import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s37321 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440993) (lf 90117) (lf 90117)) (node (lf 1008894837821505680) (lf 8486484144393913319452) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 56630687948871) (lf 1144037459110920278) (lf 56630687948871) (lf 56630687948871)) (node (lf 15504007367) (lf 882806691967041556) (lf 15504007367) (lf 15504007367))) (node (node (lf 109960827576454) (lf 864776894657298443) (lf 109960827576454) (lf 109960827576454)) (node (lf 15772000427) (lf 1008926169741606952) (lf 15772000427) (lf 15772000427)) (node (lf 1695823) (lf 6051198663690790535176) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 8191327228716233981974) (lf 811059) (lf 811059))) (node (node (lf 14027202705) (lf 105558888153099) (lf 14027202705) (lf 14027202705)) (node (lf 12282388643) (lf 8486367065097252634678) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 7969849198544423469064) (lf 52232641372183) (lf 52232641372183)) (node (lf 3449251) (lf 855785095276511268) (lf 3449251) (lf 3449251))) (node (node (lf 120407060603027) (lf 1144037459110920203) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691372719) (lf 8486511185782886891584) (lf 106115691372719) (lf 106115691372719)) (node (lf 69825498701915) (lf 8191120057635816423436) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391797) (lf 891817192172601406) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335431) (lf 3457387) (lf 1335431) (lf 1335431)) (node (lf 12013854883) (lf 954857684640038952) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453641) (lf 9372063002007264231514) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925227) (lf 7969885233938512265236) (lf 1925227) (lf 1925227))) (node (node (lf 95118293049477) (lf 94567060045864) (lf 95118293049477) (lf 95118293049477)) (node (lf 792728653582860428) (lf 819749695953223724) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972619) (lf 828744803935240200) (lf 14966972619) (lf 14966972619)) (node (lf 8523800663) (lf 936849887898239002) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161240211) (lf 1035937874518523976) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957927) (lf 8634031089679745056822) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287332425) (lf 5534689831825006821388) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293455) (lf 7969885242734605287460) (lf 3293455) (lf 3293455))) (node (node (lf 1279039888305586188) (lf 85767678656540) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 175926223028256) (lf 981894675970048072) (lf 175926223028256) (lf 175926223028256)) (node (lf 9371954918371161129118) (lf 8191327223218675843084) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3375425) (lf 999913478834339920) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630814725) (lf 3408249) (lf 4630814725) (lf 4630814725)) (node (lf 94569074278532) (lf 1116992771199516712) (lf 94569074278532) (lf 94569074278532)) (node (lf 13490512009) (lf 101165002874900) (lf 13490512009) (lf 13490512009)) (node (lf 1957999) (lf 7010501420816051503126) (lf 1957999) (lf 1957999))) (node (node (lf 1302673) (lf 128652189450280) (lf 1302673) (lf 1302673)) (node (lf 11879702695) (lf 954857684774584364) (lf 11879702695) (lf 11879702695)) (node (lf 5839167571) (lf 7969714090555602108424) (lf 5839167571) (lf 5839167571)) (node (lf 25233924184) (lf 828755800662294560) (lf 25233924184) (lf 25233924184))) (node (node (lf 116558702747780) (lf 1144030862041055243) (lf 116558702747780) (lf 116558702747780)) (node (lf 9076653869361651826838) (lf 9371954895824997842998) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136354476007636) (lf 6124994649384040972300) (lf 136354476007636) (lf 136354476007636)) (node (lf 3375389) (lf 909828290939273254) (lf 3375389) (lf 3375389))) (node (node (lf 6375612447) (lf 8633895967397272535068) (lf 6375612447) (lf 6375612447)) (node (lf 5570617411) (lf 9150620998433449492552) (lf 5570617411) (lf 5570617411)) (node (lf 123710025179345) (lf 7969687075554907602964) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195211) (lf 8191291226307494019142) (lf 3195211) (lf 3195211)))) (node (node (node (lf 581639) (lf 3383707) (lf 581639) (lf 581639)) (node (lf 1035927981061849222) (lf 1053952271081603112) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129207314800843) (lf 999917872787210328) (lf 129207314800843) (lf 129207314800843)) (node (lf 140203773485231) (lf 882806692101259286) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5435957261) (lf 100064618528822) (lf 5435957261) (lf 5435957261)) (node (lf 11215841098488869093392) (lf 9150566939844758159404) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14564368595) (lf 7969741112153366380552) (lf 14564368595) (lf 14564368595)) (node (lf 140204310388927) (lf 8191246169420499304480) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 5972959255) (lf 1035947770123173978) (lf 5972959255) (lf 5972959255)) (node (lf 11946770586) (lf 8265096213702441074752) (lf 11946770586) (lf 11946770586)) (node (lf 14698569883) (lf 828750301761896460) (lf 14698569883) (lf 14698569883)) (node (lf 3457321) (lf 909828291207708714) (lf 3457321) (lf 3457321))) (node (node (lf 14966841503) (lf 8633977032190565351452) (lf 14966841503) (lf 14966841503)) (node (lf 565315) (lf 9150593983432754987092) (lf 565315) (lf 565315)) (node (lf 1053968771877191842) (lf 7453223277486374420500) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3359063)))) (node (node (node (node (lf 286731) (lf 3375461) (lf 286731) (lf 286731)) (node (lf 1008911880453062800) (lf 8486511165991677591580) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 98531217821735768159698950) (lf 1117021358502264918) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911015) (lf 972878684514615316) (lf 16040911015) (lf 16040911015))) (node (node (lf 221195) (lf 954848888546885643) (lf 221195) (lf 221195)) (node (lf 1417261) (lf 1144034160575987752) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 7010429355525432049672) (lf 7449747535) (lf 7449747535)) (node (lf 2023635) (lf 7231844337501482516506) (lf 2023635) (lf 2023635))) (node (node (lf 1812111379) (lf 1035933476472012864) (lf 1812111379) (lf 1812111379)) (node (lf 3422855189) (lf 7822320307239519846454) (lf 3422855189) (lf 3422855189)) (node (lf 103367511405016791359471638) (lf 7674728314962298044424) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3178761) (lf 936849888569327652) (lf 3178761) (lf 3178761))) (node (node (lf 14698111123) (lf 1117019160754192486) (lf 14698111123) (lf 14698111123)) (node (lf 140200686117023) (lf 9150620994035402981440) (lf 140200686117023) (lf 140200686117023)) (node (lf 69825364451415) (lf 7969786150348663422988) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522869) (lf 936856486981271620) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597579) (lf 3260783) (lf 1597579) (lf 1597579)) (node (lf 8338730055520019054755) (lf 1035922479140667432) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166948361) (lf 9150639026026098540640) (lf 48933166948361) (lf 48933166948361)) (node (lf 13355992209000575352874) (lf 8191327227616722354196) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 774704907479523466) (lf 100059182333963) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1433647) (lf 9150404810258172526636) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 8191029983444245594120) (lf 16040845519) (lf 16040845519)) (node (lf 7986667575) (lf 6125057710773940551712) (lf 7986667575) (lf 7986667575))) (node (node (lf 1946329107) (lf 1144024265575612488) (lf 1946329107) (lf 1946329107)) (node (lf 101717107859607) (lf 1008906378532274230) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973385289) (lf 6124985642184786214924) (lf 5973385289) (lf 5973385289)) (node (lf 3277079) (lf 8781587017975575740452) (lf 3277079) (lf 3277079))) (node (node (lf 86322065875085) (lf 1053928081825529884) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691389089) (lf 1117002666804428872) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332690018385) (lf 6124994653782087483412) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522881) (lf 7969885257028256448574) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221568645) (lf 3506553) (lf 13221568645) (lf 13221568645)) (node (lf 56627600613411) (lf 105558888153128) (lf 56627600613411) (lf 56627600613411)) (node (lf 119310502109321) (lf 855766400827375638) (lf 119310502109321) (lf 119310502109321)) (node (lf 13503584176538181550126) (lf 828753600967917590) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1433739) (lf 819749699241558060) (lf 1433739) (lf 1433739)) (node (lf 12819226795) (lf 8634031084182186917932) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 6493992579054663139336) (lf 14295916739) (lf 14295916739)) (node (lf 16711884985) (lf 7969786161343779700768) (lf 16711884985) (lf 16711884985))) (node (node (lf 5838725143) (lf 123151745466379) (lf 5838725143) (lf 5838725143)) (node (lf 136352328261814) (lf 9150639002936354357302) (lf 136352328261814) (lf 136352328261814)) (node (lf 1794139) (lf 7231799293808627335180) (lf 1794139) (lf 1794139)) (node (lf 3490077) (lf 1071957877524906022) (lf 3490077) (lf 3490077))) (node (node (lf 4228112407) (lf 864776896133988380) (lf 4228112407) (lf 4228112407)) (node (lf 13356277955) (lf 1008922871206690900) (lf 13356277955) (lf 13356277955)) (node (lf 15101272225) (lf 7231844334202947633172) (lf 15101272225) (lf 15101272225)) (lf 3457357))) (node (node (node (lf 1630343) (lf 3539327) (lf 1630343) (lf 1630343)) (node (lf 22542605918217) (lf 981901273039798312) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053962173398212746) (lf 6051162634893771505672) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1958065) (lf 999900282413105174) (lf 1958065) (lf 1958065))) (node (node (lf 3288604689) (lf 1008906381149601846) (lf 3288604689) (lf 3288604689)) (node (lf 11879702701) (lf 9150593961442522431532) (lf 11879702701) (lf 11879702701)) (node (lf 117112149942421) (lf 7231916385199915925512) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204243271870) (lf 7305658340891777351716) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 5972860937) (lf 1117012562409111563) (lf 5972860937) (lf 5972860937)) (node (lf 35738356211743) (lf 9371900858127027437632) (lf 35738356211743) (lf 35738356211743)) (node (lf 122610245001371) (lf 7674566187574735667212) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309867) (lf 891813893100847152) (lf 3309867) (lf 3309867))) (node (node (lf 6509830173) (lf 8265096193911231774748) (lf 6509830173) (lf 6509830173)) (node (lf 696389) (lf 9371981933915436531796) (lf 696389) (lf 696389)) (node (lf 195719646969892) (lf 8781388850795878055956) (lf 195719646969892) (lf 195719646969892)) (lf 3539287)))) (node (node (node (node (lf 548899) (lf 3506533) (lf 548899) (lf 548899)) (node (lf 2886000675) (lf 8634112140179386712092) (lf 2886000675) (lf 2886000675)) (node (lf 1035937878814244998) (lf 8634085152666482901082) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407143526599) (lf 7969849205141493235732) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1269899) (lf 981870486713761803) (lf 1269899) (lf 1269899)) (node (lf 26941055082509) (lf 1144037459110920232) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 7674512142180183867400) (lf 6375989319) (lf 6375989319)) (node (lf 1728691) (lf 7969714100451206758426) (lf 1728691) (lf 1728691))) (node (node (lf 10134659219) (lf 1116998268757737483) (lf 10134659219) (lf 10134659219)) (node (lf 20669825044) (lf 8486403093894271664182) (lf 20669825044) (lf 20669825044)) (node (lf 66526426882133) (lf 7674737322161552801800) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178765) (lf 7674701308757696561188) (lf 3178765) (lf 3178765))) (node (node (lf 18143888236557) (lf 1144042956669141003) (lf 18143888236557) (lf 18143888236557)) (node (lf 17114325167) (lf 9372062987713613070400) (lf 17114325167) (lf 17114325167)) (node (lf 140202833862875) (lf 936849886958714892) (lf 140202833862875) (lf 140202833862875)) (node (lf 3522871) (lf 909835988728627270) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3020234789) (lf 864791188308672552) (lf 3020234789) (lf 3020234789)) (node (lf 114912455614661) (lf 9371999958209550696550) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407411962027) (lf 6125039690877872898070) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 253963) (lf 109955994943499) (lf 253963) (lf 253963)) (node (lf 7449485359) (lf 8043645201829859950636) (lf 7449485359) (lf 7449485359)) (node (lf 12396644407632502259728) (lf 828747002958528520) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17114783975) (lf 7453223284083444187168) (lf 17114783975) (lf 17114783975))) (node (node (lf 696341) (lf 981901273039798283) (lf 696341) (lf 696341)) (node (lf 100617327796375) (lf 1144014369366655030) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120967257) (lf 7010429357724455305228) (lf 8120967257) (lf 8120967257)) (node (lf 3424537) (lf 828755801064947750) (lf 3424537) (lf 3424537))) (node (node (lf 10805813397) (lf 7822194192156302082076) (lf 10805813397) (lf 10805813397)) (node (lf 106115624272032) (lf 8634058121173113978952) (lf 106115624272032) (lf 106115624272032)) (node (lf 1585320401457315920) (lf 7674521155976508391444) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211591) (lf 7969885260326791331908) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074183301) (lf 3375485) (lf 11074183301) (lf 11074183301)) (node (lf 56628540203047) (lf 1053947873035026472) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027399305) (lf 101166076616740) (lf 14027399305) (lf 14027399305)) (node (lf 16040943823) (lf 7674593214670058078230) (lf 16040943823) (lf 16040943823))) (node (node (lf 1695879) (lf 1008900880973791243) (lf 1695879) (lf 1695879)) (node (lf 16040583343) (lf 1008900880974135340) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 7674584199774221926408) (lf 1744981) (lf 1744981)) (node (lf 1007707) (lf 972878685319921696) (lf 1007707) (lf 1007707))) (node (node (lf 86871553228934) (lf 128649974693899) (lf 86871553228934) (lf 86871553228934)) (node (lf 16644571321) (lf 900825484362317888) (lf 16644571321) (lf 16644571321)) (node (lf 12765696389844703002650) (lf 828747003226963980) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3162407) (lf 7674728331454972461094) (lf 3162407) (lf 3162407))) (node (node (lf 10805829783) (lf 8633941003393546321948) (lf 10805829783) (lf 10805829783)) (node (lf 13624729795) (lf 1144030862041071700) (lf 13624729795) (lf 13624729795)) (node (lf 1859683) (lf 8191075026037589147668) (lf 1859683) (lf 1859683)) (lf 3293521))) (node (node (node (lf 4899020805) (lf 9060401163) (lf 4899020805) (lf 4899020805)) (node (lf 1333091880732491784) (lf 1117009263874179112) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 5436432397) (lf 7231754255613330292744) (lf 5436432397) (lf 5436432397)) (node (lf 1007735) (lf 7674728322658879438870) (lf 1007735) (lf 1007735))) (node (node (lf 10805715085) (lf 1035927979182309430) (lf 10805715085) (lf 10805715085)) (node (lf 11879686289) (lf 9150638997438796218412) (lf 11879686289) (lf 11879686289)) (node (lf 14295802005) (lf 882806691161735176) (lf 14295802005) (lf 14295802005)) (node (lf 3187075) (lf 828755800930730020) (lf 3187075) (lf 3187075))) (node (node (lf 1261056276323024904) (lf 1035951068658057312) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 11732696719620923899934) (lf 1053947873035206720) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 1794261) (lf 8191093036038052151308) (lf 1794261) (lf 1794261)) (node (lf 3457325) (lf 1071957878195994672) (lf 3457325) (lf 3457325))) (node (node (lf 53330676293649) (lf 9371900838335818137628) (lf 53330676293649) (lf 53330676293649)) (node (lf 109964384813188) (lf 1008926169741606998) (lf 109964384813188) (lf 109964384813188)) (node (lf 61029808365607) (lf 7305658332095684329492) (lf 61029808365607) (lf 61029808365607)) (lf 3473755)))) (node (node (node (node (lf 1204357) (lf 3457383) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 9372062967922403770396) (lf 11476967587) (lf 11476967587)) (node (lf 44535120453701) (lf 9150621008329054142554) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892553) (lf 7969876226739257507860) (lf 1892553) (lf 1892553))) (node (node (lf 3020136461) (lf 1116978478555529244) (lf 3020136461) (lf 3020136461)) (node (lf 97318390292645) (lf 1144042956669141032) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448519) (lf 5903633718300100444168) (lf 14027448519) (lf 14027448519)) (node (lf 8121147495) (lf 7453277323980437848090) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403111059) (lf 109960223178824) (lf 10403111059) (lf 10403111059)) (node (lf 65424633159703) (lf 954863182332723254) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288983) (lf 7969930263337716285448) (lf 6510288983) (lf 6510288983)) (node (lf 3162383) (lf 7674728330355460833316) (lf 3162383) (lf 3162383))) (node (node (lf 10477894764999764770828) (lf 819740897712603164) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 9371810785588483047582) (lf 8486457146985404858440) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 140202699612319) (lf 8191246158425383026700) (lf 140202699612319) (lf 140202699612319)) (node (lf 3277119) (lf 1071965575314260038) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2483101701) (lf 3506547) (lf 2483101701) (lf 2483101701)) (node (lf 94569074278532) (lf 981884780365135912) (lf 94569074278532) (lf 94569074278532)) (node (lf 119311039013063) (lf 675614719150833672) (lf 119311039013063) (lf 119311039013063)) (node (lf 130857656139946) (lf 8191075027137100775446) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 647215) (lf 119855827861544) (lf 647215) (lf 647215)) (node (lf 4228243495) (lf 7822320301741961707564) (lf 4228243495) (lf 4228243495)) (node (lf 14027399313) (lf 6125039683181291503624) (lf 14027399313) (lf 14027399313)) (node (lf 2039929) (lf 6494001599448057430048) (lf 2039929) (lf 2039929))) (node (node (lf 954848892909928580) (lf 1053958868151468043) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 7010591510958326464662) (lf 9371927874227233570870) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136903762026697) (lf 7674512144379207122956) (lf 136903762026697) (lf 136903762026697)) (node (lf 3244315) (lf 7969786164642314584102) (lf 3244315) (lf 3244315))) (node (node (lf 1302559) (lf 7822239228152575868956) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 8634085142770878251080) (lf 1597507) (lf 1597507)) (node (lf 1585320401054597152) (lf 7231817312605183361044) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3342663) (lf 7969930296323065118788) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1105927) (lf 3473789) (lf 1105927) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 109956934729768) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6107553867) (lf 972881981371777086) (lf 6107553867) (lf 6107553867)) (node (lf 17114718415) (lf 7674638250666331865110) (lf 17114718415) (lf 17114718415))) (node (node (lf 7600842271574581133446) (lf 900819990092513334) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 35737416605737) (lf 1144008871808516140) (lf 35737416605737) (lf 35737416605737)) (node (lf 1531272257522515988) (lf 828753600028393480) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 14093884496544902529118) (lf 7969876233336327274528) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 2214780949) (lf 139647037456470) (lf 2214780949) (lf 2214780949)) (node (lf 12013887643) (lf 8633977051981774651456) (lf 12013887643) (lf 12013887643)) (node (lf 14967070931) (lf 7674539165976971395084) (lf 14967070931) (lf 14967070931)) (node (lf 3309863) (lf 7969930279830390702118) (lf 3309863) (lf 3309863))) (node (node (lf 12819095707) (lf 900805693153017884) (lf 12819095707) (lf 12819095707)) (node (lf 15235375299) (lf 9150566961834990714964) (lf 15235375299) (lf 15235375299)) (node (lf 7181492323) (lf 828752501322055700) (lf 7181492323) (lf 7181492323)) (lf 3424597))) (node (node (node (lf 79174032212100) (lf 85764591550475) (lf 79174032212100) (lf 79174032212100)) (node (lf 10994736874783047434250) (lf 126450683002920) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1495239061718728716) (lf 7969624018563054534664) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 1007715) (lf 7969885235038023893014) (lf 1007715) (lf 1007715))) (node (node (lf 11879456905) (lf 900825487650652224) (lf 11879456905) (lf 11879456905)) (node (lf 450611) (lf 7822284278442500816950) (lf 450611) (lf 450611)) (node (lf 52232775720983) (lf 972878683709308936) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260675) (lf 7231916400593078714404) (lf 3260675) (lf 3260675))) (node (node (lf 85232590831888008332066826) (lf 1117015861950873696) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953575607) (lf 8486484164185122619456) (lf 12953575607) (lf 12953575607)) (node (lf 1745053) (lf 7010528436916257636364) (lf 1745053) (lf 1745053)) (node (lf 3244337) (lf 7969885249331675054128) (lf 3244337) (lf 3244337))) (node (node (lf 106113677893777) (lf 1053928081825906716) (lf 106113677893777) (lf 106113677893777)) (node (lf 1630279) (lf 1144034160575987798) (lf 1630279) (lf 1630279)) (node (lf 13208400242012121219142) (lf 828759098391920660) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3318163))))) (node (node (node (node (node (lf 286725) (lf 3490145) (lf 286725) (lf 286725)) (node (lf 1008911880453079196) (lf 8634058096983858167836) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 98530627489893313900199942) (lf 1053968763756265558) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504007335) (lf 891813891221798932) (lf 15504007335) (lf 15504007335))) (node (node (lf 109960827576452) (lf 900805696441352220) (lf 109960827576452) (lf 109960827576452)) (node (lf 15772016811) (lf 1035947767908483112) (lf 15772016811) (lf 15772016811)) (node (lf 5436465227) (lf 6124985639985762959368) (lf 5436465227) (lf 5436465227)) (node (lf 679987) (lf 8781650060673777647638) (lf 679987) (lf 679987))) (node (node (lf 7674638256168252833928) (lf 981890280943468608) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12282388627) (lf 8633941017687197483062) (lf 12282388627) (lf 12282388627)) (node (lf 65426780905495) (lf 8191210127429340741640) (lf 65426780905495) (lf 65426780905495)) (node (lf 3514795) (lf 882806693040783396) (lf 3514795) (lf 3514795))) (node (node (lf 14698127515) (lf 1053968763756265483) (lf 14698127515) (lf 14698127515)) (node (lf 106115691372703) (lf 8634085138372831739968) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690001999) (lf 8781415867995595816972) (lf 53332690001999) (lf 53332690001999)) (node (lf 3424565) (lf 972881985465417790) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597575) (lf 3506539) (lf 1597575) (lf 1597575)) (node (lf 15235080355) (lf 94563771711528) (lf 15235080355) (lf 15235080355)) (node (lf 48933166964745) (lf 8634112177562782056544) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030076604459) (lf 8191246162823429537812) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 6346382602072256233604) (lf 94560953106443) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 96768634470540) (lf 8264961094718503436332) (lf 96768634470540) (lf 96768634470540)) (node (lf 16040714443) (lf 7231799291609604079624) (lf 16040714443) (lf 16040714443)) (node (lf 8523800631) (lf 972878684917268506) (lf 8523800631) (lf 8523800631))) (node (node (lf 7748434236364146507923) (lf 1035937872303685643) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 9150539923744552026166) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769429) (lf 5682263784414951669772) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326223) (lf 8191246171619522560036) (lf 3326223) (lf 3326223))) (node (node (lf 88521223397525) (lf 981870486713860124) (lf 88521223397525) (lf 88521223397525)) (node (lf 1441187619047604256) (lf 1008916274136924232) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1144037465621381278) (lf 8781650055176219508748) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3408193) (lf 999917876880851032) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9463472261) (lf 3424633) (lf 9463472261) (lf 9463472261)) (node (lf 11544076420) (lf 1144014369366392872) (lf 11544076420) (lf 11544076420)) (node (lf 119311039013061) (lf 972858891627593748) (lf 119311039013061) (lf 119311039013061)) (node (lf 69826438324327) (lf 7969732112650693017622) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1433745) (lf 136348502523944) (lf 1433745) (lf 1433745)) (node (lf 12819243183) (lf 8043735273822407524396) (lf 12819243183) (lf 12819243183)) (node (lf 6107603027) (lf 8191075019440519381000) (lf 6107603027) (lf 6107603027)) (node (lf 16712130777) (lf 828759099197227040) (lf 16712130777) (lf 16712130777))) (node (node (lf 1237015) (lf 119855827861590) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 8634112154473037873206) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136354006204616) (lf 6272568601973985820684) (lf 136354006204616) (lf 136354006204616)) (node (lf 3391773) (lf 936849888703545382) (lf 3391773) (lf 3391773))) (node (node (lf 2080595991) (lf 9150404801462079504412) (lf 2080595991) (lf 2080595991)) (node (lf 6644359235) (lf 9150639012831959007304) (lf 6644359235) (lf 6644359235)) (node (lf 123710025179297) (lf 6051252713483388846100) (lf 123710025179297) (lf 123710025179297)) (node (lf 3342667) (lf 8191327255104513048646) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1122439) (lf 3408255) (lf 1122439) (lf 1122439)) (node (lf 1035927981531652230) (lf 1117002666804314152) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 129207314768067) (lf 1071975466825269336) (lf 129207314768067) (lf 129207314768067)) (node (lf 140203773452495) (lf 891813891356016662) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 2214731785) (lf 100061329932299) (lf 2214731785) (lf 2214731785)) (node (lf 11215908654132681342992) (lf 9371927868729675431980) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 119311307530437) (lf 8191102041038283653128) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204310257855) (lf 8191327234213792120864) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 5972877321) (lf 1035947767908483083) (lf 5972877321) (lf 5972877321)) (node (lf 104465551409306) (lf 8486457142587358347328) (lf 104465551409306) (lf 104465551409306)) (node (lf 14698504347) (lf 7231844329804901122060) (lf 14698504347) (lf 14698504347)) (node (lf 3162411) (lf 936849888971980842) (lf 3162411) (lf 3162411))) (node (node (lf 1318945) (lf 9150485866255372320796) (lf 1318945) (lf 1318945)) (node (lf 5704851525) (lf 9371954912317672259668) (lf 5704851525) (lf 5704851525)) (node (lf 6644342821) (lf 7674584206371291693076) (lf 6644342821) (lf 6644342821)) (lf 3408215)))) (node (node (node (node (lf 548875) (lf 3391845) (lf 548875) (lf 548875)) (node (lf 1335331) (lf 8634085118581622439964) (lf 1335331) (lf 1335331)) (node (lf 127007486189767) (lf 1144042956669141078) (lf 127007486189767) (lf 127007486189767)) (node (lf 16577781959) (lf 999900282278887444) (lf 16577781959) (lf 16577781959))) (node (node (lf 352267) (lf 85770967367708) (lf 352267) (lf 352267)) (node (lf 26941055131685) (lf 1035951066443415592) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 7231790284410349322248) (lf 5302214727) (lf 5302214727)) (node (lf 2023603) (lf 7305631313796454940698) (lf 2023603) (lf 2023603))) (node (node (lf 1812127763) (lf 1035933474257109003) (lf 1812127763) (lf 1812127763)) (node (lf 20669939748) (lf 900819986804178998) (lf 20669939748) (lf 20669939748)) (node (lf 1777753) (lf 7969876220142187741192) (lf 1777753) (lf 1777753)) (node (lf 3227913) (lf 972878685588357156) (lf 3227913) (lf 3227913))) (node (node (lf 8043492070650799079562) (lf 1144040758250029158) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819292335) (lf 9371981922920320254016) (lf 12819292335) (lf 12819292335)) (node (lf 105784551419033653416149022) (lf 882806691430170636) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3359031) (lf 972885284000301124) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 1053936877918584872) (lf 1351717) (lf 1351717)) (node (lf 48933703852041) (lf 9371999954911015813216) (lf 48933703852041) (lf 48933703852041)) (node (lf 13355992207350703931434) (lf 828747003898052630) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 774704907278172292) (lf 105562176487464) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3288719403) (lf 7379562415175108132908) (lf 3288719403) (lf 3288719403)) (node (lf 1712209) (lf 6051225685288554807304) (lf 1712209) (lf 1712209)) (node (lf 17114800375) (lf 6493992592248802672672) (lf 17114800375) (lf 17114800375))) (node (node (lf 237589) (lf 116557292945492) (lf 237589) (lf 237589)) (node (lf 135802102669479) (lf 1035927976699150390) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901717) (lf 6272559594774731063308) (lf 8120901717) (lf 8120901717)) (node (lf 3293463) (lf 8191327236412815376420) (lf 3293463) (lf 3293463))) (node (node (lf 10537361557) (lf 1116978477548240924) (lf 10537361557) (lf 10537361557)) (node (lf 106115691323553) (lf 1144024264971305032) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690018337) (lf 828744804740546580) (lf 53332690018337) (lf 53332690018337)) (node (lf 3547567) (lf 8191246185913173721150) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 3539321) (lf 10000375941) (lf 10000375941)) (node (lf 30239724216359) (lf 981890277923356712) (lf 30239724216359) (lf 30239724216359)) (node (lf 13490495625) (lf 972859991139221526) (lf 13490495625) (lf 13490495625)) (node (lf 110621361574202983892762670) (lf 7231871356900223533078) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1695883) (lf 864785690750451723) (lf 1695883) (lf 1695883)) (node (lf 16040452267) (lf 9150539918246993887276) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 828752500516749320) (lf 14295916691) (lf 14295916691)) (node (lf 136905708208312) (lf 882806692772347936) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 5838921751) (lf 126452897726550) (lf 5838921751) (lf 5838921751)) (node (lf 136352328261814) (lf 9371999931821271629878) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232909840411) (lf 7453160222693544607756) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522845) (lf 7969849215037097885734) (lf 3522845) (lf 3522845))) (node (node (lf 6375596055) (lf 8043645193033766928412) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 1035944469373567060) (lf 13624713411) (lf 13624713411)) (node (lf 15101206689) (lf 7305631310497920057364) (lf 15101206689) (lf 15101206689)) (lf 3490125))) (node (node (node (lf 1122313) (lf 9060024331) (lf 1122313) (lf 1122313)) (node (lf 26940786663433) (lf 1008922871206674472) (lf 26940786663433) (lf 26940786663433)) (node (lf 1053962173196812426) (lf 6124949611188743929864) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040730801) (lf 1071957876451164182) (lf 16040730801) (lf 16040730801))) (node (node (lf 5436088337) (lf 1008906378532012043) (lf 5436088337) (lf 5436088337)) (node (lf 12953460911) (lf 9371954890327439704108) (lf 12953460911) (lf 12953460911)) (node (lf 14564368581) (lf 7305703361494888349704) (lf 14564368581) (lf 14564368581)) (node (lf 140204243140798) (lf 7674593222366639472676) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 5972959241) (lf 1117012563684425818) (lf 5972959241) (lf 5972959241)) (node (lf 69823350956087) (lf 981890277923536960) (lf 69823350956087) (lf 69823350956087)) (node (lf 120410684874907) (lf 7969714092754625363980) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326251) (lf 936849889374634032) (lf 3326251) (lf 3326251))) (node (node (lf 53330676293661) (lf 8486457122796149047324) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111478853765) (lf 9150639019429028773972) (lf 117111478853765) (lf 117111478853765)) (node (lf 195719646969892) (lf 6494001592850987663380) (lf 195719646969892) (lf 195719646969892)) (lf 3359067)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539301) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3422871587) (lf 9150620974244193681436) (lf 3422871587) (lf 3422871587)) (node (lf 1035941177416278150) (lf 9150593986731289870426) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 135805726941383) (lf 7305793440084505690132) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1400971) (lf 1008892084880637963) (lf 1400971) (lf 1400971)) (node (lf 1351106279510458404) (lf 1117019159478976552) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449731143) (lf 7969660047360073564168) (lf 7449731143) (lf 7449731143)) (node (lf 135255098540210) (lf 7453223280784909303834) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10403094675) (lf 1144019867529101376) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 8633977046484216512566) (lf 1499191) (lf 1499191)) (node (lf 5973401685) (lf 7969885227341442498568) (lf 5973401685) (lf 5973401685)) (node (lf 3244301) (lf 7969849213937586257956) (lf 3244301) (lf 3244301))) (node (node (lf 15944730714125) (lf 1144050653854679160) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325151) (lf 954873077937373256) (lf 17114325151) (lf 17114325151)) (node (lf 140202833862863) (lf 972878683977744396) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162431) (lf 936857586492899398) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1089541) (lf 3359091) (lf 1089541) (lf 1089541)) (node (lf 335909) (lf 900819985864507432) (lf 335909) (lf 335909)) (node (lf 119310502125765) (lf 9372063008604333998182) (lf 119310502125765) (lf 119310502125765)) (node (lf 131407411765419) (lf 828750302432985110) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 385035) (lf 116557292929064) (lf 385035) (lf 385035)) (node (lf 3154468903) (lf 8265006130714777223212) (lf 3154468903) (lf 3154468903)) (node (lf 14027448521) (lf 7305604282303086018568) (lf 14027448521) (lf 14027448521)) (node (lf 17114783927) (lf 7969732118148251156512) (lf 17114783927) (lf 17114783927))) (node (node (lf 5704491029) (lf 1008922873824018516) (lf 5704491029) (lf 5704491029)) (node (lf 105015642742935) (lf 8265123229802647207990) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901705) (lf 7231790286609372577804) (lf 8120901705) (lf 8120901705)) (node (lf 3490073) (lf 828759099599880230) (lf 3490073) (lf 3490073))) (node (node (lf 10805813389) (lf 8633850931400998748188) (lf 10805813389) (lf 10805813389)) (node (lf 106115624206496) (lf 9150566955237920948296) (lf 106115624206496) (lf 106115624206496)) (node (lf 1585320401457315872) (lf 7969669061156398088212) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3227975) (lf 8191246189211708604484) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221666949) (lf 3391869) (lf 13221666949) (lf 13221666949)) (node (lf 88858040197222780681601030) (lf 1116998268757737512) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564270217) (lf 882796794684669990) (lf 14564270217) (lf 14564270217)) (node (lf 16040943791) (lf 7969741119849947774998) (lf 16040943791) (lf 16040943791))) (node (node (lf 1433759) (lf 1116987274916986924) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 1035922479141011500) (lf 1450033) (lf 1450033)) (node (lf 46734814781461) (lf 7969732104954111623176) (lf 46734814781461) (lf 46734814781461)) (node (lf 3113082) (lf 999900283084193824) (lf 3113082) (lf 3113082))) (node (node (lf 100065692762246) (lf 136348502523990) (lf 100065692762246) (lf 100065692762246)) (node (lf 12819259563) (lf 8043681241621995257920) (lf 12819259563) (lf 12819259563)) (node (lf 12765696389844702937114) (lf 7231817308207136849932) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3211559) (lf 7969876236634862157862) (lf 3211559) (lf 3211559))) (node (node (lf 12819112095) (lf 9150449837458353291292) (lf 12819112095) (lf 12819112095)) (node (lf 14161600707) (lf 8265123246295321624660) (lf 14161600707) (lf 14161600707)) (node (lf 843875) (lf 6125057704176870785044) (lf 843875) (lf 843875)) (lf 3342673))) (node (node (node (lf 2751602697) (lf 136348502523915) (lf 2751602697) (lf 2751602697)) (node (lf 1400875) (lf 1144030862041055272) (lf 1400875) (lf 1400875)) (node (lf 5033730061) (lf 7305541231908302716936) (lf 5033730061) (lf 5033730061)) (node (lf 974947) (lf 7969876227838769135638) (lf 974947) (lf 974947))) (node (node (lf 11879456909) (lf 1116992772206690358) (lf 11879456909) (lf 11879456909)) (node (lf 12953460881) (lf 9371999926323713490988) (lf 12953460881) (lf 12953460881)) (node (lf 972894631594852500) (lf 891813890416492552) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3195139) (lf 7305676355290286866468) (lf 3195139) (lf 3195139))) (node (node (lf 1261056276323008520) (lf 1035951066443415563) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 11732696719620923834398) (lf 1116998268757917760) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1794205) (lf 828753600296828940) (lf 1794205) (lf 1794205)) (node (lf 3522861) (lf 7969849220534656024624) (lf 3522861) (lf 3522861))) (node (node (lf 87046201075363972919820304) (lf 981870486714236956) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 954873085387358340) (lf 1035947767908483158) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 56631493189671) (lf 7674593213570546450452) (lf 56631493189671) (lf 56631493189671)) (lf 3490139)))) (node (node (node (node (lf 1335429) (lf 3359083) (lf 1335429) (lf 1335429)) (node (lf 12013838499) (lf 819749693805658152) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964805) (lf 9371981937213971415130) (lf 48933166964805) (lf 48933166964805)) (node (lf 16711999689) (lf 8191237155624174780436) (lf 16711999689) (lf 16711999689))) (node (node (lf 80999653353768227677749252) (lf 1116978477548142603) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292621) (lf 1144050653250650152) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966989007) (lf 6051207670890045292552) (lf 14966989007) (lf 14966989007)) (node (lf 8121147479) (lf 882806692369694746) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013723795) (lf 981894675969933323) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578662) (lf 8043735279319965663286) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426882121) (lf 8191291192222633558024) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211535) (lf 7969876235535350530084) (lf 3211535) (lf 3211535))) (node (node (lf 1279039888305635348) (lf 864776894657396764) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1581121) (lf 8634031099575349706824) (lf 1581121) (lf 1581121)) (node (lf 1144037465621479630) (lf 7674755338759085572108) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3309887) (lf 936859785516154954) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630585349) (lf 3539315) (lf 4630585349) (lf 4630585349)) (node (lf 11544076450) (lf 1008906378532012072) (lf 11544076450) (lf 11544076450)) (node (lf 14027399367) (lf 666609718919331852) (lf 14027399367) (lf 14027399367)) (node (lf 130857655943338) (lf 6125057705276382412822) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 81605370723245044590002182) (lf 123154362794024) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 900814489246040108) (lf 7449468967) (lf 7449468967)) (node (lf 15101206673) (lf 6493974564656153624584) (lf 15101206673) (lf 15101206673)) (node (lf 206716307161176) (lf 828753601639006240) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 116558702747794) (lf 1117009264881107028) (lf 116558702747794) (lf 116558702747794)) (node (lf 9076653869361651925158) (lf 8486511180285328752694) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136904298930377) (lf 7969660049559096819724) (lf 136904298930377) (lf 136904298930377)) (node (lf 3277083) (lf 855785095410728998) (lf 3277083) (lf 3277083))) (node (node (lf 2214846491) (lf 819740899860201500) (lf 2214846491) (lf 2214846491)) (node (lf 4765294659) (lf 9150593976835685220424) (lf 4765294659) (lf 4765294659)) (node (lf 15101321433) (lf 7305604288900155785236) (lf 15101321433) (lf 15101321433)) (node (lf 3408201) (lf 8191291225207982391364) (lf 3408201) (lf 3408201)))) (node (node (node (lf 73735) (lf 3506557) (lf 73735) (lf 73735)) (node (lf 127005338427555) (lf 981894675969933352) (lf 127005338427555) (lf 127005338427555)) (node (lf 7181393995) (lf 972885279906660420) (lf 7181393995) (lf 7181393995)) (node (lf 17114718383) (lf 7969786155846221561878) (lf 17114718383) (lf 17114718383))) (node (node (lf 1187857) (lf 900819985864507403) (lf 1187857) (lf 1187857)) (node (lf 35737416572945) (lf 8265123224305089069100) (lf 35737416572945) (lf 35737416572945)) (node (lf 12544182333624451366932) (lf 7231871349203642138632) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 14093884496544902529086) (lf 8191237162221244547104) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1543675913) (lf 139646433148939) (lf 1543675913) (lf 1543675913)) (node (lf 12752142506) (lf 9150485886046581620800) (lf 12752142506) (lf 12752142506)) (node (lf 14967070923) (lf 7969687071156861091852) (lf 14967070923) (lf 14967070923)) (node (lf 3326247) (lf 8191327237512327004198) (lf 3326247) (lf 3326247))) (node (node (lf 14966579355) (lf 8043681221830785957916) (lf 14966579355) (lf 14966579355)) (node (lf 8338874188302428700867) (lf 9371927890719907987540) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772475619) (lf 7010501419716539875348) (lf 15772475619) (lf 15772475619)) (lf 3473749))) (node (node (node (lf 900799099506311300) (lf 774704900767711243) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745468587) (lf 128649974693928) (lf 11745468587) (lf 11745468587)) (node (lf 182524299526156) (lf 5534689829625983565832) (lf 182524299526156) (lf 182524299526156)) (node (lf 1007699) (lf 8191246163922941165590) (lf 1007699) (lf 1007699))) (node (node (lf 14026940553) (lf 954868679756480523) (lf 14026940553) (lf 14026940553)) (node (lf 417827) (lf 864791189785149494) (lf 417827) (lf 417827)) (node (lf 48934106488855) (lf 999900281473581064) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293443) (lf 7305703376888051138596) (lf 3293443) (lf 3293443))) (node (node (lf 10404368998033136959498) (lf 1117015860944044043) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953575599) (lf 8634058116775067467840) (lf 12953575599) (lf 12953575599)) (node (lf 123159933780124) (lf 7453250294686092181516) (lf 123159933780124) (lf 123159933780124)) (node (lf 3260721) (lf 7969930285327948841008) (lf 3260721) (lf 3260721))) (node (node (lf 123708011454621) (lf 1116978477548617756) (lf 123708011454621) (lf 123708011454621)) (node (lf 47833655337027) (lf 1035951066443415638) (lf 47833655337027) (lf 47833655337027)) (node (lf 13208400242012121219110) (lf 7305703368091958116372) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3342687))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 548869) (lf 548869)) (node (lf 8265006124671624773776) (lf 9150566931048665137180) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 98531217785703672605851654) (lf 1117019159478976598) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577847527) (lf 909828289731313684) (lf 16577847527) (lf 16577847527))) (node (node (lf 1138699) (lf 900805692213133323) (lf 1138699) (lf 1138699)) (node (lf 15771984035) (lf 1053962166686400552) (lf 15771984035) (lf 15771984035)) (node (lf 5436465223) (lf 6493920521460625080328) (lf 5436465223) (lf 5436465223)) (node (lf 13651140118577370775602) (lf 6051252716781923729434) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1204243) (lf 981890277923356683) (lf 1204243) (lf 1204243)) (node (lf 1466531) (lf 9150449851752004452406) (lf 1466531) (lf 1466531)) (node (lf 103367511432038939215151174) (lf 7305793433487435923464) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3547567) (lf 891813892295540772) (lf 3547567) (lf 3547567))) (node (node (lf 10671579283) (lf 1117019160485757030) (lf 10671579283) (lf 10671579283)) (node (lf 140200686117047) (lf 9150593972437638709312) (lf 140200686117047) (lf 140200686117047)) (node (lf 69825498701911) (lf 828759097855049740) (lf 69825498701911) (lf 69825498701911)) (node (lf 3473717) (lf 891820490707484740) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1204363) (lf 3162479) (lf 1204363) (lf 1204363)) (node (lf 12013887651) (lf 981879282806915112) (lf 12013887651) (lf 12013887651)) (node (lf 48933703852101) (lf 9150621011627589025888) (lf 48933703852101) (lf 48933703852101)) (node (lf 13355992209000575549514) (lf 7674755343157132083220) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 702640716170477700) (lf 94567328481320) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 95119165653132) (lf 8486322023603420708908) (lf 95119165653132) (lf 95119165653132)) (node (lf 14966972615) (lf 7305586267904576503816) (lf 14966972615) (lf 14966972615)) (node (lf 7986798679) (lf 999900282681540634) (lf 7986798679) (lf 7986798679))) (node (node (lf 1220629) (lf 1053952273296474184) (lf 1220629) (lf 1220629)) (node (lf 105015777091751) (lf 9371900852629469298742) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288981) (lf 5903624713299868942348) (lf 6510288981) (lf 6510288981)) (node (lf 3211543) (lf 7969930278730879074340) (lf 3211543) (lf 3211543))) (node (node (lf 88521223397517) (lf 1008892084880736284) (lf 88521223397517) (lf 88521223397517)) (node (lf 175926222913568) (lf 1035937872303800392) (lf 175926222913568) (lf 175926222913568)) (node (lf 1144036915530023070) (lf 5903633724897170210836) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3440961) (lf 1071975470918910040) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 900825483422728232) (lf 1368103) (lf 1368103)) (node (lf 14027399365) (lf 747680009770287126) (lf 14027399365) (lf 14027399365)) (node (lf 13503516619794991923246) (lf 8191093041535610290198) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695889) (lf 139647037456424) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 8265096202707324796972) (lf 16040468655) (lf 16040468655)) (node (lf 6107619411) (lf 6125057697579801018376) (lf 6107619411) (lf 6107619411)) (node (lf 16712130745) (lf 7231916398394055458848) (lf 16712130745) (lf 16712130745))) (node (node (lf 5838659603) (lf 119852807929867) (lf 5838659603) (lf 5838659603)) (node (lf 136902151184567) (lf 9150620988537844842550) (lf 136902151184567) (lf 136902151184567)) (node (lf 136354476007624) (lf 6493929530858903093260) (lf 136354476007624) (lf 136354476007624)) (node (lf 3440925) (lf 972878685722574886) (lf 3440925) (lf 3440925))) (node (node (lf 4228112411) (lf 7379562406379015110684) (lf 4228112411) (lf 4228112411)) (node (lf 6644392003) (lf 9371999941716876279880) (lf 6644392003) (lf 6644392003)) (node (lf 123710025113761) (lf 6125039689778361270292) (lf 123710025113761) (lf 123710025113761)) (node (lf 3391821) (lf 8191327260602071187536) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1237127) (lf 3441023) (lf 1237127) (lf 1237127)) (node (lf 8486322024707295297670) (lf 1144024264971190312) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 981897982089117834) (lf 5460866824533992112136) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9372022478413690945710) (lf 936849887629803542) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 3288473609) (lf 981884783385329718) (lf 3288473609) (lf 3288473609)) (node (lf 11215908654132681310224) (lf 8486511174787770613804) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14295916741) (lf 6494019600652427411464) (lf 14295916741) (lf 14295916741)) (node (lf 140203773386943) (lf 8781623044573571514400) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2214764553) (lf 1053962166686400523) (lf 2214764553) (lf 2214764553)) (node (lf 1564735) (lf 8634031095177303195712) (lf 1564735) (lf 1564735)) (node (lf 122610245066955) (lf 7305631306099873546252) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195179) (lf 999900283755282474) (lf 3195179) (lf 3195179))) (node (node (lf 6509830175) (lf 954848888681562140) (lf 6509830175) (lf 6509830175)) (node (lf 598085) (lf 8634112170965712289876) (lf 598085) (lf 598085)) (node (lf 23891558468) (lf 7969732111551181389844) (lf 23891558468) (lf 23891558468)) (lf 3424599)))) (node (node (node (node (lf 286739) (lf 3424613) (lf 286739) (lf 286739)) (node (lf 2617548835) (lf 9150593952646429409308) (lf 2617548835) (lf 2617548835)) (node (lf 927851487757353094) (lf 1144050653250650198) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16577781927) (lf 1071957876316946452) (lf 16577781927) (lf 16577781927))) (node (node (lf 614411) (lf 85767678558219) (lf 614411) (lf 614411)) (node (lf 26941055131661) (lf 1053965465221333032) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 7305577260705321746440) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 7453205266386399789082) (lf 1859795) (lf 1859795))) (node (node (lf 3422740499) (lf 1053947873035026443) (lf 3422740499) (lf 3422740499)) (node (lf 20669939732) (lf 8043681236124437119030) (lf 20669939732) (lf 20669939732)) (node (lf 53332287348821) (lf 8191237149027105013768) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293449) (lf 999900283352629284) (lf 3293449) (lf 3293449))) (node (node (lf 1286173) (lf 1144040757645852683) (lf 1286173) (lf 1286173)) (node (lf 12819292319) (lf 9150639008433912496192) (lf 12819292319) (lf 12819292319)) (node (lf 105785658228184424664121374) (lf 891813890684928012) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3408183) (lf 999906881764573252) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597587) (lf 3309935) (lf 1597587) (lf 1597587)) (node (lf 303139) (lf 1116987273641295912) (lf 303139) (lf 303139)) (node (lf 12101460473106039095364) (lf 9372063005305799114848) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 109412288176132714901618730) (lf 7453178242589612261398) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 139275) (lf 105557411561483) (lf 139275) (lf 139275)) (node (lf 3288719399) (lf 7822284272944942678060) (lf 3288719399) (lf 3288719399)) (node (lf 53331750412361) (lf 6125012661583527231496) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712130791) (lf 828752502127362080) (lf 16712130791) (lf 16712130791))) (node (node (lf 5704491029) (lf 116554004594699) (lf 5704491029) (lf 5704491029)) (node (lf 105015642841255) (lf 1053942375477067830) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526963769417) (lf 6493920523659648335884) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326231) (lf 8781623046772594769956) (lf 3326231) (lf 3326231))) (node (node (lf 10537361549) (lf 1144000075715117084) (lf 10537361549) (lf 10537361549)) (node (lf 106115288670369) (lf 8265123239698251857992) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332689952801) (lf 7231799298206673846292) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359043) (lf 8781650082664010203198) (lf 3359043) (lf 3359043)))) (node (node (node (lf 11074117765) (lf 3187075) (lf 11074117765) (lf 11074117765)) (node (lf 56628003282983) (lf 1008911876090232872) (lf 56628003282983) (lf 56628003282983)) (node (lf 14564335817) (lf 1071939182941552662) (lf 14564335817) (lf 14564335817)) (node (lf 16040943847) (lf 7305658333195195957270) (lf 16040943847) (lf 16040943847))) (node (node (lf 1302663) (lf 954857684640038923) (lf 1302663) (lf 1302663)) (node (lf 12819226791) (lf 9371900847131911159852) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 7231862342004387381256) (lf 14698569875) (lf 14698569875)) (node (lf 1040507) (lf 891813892027105312) (lf 1040507) (lf 1040507))) (node (node (lf 84023517546408279781031942) (lf 126450683002891) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16644513974) (lf 9372062982216054931510) (lf 16644513974) (lf 16644513974)) (node (lf 50033349713947) (lf 7674521151578461880332) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178785) (lf 8191210143922015158310) (lf 3178785) (lf 3178785))) (node (node (lf 6375858207) (lf 8265006121918684200988) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 1053958868151484500) (lf 14161584323) (lf 14161584323)) (node (lf 123709622460577) (lf 7674566191972782178324) (lf 123709622460577) (lf 123709622460577)) (lf 3178833))) (node (node (node (lf 22541129293829) (lf 100064618266635) (lf 22541129293829) (lf 22541129293829)) (node (lf 26940786647049) (lf 1035944469373550632) (lf 26940786647049) (lf 26940786647049)) (node (lf 8634058124478159274122) (lf 6272523563778688778248) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1712305) (lf 7305793441184017317910) (lf 1712305) (lf 1712305))) (node (node (lf 5436219409) (lf 1035927978913873974) (lf 5436219409) (lf 5436219409)) (node (lf 106114751766673) (lf 9150620983040286703660) (lf 106114751766673) (lf 106114751766673)) (node (lf 14564368533) (lf 7969786148149640167432) (lf 14564368533) (lf 14564368533)) (node (lf 140203706269886) (lf 7969741127546529169444) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1261056276323024916) (lf 1144034161180262490) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 69823350956063) (lf 1008911876090413120) (lf 69823350956063) (lf 69823350956063)) (node (lf 999919527894007962) (lf 828752500785184780) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3391789) (lf 972878686393663536) (lf 3391789) (lf 3391789))) (node (node (lf 6509830161) (lf 8634031075386093895708) (lf 6509830161) (lf 6509830161)) (node (lf 116561655931074) (lf 9371999948313946046548) (lf 116561655931074) (lf 116561655931074)) (node (lf 23891312676) (lf 828753600833699860) (lf 23891312676) (lf 23891312676)) (lf 3391835)))) (node (node (node (node (lf 1106053) (lf 3359079) (lf 1106053) (lf 1106053)) (node (lf 6644097059) (lf 9150638988642703196188) (lf 6644097059) (lf 6644097059)) (node (lf 1035941177349128326) (lf 9371954915616207143002) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076870067985174806694) (lf 7453367392674450538516) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1663115) (lf 1035913683047514123) (lf 1663115) (lf 1663115)) (node (lf 1351104630041640972) (lf 1144040757645852712) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449862223) (lf 8191020976244990836744) (lf 7449862223) (lf 7449862223)) (node (lf 2023543) (lf 828753601236353050) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 1144019866924613643) (lf 12013707411) (lf 12013707411)) (node (lf 30239992635415) (lf 9150485880549023481910) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348809) (lf 8191246156226359771144) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260685) (lf 8191210142822503530532) (lf 3260685) (lf 3260685))) (node (node (lf 18143888187405) (lf 1144050653250650123) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200551833775) (lf 8043735289215570313288) (lf 140200551833775) (lf 140200551833775)) (node (lf 140202833862815) (lf 7453340366678639755276) (lf 140202833862815) (lf 140202833862815)) (node (lf 3211583) (lf 972886383511928902) (lf 3211583) (lf 3211583)))) (node (node (node (lf 872488965) (lf 3391859) (lf 872488965) (lf 872488965)) (node (lf 368677) (lf 954863182198259752) (lf 368677) (lf 368677)) (node (lf 13490512069) (lf 9372063010803357253738) (lf 13490512069) (lf 13490512069)) (node (lf 129207851638955) (lf 7305631311597431685142) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 385031) (lf 116553870016523) (lf 385031) (lf 385031)) (node (lf 4228243499) (lf 8633941012189639344172) (lf 4228243499) (lf 4228243499)) (node (lf 15101206735) (lf 7453178234893030866952) (lf 15101206735) (lf 15101206735)) (node (lf 16577781943) (lf 8191093047033168429088) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108525670533) (lf 1035944471588290644) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802505322647) (lf 8634058111277509328950) (lf 135802505322647) (lf 135802505322647)) (node (lf 123709622493385) (lf 7305577262904345001996) (lf 123709622493385) (lf 123709622493385)) (node (lf 3162395) (lf 7305703377987562766374) (lf 3162395) (lf 3162395))) (node (node (lf 10537312397) (lf 9150359765465805717532) (lf 10537312397) (lf 10537312397)) (node (lf 869299194036617376) (lf 9371927884122838220872) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1585320401457250336) (lf 8191029990041315360788) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260743) (lf 8781541999571487998020) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221798021) (lf 3416479) (lf 13221798021) (lf 13221798021)) (node (lf 88859811084653856798556166) (lf 1144019866924613672) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7969930299079227113608) (lf 972868787232243750) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 17114718439) (lf 8191102048734865047574) (lf 17114718439) (lf 17114718439))) (node (node (lf 1695903) (lf 864791193073483830) (lf 1695903) (lf 1695903)) (node (lf 26941189365801) (lf 1053936877918928940) (lf 26941189365801) (lf 26941189365801)) (node (lf 48933972254741) (lf 8191093033839028895752) (lf 48933972254741) (lf 48933972254741)) (node (lf 2089087) (lf 7305793446681575456800) (lf 2089087) (lf 2089087))) (node (node (lf 100066162565254) (lf 136347495612427) (lf 100066162565254) (lf 100066162565254)) (node (lf 12819259547) (lf 8265042170506912530496) (lf 12819259547) (lf 12819259547)) (node (lf 12765696388194831515674) (lf 7305604284502109274124) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3227943) (lf 7674737338654227218470) (lf 3227943) (lf 3227943))) (node (node (lf 14966595743) (lf 9371810766343270563868) (lf 14966595743) (lf 14966595743)) (node (lf 15235342531) (lf 8486484175180238897236) (lf 15235342531) (lf 15235342531)) (node (lf 876643) (lf 6272631656766815633428) (lf 876643) (lf 876643)) (lf 3375445))) (node (node (node (lf 4899282953) (lf 139647037456395) (lf 4899282953) (lf 4899282953)) (node (lf 10994466657705893576714) (lf 119852807929896) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5436383245) (lf 7453115184498247565320) (lf 5436383245) (lf 5436383245)) (node (lf 974931) (lf 8191237156723686408214) (lf 974931) (lf 974931))) (node (node (lf 14026940557) (lf 1144014369970962486) (lf 14026940557) (lf 14026940557)) (node (lf 864788446912544912) (lf 9372062976718496792620) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48934106587207) (lf 909828288926007304) (lf 48934106587207) (lf 48934106587207)) (node (lf 3227907) (lf 7969759141945038684196) (lf 3227907) (lf 3227907))) (node (node (lf 1269787) (lf 1035951068926492768) (lf 1269787) (lf 1269787)) (node (lf 96114251527134608588390430) (lf 1144019866924793920) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1843413) (lf 8191102043237306908684) (lf 1843413) (lf 1843413)) (node (lf 3178801) (lf 7305793455477668479024) (lf 3178801) (lf 3178801))) (node (node (lf 106113677910173) (lf 1008892084881113116) (lf 106113677910173) (lf 106113677910173)) (node (lf 116561454579844) (lf 1053962166686400598) (lf 116561454579844) (lf 116561454579844)) (node (lf 61029808136231) (lf 7969741118750436147220) (lf 61029808136231) (lf 61029808136231)) (lf 3539291)))) (node (node (node (node (lf 1597573) (lf 3391851) (lf 1597573) (lf 1597573)) (node (lf 15235063971) (lf 864785690750451752) (lf 15235063971) (lf 15235063971)) (node (lf 40136939708425) (lf 9150639022727563657306) (lf 40136939708425) (lf 40136939708425)) (node (lf 2040009) (lf 8781532965983954173972) (lf 2040009) (lf 2040009))) (node (node (lf 95117487743109) (lf 1144000076319801372) (lf 95117487743109) (lf 95117487743109)) (node (lf 95119232770189) (lf 7379517379178834346028) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040730831) (lf 6124994647185017716744) (lf 16040730831) (lf 16040730831)) (node (lf 8121147447) (lf 891813891624452122) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 981894679258415176) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578646) (lf 8265096208204882935862) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5973401673) (lf 8191327221019652587528) (lf 5973401673) (lf 5973401673)) (node (lf 3244303) (lf 8191237164420267802660) (lf 3244303) (lf 3244303))) (node (node (lf 1279039888305635340) (lf 900805692213231644) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 35738356162593) (lf 9150539933640156676168) (lf 35738356162593) (lf 35738356162593)) (node (lf 1008928926708908190) (lf 8191264172823892541452) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326271) (lf 999910180299456586) (lf 3326271) (lf 3326271)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 2483134469) (lf 2483134469)) (node (lf 94569074278532) (lf 1035927976698888232) (lf 94569074278532) (lf 94569074278532)) (node (lf 14564270279) (lf 747674512212148236) (lf 14564270279) (lf 14564270279)) (node (lf 129207784521898) (lf 6493992586751244533782) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1187979) (lf 123151745089547) (lf 1187979) (lf 1187979)) (node (lf 7449600047) (lf 8043681230626878980140) (lf 7449600047) (lf 7449600047)) (node (lf 1008921229322158224) (lf 828750301493461000) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 25233924214) (lf 7969741125347505913888) (lf 25233924214) (lf 25233924214))) (node (node (lf 116558232961156) (lf 1117009263874179083) (lf 116558232961156) (lf 116558232961156)) (node (lf 9076653869361651925142) (lf 8634085132875273601078) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1117015867454554312) (lf 8191020978444014092300) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3293467) (lf 882806693175001126) (lf 3293467) (lf 3293467))) (node (node (lf 2214846487) (lf 8043600157037493141532) (lf 2214846487) (lf 2214846487)) (node (lf 5033730115) (lf 9371954905720602493000) (lf 5033730115) (lf 5033730115)) (node (lf 15101321425) (lf 7453178241490100633620) (lf 15101321425) (lf 15101321425)) (node (lf 3490121) (lf 8191327254005001420868) (lf 3490121) (lf 3490121)))) (node (node (node (lf 188423) (lf 3539325) (lf 188423) (lf 188423)) (node (lf 819750800901554310) (lf 1008916274136809512) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291233317385788735498) (lf 972886379418288198) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140203773485287) (lf 8191147084731138834454) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1140957193) (lf 954863185621057590) (lf 1140957193) (lf 1140957193)) (node (lf 91880723694654925561987088) (lf 8486484153190006341676) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1531270608053633044) (lf 7305658325498614562824) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 14093884496544902398014) (lf 7674737335355692335136) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5972877333) (lf 1008926169741606919) (lf 5972877333) (lf 5972877333)) (node (lf 12752142490) (lf 954868679890862144) (lf 12752142490) (lf 12752142490)) (node (lf 14967070875) (lf 6272613637970259607564) (lf 14967070875) (lf 14967070875)) (node (lf 3375401) (lf 828759099868315690) (lf 3375401) (lf 3375401))) (node (node (lf 12819095703) (lf 8265042150715703230492) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 8486511196778003169364) (lf 1613893) (lf 1613893)) (node (lf 15772442819) (lf 7231862348601457147924) (lf 15772442819) (lf 15772442819)) (lf 3490133))) (node (node (node (lf 900799099506311300) (lf 819740903148535836) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11611234467) (lf 136347495612456) (lf 11611234467) (lf 11611234467)) (node (lf 182523896823820) (lf 5682263782215928414216) (lf 182523896823820) (lf 182523896823820)) (node (lf 1007667) (lf 7674755344256643710998) (lf 1007667) (lf 1007667))) (node (node (lf 11879587985) (lf 954868683447631936) (lf 11879587985) (lf 11879587985)) (node (lf 417811) (lf 8043645207327418089526) (lf 417811) (lf 417811)) (node (lf 52232641470535) (lf 1071957875511640072) (lf 52232641470535) (lf 52232641470535)) (node (lf 3318163) (lf 7674638258362913259556) (lf 3318163) (lf 3318163))) (node (node (lf 10671595675) (lf 1117015862219309152) (lf 10671595675) (lf 10671595675)) (node (lf 12953575583) (lf 9150566950839874437184) (lf 12953575583) (lf 12953575583)) (node (lf 1826911) (lf 7674611223571009454092) (lf 1826911) (lf 1826911)) (node (lf 3309873) (lf 8191327243009885143088) (lf 3309873) (lf 3309873))) (node (node (lf 123708011454609) (lf 1144000075715493916) (lf 123708011454609) (lf 123708011454609)) (node (lf 56630687899719) (lf 1053965465221333078) (lf 56630687899719) (lf 56630687899719)) (node (lf 13208400238163494748198) (lf 7969786154746709934100) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3375457))))) (node (node (node (node (node (lf 155659) (lf 3539297) (lf 155659) (lf 155659)) (node (lf 1008911880453079184) (lf 9371927859933582409756) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 98531217821735768226848774) (lf 1144040757645852758) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16040911047) (lf 936849887495585812) (lf 16040911047) (lf 16040911047))) (node (node (lf 106507) (lf 954848891969896476) (lf 106507) (lf 106507)) (node (lf 8633859947400709554314) (lf 1117012562409111592) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6376005711) (lf 828743704423596040) (lf 6376005711) (lf 6376005711)) (node (lf 2023651) (lf 828750302701420570) (lf 2023651) (lf 2023651))) (node (node (lf 1543675923) (lf 1008911876090232843) (lf 1543675923) (lf 1543675923)) (node (lf 1466515) (lf 9371810780636921724982) (lf 1466515) (lf 1466515)) (node (lf 103367511432038939215151126) (lf 7453367386077380771848) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3383707) (lf 909828290805055524) (lf 3383707) (lf 3383707))) (node (node (lf 14698143899) (lf 1117019159478976523) (lf 14698143899) (lf 14698143899)) (node (lf 140200686117039) (lf 9371954901322555981888) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332690001951) (lf 7453277316283856453644) (lf 53332690001951) (lf 53332690001951)) (node (lf 3506485) (lf 909834889216999492) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335435) (lf 3244399) (lf 1335435) (lf 1335435)) (node (lf 15235113123) (lf 1008900880973791272) (lf 15235113123) (lf 15235113123)) (node (lf 44535120437257) (lf 9371981940512506298464) (lf 44535120437257) (lf 44535120437257)) (node (lf 13355992209000575549482) (lf 7969930269934786052116) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 774698310208405636) (lf 100064618266664) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 96768634421388) (lf 8633895976193365557292) (lf 96768634421388) (lf 96768634421388)) (node (lf 16040714439) (lf 7969669054559328321544) (lf 16040714439) (lf 16040714439)) (node (lf 7986798647) (lf 7453340374375221149722) (lf 7986798647) (lf 7986798647))) (node (node (lf 172051) (lf 1117002667811340360) (lf 172051) (lf 172051)) (node (lf 105015777091735) (lf 981884780365398070) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426865737) (lf 6051198665889813790732) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227927) (lf 8191291207615796346916) (lf 3227927) (lf 3227927))) (node (node (lf 10805813403) (lf 1035913683047612444) (lf 10805813403) (lf 10805813403)) (node (lf 106115691389105) (lf 1053952271081717832) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843297) (lf 6051207677487115059220) (lf 1843297) (lf 1843297)) (node (lf 3506497) (lf 1071978769453793374) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074084997) (lf 3473785) (lf 11074084997) (lf 11074084997)) (node (lf 30239321546787) (lf 954868679756480552) (lf 30239321546787) (lf 30239321546787)) (node (lf 14564270277) (lf 101165137092630) (lf 14564270277) (lf 14564270277)) (node (lf 13503584176538449985582) (lf 6494001593950499291158) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1302667) (lf 139646432772107) (lf 1302667) (lf 1302667)) (node (lf 11745452199) (lf 8486457131592242069548) (lf 11745452199) (lf 11745452199)) (node (lf 14698586323) (lf 6272631650169745866760) (lf 14698586323) (lf 14698586323)) (node (lf 136905775325369) (lf 7674638256163890004000) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3691241495) (lf 123154362794070) (lf 3691241495) (lf 3691241495)) (node (lf 12886417590) (lf 9371981917422762115126) (lf 12886417590) (lf 12886417590)) (node (lf 1117015867454554312) (lf 828744804203675660) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3473693) (lf 999900283486847014) (lf 3473693) (lf 3473693))) (node (node (lf 6375596059) (lf 7822284264148849655836) (lf 6375596059) (lf 6375596059)) (node (lf 97322144410151951708749891) (lf 981901273039814740) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15101272273) (lf 828750302298767380) (lf 15101272273) (lf 15101272273)) (lf 3440973))) (node (node (node (lf 1368199) (lf 3506559) (lf 1368199) (lf 1368199)) (node (lf 26940786663461) (lf 116554004594728) (lf 26940786663461) (lf 26940786663461)) (node (lf 1053955576127045770) (lf 5903588682303826657288) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1958097) (lf 972878684648833046) (lf 1958097) (lf 1958097))) (node (node (lf 5435957257) (lf 981884780365135883) (lf 5435957257) (lf 5435957257)) (node (lf 106114751783085) (lf 8634085127377715462188) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916693) (lf 828759097586614280) (lf 14295916693) (lf 14295916693)) (node (lf 140204243271902) (lf 828753601907441700) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 5972959253) (lf 1117012563415990362) (lf 5972959253) (lf 5972959253)) (node (lf 35738356211759) (lf 9150539929242110165056) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610245066907) (lf 7453205258689818394636) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244331) (lf 855785096081817648) (lf 3244331) (lf 3244331))) (node (node (lf 4362346525) (lf 8043735265026314502172) (lf 4362346525) (lf 4362346525)) (node (lf 5704851525) (lf 9150621005030519259220) (lf 5704851525) (lf 5704851525)) (node (lf 23891558436) (lf 8191093040436098662420) (lf 23891558436) (lf 23891558436)) (lf 3490135)))) (node (node (node (node (lf 548883) (lf 3457381) (lf 548883) (lf 548883)) (node (lf 2885984291) (lf 9371954881531346681884) (lf 2885984291) (lf 2885984291)) (node (lf 8486430125394151096454) (lf 8486511200076538052698) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15503777959) (lf 7231979442191768993812) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155211) (lf 981870489734168604) (lf 1155211) (lf 1155211)) (node (lf 24741897609229) (lf 1117015860944044072) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731147) (lf 7453151213295266594824) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 7674566195271317061658) (lf 1859763) (lf 1859763))) (node (node (lf 5570224147) (lf 1116998269764829248) (lf 5570224147) (lf 5570224147)) (node (lf 169328146415636) (lf 8265042165009354391606) (lf 169328146415636) (lf 169328146415636)) (node (lf 48934106603593) (lf 7453376393276635529224) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326217) (lf 1071957877390688292) (lf 3326217) (lf 3326217))) (node (node (lf 18143888236565) (lf 1117021358502264839) (lf 18143888236565) (lf 18143888236565)) (node (lf 17114325175) (lf 9371999937318829768768) (lf 17114325175) (lf 17114325175)) (node (lf 105785658223678075989245982) (lf 909828289194442764) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3424567) (lf 1071964475802632260) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597603) (lf 3342703) (lf 1597603) (lf 1597603)) (node (lf 3020234789) (lf 1144008871808172072) (lf 3020234789) (lf 3020234789)) (node (lf 12101460473106039078920) (lf 9150639029324633423974) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 131407411962059) (lf 6051252714582900473878) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 253969) (lf 109960223064104) (lf 253969) (lf 253969)) (node (lf 4228259887) (lf 864785692227010604) (lf 4228259887) (lf 4228259887)) (node (lf 6510223433) (lf 6493947543058389352456) (lf 6510223433) (lf 6510223433)) (node (lf 16712130743) (lf 7010501426313609642016) (lf 16712130743) (lf 16712130743))) (node (node (lf 172037) (lf 981901276059746388) (lf 172037) (lf 172037)) (node (lf 105015642841239) (lf 1116992771199778870) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510288969) (lf 828743704692031500) (lf 6510288969) (lf 6510288969)) (node (lf 3408153) (lf 8781650068370359042084) (lf 3408153) (lf 3408153))) (node (node (lf 88521223348365) (lf 7379472334386467536924) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115624272048) (lf 8486484168583169130568) (lf 106115624272048) (lf 106115624272048)) (node (lf 53332287299617) (lf 7305586274501646270484) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162439) (lf 7674737355146901635140) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 13221601413) (lf 13221601413)) (node (lf 56628540153895) (lf 1035933474257109032) (lf 56628540153895) (lf 56628540153895)) (node (lf 119311039013001) (lf 972862190162477082) (lf 119311039013001) (lf 119311039013001)) (node (lf 17114718443) (lf 7453232285785140805654) (lf 17114718443) (lf 17114718443))) (node (node (lf 1433735) (lf 94563771711499) (lf 1433735) (lf 1433735)) (node (lf 16040452263) (lf 981879282807259180) (lf 16040452263) (lf 16040452263)) (node (lf 981901281160872082) (lf 7305649318299359805448) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1007723) (lf 936849888300892192) (lf 1007723) (lf 1007723))) (node (node (lf 819742003734659206) (lf 126453166162006) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136352328261814) (lf 7822320312737077985344) (lf 136352328261814) (lf 136352328261814)) (node (lf 12765696389844703002698) (lf 6272586616372495335436) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3326241) (lf 7305793449980110340134) (lf 3326241) (lf 3326241))) (node (node (lf 10805829787) (lf 8486367050803601473564) (lf 10805829787) (lf 10805829787)) (node (lf 15235326147) (lf 1117009263874195540) (lf 15235326147) (lf 15235326147)) (node (lf 1013431976446263456) (lf 7969714097152671875092) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3244369))) (node (node (node (lf 2751537157) (lf 116557292929035) (lf 2751537157) (lf 2751537157)) (node (lf 1333088032240467976) (lf 1053958868151468072) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 5436432453) (lf 6493884492663606050824) (lf 5436432453) (lf 5436432453)) (node (lf 15973613744) (lf 7453367393773962166294) (lf 15973613744) (lf 15973613744))) (node (node (lf 9731940489) (lf 1035927976698888203) (lf 9731940489) (lf 9731940489)) (node (lf 12953460909) (lf 9371981911925203976236) (lf 12953460909) (lf 12953460909)) (node (lf 119311307415701) (lf 855785093397463048) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162371) (lf 8191102056431446442020) (lf 3162371) (lf 3162371))) (node (node (lf 1261056275651919880) (lf 1144034160575987723) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 11732417495893667069982) (lf 1035933474257289280) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1843419) (lf 7969732107153134878732) (lf 1843419) (lf 1843419)) (node (lf 3440941) (lf 999900284157935664) (lf 3440941) (lf 3440941))) (node (node (lf 6510092321) (lf 9150539909450900865052) (lf 6510092321) (lf 6510092321)) (node (lf 954873085387358340) (lf 9372062998708729348180) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1892455) (lf 7231871355800711905300) (lf 1892455) (lf 1892455)) (lf 3440987)))) (node (node (node (node (lf 1138821) (lf 3408231) (lf 1138821) (lf 1138821)) (node (lf 11208532131) (lf 9371999917527620468764) (lf 11208532131) (lf 11208532131)) (node (lf 1646665) (lf 8634112174264247173210) (lf 1646665) (lf 1646665)) (node (lf 2040039) (lf 7674728321559367811092) (lf 2040039) (lf 2040039))) (node (node (lf 1155085) (lf 1053928081825431563) (lf 1155085) (lf 1155085)) (node (lf 1351106279510409228) (lf 1117021358502264872) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14027448523) (lf 8781316786604770230280) (lf 14027448523) (lf 14027448523)) (node (lf 8523817079) (lf 7453250302382673575962) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161191059) (lf 954873081225707592) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 9371846809433940754486) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769431) (lf 7674755336560062316552) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293453) (lf 7305793448880598712356) (lf 3293453) (lf 3293453))) (node (node (lf 10477894764999764770828) (lf 774704900767809564) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 140200551833759) (lf 8265096218100487585864) (lf 140200551833759) (lf 140200551833759)) (node (lf 140202699612367) (lf 7305793435686459179020) (lf 140202699612367) (lf 140202699612367)) (node (lf 3244351) (lf 999907981276201030) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1409359877) (lf 3424627) (lf 1409359877) (lf 1409359877)) (node (lf 303109) (lf 100061329932328) (lf 303109) (lf 303109)) (node (lf 110514274869385) (lf 666607519896076296) (lf 110514274869385) (lf 110514274869385)) (node (lf 130857656139978) (lf 7969714098252183502870) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 647199) (lf 9060401192) (lf 647199) (lf 647199)) (node (lf 7449468971) (lf 9150449846254446313516) (lf 7449468971) (lf 7449468971)) (node (lf 15101206729) (lf 6051252706886319079432) (lf 15101206729) (lf 15101206729)) (node (lf 1144050661371723958) (lf 8781388857392947822624) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 85771907383428) (lf 1035944469373550603) (lf 85771907383428) (lf 85771907383428)) (node (lf 135801968320663) (lf 9150566945342316298294) (lf 135801968320663) (lf 135801968320663)) (node (lf 136904298930389) (lf 7453151215494289850380) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195163) (lf 7674638259462424887334) (lf 3195163) (lf 3195163))) (node (node (lf 720662262378037388) (lf 7379517370382741323804) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115221553312) (lf 8486511190180933402696) (lf 106115221553312) (lf 106115221553312)) (node (lf 12986944728738332016672) (lf 828747003763834900) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3293511) (lf 7674755369545411149892) (lf 3293511) (lf 3293511)))) (node (node (node (lf 7231862348606289805445) (lf 3441021) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88859811120685952419553286) (lf 954873077803057192) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1663051) (lf 122058139721822) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 7231916392896497319958) (lf 16040911023) (lf 16040911023))) (node (node (lf 1695919) (lf 864791188308672523) (lf 1695919) (lf 1695919)) (node (lf 35737416622121) (lf 1116987273641639980) (lf 35737416622121) (lf 35737416622121)) (node (lf 1531272257522516036) (lf 6494001586253917896712) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 69826438225983) (lf 7674728328156437577760) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 819742003734659206) (lf 139646433148935) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819194011) (lf 8486403099391829803072) (lf 12819194011) (lf 12819194011)) (node (lf 104576584825607806998102042) (lf 7453178237092054122508) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3260711) (lf 7969885243834116915238) (lf 3260711) (lf 3260711))) (node (node (lf 10671579287) (lf 7822320292945868685340) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 8634058127770183745620) (lf 14161633475) (lf 14161633475)) (node (lf 811075) (lf 6493992585651732906004) (lf 811075) (lf 811075)) (lf 3391829))) (node (node (node (lf 79791760605864921497911300) (lf 85764591550471) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90068884478223274941366282) (lf 123151745466408) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 182524299526212) (lf 7674476113383164837896) (lf 182524299526212) (lf 182524299526212)) (node (lf 974899) (lf 7674737329858134196246) (lf 974899) (lf 974899))) (node (node (lf 10805715081) (lf 1144014369366392843) (lf 10805715081) (lf 10805715081)) (node (lf 1466419) (lf 7379562420672666271798) (lf 1466419) (lf 1466419)) (node (lf 52232775721031) (lf 936849886690279432) (lf 52232775721031) (lf 52232775721031)) (node (lf 3252619) (lf 828759099465662500) (lf 3252619) (lf 3252619))) (node (node (lf 10404098780955983101962) (lf 1053965465221333003) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 11732696719070564040734) (lf 8265123235300205346880) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1843357) (lf 828755799320117260) (lf 1843357) (lf 1843357)) (node (lf 3211569) (lf 7969876242132420296752) (lf 3211569) (lf 3211569))) (node (node (lf 123708011454623) (lf 1035913683047989276) (lf 123708011454623) (lf 123708011454623)) (node (lf 116561655931012) (lf 1117012562409111638) (lf 116561655931012) (lf 116561655931012)) (node (lf 65427854647335) (lf 6494019607249497178132) (lf 65427854647335) (lf 65427854647335)) (lf 3277151)))) (node (node (node (node (lf 1204359) (lf 3441003) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 900814488306286632) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852103) (lf 9371999951612480929882) (lf 48933703852103) (lf 48933703852103)) (node (lf 16644882632) (lf 7674737328758622568468) (lf 16644882632) (lf 16644882632))) (node (node (lf 95118293082253) (lf 1144000075715018763) (lf 95118293082253) (lf 95118293082253)) (node (lf 96768634470564) (lf 7822239236948668891180) (lf 96768634470564) (lf 96768634470564)) (node (lf 13893198023) (lf 6493929528659879837704) (lf 13893198023) (lf 13893198023)) (node (lf 8523800679) (lf 909828290133966874) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013756563) (lf 1008916276754251848) (lf 12013756563) (lf 12013756563)) (node (lf 11437512780695877238806) (lf 8486457137089800208438) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8120901719) (lf 8781623031379431981064) (lf 8120901719) (lf 8120901719)) (node (lf 3260687) (lf 7674737337554715590692) (lf 3260687) (lf 3260687))) (node (node (lf 1279038238836817932) (lf 954848888546983964) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 175926223028272) (lf 9371900862525073948744) (lf 175926223028272) (lf 175926223028272)) (node (lf 1144037465621479582) (lf 8781559983183671934988) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3350935) (lf 972891881070067792) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3375481) (lf 4630683653) (lf 4630683653)) (node (lf 11074289796) (lf 1053942375476805672) (lf 11074289796) (lf 11074289796)) (node (lf 119310502125705) (lf 738671711003901972) (lf 119310502125705) (lf 119310502125705)) (node (lf 1071985919098699946) (lf 828752501456273430) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1187975) (lf 126453166161960) (lf 1187975) (lf 1187975)) (node (lf 11879702699) (lf 9371846803936382615596) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 7305631303900850290696) (lf 1728595) (lf 1728595)) (node (lf 206716307161176) (lf 8191102054232423186464) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 954848892909928580) (lf 1144030862645379156) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076626847213796245654) (lf 9150593966940080570422) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123159866671304) (lf 8781316788803793485836) (lf 123159866671304) (lf 123159866671304)) (node (lf 3326235) (lf 891813892429758502) (lf 3326235) (lf 3326235))) (node (node (lf 4228128799) (lf 8264961085922410414108) (lf 4228128799) (lf 4228128799)) (node (lf 5033746499) (lf 8634112164368642523208) (lf 5033746499) (lf 5033746499)) (node (lf 15101321377) (lf 7674539170375017906196) (lf 15101321377) (lf 15101321377)) (node (lf 3162443) (lf 7969930297422576746566) (lf 3162443) (lf 3162443)))) (node (node (node (lf 319495) (lf 3359103) (lf 319495) (lf 319495)) (node (lf 1035923583015338118) (lf 1035937872303685672) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129206509461699) (lf 972888578441543754) (lf 129206509461699) (lf 129206509461699)) (node (lf 140203773485263) (lf 855785094336987158) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3288473613) (lf 954863182198259723) (lf 3288473613) (lf 3288473613)) (node (lf 11215908654132681343016) (lf 8634058105779951190060) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1531272257522401300) (lf 7674593206973476683784) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 140204310388959) (lf 7969885240535582031904) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 2214780937) (lf 1008926169741606923) (lf 2214780937) (lf 2214780937)) (node (lf 12752076954) (lf 8043735284817523802176) (lf 12752076954) (lf 12752076954)) (node (lf 14698569931) (lf 6493974566855176880140) (lf 14698569931) (lf 14698569931)) (node (lf 3408169) (lf 7969786166841337839658) (lf 3408169) (lf 3408169))) (node (node (lf 14966579351) (lf 8486403079600620503068) (lf 14966579351) (lf 14966579351)) (node (lf 4899512387) (lf 8634085149367948017748) (lf 4899512387) (lf 4899512387)) (node (lf 15772442787) (lf 7305649324896429572116) (lf 15772442787) (lf 15772442787)) (lf 3539285))) (node (node (node (lf 109960357789828) (lf 819740897712504843) (lf 109960357789828) (lf 109960357789828)) (node (lf 129204227498147) (lf 139646433148968) (lf 129204227498147) (lf 129204227498147)) (node (lf 182524299477004) (lf 5903624711100845686792) (lf 182524299477004) (lf 182524299477004)) (node (lf 811091) (lf 7969930271034297679894) (lf 811091) (lf 811091))) (node (node (lf 14027071633) (lf 105562176667712) (lf 14027071633) (lf 14027071633)) (node (lf 1499315) (lf 8265006136212335362102) (lf 1499315) (lf 1499315)) (node (lf 47834326425623) (lf 7305766411889671651336) (lf 47834326425623) (lf 47834326425623)) (node (lf 3350935) (lf 7969786163542802956324) (lf 3350935) (lf 3350935))) (node (node (lf 10537361555) (lf 1144037459715145824) (lf 10537361555) (lf 10537361555)) (node (lf 17114341567) (lf 9371927879724791709760) (lf 17114341567) (lf 17114341567)) (node (lf 53332690034775) (lf 7969759128750899150860) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375413) (lf 882809992917844030) (lf 3375413) (lf 3375413))) (node (node (lf 864779649745649808) (lf 8265123215508996046876) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 56630687883331) (lf 1117015860944044118) (lf 56630687883331) (lf 56630687883331)) (node (lf 16040911075) (lf 855785094202769428) (lf 16040911075) (lf 16040911075)) (lf 3408225))))))
set_option maxRecDepth 524288 in
private def p37321 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c7638e870b00ed456630784128e471c8c05d51578dae0dda8aac61706a1454e311845ca2a3030406380a49fd316b47f446f780b61bda8a7c719017545361218254a297407417251498d920d2a41ac855106a1a128a3c2ef076545163858778a2870e7417251418b5a12c2865d0cb04ad44fe36b83748f3320ac3cc513d85120bd289dc7270e71430e00980bb21861bca3b4c7f90ed144e6088913682a701940a9513780ca077c0a8512d838a0224896512f80ca0444897513584320a8a899c111216d44c6032912f83a205423dcc79f0f7140860d79020a25b0dbc0bb879b0ff21cf2895c04d22530a74893c21904711c6e38d80ba9fd302ec2588fe90e31449688983a4a24703cc17a5121842e432288fc06503ba053a88ec6b906a11c4e3858712a23713142bf8550a15b019c8564275811609d288cc2d90749445e0318045213d44563648350a227210c3d2511190824402887c12b026227b2886c2c104b9442e35e91098da6210442a88528ec320c43b051078182033403c510580ca04440a95103898614ac38150ad858242b281dd03b0b65440634b86bca1ff218c3f6c8550fd943f634e86bca11b42342d94843908a210a87dc72101751f5e42a87d68dbb1a842c286dca1f3174c7ec40a381e2028a42fc86110be425287bc49d01b142de03281dd216d1d8e4268762a1eb011c81450f380c603ec2288080a1e308442fa8258a1df20f43aa50ed83ba43ae19381548e1720f4385415580ca0552874c39b05c9433e02e80bb219e0532873c0ff0b9a081a872c09508d1438e1859091a1221af2053c08f014d4366022807aa16342c41704fdb8d0a1b4c7ed8832a19b1c1c36e4765909e1d92865d0cd0ea91d660fd83b68ea3017c86c46ff81be0a4417046fd8f7202ec37f87228de31d443ac86f10dfa1c243db90ca8f671c7405d46f781761c6438e86f10dee1c243d990cba19601da870c3bb21bf02ec202871d21bb20f43d950db8eb21fe43db50d98422095286bc3bf0a02102286ac0471fe901e60228078a1a70254868c49701b11c9e41e8726a19f1c9c866c83d0e391df637e877ca197001420240a3811e06bc05150c9859a019c192825c8e7720ac39d50c7811e029285ed0bd0ea1431642687508e6f213c39b47af909a1eba861c84f0e35430606082f4a17f03bc03c47578222053a394c72910561d5a85ec84d0e1142ee37e8758a173218c40ec855103942de193814e84871d6405d86fd0e4108ee11d801b048542d6224807ea167084412942dd85ba42c605d8775109a1c62051c04b014542be03382cd215b085c12e407f80c601fa855c4ef027942a634d8ad8a14f1a5c36d8fd19fa21aea852c06907921042851c01d005e08e2850c6db0e0f217c383885190a21b4a84fc0f700f13f4e34b8fd28f23195437447058e0a1e4284ec22104461a4a84dc24f1ca51c0e26c87dd0d7e1c0c424509983d216ca84bc6990d75425634b9072a1270c34848c8410f0321543c0508f90821afa846c8010e031c0442186baa117210c38087a5073d4226169839ea10f1a941fe8504a0ef1b4c2da907710a5421635783450d95420e40187030f4e0e82840d009006141fe35186dc8f431e8483ec1ef074141ee3d0878b90c21e2a83cc7d720ef21543ff507583d60e82839c6cd0db91e0e3c183a10e021e92838c85f10c21dfa837c30d20171b4c8058782a0db12bc2d8506b82960c72834c2f920cf093c18d4837906e1a12832c7450fb321143ec47eb8fd621843a050638d561ba2830c78702e61cce3818732a0bf1f5482ec8610fd5416e380878f0639416634287ef108a20da82bc50520ab1f543f0c8610fc1414e1ae835f060a0a1a828d0470d25413e3a2904d908a1e0a825c3b320930bcc17580d8a08f00ac01685e0a08b089c1658286a0871aa428c90418296141a81fc2c7050d40f635d85b12077210c4228800a0731a8c1b5831aa06f143c81ac4c109ad40ce00c802d07dd40c610d821906c140be1ae8361012608641648286a05b0dfc1ae502b80c603e403c50278aea409a814c06308a601fa813c2030402074c1d75025822a04da7f3c3d11fcd408e04a849f07a211b2810c111026d407e09b802b047d40763a8884d0ee9406e06080c50b391e4e15782e306e61dd44268792a033031406a8200881b01a4206407b80c603dc03d50178f6a40564158728a027103c808c6010c161a4a807c5ed201b1b4c406900b908a215a804c21b043a1a4a803c069093e1032802c6c90a8d400e25480d8a003126c7fe4fff9c5236d427d8e229ffb07542ce4ffb81ee3fe603180789fef03dc031844900f5082605f80cd0409080e10480c104053fd6031845100f93fce35586ca9fe3034c1024fef80c603e403e4fed80c6112c03e4feb8f5e3fa642687cc9fcf025424f84649fcb07542df82008b3f02541e58fe48863126403484310792103a2cdc59f01aa166a7f2c49708c93f8e369839f10a621543d14fe18da2116c7efc54f1fbb1b4c3f58fdb90c22142314c6d108b618a27ecc6bd0bce2104405c85510153f5e14987718da61dc441888589fab1b4422d85549fa71af436d8fd1907e3f3e430885e9f9b1a6c28f86be9f9704840c54fad8d3a1afa7d5c4c9099600c27a6cfad1f5617d47a64fc9843e0b1c1324fc78da215fc262854e885b145425783fd0859) (ReplayFast.packedGroup 6 0x75407f9182a02f01742808855202e053291ac5db0c6d3dde157839d21f61e6c1b74f759eee3de42148f749eef10742118f768acf159c7e5523381f23fb60248feca46315c41fa522f808e114c03e522d8e1201da915c1d10756081a914c44f0101489e0ee8150a373177c8dc52258a921672309c49b0b45184630886130d25488e36a85a48bc3178434951c981fa4722910c6b30dcd0f4e1ea83d30d2542f685e8254a393012c8e4521f8932103a90ec4510101486e7fd81d10032054290cc6590dcd485e818823ea42b42f4129521380ca077406c52118b8a081a907c02b026d48361898154a4171c3c3e984b0a0f741ec1cf52098cbe1b9a903c64f0c75466e032919aa40b035c25e52038096431a900c1c502ed47fe0e981fea3fb0e648fdc2ff06c147e61be80d8a3ef0b0c0f09184a007078480151f58ca203628f9c4a50829400e1689002a3e3129420951ef894a10328f6cfdd1f8d3fd607d8ff4a3d710ec20651e9893210328f3c30b0f021e8c1cf51e5886a10328f1c607082943ae0e990eaa3c30f2420651df805e0fc28eec8050e461c243dc807723b7001420151d98a0205328ebc18d027d47561e48414a3a7008411c51d1809a431a8e7c6fb0efd47361dd8404a3970ea41a351c9835e431a8e3c043218d47163d486d2a3871b941688398a38340342f551bf805609028c5c41709791f9e3f387aca31341742a7517583ba05528b2c0f5218d457e07a80a6a2a7012c055514f8da61ea41d043cf879e0f34349514d838e2012052c04d0149452e0228ff8a20f04448838150a28703fc25e51418f96214a878c11102a1435e21e8412a19b105c8d64341809606bc052433986721a2c1a050cba1b61012853c05f229941fe02f90caa04f1b34866501380d2404a37ec48b0df9407e156914a8de301843784fd3890e4502430c2af22852176046915290b702348ba48598572459242bc06121e1215624690d6909f1b347e9484d8af2409a422c051203d1c7e031871e907b01a48c5483b80d2462241bc48522bd20c60288238905f1b34853482d8d9a41fa03bc05b00ed18b6367862c8c571b3c31546278d9e189a312c6cf0c49155e36885568aa71b442a9454f8da2153a0bbc08902ed094e02f825284ef022c13b4179811205e20bdc08902f5101603084048137021c04d440380c2100a204c0610811101e030840684b3017c12c425580be095212bc05f04ad053602e814c84f3022c13c445d811a117236cc6cd0db1155636885548aa31b442a846db8d9a1b6a03cc06500f120ae42288368fcb21143f2478f908a1e3a398c8450e612036422880c904b215441d47c590aa1f123b6c8550ed91d0e42a87428deb20f437a4805909a453a377c84d0ddd1efe42688248f5721343df47a98f561ea23c4c7ab0f111dce3d587728e971eac3a54803900a200a3f9c8050fe51f9e40287e68fbb20143ee47cb900a1f2a3dec8050f791d264028748904320c44104819906220623e4c8310f91203e418880e8df7218437d43c790c20f1a40dc8611035205643088148f3f1e7c41747fb8f3e1fea3e9c79f0fa51fe63fc882c8fef20ac3fb46f3909e1bca369c85d0da5214e42d86d29077214c369483990b21b4a419c8570da51a1641d86848f5b20e434246fb90661a121e3c7ad078d004e37d80128df31be400946f58dea004a379c6f300251bbe3778012a37b071415a836ea167017c859515989324562886c0672219446e368911a8dbb1b3436e50458126411281fc093207d119604a84648157023c055425d80ce0972233c09508cd11ae04a846a84cb019c132426180ce098212fc06704bd098e0338262850f024c143440f80d2103a0abc06502ad020603180808153023c054415180ca054203ec06300f93f2e0488fca831702440c5441180d21042209c0690825401e1e89006a377011c7f750d581f643527fbc0491fed3f260338fc88eaf01943ab51b98bba00c28dbc1d102a9053e03281d1029d427e03281d1213d46d613382e0a003171480040a5811e03c405251b38b9a080a8d8c1d50b8608028d7c5c3040510560348414a35b1b242a251ab8b8607542d151a98c9e1bb23cdc7f90f351d563aa883d0f2d469e2c28ace8f871e7c3e147358e22213439a51a58486096201ec08701be0a4401e809aa34702440ed9184a34308cc7ec519f80ce0744194814ea33b0b3c8bfc06722fd466e0e880d8a333030406285a4a32f0b2c332519580c6011c03e51938a9a3f6a8c8c49b0cdd1c7e30c807c81771c7c05d50bf8086018c85f518f808e3fea8c6c0472055462e220807ca313040424c80d8a30f13147f051858202460e24d80d8a13f053c00c909e81070124041518185120b828bfc60904bd45f61cd8206a2f7022c86751798f5e1c2237ec05b011a1bf48ae51778e6e1ec28a5c05b22954566033843b22b145d61df9152a197432c05d50b3856642ca8b9c10122dd45c63d887c1909e1f028b7c093057e036238cc05b01761c64426870900ee000c8a6516d85e203628b5c0fd040145a602a83f088db02542364feb9fd612c28b3c067058203628b2c1c50112042c8b1c317219d456e8ad846c8e4302ec39091618ff220b4324514b84d6452a8aec48300b60efc8ae515f80b645762108404a297452c859471d8e3a02ea8adc02301b111a604a84a308d1)) (q (ReplayFast.packedGroup 6 0x4c494953bb8ac611929dcc45301014ede15690a68de31bc412a53b585fe0d729d9c1d702a14ec61dd841b08054ebe10693ad857609529d5c13d0af204da9c7c043271d42d602490b4a75300740118029005e3eac27953a7894e103a9d2c60f25d14e8e06a80c5040d4e8606280c30dca19929cfc3cb08c94e7635986e8a737152c0bd5157839a0af48ab53998386042c0a6539780ba072c87d539587b21a4a9c9c2b304b14e460e4814ca71f03bc03e538d84aa4e269c4875aa71709dc3b593898f3e1912990d3210c894e1e3499385894618bc1ec8466a70720e44108624a70320843f8537f82a20d0a9bec12b0262221a9bdcddf1bca13ec6d3537980ce097c01380d8a6ef210440585e4a6eb15443f5c7eb03394dce32a93718d621b9a9b7c04500fd248e1f3892309b619fc34185eb26520c32491c7db0fbe203c3c48922a6db0f9c9b5c5d50bc94c4e33a867726254da635983850dd54d9e1f285e4a6cb19dc35e536383a64ad2269c67f09a617aa9b0c5d30bca11dc9afc7cb10214d7641c87c908fd4d6e2c0854ea6b3068483284dca6af0dac1d05355809e02aa9a9c833209a0c2a85ed0bd00ed4d462be85b4a69f11bc79e534d812a024c343863ca6970d943c8c6b10f214d261488d76a68f08c42f64d4d8ba63f6a6a4d3471a9a11bc6a4534788e211cc7385345829639a29a1c02704b94d0628c933fa57216ca99ec61d0a7d4cee7ee911aa4df1a6c93753398fba135a99bc45b1f8d4cd62ce86ec9b6f371c6db81911a5d4cce18693318f12212c35f532f811e005c049802726154cb6047809326060a82995c5e72653203c3c25327811e024c17782a2a64b0be4095830ca6470be418653218ff243ea4b1c9630da54c7e2ea85e6a63b116c2a7531b8a4a4c6626184d8a0d71aa483553178982144c26c531588b618aa989c4d926230c34987c7890fbd08e600b802704714c362be85508bff17fc349530b847e0a92984c839260f203c2f253059042189a981c017004e08fa936d26d0c4d4bf697e86bca60302540499206a5ff1a7497f505ba0b6219297fc31d0d7e4bf6382884aa5f716042a84d59832a063c6ac52f99056219293ad27510654bde23d84d6a5eb193c3374d6b832635aa979c2c7043e097a978c2c125d1089e1f28a56844b08941138692a5df1fb4976c7ff0b654bae04582ab21f54ba610b825ea5cf122c1df840922e21172377c05f041a1bba972c48f077e17d420452e38bea101a970c08d091a2012633c0df01d2319a96fc5ab0b5e346a96ec04b01e60a6c05352db8d3e1b6a96cc0fd03a6036296bc0fd03aa036296acf8b084e3e7a969ce07084e3802968c4a708254b3e15f8637050d217e42f883ea59b17542f552cb88e24b262378d329f6f0f9422d8fb6a58f44247d652c59a76058c69050ffa1fe1542961c4650c7d4b061a386caa57f03fc0788d38a57b014409e52bb8386042c0bb52b99006214a95bc6230c8d4ad604982c901b14ace083810b1a454ac62df81b304094abe02a823ea55b015401852ab8556083c1458276a553075c08c815692e7127c4b952a78c4e4a961b2827306b54a8e82687a4a54306c41d8529f86f20bfc1ad529d849e3cea94dc5d30bcd4a4e260850d09b149ae2c286dd24d316cc40188668277050400c813a930f1d0c3ff447988f24a4c30e898692e70f4420749638e96067a49bc80d103d248e18788ef8d0217aa1fbc6cd10710fb61f6801d07ed225617c878906151f1e366847b8fba214a23cc92308f624dc23c897324d215bc2bb87ef12c622543ec83e3098604cc26e4479811a021c29088ef24d6225425783e308f21f1c3ec898d8266137a477c08d010e1fc43e484af07c611e223dc8ef131a022404680870ae2258c2ba8973095e49f43f887c908f54a662c085b2a5274a644209292a53323bc4c686cd10494a5e3eb880b0bca19fc26b45578b12155a94ac22b06154a4e477910113194a4617c836b06394a3e41c88210c554a363f7928b90861af2944c68306194a1e1408360a50b07ec1d8528386ca0d72940c74910a549fe3eb85850ffe16c293ec5810aa549ee044808d248e130c93cc7ef24eb1f6426c48ef91de25cc93a856f12c545b6174916ca4eb49d43688fdca4ef196c06c527591de49a44b95273a2260e82938c133033d49be2889254a4db208441c5269811202342b7857524d149ae044808d0af215cc934c963248e24da933c3650741260e140863891df23bc4c192658d9e214440d9256a4c71b4c33886bea4c30a041ad48ef8112023404388ef112a15e42b9893712c6242e92387f10f92497a477c8ef121625343a3874b0f9249844b186d10da5498604680870ae224dc92fc3e908f923be477925d86fe496292dc2ef0cdd496632786e8a4af02340459248a4ab442435f524d83c60eca4a6c089010e494a477c94d0d56261c28b86b311de02240468087249a242c7d688410e861fb47e389630ae62254929c1eb033949364a686ab130e145c34a868b011249344b19251a236493e38087eea49b253481681830ae2225449b84c10d7e21043eb813309b1492e24d84bb01b149262ea862aa48f130c2aa524580be1edc86e90bb0f66002412a5243811a123c4025241811e03c406c523f803208e291ec3c90866103291dc04f218d48e6028823ea2f310148bc8076a46f) (q (ReplayFast.packedGroup 6 0x8c00a83f0a813105c1f985449a07033405f88e9840e4fda1f9c0cd017e018c4748d0328121b24a0f83f3040e50b4210841919e213bc9fb542d8d924f3a1f9c41700d2018c0118015285a0fcc679542d882e018c011801508421064a165439a7f633caa0fcd030d861b240338065283e50de17f833ea5db1f5c9765435a0f2137aa19c011000645e2a18c2ef076d50be2138e6c87e7108421383f31f0950b61f98cf0a857018c678542380d2508ca13c421084e384aa11c06900c6502e646841919154fde032806327ed50260328d030d92019ca0483790671502668186c911d25024a05941f0842109c03480651cc63e140ad84ef1c05507e68194090a721b2406880cd00ca236448c814b1cd250562b8859ca817340c364806700c6336468194090a72502c46c94151231502e68186c900d2018ca0594150c2e23b41fe8cf2a82b052c68186c900ca018c6505409a67a340a9ffd40911654fee21084271f094f6e18b88ec9f5301bc8614d039a064f6c7d4941500ce005401093fb047e4ffc7e28eed075a09b479c53ff84d209aca0f83ad1dfd340e6819422a7bb04c426f53db9f52340ca0a9423019a02fc103801500423f14134823f283d3ea66819415019a02fc0318fa9040e330430e93dc9f5301940318ca7210a4f340318015004208fc1198cd29a07018ca0a88e900ce019400a8021284e4ffc68193db210a3ea46538ce1279a08fc669826719da50961d3866920c53ea6842806900ce019421094251cf23d5c1d48fa900ea50a618b88a6a7b7033405f8207284a033405f820700c633040348d1327b60ff4a14861712e150a60f786171211509e03480631a3a10847e1542580d201942108e7902be3b7aa11c61d115d5046033806502c605ac71851e785f2479a71dc4fb1c753cd6774826d1e693cde034806700c6107c2158cdc9dd7019c0318cdf1dd609b479b5405a80a247c2878946a80b14342908918a7fb099c1348ceca7d34ca418553c780d2018c68f85f51a2545168a282e09a07034406685a291d323a4a028347019a02fc1038d0327fa4f1c0318015004208fca089415283e508c68c8cc127d2099c3368ceca847019c0328269117622ac9f485b71c6e1ffc403815b0f021ea418683a105ee50861b28342a83f0194031941d9c86334c0af8eb2a83732040ae8c9aa83309ac0b48dd6a82f327c0ae8c84a82b1874a075411802a008411f8fc5281a504428c823311753f16033806500c63384729815f1d7923a6a0293c700ce0194031801500420d147e288e919c2394c11f8eed02be3af41d68f3904da4f32a09c06700ca018ca098c9d02d236a2a09c06700c6058c0ae8c82a81b019c0328063281923a6a088015004208fc03380650a3223a445d814b046638eaa08c015004208fc033806500c622dc119940d998a058c71d4fc5a80a0d147e2940f0c365034a00540fa81e251c2978918a81f146428e891ea81324d412788dca7fb034406693fc9f8b50141a293c700ca018c00a80211f8a329c68c93cd0cda33b4133823f19a53f16a0293c71f8a019473f8345002a00849e68269047e3c927e2d405068a340c9e380d1019a01947e2859d0cda396c13588b71176229c82a857111653f1600a8021047e0d149e6866d04d609a477f4d03a80a4f1c03380651a06501ca048fc51d023d6ca088345281e4f32a08d3c7281201947408d03280e033405f820702be3b8aa07c26b0cda3df2a04d3c71a065024a07940700ca033405f820702d638e2a07c06700ca502472a8d03280a0d1430b940d8a3223a44b8824f1175502668193c702c6501e034806500c6347465484fb1a29340e9e3940500c6251ca0394091a3a340c47f80cd017e018c0f782071985340e032806319520d1447081611a060ea46615409a78e5014a039409068a502e45b88e1049e185c4a55409928e23fca0480cd017e01940f782071c7150269e388ff128e033405f820703de058c771540780ca019c0318f5b19c6058c72a5405a78e018c9ff8cfb278e4ffc03280691f463e5c734842309f6500e30e8918a803252c470824f116d4ffe06880cd27fd4fee06880cd00ca4feca00816327fe39a2a00c0d1019a3e8c9ffc6cb27fb1aac2d153fb81a2033403186cb0d56168c67d53e799f2058465053c781a203349e385a327cd4fde9fa93f7190e019403193f982b232829fbc06527ea018c65e53f5a7ea057c0b28daaa7eb371c0ad8e32a7e70964394814ca7e3007c00a813ca7df056c73253e78d924f9c06880bf097a3e829f6c15f1da54fae032806319524fac66153e7a78e034406685a327cd4fae0ac8c949a0701940318ca9062e340a9f4c8bb03de22aa9f3c6c9089a3e829f2c0691f2d4f8e1cf93e18f5221a29efc78106194f7648f81ef11f136c60af81651b614f6e4a381ef11fd4f1e36493c6a7b30d9483153d785320bd29eac37f07654f4e0338065071e4f4617f8342a78f187406880bf097a4f1a9e7c06900ca018c7318cf302be3b329e3c0cd017e4f3c10393c6a79f018c67b80671e860194732801500424f049e6826b04d23dac78482ef04794f3645b814b114d4f2e033806319b23ccc1368ee6a79309ac1348ef6a78f01940318e6519ee057c76753c584d63da29e1c015004208fa9e0c06700ca0e1419c53bf81a202fc25e505589824ef482a9042a77b) (ReplayFast.packedGroup 6 0x34405f8e79097a37ec9ed806900c604346798cf1083233da086c10d219a39e66fd93db021a007c00a85c70aea15dc09c8063284632426fdc10d1bf6171c0688dfb017e462a6fdce79084e37ec08680691c3e01940348e7702be3b742e48ed49cf337ec9ed810d082e01a47c286c91cf2384a710c8470d8137ee20b810d27b610742108dfb1c421b2473cc4ed0a853886210841d27b6043420b80d1017e01a40328e8b1cc212f40af85cd1d9537ee0328e171b5a4efc2e6815f1b9132363c48310878317349df4315990e380c2108e068427084c67984291f09084e211841b19e1043620b8023003e005408685770aea0fbc18a813f04250c6634d86be862b007c00a813f00d2018c18a8c8d0852384a18ac4230836322a086ce710219084e03480631926388420e8e18821b043403480211bf639e476a83c1062a0c6476b8fbf1dbe16b41094ed7882e01a40329405085210ac7d78e7709e213e449543c19cf23b5420b806307825014211841f09ee106c49584f11a110f06033806500420f042108f591cfe48e42808f2504d222da76ac0cd017e06c41004e79803e00542bb8575027139d684986bc9ce3105c9df4dfb80d237ec7388e210856387a738c4230842389a6fdc06900c639e46464c8f88423e7a2e8c42b1f250f0603280631982346465385ad0a02251a18ac57d00d201940318cbf1a264b7c65284f9128d043620b810d062a0f046478dfb0842107421185d11f7a16f47dc4e6d8422429a711d3290bd937ee1e08c8f00d201946fd8e230856058c73b4e2380d2105c7df8427283e3ec23a8c2b30ea137ee6478315021a0f042de841700d23f0c21485d11f65323e1e0841700d2018c6478dfb1a263444212941f1a0937ee03184171bf6346420c941f1a1537ee0318417083e106ca0f8d089be3217c8804c8f862a04341e085bd191d36c620d8cea9b5f43bc12a4d1b84ce4eda68bd0912645323e20b806900c6347468a841b1a1a1746011801509e20fba1e0c3150b8e0f040868063191e345c68d84190ba2343268bc5bb062931de68b847318ed325e4798c958d664f4a647c063078201a418a85bb1a290f0618a806900ca0f04213841d191e3f0473b85c302be3b72647c06900ca17042e68e7b02be3b821e0c10d07820c52644cecf08423b322e8c4ef27e10f0600f8015215601a403283c108423ecc73685c31da90f061e08fbb1ce2170c0af8ed6878317042e68e7502be3b6a18ad409062a36c408683c10842108c64443c1862a36c41f9897901a203340328063078234746538c8f192a25c44a385a30a064f1c35d806900ce210440585d10caa185264ac3fd128d323e20b80d1017e018c685841928810c56a04806900c60c541e08d12862b0c5420b80d1017e01a41e08fb1084e514218acdb107e625e418a810c9913019c01092391ef222ea63ec67706190f066d883f3078225e261bc8410bef1e049914315862a0f0628d8946862b105c06880bf097a008c00a83ef09de0c6403480630042344c109d239062a084a18cc06900ce3d5c79b8f5484273c842158f1e821b043403482131c3e4f6ca11421380c601a40868c8d1c4601946d782130b82058c71042139b6204340318069191a019c6f8866d078237ea086c10d1b62105c10993bf06310f0613588ba86331084a2680671be60c5613488ba8427105c086841d084610840328213062a389c2e19448862b01942e085c51b66057c6e74213a83e386a086c063192a105c08683f3281e1514649410d80c6019c641806518f6321c068805928b631fc0de8161192617046489423090a106407586c9021a0ff427f8503062a0c64109808d0112323c63e8569273d0c66031806719060aec1568c970cd23212109c1bd21f642ec109431580c630dc0338c83041a085408788090bd1084e0a58258821f085410986fa821b018c61b80671906019463d805910e2254c18a831905720c5c3d990cf21ba003c086810f081217dc2f9945c8633018c6448c96862b17d415d87b321ba102400783c30782433c18c831528bb1aec37d883ea8b7170c2e28e799926107c6484c899912213c37289588ba30f742e885e49b63105c06880bf00c6169c2578db11cf212f46484e798b4e39e2a2cc24f1185512e3c2876104dd510625e8d189cf3105c06880bf1b6212f473c4899913207ac4874e79895e0fcc0318e792882346273cc41707e613b42a34db1a81212bc20b8e79084636c436088491006512c2db545784560c42a25c0d1017e12f4a2554558f821d4aa29c5d30bc9512e032815f1cfd36c673c84231b6212bc1f98067004248e44618f799ef209a41368f590cda3ce27bcceed1e4a09ac3368efe9cf30fcca2084af07e601a40338fbf1eae19b47bc826b118601a4032944b1cf1514625e8fbea89f1e041884db1895e105c06880bf00d236c425e8e1e9b6312bc20b8423277e36c4a26d3c31bc5512e36088491006057c2db4db180ce37cc134806507e6230c3608849100636c42db54499b623732a23c0cd017e081aa22ce6102be3b2a745cf931acb10747c44d559aaa3a2c0c98d649aab06540c78d549dab057c76a544380d2019471a815b1b955106296851512a550fe1d48206a87b138c29e53db882e507a9e3c06700c633840328ca70d661b7c35886e3278e4f6c680543b908250b63c0830aa83f)))) (q (q (ReplayFast.packedGroup 6 0x2dec7e38b70aa13207c406936aaa0f04344945505821a249aa81c10d11f149ce1b59272aa031a6ca3a54ff9f8e3012a7ec02d003a04f2a7dc4c1105553e617c830ea9e704c429594f2a9ef04c41865125a24a1afaa7ac27328f9440e0989102a9e74c4c88154f18d060c2aa77c6a306d61b6aa76d16d0cdd53ae26e94e98fba2042a73d3810aa95186428928f20ba5182a72cfdd248d538e3588614a9c314442938ba6a9bf148ca6ec51117f9536e1b2836b276a2d22a6cc33d29af075c08c818aa9ab1afc420947f8f021f5ca3f54d386ca0e3c5a494d18f064c8aa67c6cd2221533628889f8a96b30d460e86cd2969532e945881ea99320944198841209a31f663e86bca98f04cc50854c583d60682a61c47b09b952d67ee94b4a9831b2465e54bf8d260d743578398a97b41341884f6f8efe0c2a761cf6b1d8616b47b754bb84662a62a5cc5810b0a2f1aa5bd44f108152d6261935aa51b130c9ad8697251952ae09994aa9e9b16247a654b38d56486282fc4c3248e417c26b54b18b122feaa57c5811be152b61198a96a95707ac99192a307493d361b58f4ca9530e9488986bca94f51f45b252d5a5aa33e2a52d04d0fdd528e00e823ea943128c337549f8a46137aa4ec2ed054d526e069820690bf217c35f462d8bb2190c316503787ce40daa4cc5210a1a2e9a380cbdf13da2d945f58bcd20ea1a6c28b87010f4930de61b8faca4e749cc7d65497a09a0c32a4ac1cf01b1524e419904d264544464129110a9231434604528f8d9e4a3a441c10d1105523e9878310a91b043448b548b83d6066aa44d47d173614545e6548783d616e44c3c9870335521635586eaa9071484291850d175152060e78204a8fb1b3ca3e547fa5121362a3ec5d5251d258e0998962a8f71b3434b9254a8f3442436054778d364952a3ac51724a951ce0f58ed6a4630154918547181ee02029b0c3e526c151be07682e4a02f072c80b546d856a0dda37ec0e70df9407e072901ea45703f49154cb380be32ca9cdc1c727354b8e24992e2a563075495852d985864b622abc4c50aad51ae15a82749fa703ac7e9486181d2218242ec48f10b9216e245885a90af0adc42b485580c221529f7c22127dd474e02a91d2a317076c8c553b382324eca633c0e518cd51a61b5882ca38707848e1546781f220f2855c6032155159e0ed8566a08b18c48225465846a2342a31c5f50de1518633f8554a8bf12a416580d8a8b7129491e5451a09e0c32a26c6cd0da225baa24c08d12a23f1c4b254478d160d6aa21c2350529510610b825ca8670bfc19d542f82624c5aa15c2331145508e40685e6a49f493c7e3541f870a4e72a07c231253550261608262a80b00ac00c823ea7df0c8413053db842e09829e9c691067d4f1e1d683368de350cc378539384224e4a748c051027d35ae1f492cc9ab7356c6b58e90a77f1a9434d86a118654ede2c49186a05f0d8414c902ea75b0fa45f35377841a0ae412951c781de471a96fc3e91361474e14c91269db71a5c76d503f8c0e4e9a79ac21f207d32fe79a826b197d46b607b93b8a31712842b485a0932f08cc11a8996866f03f40ff8577040d0cc604a8065066e0cc484e869307b200c2866d0cd16c214445c250cd8a1a145c5b350c385020a7a855c6870d1a4274849c2c104bd0dc636683709fa3022408581c321853f0628985190a3e2f827dec0f927713d56040807f018a31ce00e840c928f1a646394933928e24cc28b892a928f148c288894699470be47ed4c738ba64ddc35e43c18bea4eb2086c3c1021a31cc20b8ca30846019420e941f1ce5328e0328063082e329c20d941f1945043608683c18782433436484171e6f15d42a14edd8986135a76dcfd10db1346e1068d1a9daf4ae42dc4e8b8b8248926fdc649074e3b6a6adc195031e356a67fc26b11850436086815b021a057467f4d15874a16e440187a699ff018c639810d082e056466093db1a16106468c85cb277d0f060868063078233fc0ad815d19f133fe1e08c7300ca018c65084231ccd0f06086812527ee018c639841700ca33fc650842107824fba67fc10d02b64f6c031810d024a4fdc6398417285610641e08cf698e7105ca0f8c73021a33fc68a815b1bf539e618991489cef2104738c3e9252d37ee0348065285e39da68ac5cb1ce1343e05f8015014d33fe0868cff024a510c6394cff821a05946394cbf84d23bea652c01523a531ce0348063021a01946798ca5197e31cc7454cb3811608443794c7380d2018c6fd8d1300ca3294083841701a202fc76b8c73097a3442639d4470736018c0348065194a0ea467f81c900ce33741d68ceb055a0c5c0a6872b0f360dd436a8e7901da343c8678859010e32cc0d28c729a1f018c03480d1019a121c2418d151a1e156c2d04edb8daa0e6276bc06900c637ec6898065194a1b240838e7903f60d4273cc06700d2018c66e8065194a033405f91b103fe080468a83ad075217340e58ceb19fe344415680ed062e121c43890ce9bf7018c034806502ba329265fc06300d2105c6fd8e791a2232fc68984251a0a008c00a8ed58aea0fba65fc06300d237ec0868065194a05642e48cbe9cf30434031806900ca32946fd8e791d17056465f4e7980c601a40328ca50b8a173468a84f91a2537ee031806919e6018c0348417281e46b4689410d882e) (q (ReplayFast.packedGroup 6 0x14442938ba2aacf559c429556b967e558c574543ba8763eb2ab4c6cd0da5559e3ee942ea49b4c44a174a17a0924932508c2d31fc526ce35586e68abf157c50b89b3294e4dcc5088ac917ca2c84ab2c2350ba64cacab0555985f22a9eaac878506152846a53845714222a9aaacc5d5101e179a553c6cf270620cc320904d0dce1aac59195631595284636788332706210c32086e70d2a1af24d9c55f142e15cca539373154e55144d98a1113820fa411a85d305f255269f485ea954f285ca53855f2a8a04cc22b83e9270e4c8caac8aa6942f15cc2af8a172a9227c44d889ed0d9a20cc40685d5046a179aaa4c55f142e5524564809917da115c36688530f9611f41f28b9b299e18745f55549942e157caa4955b08ae1b3c41c88212a7e4b7c5658617158d5526aa4955b959a4b7e11a951a942f15cc2af955b142e157c2b9955b25be1b3c22b955ca5bf4b7ca9e5563846a558617c830aaabf1354966555d87d2214c419947d0f96203423e828f1ad5556e2af9557aa8a04cc22b95572ab3026411a83e9270e11f418787c90cfa20e29cac3d72729555e57983e90d9a214c3ee84dd09822b52aaac6cd10a61f2c92f5553846a55463668c8d991a1b4aaa7caf52a7e2bb2aa6c839104254faaa5c235062155263679110a617035c062930aaa7f17643218624aa7b17543679308912b22543694a17942e26cc3669537846a537e1f4900ea9a30bfc1bc835ca62708d46b5530b85ea1f1a94ac0990ee20a52866c8530f9611f2380c10d11b1157e04a85730abe1c042b1835f06c20c1417f90cd252a52cc2338023003a45b411f829ea52b54dca688398a19b030406a8467003a431c9854701a62615cc2af94df26e6511ca53953d06ca15bc38086cf219a27bc5b38be12a7e1b4a866c6cf219a4a544f589e90d324954aa3c51713c943363678b630d32433492a52958d9e1b4c7f187892a7e0b4c58e829f05f24a52a9cc1eb229d537e98994df17da2fac366869724aa54e45e654df8ae64c4c36794df13e227bc34b925513ca145c2b789e8a9bf4c4c2af94d129be547453854df8d9e115ca6f8b691072203c2ea938326ce190c5a7861916c543368668b5ca9bf15bc36794df0da62094420953f21fa2c72a9fc7890f5207ac1d183a505ee0b4ca9f830aa9bf1b3c17f86d3104a0e8c420910117c5534e40888130f121f74a48830ea62715cc2af9313288e529ca9e83650ade5514a698133142a27444e094df1f5a0be4420884b0f021ea4185839f04560b4c14f54d3aa8e534c6145547a9be5352aa2c6cf1072203caa0c5d5299b0fa42f253138ae64c4caa09545142a285c36694cd28f155162b78c2902665374a6a53138ae6157ca689312aa6f030c06b82e908ce0a8c00e90c6a9a30bbc3e3829f0546119c026802f047d527e1b594d087471d2c3d481eb06c20d6c0ba836524a60e8c04b82d30545524634184dca62755049898c35142a1b3409983e910a61f74a4884dea627148ca9b9313171e04cc36683e910a61f74a4f53138a464c4aaa0c55f08ae1b3c429883907d21f2c407847d2a824b32989d31305a654fca5d55438fba137aaa0c22b012e0a92a9fc22b053d54a63219382a98f1a6435e5331a6624c8aa50c78b06354c4e099852326265282a5dc1332626544aa50c52303d644923e3c4972941157e13984570f8e157c2b786170c3a51f45ef8be526c22e6a505c2332535157e3e3855f2a7a282c5f694cf17d5282e139845728f91f1e2af953d05de09cc2b98457298e15bc30b947d0c3a1f1c5058a1113c24d8625793608f8f0fa409987c7270e1b3433e94bb061d531e2af953d05de09cc2b9845728fa0fa4a638a170d9a1f1aa63c55f05de54f422b827328fa0fa4099953f270e54a461a8b490d9a0be4429830f0f96531aa94c3e902664e1c9918b4b0d9a214c3ee952909bd54fe1bc8563276954f61bf86eb0ac654be345902ca98f11f41158947812e0a9a3e3c8530f9611f404b82a70456403a2afc2730ae6115c3e394a70abe4dcca3e894717d62f942e986991fb208cc5374947a8fa0fa44a38a15169204cc99193878f0e1e243ee86d30cf613724a3d3732a5251f4a6a8947298d157e35594850dce0d4c2af9386a94f0e3ca44c6b30dd51f1e139857308ae1f1ca53947d13da2fb45e6952f2a722fac2b78bdf0c3a5222a9cc5170ade2f7aa97c6cd0ade54bc5ef47c784e615cc22b95390ade54f4a3e83e90f8e282c28689f88f8f04cc3e38bfd0c3a52623e3c4c10a1a13743e38c2aaa7b09cca3e953d13f2285c26086cd2a6154f6a3e813307d2137c3ed87dd101e214c3668679297617aa976c58525da4a4aa9cc2730ae6115ca3e95392a5230d450a8c090d9a04cc1f484c1298554a62b79528aa7351f4a9c813329aa30d4366953b87d211ee23d84dea9ab4c4ca6a5539942a54de4fc8a170d361b3492a5535826649d2a99c4c124e954c61f492f6aa5f07aca96c585267d54ae1e8849f08cd54a6291851128fa2ff2a93c3e909ad47f60c591fca88f511c375552585f213147ed55238a2227d2a90c2ff071a0d6aa8fc6a1204d5476119951b8d9e54662ea9517a01a179aa1dc2f928754e0e36785d5270541968329292aa2b304428b8bf4aa2752dc35f55118b12153aa87c6a10b12409aa69ca15171a07aca69550d81aa0e62a85c8410fda) (ReplayFast.packedGroup 6 0x566636895b4ab0f511c235802f21ca035c143802d01aa11a42bc818b2b4e567aac1c85120ba5662a94c12b03d2066a7d9c7450e964134369867d06192afe28b852d174d272e2348575139611a4a2390e508d60314017801d0c2e15e4863823f0c3a52cc22b8abf08ae3ecc96f86b908ae54a4ac34abfa5be3ecc55f54f5846a08cc513549f8256079ca4f49cba88e43944e592190d1611a42bc94f4aa9f2b84ab18b36a9eb11ac872802d01aa115c0c594f4939711a42bc944721ca128c24b89cb24b611ac01680d501ae115cac149cb88d215e4a2389cb08d600b487280d5031600bc06b828707b2128c81184572b3e4a7c92786cf1072208496f954eab6f2cdc5be836b184156d611a8894a9971a8ca6555b3846a08cc51655ad8b1216045ff55ab80ea05caac2cf3506b5556e17f958502260d82a65c36b204d493e4e6868b0c2a2f1479a82cd06bd27361b0835d05920a1a4e5d44708d2272c87284970946496c946857921ca125c251925b08d600bc06b828707b200b406a9023031653441b0868b178a125c251925b08ae4b7caad951b299608cc51449cba88e11a4ad690e52b5615d490c84a30dda0d9434a857908ae566c4e689cb249e2722ad5d44708d6439406a80d708d2115c2bc85d5005a56aaad7c6972b5d56c611a8a24ab431754ad055af8d362fe2ad4d5a906bd56b6a238457031a1754872846b01ae0354016818b2b56486434594f4ab5747f4ad4c273251d569e90c868b06c156960ba95a386ca0d7aad0c69723422a02a54c1eb2951567e235802f21ca035c143802d01aa47f2aced40523f95646347835aa8a30be40959451033d556e367883310864b7ca638aeeaa9b014c1f85497a4aa20cc33b9496a88f15c42344be5a6560c424e8c5171799157e0ba928288d3274423494471592157c5eb846b07b20f5c368823517ca2faca5d889516412f9623489d10abe2f5c3688be4a88f157c4e8846917ae11ac1ec83d721ca128c24b86d124b62d945f28beb296652ec3378bed16420b4c1b58fe297cb20cc42194c717ca4dcc8808bec958f0b647f1446988d227442af944721ca128c30b849724b652cc22b86cf2ab6553496f8ac6a88f157c872846908d60f5c1ec802d13a252ec30b94b301aa035c22b87c705a61874ac886cf288e56744198fe3209a0dacab0823314e556765b18b4f26c22d82a5dc2ff0d5e1a4a3d6d04d2ac111a63d6846913a2157c81190e508d6035c24b84a3005e00b400e83d90796496c14394bb24b64b7c56554bb892e128c92d845701ae4a7c06a86cf2b3a15dc0c5836105ee1a2c5e294bb1066413411a830aab3b125c251929f018a496c05382412b3e1a74ace559f964a2c6c58e8a9f046a160478ecf271e3a35c623a8d70ab3b1b3c88554bb959a532c5635447964a2c7c58d8b1d0b02280a3d6c9d1288e52ec5b389d1294e2be417c937316c61764367855f0d3a2d7c22b90e509461bb41b28b5d098a1eb434286fb0fe61c1441f854f063a13e435d54bba88e27442af94a721ca128c90c86ed0d2a0d94a5d959b8f8e54fe169908aa9771b3c5ec8b23179e1754a92508ba1161af2a23c9d1288e2fbc22b93830c8652ec5f3544793a2511aa65c697299654faaa2c2ff06c5493e28b924eaa1713145e75447a88e52ee3678839101e1864a8d936b0466089aa23d447299e2fa2a23c6cf21731a648854a03aa7e42e4ac549d19406157ca2389d0a3cf1a6434d8c0293a3280ca5384692a8a157c87292190d2a128c376836521ca115c3e382d32a1615dc8f38b8d14a22dc44e882330a2252ea8f3c39f0f4a210c35e8b49152e08cc8f3550b85a6566c5c68b832a161af2acdc39f0f461e943f688430d7a56666148c091f8e30729b6c3e726da565e99c8810ab2b15dc0c58360ab27130ca98c4c117ed53d6a7a8360a88f52cc87244698abe0dfc23486eca61708d41198a1ca51b0dfc37694470946196c985846ca0bf0fa482f4fbb835a0a927d9d4f50549383e806936a9a1b08d48074bc584ba1852501c55f178a5514707857714061b44a984bc58abe5514946902308ae439423580c5092e00bc00e83cb047e185c30e807d178a52d41f48d0d0b1216045fe4d0d9e3a3eec7d98d0d0466108453054b59822305c9b08bb0978b30ac618936117894a362af8e0f2a8a4a34a5a86cd0aee54c64d483e929e708cc80754b5983e53cc61a528d8abe551422b95312b264a34a678c28a51b54c494694b4ab27533c60e5531983e30d461586d10986148ca984abf95d62afc9b08aeeab2315dcac1558f82ea56361398360ab17190c34f86d8ab13130c97b545d85f25172aabd2df15c5536e2888c00a97f04c4a6a4e0f9c1e555a985c02f050d387698590e49c1f157c0c6846b005a439406b80d5092e128c92d91fd2a8a007409f818b07960f641eb95890266562c3e382d329b652fc1a983e91c3a386c36b8e0ea9b71b345c694db1fc5562e2af9545299e562660f86d1098604cc1f494c2ab0f546c1198a2d0c2e28a2ac2c2ff06c254840c55583a9ea47f60c591fd06bd560635390f889bf4c4426f5543aa862042abfc2ff253e0de435783451e6a0ceaabec233145d55ee00d910caaf3161436c55778ba655d634c8fd8aae70be435386faa1130d9484455718466288276bc1ef1dad55be17f86b5067d55b63d491188a4f))) (q (ReplayFast.packedGroup 6 0x41f25bfd557183d2deeadc8b7f16f62ac411a95c5104a20e4431880f2b1635ac5bc96330c36578a977c51925de3f1a9a0d341164d469e2c291a72ada29d2813c58106b60d841b28175204e59b633a8550ab4b446cad286dcacd7059c1884b8f96ea2dfcae48b8eacd31494098953aaccf056c72d534183de4d028d3c581234d57162c095c4accb175431354bd846a52f414a566384665562b30c7731025597e36886cf15bd59761659062a60b20e42ea9304a54741f4951830cacb70c44b2cc7810e5d17ee12785faacaf418c2549484a047408c283562b89421672aa4c4dd29d24daa491d62b12453b5e17c823515fb4cac185492392461874b148afd2cae5964b2d8ed70cf219f41f2857315be08d4aa4565b8af22d92b2cc6d11dae2ad4ada8b02acaf15e45cd4afd8d9e2bf4707c3e51c1d58ce1f292cd046a15e45564afd8c3a248c57e85792c6559562859638ac6715cc5ca55e38ae62d4a9c1c57d24ce521257ecafd0d9e214422d96552c6651f417b817504e60d7c1b293830c8226cc2be86cf104a1e8cb1c906f02ce0e8257ecafd0d9e214c3e584af07ca526622d847695fb15e45a749238c3a58a42b9965715fa578ca4c8bb115be04c411a8922abc71b3caf18ed7895e3b5aaf1d65916192bf6af18afd2cb304c4a49565787d21494a5b565588b61b44428947d2b1e58cab29c3e92c01594611a964ca3cf13148f3564f939a0d84015964ea3cf15fc8f3911aac9f00bc2678224ac67417440d9632ac9b1b3c8068d6aac9714bc28c8b92ac9314a42898ba2ac8f1a6c928564581aa12f2b21c6410afa26cab20c11d02a54f6632093d8ac7f408c7e3556d83de55b4369563d89424392b1dd05d0aa158e60f7933eac3b587456156378afa0d94a42563596422f3498dc4c50afe410a988c13126224c6ab19c45b1faa154c33f857d0c4a19044d95621ac422f32b18cf352c5f0c941ad562d805600bc267562babb6060caee524d82624932b14c38f288d589e06285a2abb70dfcaed56258d9a1b3c61a56238942119a423c847103217eab10c1312635587e61695ad1fc119de57882ff06ba0d948398677061608bc54b4767841e1bd43b38274abbf0864aef561d96360be4185822f14d1586e29594beac3315f4375561783de0e92b0ac4c308b6584e29083e3095e135c23b87c90fb5584634e910aac1f130c7ea560d803600bc1f75609ab1205f4b04560b8da21b3c6085609871e529c9ce95e18cb21672adcc6cf2b71498e93187892bc20c2a97dc4c325f5581e33e830aa6cb4d941854bd78da21b3c5eb56058a622f8aad1c2f90d3a0c6a063c0c72b45580626092f68a4f57b41ad450f8a1e520c2988fc1179d143eb0085270a1d580e2c29054ac032f245f0851b172d143e5dd850f17fd57fe0a88338abbb1aac1bf95d520c612a42ce80c72bb957f687295fb8942128c4d955f98942168aafbc35d06be024caf655f58a322b5aaf9c09101260d7aaf8c51917ed5616ac4817f2b0957be28f853317455616ac4958502fa0542af6c305060e00c2af5c6bf2bd31a7434d8afaabb70d7c1ae80930d16576aa97d52f2ba9579e1bf83b0abcb1b443678c1cab972cdc59795cb1691578e36886cf16f5498e4259262abc319f433b9254abbf0afc14355dd83b6568aaedc37f20a60d7caecc2cb0dd1575e34d869d1651561617f838f0d6656141a1504586b6411434955d586fe1baaae9c6cf16665746428905d1fa9573e1e58466a0e341c418655cd88b618aaae5c57f1fc15726368885120ba4cda76bc52f1dad4b6e9448550a54f176432192a725b5571e0fc83b2ab8b16145b555c385ee0c2aae0c17506b94f8e9f186daa6ff0de417f937eab47034c0f09052a6b71a74a3a462b8d9e214482e88391042160493e935b02ea19fc33a862b204e09ccad155bf824a4ccaadec5850a2e3b6aa88c4c52a21511e35782ff288d52f6a5e876eab7704cca4555b98d9a1b4460f559b82ea562617f838f06b9561e17f838f06b5560e1179560a96f1b44ac454b5904a1e8c1d254ad9f660682976c50d25d9525e1b28fe2a88f0d741ad817d02fe3cd49bf528d82560c42927c585213148861488310a3db1e043f151e78fde1f948215109aac22d22811c7e50fdd3d36a4b8f278ce219f49994d71a2022e0e7ec88410d0250b2234c67727d109062348575288e11ac1ec83d7005e439425184972046272c22b824124b635c45c191e708ae307436895829c3b52b4ab04b8381aa035c6088b83185252cc30b94bb17fa30ac6118399167a09947a64d71a88e439425184970482496c235801d005e272c35c8d7124424864376869506ca566c11f8a5106921af41198c51221135c64e594471ae2533c60f4d719396511c23583d907ae1b446b8910b0d2a1a7434982ff169535c634b86d12215305ea5b86c08483511c235801d005e439424b80c52046272c22b80a70482305c70e928d1e4e35c48f3c6170c3a52d436891ed18064d845d34f27982230a45738c2b0c2e187411a8bfd18462ee42c483fd1e4535c660e8af1186a1b4411a8d0d0b0235c47934c179396511c235802f21ca035c14383d9005a128c06a902308d2025422b9587251a4a7cacf85790316414c927836523ce307c56f8c170d2e08d487c51e78da2214482e8fc71816479cad3c581204d567e6088ae7167a) (q (ReplayFast.packedGroup 6 0x2bac6148ae7167a08d41858789109643f2575c57915d518ae82483b68bc718949c0855289ab19dc2f184d50ae23044b058bfd2b3e561461585890c552ace36795d088d311a42f345e38bc617545598697234213542b886772b424edc53b4ab38bc619dc2ea8ab315a21a6c8d08a26956713542b88677156608d42f185d50cee5614aeb8fd88bc719dc14984d50ae2304c2ea86cf17fe13142f195852c3d18ae26288532a1e1fcc1b295c10aa1135633b8aeb15ce08d431584d5232630aa575c67709aa18ac7108aeb0baa3b72575c6cf17c62bac419904d101a414a710c6770c561354a3d8e2115d53b7634b91a10a5629aa0a1c7e11f9e13142c4850720e6050ca104ad983060d7233bcedd0a623b74a3d86768e9f1f4c3a746778cee3b743688e2122b62b64ac4817516fe288c119926295b351dc56c515b8da251dc9638aa096f71a6c816817524a1217e34b885e959b2dec2f346779dba19dc34b915b0ae2469c56f85d51599469e11a86771dba464e34b8d70a2b73b7433b86970d9a15cc92a85170a462f1a566d1a1144919de33b8571159a3b74ac295b92a022fe2566cedd159a464c3668edd0ae6456c561926f159d464e33b8edd159b15c45665189a7d24b32566cacd22b6597ca3a8acea2b7388428b9515164e1b3cada511383de44260a58e329dbb15e43154b7f8a2e591a566c69b0d3a2c9a33bc62b09aa15ccadc8edd159a4b7c5f6462b852618ac574823518525934884462b85261354b1285730cee2bd45788ae10baa18ac5bf8ad68cef0a4c26a96252212214482e86d30f1220944318573222630d460e95630b024bec5a481750ced444eb28910985262b2c96f8beaa0a708d4aa5955f24c53b7629194789c4308d49314d6ba9d23b725bdc80f1c412d2ea84966495ab03b415890b095831a74a2e45e3967e2d2cab544d589aa0a4c2f18ac115922dec3678ad496f72b9c5fe8b3d046a1444a1d4ad5906649bc8268ad12ac62ca2560c29318522ffc5608b3f159356240c19608958313042ea86cf16f5178e5ef8be1158a2f242ea82350d363f6226acac109aa148c2b99263046a597c963926f2c122a8226acac105262b24af28833209a20342f1850d18122b5c11a92cd09aa0c422f1c2932bca20cc82696092a9e2b54a5b85d50bc6442256ad5e510664134aa784c32b965584415823515ad2b265608293030656245648b4915e2302417c82350a1a1304185878707d24ce2564c2931582060cac486cf0baa20cc4068ac9046a2b5c56a8aa8959335ac560c29320a62b24b048ac09593060cac48ac1a22608d45648ac1153e1b3c9ad5113a4c6145c5e695591631414e5e78acb17d61b3c11a90532b122254591505382ea060c99d8bd8982b1aa460a50278742444c7e65023a61e137260ac14b18293f6e32d90492b8e036260fd4e91ad530568118550968346244044835861a47b42834293852620d457382350ae6582c6088833209a558459e962918562ff4a2383652a1d2ce605d87f70b1520d62b985d50d9e0a4c41a957f2bba2ce45a093b715a2116caae857917912d062ea86cf17e22ccc35082f90af23f6c2608bd2967330545a08aea95471a84262858921fe41ca41ac573052620d455182ff288e0d9455986cf10a220e47e7881b101e4a9c59c950f15a208d496683e50c3a2e8a59cc617181d2ace3678c1518021314428845b20ba409a551c293106a15cc2ea86cf1672307c5598adb15a2414c5514ab3852615cc41a8c1f046a2acc3678851112a4174594845b2a212ace3678ab2a0a70daca874c1f982a307c57550278aaa563ca3e4c1f8baa1b3c5a0cb41183e300259ccb8716ee2db457f86a12a492aceada8b32906b2ce42b9817d171e0d940ba9629052620d43678833209a08d4ab0830b0d06574a41ac5d50d9e2b6c5598aa315a20be426286a910561bec41a87a50efe1e341d0830d02b20c7260fc23505f2131435491cf2ac12e3ea4296570b392dee415883296971aa417c91ce967315e4b1486ab0ae6175436782932c9e0bdc419904d16720c2c11a8adb15462b44261882a96732b14ab18b1c966b02548ad492385f253da3b9c2352af90a4e14989230ae615e43b947e3846656c23b9cb390d9a55fc419904d0fb22cd4b10957f0d9a209443185810ee60d94428905d0fc6446cad281750126414c15f83b303c658d4286933e966b2cd4ab18ade967355fcae686cd1072203c59c8acf26262f1a59cc6cd10664134b0e8af387d21434b004923852655fc49185732b72209441987e315e62d2cae48b389697302c98d8b4a96732b643d68b3095e72b8c59c87ad846a1eb2415c2f90d5220aa56ac2f90d5253ea3dec7bd10212ad693490728ee71b744168b2c8527248c2b98b7b2b722ad457985812b9a2094369885110c61dcc82e9469171e2cb417f902704e629ec56a823505252e3e428905d104a218c36e8fc706ca2dfca2385d30c2e2d0a579d5b910a241745c78af3266e2b625c7d5b910a2417436987890ee64b7c6058235223655840ba8b4b05fe0d8454c827305270b641494b7f90a2417441288630d421b7488d8b7f23252ad6adc8b8f183e573455a4c1fab9a2094369885116e2218c3c4905d046a1b7488d836502ea570c1ae4b7f86ca05d417b835c96f7248c2b995b916f62dfc41287a3234e532c9a0944706ca) (ReplayFast.packedGroup 6 0x31142e986fa86e3019403185f30df6312461c830b06e209a43aa9376917319f4a8044fd917615fc35986b100d2019c03284c109fa393445c857127fd22e6034806500ce393435988e5049e22e2282c4c10a0939ee2fa8eda9cab019418b8e6880e701cc6548e550d6623cc4a9946f1276019400f8015027a15040a581311b65397645d967101a203342d1895328de24ec00f8015027a15040988e289cab22ec0398ca9132659c406880cd0b4624ec4a9946f00d2019c0328e551eb63a047e18e5d10c61f5ca174e5d8d2a41cc36c83170bea23cc35a89849cab01cc2a08ca99176033405f801f002a0fcc3558ca90d8e25fc09e93f70ae608024bfc8bb12fe16142c089429c7f04342004ca98d561abcb3786ad00ce007c00a8ca91256500409e8525026237d2654c06700ca1614493933b1316231684d88c480e722ec034806700ca043403983f30d561abc356966f080214e46548585124e262c462824f2cbe394a654c9590b0215c44a1492780d2019c2c2850109f2262c462824f1ead100648c8585125101ce06880cd00ce01944a9840100e6392491685a30d66052c47940738802230c0328063002a00840398ca104d2093611f8e3e80e7254c43988bb01a20334034806300b2052c0a2814911e61ad49e089850b4659c4124824d19f601cc7cb440191860434493895310e622ec06880cd00d2018c02c8015004232a430c8985047e08cc200824f0492093447986b30b4659c40a281491e4601cc66a440181a2033403480671dd2140477785a30d660d32039c3ff080201cc7d44ca9869a22ec06880cd00d2019c03280630d6a1acc4c285a32ce239546548e7b0bea09ac74186691cb959ce09b820103d204ac6d25671932616144a9566f91c2161447a522d80d2019c79f85011e8d25e603380650d1e1a1c19f497199b217d467946ef80721bbc916491f83ce38c245dc8bb12e225e4086861d123d597e27b8e4caca3202c40e929b234359941158273053d25c6b2889710ba61a648d05651821a186448f564f84e65992b25c98305025642a37c933127614344bc546d856251baa0cc1c528d94ac607892b09eef06fc7bb522184d2506286dc5f525ca436c12b50cb8bea432c1e042ed904a20cc3d1904d24420e92173c2ed05ce0362b23c053206604e2b22c6ab0dce0b44a42563b80a60fba87bc0ff21ed176637482cb0bb20d7c08f818aac6b04ac99952778cb249dab19c65901b158a62c99218ac430ebcb0fc2c525ad58761c4838701b1584e0fe83b2ac1307ac2d956019c1233e40ad8e66abeb4a7c1bc82990765527604f949cabdf1a243458122abc703bc05352a78d2e4a9aae8c4c309b93cb624b84bc9e273c4cae88f2ca937030ca4d55dd83a606daaecc03102fe57da9fcd5f515d14fd69fa8cbd27f2321aae9c64d0c714d26048809306c14506257961308ee19ec8a04f5d9eba4d247784f8f9efe3e3436b8f8eab830254ae04f5f8b42462c77ac1e106b9362677a8f5f1b120a3c77f4f2b83c606da77acef505160a446bf4ef59ade0a3477a4da19e5636841488f7caba31b5c79555cd808e01fa064c0bd01920bd2ae2c0d72b89572e024807eab930304b2250c181a64302ae2c0c505e953de06180d729ed48fe015923eab870de41a655c1879600c2ad0d5a11b9e324c0af8db2ab6b29ac1278bdcab63191c3cf879cab4b0bbc15355a1ab3e329c0b28e36ab3f05640ad8cc0ab1f53441a65585869a50c213bc62304ed55fe1eb8464a44f0cfc913833aaafb56b45fb858518254efe16c8a868f071e0c18543db8d221a3c1ed52a7a77e4a9aab8c2cd04bd55ae1688664a5231a8c9484c89991232f27d2cf831f461b5c7d255318c4e54c45ec555f821a339c457555d94c612bc54753c98d6a54943494ce799ce332c9e48ee6aaaf14c4af7554f867e552e08e8692aa4b0c04a9254f1818603143324ce7a9e2339aa92c3030061545624d84bcaa1704344575509859e097a26bc67509ad53ee0f794e1895e16e2a5cd4b929c153de25e866ea9e309b41338cd892ff25fc4b6857f12b14cee49f850d12b14cde99d9336a9c32f242c48bd2a9971494b25547b8b0a160453a4ce79e664f24673547780a604f2432c78f10c951d63579474822f045408b86929dbb1a5c76e52ed82624bb2a3ac303067551761279038a88f2a3c1278c24a8430d44aff51f986f647e29f4c17d06bd4ede04f82ed05454e06567851d15794d6e9c0852926b54e065ae851d169d4cde99b8b66a67714ac99d53398a564ce29adc51316a14d0600a802300c601a41fa845497cb08d45f2533b8a3e2d7299cc51f178d4bee97d85290a262ea299bc51316e54c4ea708b9b0a362f3297dcbcf0a3a2e7296fc57705254b361f282f9046a388c18552c796a2052c57b49cbac7a272a6b8c2351ae14a9e34f8c04a4df030c0608398a4d308d457643db87b657b2312c5d50c49050e3508142a08316248205263898229d2928c2c3073147b61c78790a083131482047358e6a4aea8d3c2352ae1464e3c494f0a2b7203498f40c782fa031a87fd63b10a1414eb3082969dbb1a843518b2e9c43162460ac4c5182930463508589098a43fc36c4bfd872605f41ae4aeb8d923982573c3910cb61ba233bc5930dd9189e261950a8bb30e44aec835a89ab176431342938526135417b82ff0cee))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc06880cd0b4616ac2fbc9530b6f0434a0145ab917601a403285878b0a501c740815b1ffd082603989591176033405f806500c61464ad081e3040e08244c98319108221243eb8803277a24fc2b8897f0b650826086892912b222ec1f983452cde186c2c34073841225649f8810d125201cc2d5861d132516ae4ac80d1019a168c45d8065063221242b8880312fe501c740815f0b65094627c84f70b5638d2104c0d1019a168c01b88bb041225fc1f9825112a616dc47086b70bed1b1e72a8f468bef049484a85f710c51ade2db88e10a6222722dbc06700ca16dc1b293d08b6f14c442f4251841225fc06880cd0b46094406880cd0b46501c1f988bb017e019c03285b10a323d6c740815f1dc6081c1d68cff1ef916c603480651cd23e8c27d8f9684a322ec28b80651d02501c0af88bb0a2e1a848464209803e00542b9813683db413c0cd4037806e0fcc355897f0ae232a401bc037114200dc4a980738a3222ea01bc03700e607b410483f30b6216dc35988f31176033405f806504a116de01b80730412034406685a307e607b445d80bf040e07bc1a88ed28b6301cc10483f312a5082601b807303da22ec06780cd0412254c35586af073259bc4ac836b021a10042d886c51f0516c601b80cd017e007c00a85390d8e04f44744251840e0d2c889420984a201cc45d96710d6600dc3588985069223cc45d857f12ce01a42d885731132082476645b180ce019428094591c91094601b807304a207b22c3c5851316019c03289271189094635788bb0b0a1aac47a80cd017e019410381ef029638cc3638e3683db22ec48783f30d56244c2c288fe80e700dc0f688ff006e07b403988bb0d721a542c289130d6623541a581f185f256fc68141ed80e607b40f8869511761afc42587a90d7200dc06680bf00ce019403181ef20fa081c1d2834b197a3aec719826b285107c6359897e83db1ae401b806500c6007c00a85710ae604fc10485412b4107962b9888a828b212c3d48849100607c42db80ed074901ce01b80730daa02fc06682070d72034403280630b4605141a581e4828b01cc06680370d72019c00f885f06ca5082039c6b9006e01cc0a2834b1a0601cc0a28695024a4cc447041458d662562039c037017e033410388bb0d2a0344034806700ca018c03986b50d66262c48985a310ea07bc0868e391d7e3b846619125028a0ffc0ad826b01ca1bbc60b407380e600dc05f80cd040e1ae445d80d1069607b448985a303de3b4a0f6c037017e033410386b906961a2c00f801527ee04dc0f686e315b101ce01b80bf019a081c45d86b90d2a03442ce80730d660d2c0f6c06500c6079673493ed19f501ce48986bf03de40ea01bc8bb00e600dc128875503ca25644b684c51f9a2dfc41f81750fc2410ca6888f483cb161c453875501a2033412885a3006e22ec03986b907361a5402c888710e222dc2a286bf10be3b6c42482bd100616cc2d881e503da122405d87230f321ee435b831306dd1ade20b86b70bde101c1a693e4910f1ae41cd86951f9a217c76d883f057a1f8444786b5110e410445c488780ca221c472488f9f9a2124401909910be3b6c15e86b907361a5435b8313117215e444748b99f9a21244019099107e1f842628b7f0a0e05148964587914e161a45bc06900ce3d6c7e18e7b12961ad4470889d10bd229e03988a18a6222ea3aac8bb00e614c43aa489d80ce01947ad83171d01221e1a693448f6b18cc23347558ae2161e06880cd04a2168c01b80730d720194031801f002a04f42a085099d0234740ad8e2884a300dc03988bb0a12094436f86950d621acc35f88491006210440585b10956161ca1d925b046a08cc4504587895623b492d88c9281e229a284c6b11176145c284894a84a300dc03986950d1622ec066801f2a5e0dfc37682510316161c2bc8933125e2dec495458786fe148c35f8849100616cc0f184fd8cd20eca128d52f0d6600dc45d80730d2a15cc2b8856312661afc42088490f021f5c40185b104a213f44708583111513f600a80bf218e40d423a846f1b39094684c8886806f22ec039803709fa09422c1c1332645142634a88b7046643e227ec6b30d2a14242c1814b10fa22e427e458391c2222c17c84fc8a131acc2b9850911c215fc47245098d2a15cc0a5894322060dce2bc892a84a309444bf80730d2a15cc1b944fd8a6258d21b9c88b1176033405f806700c6007c00a88b7026e0804298812b03d231fca8982691b89094603988bb0a2e16144bf8573113a04ac7a64037917601cc01b897f04a216141b8c51706322124399837302560dc21b9c16d03d20dc62b9889c84a300dc4bf85731176033405f8065003e0054b39888a806f01cc34a86b10d6600dc47082f928024bf418f40378d661ac436a88bb00e61a5428b85870afe160c01b88ed12c20be418c92ff108220fc3c0878b063e09442608571126909461cd825105721f8408685090df60f0c20287b50f320dca128c2b900ca018c61c830b06e609a41068daf0f2d00de45d858700e6145c36a839b0d2a019403184fd0d7e20fc424878b0fc2200c28483fd06e20be418f92ff0be6093c1288ac118724ccc1b980370f2e1c2c03b816501ce16e21b8c6950a2e1afc41f87e10a1221043c0839b11721d5434a80650bea17cc1b886fb0dc231323aac06700ca) (ReplayFast.packedGroup 6 0x116c314867f29cd178e22d85e28bf71a9c2fd4e3583aa073ca974dcb86fe595ca428dcb20c537461ac85672089372eb1095e69b93027c1534dc587ae15942364dbb86760cfc0ee954f02a136e61bf83ae9b6b08d42344dafa52e423a196c6930c2a42741964d7199a2108c78f4d638036477a196c2cd065a09726b0c23308d1354e254961e9aa312a4250923499ff076c77a42fb85f60c320f9c5ad03e5330e01780270042006c2934ca98d2e35c263dc9b323ee418a62bc56f0aee062a021c0432bc52d0626185d507d2179422d8b40989b40d426090569893131498e4c3980a604da4c2c5db2ba525fe61c897f130931163269234987306544c24c378926518a60bc0dd00ed2e1e0df80eb0e452e0e24c84128db316047e7905d2cda1b625bdd3e126ad2b065608193031e358a560cd53032a3a224c9c9931a69282600e807c93ab34ec6e081911b9d26fe6dc81911b91264e6e581911b75262e6998d291a6a124c10683bb0836432a4c2cd61031e35424bfc1931d0d234e11a88d2924b188c492496da68603624b3d3e702d6057c733496192c205ac0af8e5a92c3259c64f40d192c205ac068496782c233b24b0ccd302c2326a4acc26304be0cac84e4943822e04da49ac10b02f124ce250939e925f058463d4927843e45fa481c8f302a123fe2a4818a91f3125cae748f5861a4c1c3c248f3805a00641f848ed83be0552474c08b0112353a472c1591a5d0b7604582ab05160b72464c0fb2451231650481ef139d22ee07b81d1040d22e64df89a5049e282245bc21f058e09722dbc5b704c604740698156914f03dc10348a5893e0f4420a48a180160044853489d913a2e1c0f489d4913b07bc0f38a0e91330f2cb11488f892a192a445c05d00be0c7a443c2cf04c521f609893de88d321f4339846890fb2e0c35e487581ca451403b48718afe16ca436d2f920e5217e25084648f8f1f1c32886368f43175440788212342179a3aac0552b811c76351905b10591bbe141827b05251b1e0e7809101fe434235bc1a9031517de02d871c8b6f427413045b18126023c15088a48b57183c8ea44ff890a13ec9d843f381f6018c0f0918286e7024c16380d886e3122c1df840284a304240dd817883cb072c8ec41438c9e18e201bc073006e050c4a988bb0a620794095813106e6222a0f2cc95186e23820a1c0370b6d03460af8e42806f01cc01b88bb00d201940a180d106e20fcc7f9857d0dd61b9c27f825109fe0fcc45d81e50b5a052c03286671cfd13fe06680bf287d0dc645d851906e2052c0a1437181a2050c1898065069a399a068c14300e603440a5803707e615f43758365117615fc354810d05f20c743c6878f0f021f5c3d293bd06e2575483e88f886e314e449793230ae64df2126d30f252508261b2961883e3039403b40d18286052c18980d103e2019c0328063069a230c65082691c9107c60a5831300ca0054010834d049903460a182f900e615040a5850b006e034406692ff06ca50543754143828615f41f980cd01a2167403988bb192a23cc7e688410fae4ef42b888dc828701cc01b95d500e622ec0a181ef192a23520a1c143017e0334103807303e208242809115279d08260a180bf019a081c03981f100ca445471941f1806e575445d85190afe033405f806500c6007c00a82072b4204f40f281ef0ae2240a0f2c06900ca38dc2808ede828b1874a81414380e600dc45d80cd017e019428c81430b62501c740815f1dc6081c1d486ea82870fcc0398541192e22ec28c83191092200c84c8c950af221f2039c03700e6050c10481450d720334033801f06a24dfc1a641458a1622ec18c883f1f9e034406685a300ca05142d5814b1cd20dc44bf41458a16051445d80d1019a168c033801f03ca4dfc47a41e5863220fc7e7810d00d2019c03285850dba3e5c7a383651cf60ce4476861911b1051645d8319107e1a6c06880cd0b4601a4033806500b207940f8966f10da23d446a8c571db6217c7348f971e8e051415e849306da13fc73d810f234907c634d81f08b57019c2c286c70db910062ed8982841301cc0a189590d2e1b342859254828701cc45d814312a60fcc1048e3f003e005429c813c8413050c4a983f300e622ec2008131041224aa200c14312a601cc01b80670b56043448c84011bda161e30d94008803050c03986c912a5050e0a18073117601942fb814b021a161c1f98585080214e449f81310d9236aa2c3c5f70296034406685a311760194b3885871cd117de0a1807301a203342d18037117602fc2fb96711cba1adc2bc82008d6f01949f586b71ba2057c6da46b782b6059471c45f791760fccb3785ab8b561b2468145ab868a07920a1c0731176007c00a813d028659c4104c5391c7d050e039801f002a04f4092850b01a203342d1803711760fcc4c982090b0e23cc066806700ca007c2b8937f05fe259c487834302860d943d0458786260d32284c6a120b61b72104c06504124d1447942099326019c0328339067e0d9417b90710db907960338065286d01ce01b88bb00ca018c03981e50412142428c96008a131b2c4a9420980ca018c298960083cb01cc06880cd0b4622ec0348065041216ac2c385ab00e6034406685a3017e0194031850912fe5684100818d03c9142603280630a1116ae45088bb0b5614642fb45ab8412)) (q (ReplayFast.packedGroup 6 0x9643949398943f0a84145826d143d59ce0de81bf2ce334841998d3085c30aac14582e0acdf0ccc0ab954b8236552ab36c0fd1a4a03e40af8c64acbf057c9a256358a024d127f4c4871fd1415e0f086e520ae1692b11c017012a02f469b807d08a234e422094911a69588603180f901b1587e21084231a72170469d5619837e0abc40255f981160ad43d95173855a0acc69691731a55578e24e86e50b82168aae9d2bf090a573e24184891a6a34dc69f8607114956fe1348d2f065234a2956c3cf255955ee0e48d2f06523482aa2c11902a15246aa294911a59553e3348d3eaa8b48cc9655491a922539e0de81bb29ab3484a5ad3b31a4552464938061011a120c07588050f9a524407585af1a75524685a92ca924f0aa415582ad056234ac69489271a7d4b8620c8d330092105c03f5297818a128c69b8fed259538de9f680611a5a03b4136803900ee1c248628e371a520ab4106937f04a634fc18984a9094634f469b92e11967072c0e38cb31a4138de9f68d2d01da09b401c80770e1a1df438487af090243342f7946f1a7e12a42518d3d1a6e02341b885011a4238dc9d983331a4634c40e29296a8df34b413680ed05624bcc170828b1a55518e07b92bf18ca4fb41368039280551661d38d2ea68b055c6904ffb881a031403e4fd189224d1469e4275a84234a415680f700c246b47f68d3b1a660eec8c78ffb0102349c0198451041a099c69c848501da13fc7e887b10f6e348c3b290bb04a60c5c698827528970d5c6955421a43a34fc167860904be006c7fd521d8c824874690944b284234b2a25d2331a66124c90d91ad1a764ec43db90bb01ee46340408ff91a4e006ca2582c10c32097aa25cd29057617d410682591a5e0c5c1d68d31285b074c19b542181ee3fe407b8fed1a66486c2498063003a011c69394211a5246b40408d3b082e11449d88d390f62437407687650f9e12c471285a91a7a0754250962306e618849558d2aa843099c89d85f50f6e42ec9d7521d81ee508490e8d38a8430744a108d2d066e50a61d68d2ea84334fc249921b01ee3fb469983bb27da100c86e87cf095607448d680ed1a76427c2588e250b4e16a41038d3d283e57e2a0ac3bb1a65486ea0a921b1a41505607b84fb0a0234ec69e84530b8646c4a03c5790a7d500e0738076a80303b425853ed8842107c20c8c651a763fdc69951b5851646d29f5d0cb1a52085c076882721ba1fe42498061219a17bc97992e91a560b349758d310392348413091a5865234ba866d0cd106d1dae31182ab01164aac145876b0eca1e7c3bb871b234a0db417153e7aaf601f29c5c2b727154f9615f82f5050209042508dc4a7bf0c946974e6d811639b29e8cd2b27830d5c691538d84ce09ac6938c6521ab432c86a8d38a1970aec2fa849301da4dfc63290f5231e34ec69285af083e1f3c3e890dd0ff21014203864507720efc27b90caa6ff03b415d826b26af108461b53458916121469b8d39012a0fca9a1c6210c894cee156805f214e43ec858820b04221fe41448d2b0c8a0d5c310835313994cc6322862108cd4c760e681c51a7a15a469150bd8002002485e530fa00e34da95dc485261e209c86e8405077200441dd92bb1a654c3e0dc82b101da121432286490c421b54987840521ba1f3c25885a72c46462c0168d23038a070c6988d210666055a987c3b92c454aee15884851266588c2b486211a4648c40e281c31a4e34c469092bb1a5217d4133938ca5770ccc8c850cd877e0eec61d90cca197188469b96231a7901b624985f50422022c15d805f219610143d887b721ba42ec42b831300da46443d94cb3a552348a036c0e300da34946598105029d46460dc8154a27717d41dd8493081109d6107828b04e918169cc913b257517fe30285fe9f7310d481f4ec181b249dc8c892189c6738cc68584211f7138ce20c841d1a3136de2d68ec092ff25fc6db4cbd9da232f40b18e328bfb174c2fe4da582c605a40b58da4a60f2d9c09989d2936304ac09889b0a5ff511467852fda596385a712d2f91c4a11cc69c52f988ea4ade2378d36a52f0abc2fb45af890a16bc20f84b0a4f31254402413f809604fa916c05507e948a61898856a3f708cc53151df894e10528ecd2f325e20a928d2c2b7256d003e0078402a3430d840ec835aa30704c44f551458d1e18c41b0512d898649e42a75113a22607bc0f4899aa22729340f389a4810703e4041510381f2020287cc55b12654346099949120dd28461b28a1098fb04cc63e509b8982144426c4d5b88b651f24eacd5b13a9425629594d4a123023c04982a496f72deca345073851e0a346eb507184560a8282dc15b1bfd35560f3812b1b8515462628550998f07aca5a4c6f812602448fd49939aaa264a634c08f0126331c82d8c69051631ba82dc28d051e332282bc56f0b453ffe0498091071e55127e1c095012618f27d4c029002e0fc27bed0dd0809339642a91772735331e6368cc7052233927add44b061d3bd614090c31dd30a94770c0f3218d0bf617e812906193b6e07b919491df23bca164ed38ad23ff275fc69d21225582744c23313553a1e340830a9d07060ca684e7fa4b60a4a73dc281253d397609589e49cab2e5c09989dc9c9b174c9844e3f84321d5271cc13113dd38de0ab802b04c91c761b5871c8c531ad41a145e38bc6) (q (ReplayFast.packedGroup 6 0x22c47f44dc585a209d4692806301c603e41d396232c660e624c5c98b1a5219b49c68d2c93170eec249841b0bde101486e80610a16262c69680e504da349c9629121065234c445b91912bf234aa4c5c16b1a4a038c9e3400f801e07340e08d311a4a51640718336801f10849d8849300c20adc04580bb100a1c8c80a87090f72371487085f51a524bc4a048d27062600e403b898b1a42140400781e4a1c3022c15b84931b8a01849d890fb21761c8c3dc842101c61bdc2038d21131634a491481549b8b01849d887230f72108407185ef0dee101c690815102aa56fca028d2685bb10648704277856e09da110c2751a4a524469b84a1012a038c1108d2d01f2459c3348d290bea34fa110c5ef044243d469382671a52020403f80c32cf1088613a8d2529ce088449382d30bde09d469294911a6e12149d8806100c608ac16e88591a56371469f85f525e634a26e2c0c3094218cca788dc50dbe0894153828685bb128404a84852762018407180d9243a34a42fa8d3f20060b2c6988d2b073a0b7290ec0e306e60b3c6958d3f01160a2c56a485981160a2c858458d81f60202110d0f51a4d075e85d939281c7075c63280e3082e216469a80d501825a420ebc0e32d4234e442c8d3501aa10ac213969b1a75038eb508d3901c62164ae740e38b1a5a9469280e318ca487469881dd1a42075cb508d392762216469a82211a5206e406081611a7610fc8ca91031a4e346c696521dad4234e49d8858d01c631940eb96a51a4a0884694805f03720ae4a0a8d2103be3fa469e41d7ad4234e49d888591a6a088469480d5011a02240598d371a460f440eb81d903b634846988d3d001a13e4206843f1a75038eb528d2501c6022469181d72d29038e1108d2901c634fc90e80e31a7e5a8469c93b10b1a088469481b90e3209acb3d51e587924792b52d6a11a724ec42c682211a5206e413a81cf03a631946918d3101120ae438c826b01c6553c69653b181ce03ac9d8458d8bde216469a858d18ca110442c8d3501aa104a2c6c5ef10b234d4b508d3901aa1634207897307925a8e9658d368b1b163442c843d1a692166b508d39044234a402f81b910b234840ee81d703be07446988d231a7a349415c808901d65a8c63284211fd15a8eb5196a11a72216469081d71a4602240dc82211a52017c0e88d2501d6077469882b903be34f420b8fe890b32164692815f18ca5a9469d80c127712166b508d39090a08846948275039e07540e98c651a4634f469880e70a022162b52d6a11a7212141108d2909f605846928275039e074c6328d231a62039c42c56a1ad42319422896a381820202b50c0e32d3f199c69f569d81ca223ab4dd23d1a655a6621c8b82ad1f03a407293b19a4a09d463242218442034c9d88d2e84430884b478d20ad2f4f7c69847f78c1e097a110c2211a7e038c63242218fee030400d8ff904423194b4ac15f1a41088669281d3039e088410f8362ad2331cc03e568f84ea3494a0ac0c102c202042298d3aa1af03a4447c66d1a591fde069917e81c7038c2c6cd3b258a05ac0e88d2481c7038cb478d2481c7034c0af8d211a5e038c9d88d2881c70354b4a815f1a4234bc36496911a6a038c0dc805b03ba34c415e81d71a46022405d87f721f61fe43d990dd03be34f436b90d7111e18842c68417088e5054202458d9a7a348c0dc80d50a8a169c2b7858d0a96439469b5691887a3cde79b8544a1af17bc2fa90d71a695a3eb4a805b03a2073c0ea81d31a42348c69e8d312d1e34a4b4882bd0dae02240dc80d50e4621643cf85010c9234d42f790d6ad2b1254b498d3d03be4b129d8c32927615a4e2498489091e34d469c8d370872401ab47c15f1a4a0174b47969181ca039cb468d2c880f1404203568f83a634c415e81d51a7a1b5c24a81cf1a4602240dc80d301761c8c3cc879f0c9217bc13192f306265064695568d8cda34e2b45c00b1a5610242f792f2ad1322dc0458d2aad0f0c4c12e568581ce17dab41c15f1a495a062b292c31b8959fe7fc8c64ace716bc6924333890a0b0421083332ce600cc01c8d272cfb085c11f43338e121ebc20285ef25e6097c1318333198559ce21080e7090a018416094032766348c044898b0bde18242028d3f21ba4ec41998d31057a07143d953b184ba00ac0a9498b85824bc413195bf1a4d13fe07e919a841f09d469280eb07f2105c229844b1a7634cc4c585af008301041dd80eb090a01843e787d321ba13fc9d884051a4213dc2f78d3d25e6077c695808b041e0adc37a8723020a59cc0ab56798036097a90ec2ad2cf509d6b3e8d35243a34fcb3d921d1a7e46b469d82752843121490dc6671a7109d607b8fed1a665084694921d1a7e249c90d93b104ea1edc69090bb213e0c4cb3c567d888251c2b3cd679041a094c133967b8cd234b2b3cd18f1a4d4bae2f791b51a720b1c69582c11a5a0b3c69f805d05524bac3fc86492cef035c06986d50dae34f42d185c50b824fce69292b382c234ea8dac2c71a56022c1608d2d059e34fc02e82a901ae034c07684890e461c6c3cf87370c8a192431186d50dae34dc69e85a50a9215a469192b302f500360e4805d062e001c3d990cf21de003412c4007800e00249f9501d81da0aa416682c91a5234ac865938d1a4e1d4480e91b4aceb0aa416082c31a5234c410883172733) (ReplayFast.packedGroup 6 0x126469c93b1020a02cc24f8d37011a433c27c8d3b018a0064205807d18ca057c6978d250d9217242a25145805a451420651e9a3d201da906c26b03e247a60018252a28b02d421fcd21087e319421e92c4887f09d421f93f28e531ca49c950d581b2588407e9013ad06319239ec2c100565a1a317d0cf0bff0c4c13043638e7a1e6c3b4873921de084418b946b04a60b648de40b5805a0d8c69f85ff2b9e02d41b18d3f059e34a431782cb1a56006406182c51a5a18c4859831325c120f61038d248c6309acb3f462f816a0d8c69f82cf1a52017c08c8d23059634ac10882c51a5a5a3c31780d7011202cc082802d0ea643bc3b287370f6609e40bd848b0c4220f22ffc3631a7e047408d85fe86c702d43188d2d02320b0c15f811b06c520f62a4846d1a6d18c63188d291a5e0ca49704631816a030c00c863104d64e34632883d1a691ddeb4785f51a3643546934631805a18c424484931a7247a469a463180be5a3c31780b50232348c044811d023602cc01690fb0efa42ec3188d310eee319413a88611a491dde31781191a46022405980b501ae00b407187771a6a17d4906907e8eef105420685ef082e1c62318c0d7059234ac10883c10c6118be05a80d701860464691811d023602cc016801f004a02bc0e381bb038a34f46928d31200609d496c82cd1a7e31946968d2904d618bc69a8c3726fe105cb0f95151a7102d608e811b005a58cc05a86319a6a18be80884148c2334dc05cc5ef114902d605c8d3f0c62009400f80e32c66036406d94d51a6202d469481191a4602cc2fa84930c2234940dd90128c23036c13a92bf066b4fb461b8c648173046408e811b0c2202e48a28692817318bcb1980e30232046ca6a8d310c22563469b8631004a007c06c80db1a4602cc082833507320e6c8248d2d05ca1ddc39b939b0171563631983608c2318bcb1994d51a62047408d802d2ad617bc3088d352b1a119c69b558d8c62009400f80e32c66036406d94d51a6202d469481191a4602cc24590130376349413a92bf27da1bc46325013811241fc18991748c5f009400f80e32c66036406d94d51a6202d4694805f0232348c044811d023602cc082802d0dc21b943498d3d038e18bc69b848d2cf118c6012801f2c66535469880b51a52047408d802d0c6234d48098441087a319469d826b1a5a4b640b58d248c63009400f80e32c66036406d94d51a6202d4694805f0232348c04480b3020a00b43188d3f0bea4e342498d2d2c424b640808c651a4a34e40dd8d2f017643ec37e8327074e1cec3fc8d3724de05ec36a85490c9618842364631816a34a4b1994d51a62047408d85ff2b1a34ac31886650cd2199c3198d2d1a7234dc1358c6504ea52446924631823604742ff802d00561b8431885e0ab1b046408d958c8c5f18bc233567981761cec9cd566d894234dab19d63321af4ec469c90d72d3a319286bd3b11a7209d486b8d24ac67535469896331a5e0c9c8c85633890202d4694805f0232348c04480b3017643ec39d87f92c6634fcb36849f094234d42fa9343048159b608c8d23011202cc24080b51a52017c05d873b2c6634fc3d990dd018a041400c8d37273634f4252849b1a6a34e42fa83bf22ba1014632841700f958ce08284a9094645cc69e55cfa3be34d2adfc01f004a038c06d93b101b2127469c54e786ca4ed2a6ac11906ca469608d835c816b469405a52e181c605528bfc02b04bd02d6015825c816702cc154802b016a09728b9d39b1a6d02d605980b51a7e0af4b4b502f88424b8463240b581660aa4015917e81670aa400f80250056038c69482ad056634b469580b3016a45b414340b59a520ae469880b3057634fc05a80b9a0ae34f205acd29056634ac15d8d3f0c6634dc31082b91a620d5c69182ad1a5a038c01282a901665884632801f25b234948b98d39017204142a5939b0e7e1f0c22e83bf259634d491e816b1a7502ce69482bb1a7e128c69b84a71a6a0efc2548d3d003e45cc69c82b31a560ab469682b91a6202e405a80b3020a00b400c80252bda0d5c691854b27361ce439f87c308ba11bc3108d33205e349c10686f5007248cc6325173857634fc071849d22e518c637086310d2552d637386870c6d519e0e69191064e34c2a2cc1cb038e5352266c0690a16121c07192f9258a02541e8849f1fce152420a945902aa180400c84cd2791516602d85a92762038c59c84f92853054469053c7805e229420893c71a6d50560e08fe8a78f10d496553998c4634aa8f4c43b23d14bc615d85010bea4e62914cd290c124bca90ec489057a1eca870cd311efb072469081c529692e1e0718150866317d420241f184d607c2020cd35082e0cc42f785f51a52114c9788d3b1a4e01047e943319a6a0eec2428417080a43743e78fd280af34cc69a83bb090a018404a84172762038c25086691a7e4384692805700c603e4b10916722de0b0c6948d2b1a6217d40df8f7d2bf1015e04a84a10cd234fc8708d251a6a34cc20b80e318ca0ccc2f785f51a524bc416091672156015c979940904be00ac017966d2d020cc4690433387761214030840502be1ee46978d21066623b49d98d29064e348c15d8d3101122e1a870c4ab01c609d407e84550b8650a41035015894e038c1629621002e519a110d3b100be09d46928453216a34cc11084191a7a)))) (q (q (ReplayFast.packedGroup 6 0xe644d9834e8a07102c69a80b51a42041415f82c31a5634c418b872903c910fe0bb8d2d016a34840e5840b1a6a14040878d230166041407182c52b7e0624867843f062e349469883ab01fa05fc0ff4189821e348c0168188887f05dc69682c52b7e02d469081cb081634d428080b3020a433c0af88e506260c5c6328dc51a6105de05a8d21003205dc63282751a4a101e0b090291a750d8e2fa938d024505deb4780b51a42072c2058d350a02043c69180b3005a09ac09185f51a7e05dc0c4c08b011a34ac69b84a30c6606242364177816a348405981cb1a5e102c69a8501020a433c0af92c506260c5c6928d3107524522091d24511421022087c40b1a6a02d4690805d016602240e1843f1a52163c69683632d1e17bc0878d3d0a02124439187b9080e102420b80110776429c699826b2b963192087c10f1a7e102c69a9421021e34fc0bb8d310dca00942c78d2d0246007c071968f0a06036405a8d210386022402e80b3020a1c6c39b817b0a924662325d0f518c905de2c78d2d087e34a405a8d21062e05da2c7c10f1a7e02d4690801f004a038c16295bf21aa140e0878d3f016a34840e18089081634d402e80b30902128c254849d0e4634dc69e8d390f72140a1b1c10f1a7e02d469081c30112102c69a805d016634b4b47864b0e461ee41b184a30952127469b8d3d1a72140e1df8501205e100a1b1c175005a006400f80250a06102c69a80b51a42038c0878d3f1a5a048c1b1843f1a520c5c69890571a7a1404012801f01b25a3c0e180b30112017432587230ff61c6c39b8105005a1c6436a858f0a92152c69b863308d91c66a78863322e5192e05a8d21087e34a41b183171a6234b4091810f1a7e05d42058d35005a006400f802501c61204248848b01b234f469b93a10c66140eaf6836086c734b4091840b1a6a02d4690801f004a038c0bb8d310a0612042428fd106c60362281cd2d02ee34c4b47810f1a7e02d469081c30112102c69a80b3020a433c2808d3d0952415a0bbc1232d1e05dc2058d35016a348400f802501c6120424280d9078334e407d8363a57e404a091d68f021e34fc21f8d29016a34840e1840b1a6a02cc082802d01c6035c16882cb1a6234ac18b83630e3205ec248848b0a9234f469b846d0cc21692087c43f1a5202d469081c30112102c69a80b30bea124c08783c11a5a5a3c3bb812318ca0c5ca358d308783043c06b840b1a6a10fc69485f5016a34840e1810501c60afc1618d2b1a620844b3a831725e213ec42b81231a7a34ec3a993b10e6e34e4745817a821f102c69a843f1a5217d405a8d21020a007c01280e3021e036c9d880d91a72126c24b8d3d19ca34da087c40b1a6a124c21f8d290bea02d469081c30112017405990fb0e4642ec3dc8123021e34b49c683c10022052c204410f816a348421f8d29024634bc18b8d31081634d424981c30166022402e90fb0ff2043c2fa80e31bf5048e2058d35092602d469081c30166022402e87230f7243ec85d843f1a5217d483f8259271a00441068d2d080a349c20b807523763192087c40b1a6a124c21f8d290bea02d40ba8d210386022402e80b3020a30ec1898303024612fc2ff90fb0e46433c83f90bb0f72140c9c682590022083408784050eba01d413845ff881634d405a8d21020a007c01280e301b64ec406c8d390936125c69e90171a6d10fe015843f0bfe5a3c8498d2c8bff10fc325802b10760b1c16682c11a5634c469685ff0e3120ee21f917e8e43126c2e0859c8c97102c69a80b51a42007c01280e30902124c2428d3f1a720b3c87b80d901f6404a21fc02b087e0b349ef825c887f435c2f78d310c06182421f840b1a6a34fc24980b502ea57bc69081c3011201740598105005a006400f80250056038c87d8723219e1e6c3dc850109f634f469d864b0e4234b48c2910d1f7a34e418193c9067a31947d586c922ba150c69b844700ad1c862f78d310c1234fc301843f081634d42498177881634d405a8d210112070c08280b3219e13ec69d85011a7a017487d879b0e361cdc7bb836f02ee34941cd818d235d1c662058d35016a348404481c3020a02cc86784fb1a76140469e805d21f61e6c38d8737240246f40c68f77073646bc692464b83860b1c8da8d2b1a7259dca0c443f881634d469f8493016a34840e1808900ba02cc082802d0056038c189873d1a5a5a3c12e88b70e3643ec06b8d2b0e6e1fe40bd8549258611b469b86232736192c9118d3c8817102c05a8d21028e02d4690840b27e634a469783171a623fec63291eb087e17bc189805d016600b400c801f004a038ca3587191a5a20ec1d38d3907324ec436a86b12bda180430386931a7e048469180890e411c667fd8c6523d610fc2f780b3005a5a3c13593c1094e103420b90bd0e314f06059968f23d610fc2f78ffb18ca09ac7368d2b016a348420583171a6234fc99d8089278151ae16182c91a5a34acb47826b1cd94fce307843e9ff7110401680191ff54b86062840ca3d710fc8f58d39259312243038d3ea3d700b424091eaa3ef34c495a8d2aa28b02d4690801f004a038c8fb81011a62459c18b8d28887f02d4016843f0821102e05a8d210166041401691450902129424f84991a7a34dc69c81cb011a4ec486784f91a76102c20884332591102e8a284a51a7a02d469084810396) (q (ReplayFast.packedGroup 6 0x59c20ebd3c70fed06062528181082906269d882cd058e0b3c6988d2b1a7e0724045921c83030f241e896a282ef03f4692814d9a5e048e194969482430ab400380e30e1643bc90692c50626055a087c26b055a5a3c02d85ef217a4b2440240b59a760ac4b478423016634a49c68c3681674f6c19492c4815f0b3c304937880df0f247dc400d800e2e1a005c3211a5d001e016840b1a6a043c69180070902124424581771a79001e05a8d21003e009407180071a7a02bc0068d3f095203641e0800b02463492005c14d015e003469f8189000e34f4005806f024234a42058d35016a348402e80b3003e009413a8d5327da319469691dd03021edc3dc90bb0e1e051c9064181881634d49f6800d1a7e001c69e806f0952043c691802d06e205de0bb8d36829b003469f81211a52001c69e801f004a048c69282751aa631941358d2c824702d4690801902be101c632400d816a348400c814d1a5a0034692815f20563192006c123015e001c69e801f021e348c0a68d2d234634e403780b51a420484694800b0166102c69a85f5001a34c4012827525ae0eac9f68c650942571497182691a6e1edc69387f905324e643224123815e001c69e801f021e348c0a68d2d234634e42058d35024234a42fa800b00de02d469080b3024606f46928275066905362058d35024234a42fa80071a7a02bc005806f016a3484059801f004a4e3409181bd1a4a09d491b8c6526fe34e2057c06f024234a42058d35016a34840598181015e090c69f85f5001a34c416182c91a5a34ac9c6901d0ea234e43ad87b925ca44ec69b859f1a6502be06b806f024234a40038d3d081634d405a8d21020a02bc9d8968f1a7234b48a282c5057e053469f8d2b0e5617d40eb424380de048469480b51a4202cc08282d1059634c469581c9062e45ea0c0c06f024234a40038d3d021e348c05a8d21016604142b48d37011a06041218d3f05a234c40e49162848706040878d23000e34f42b48d370a9201bc0908d29081634d405a8d21016617d400692e71a62188c1648d2a8303035c03780071a7a02d46908105015e4ec4b478d391a5a451416282bf029a34fc69587250f82140a037c1211a52001c69e840b1a6a02d469080e309f634ec03793b12d1e002c69c8d2d01ae17048a282c5057e167469f8d2b0bea4e4ca2a850280df102c69a80b51a4213ec69d81211a52001c69e810f1a46007c012806f037a07246928d3104ea170c21f8c651a7e060491b8d3926fe34b496b83ab274506062e180c301ae46ac7fe838703025202037c0b51a42052c1248d31081634d405a8d2109f634ec0908d29000e34f402e80b3003e009407182431a7e0624af1843f20061c6c12c8d390cd20ffc081806f044109262058d35016a348427d8d3b024234a402e80b3062e090c69f81890f661c6c38590ef04b20ff41ff806f26ee47a43258d2680df048469480b51a420174082801904921bcc037902918c9096605a8d21016601743d990ef21ba0484694840b1a6a41fc12c8011041a101469380750c95090e12181211a52001c69e810f1a46102c69a80b51a420174059801f0bea0dd43d9907f21ba43bc9c682591a5a004410691a3080a349c69c8421231a31921bac40b1a6a048469485f50c82001c69e810f1a4600b400f802501c6022c04684791a5634dc250856908da03648cc863529c5090e0908d29000e34f40878d23081634d401680e301ae090c045808d1a5634dc165856908da34fc2d286350bea538c23c4243848634b406181211a5202d4690805d016600643d990ef06ea34fc1658d2b0c6242ca1bac40b1a6a02cc2fa938d04ad090e0908d29081634d405a8d2100ba02cc16282bf1a7e34ac2fa808b04864e4a090c12106ea0b04696968f016a34841668d3103924baa1bac0071a7a04841638d2b059e34fc04580b3058234b4b4780b51a4201741668d3103921c8c3e1850321f61e6c06b81050056038c2048d25073a18bc0e485a50daa052c1ba4503821e348c2058d350a9215a442d8d36881304841638d2b011602cc1608d2d2d1e02d4690805d059a34c40e487230f860b3c69f80d7000e34f40878d23081634d428184fb1a76170c2048ffd1a6e152442d450382420b04696968f016a34841668d3103920b1c695808b01660414015862e8243043c6918121005a006400f80250056097412f8603279110fe25486e5235510262508ed283cb12840bbc56908c9002e00f802501c6036c9d880d9093634e2003c02b000e34a400582cd2d0e001c694800b059a02d469081cb081634d4280810f1a4602cc0828177219e022ca25417780560792005c0071a5200ac698817700165a3c69682c103cb17fc2f7825e801734c421f840b1a6a041405a8d2102ee079439687b90e4e001c69481cb0a02043c691811f00ba02cc01590cf2bf2002c6958409058e17bc0c482651a7e0cf435986d712b510fe2058d35020a02d4690817703ca1cb43dc8727000e34a40e5850100ba02cc21f90cf2bf25a2a21fc10f1a460484b478d2d058225642f785fe82ef001c694873d1a5a5a3c18980b51a42072c015826125d60972003c0b51a42001c18b858f1a61001e0bb8d2d081634d421f8d3f0bea140c05a8d210396140405981050bfe001c867458f82ee34b42058d35087e34fc2fa85030afa038c1898d2f074e) (ReplayFast.packedGroup 6 0x1a4c0e487b321ba101442a84170846107469e8d3b1a66587c364943c8247003c69c806701c6126406c80290c1e10ec90f406d801e34e403380e308ae01b469e849b06e6036469586671a7e188c333863b118101b60078d3900160104632800701c6048c21186671a7634fc03682b12d1e0104632805b24861dd400380e303ae34940a6965e83af0ac487490e68247122c046800f1a72002cb47804118ca199c69f82b104921bdc2fb85ef00724ba4693406d8486072c9a2400f8016010463280e300da34d4242800f0bde182430686031a7e0ac4057800504da349c69793eb2242510419486490c8a34c41908d210c421b5c34981c91a7a1bf469b84a10aca2cd2002d68f008231941ba8033000a00e441b8d270f6e085c3be9181047902be0208c650e121ebc866400f80da34d400582d30082319407192e91a4e00e413683750e1a1df4a37825f043e4de2005cd2d0016223c69c800f1a520b04036c60f03ad003e4478d391a5a002c03480e3015e003c24484831a7e34dc162809501b1003e696954f1a5a08840078d2b0566223c69c93b10082319402d812301161ecc8779393062602bc0058069000e038c0368d37012a036416182bf1a6101b66968221001e34ac159888f1a724ec40208c6500b601b4091c0af001e34ac1088d2f1a5a002c034822101c602dc87082c3074e036433482f5012a34fc1448d370c464e2a057c00f1a560acc0208c651a5e223c69c93b11a5a002c110805b0902129424f84a71a7a34dc69f806d28ce072c690406d8c46022c990400f808231940078d2f04d2349c4478d39276234b4005806900b6038c8b7812323a6129424f84a7075a0e9c6998d3d1a6e34fc6928d31084e023415d81bf1fd1003e4478d39276234b400580690442038c697806d22de003c24084a5093e129c6938d3d1a6e34fc106808d275e0aec85d8277214d01b6697888f1a724ec4696800b00d208840208c6500b6038c695808b05661d4487790bb015e01b406c8481094a43ec69e8277a8ce4e5c690406d9a56025445f806d1a6d02be695808b27620104632805b058a0b0c69f8d3121c24872036c6010c0e18fc69f86231181003e4478d391a5a002c03480e322de474c24f96a2801719b40058d35008231940718d39001e34dc0368d2b0126459c69486691a7e4b2c15d843f23a609a4693406d9a6a08840208c651a72003c69b915d0f6e42ec05782771a520acc9c9806d0dfa0cce18991911a4109de05782730016038c03382c1253e25b2057c273001e34dc69a804118ca34e4210800b01c609dc69490ab05824de405791670c7e18644928d3e84ef08840208c6522ba1ec43b2821105661bf43348d3f21c209dc161913c857f0c5c9a2406d890a010463293b100b634bc1d38d3121c20c5cafc90ef2725003e00580e3012a459c6948d391a6a010463286691a7e0aec21f82691a4e003c1778ca52091003e3348d3f1a72010463282bb087e09a469381231a56003c69e84210442038c87c8d33077601b496285bb066620f2091c2bf27ad002e69a8221008231942408123081619a43368d3f1a72101c69490ab23b210243068619099a34dc2508d3d001e34ac9f2800b0d2513360208c6508424ec4071915d21ba1f3c258846f0b4e34cc1f684eb0af234ec1029672880f0a24240804118ca0aec21f82691a4e0a64695800f0422101a21fc04118ca4ec49ab440b85de048a204c8b7215a0a92091c2210cd234fc0208c650cda34e4ae2800701c610246948d2f075a3494091965e88130104632842109020aec69783ad074e349469881bf0dfa34dc2508d3d1fa61b5c8b087d0880f4e2c69e86232cd90dd6210940284430884b464335acbe349213ac42b0b52482ca0142218cd234fc1108d290bea34d42f7827512e634dc23790a51a6509d621d84351a6617bc45292f91a71096621a8d33087a34ec0208c6528b21332110c5ef01c60b049bc822123b25712110d40925e64a7a02bd09d04bd010602b8d3f008234d4220903f003a01fa020c0571a7e0104696892721e634e49d882751a4a003469081bd00ba12140b08d3b08a6572c87a8d331a4e106412c87b321ba0cd41e08d2904ce088212cc08b116234ac133922880af010469682751a4a00346908057256634d48798d3906ea34a49c6825880af110498790f31a72572c965404184ea3494b118057008234fa02bd0f31a7209d469280e3202a101c69a94911a6d010688192331a6643cc69c82751a4a110469a8041292234f402b8d36880f128c162962087ff44dc69e43c1890a10648e6437588a609d469294911a6e12147de808100fe0cd469680c3018a006c00e87b70562097c3fc85ef2661096669a82591a52432c2fa8d27275e43bc3bc946d07364454697425988a609643bc90dd066b121404090b500fe030c699801b08320eec12f85ef0809096613a8d2528da21841cd8d311a5e0c948a4420f9a6a031469483351a4e096469f937f18ca083c0404335855a01849d88481018a001c07190cb1a7e128c2548d371a7a02341df902f28b243ec40287b321761c2486e84032c6a13dc1898d3b23d248bc6324259855a0b4c2518d37095234f4817808d2762120406b80e3252e319401c8e370bee0704692421f9a7e12a469e80612762120410b821f1a4e34ac1558859049332cc121c1cb039a))) (q (ReplayFast.packedGroup 6 0x14694800b00823194071800d1a4207240e581bd1a6234f469292b51a56051c962901f0b8645f2008c0af1a7200cc0078d350016001469482ad00823194135968f002234cc01d84270bee42f40468610802300cc0078d350016001469482ad00823194135968f00b60f2400887b3011a34dc05b85ef217a105c80340b7801e34d40468d37093e4752008c00f1a6a02dc20680b70066003c69a804118ca002c0028d2904d65a3c253849f1a7e34dc04684110bde004499d8d30816f0104632800b000a34a413580af1a721c2c0598d33001e34d420b8433024102ce01d8427280502be33380b3001e34d408780af1a6e34fc0078d350932038c03480b3024602dc95a8d2b0c460014694803300160ab40208c6504d64e243a84123815e34dc046800f1a6a126401980690016001469482ad00823194135968f01c6048c736801123ed048e0078d350166043e2f78b82802300cc00580051a520ab40208c6504d65a3c00380e3002241fa05bcd310932038c0e681bf1a7a34948f885c50f22168a059c00f044102be0078d350876401a019c04118ca0034962800f1a6a01a407196931a7e00cc69e8487091a34e469b843921a6195c4b94033ad2634fc0078d3528b634cc0198d39087201de30392d080670104632803b016e003c69a800b000a34a41358483084e500c69b8709021e2292007c00701c6003c05b8076801f001c071812306264d140598123001e34c40208c6500160014694826b055a00cc69c80af2d1e1bc407181cb037a34f46928d2f2c3e50fa0a3c313000e038c0a39344824702cc0198d3900823194005968f000a34a4156826b015e199c69f86f1083a34cc12b875b0f3e02d486d8d37268623e205ac00701c60524a1440b3800e038c03bc15100ed02be2fa969e80ef00cc69c969f00ee17bc0208c65001600146948d21006634e4156826b2d1e038c61b849306c6108c0868e6d0a0234ec6958d3d0b82126c2d192b50f2101de690800b000a34a4156804118ca09acb4780771a7e17d4249836308f2052c83f4077a43600ce1fc800b000a34a4156804118ca09acb4780e326fe083c21084851a7e00cc6958093059603640328d2100ee21ac036c05b0f6617dc8ee90ef0006052c1294033800a34a40208c65001609ac9bf8d3f07f2083c00380331a620b4403680771a42484c0488d23038e0ffa03bc00701c6070c0e581bd1a4634f469281a70aba062a036c0051a520844045848500823194210800b055a09acb47805b000e038c3d991dd21de094c0a59428806700146948211011612140208c6500160ab4135968f00b6001c0718f7d0f6643bc1298011862e50a2007c1c906650016005968f0082319402d800f05520b3c16382cd1a7e34ac698808b002234e424480331a6a10840eb8d27042e4fac00285ef0c92191436b86231a7a34dc95792bb05ba34ca002c04118ca002cb47800f058e34ac0088d39006634d421081d71a4e001469780b30d92187a019c005002234e400780d70b56183c6998973256d001600782cf1a7e002c0088d39058e34ac04582cd1a620aa4b47804118ca105c0eb8d2700da001403b8d34800b105c244968f0082319400285ef27b6048c10b8033047d0016057800480db002c00782a9058e34ac0088d39011601dc69a821f00d901de3078259030234f2036cd33008231940058d2f2d1e003c1678d3f058e34ac166841703ae349c0088d390912035c02d83f90776115403693db029a0ca41958d251a42062486e84030a0234f437491aa80db0104632805b000e038c2f7883702a243740c48d208023003c1638d2b059e34fc005968f00823194036841703ae349c0088d2f087611342228d351a7634cc4c580b480230aa41678d3f058e34ac1668d3100ee035cb47804118ca001c071824300221dd443082e51a5e34941cd90e7233e4b12008c08b2d1e0104632805b01c61d8c3d587bf100a586432381cd038a349436a8d3d1a4617142d0827923161524008885d1a6d090e1678d3f0926088621d8d3480ef0104632968f082e022c02d80070c42188c69b88f91a6600ec03b87090e1a1df44308d2f1a4a467c69081c9100a124ca958d3483af00e413680770e1a1df4170406d80da456469a406d801e0b1c695808b059a34c41678d3f0552002cb47804118ca016c249806d03ae34dc47c83cb0b3e18841f8931d00aa43ec69387692555075e00782c71a560b3c69f806d09260b34698800b2d1e0104632805b03ae1dac693421f808231941368d2703af085c957406d80823194699841d00da003c1638d2b00160b4c0eb93db143e349a0ebc04118ca34cc20e803b00da003c1678d3f09260b1c695808b059a34c4154800b029a34940eb826d1a4e34bc05a86c90b9a15120ebd68f00823194091d57b0bed01b600782cf1a7e124c1638d2b01160b3469882a900165a3c0208c650bde180c12d81231a6e075c699803b07761074036917883af261447c41239a7e34ac04582d30082319422b8623077e18fc0368a61083a34cc9578d2705420a2c515406d8bde124cb47804118ca016c00380e304da349c9578d33083a101486e81510f660724690400f80ce002cb47804118ca016c071800f1a72434c69b808d024634d4036848b077e09b43338d271a5e34fc974912128820ca4190832b056217bc3018d311a42) (q (ReplayFast.packedGroup 6 0x1aa45a64771aafa3082342c1cd0d09046618181188b5f03ac2d746a18d4255e23b5c1d524210cae031832a8ec703e49f3475b85de0a7a3a9c035182d09460c782508ea31b5495342ad83460ab239ec08711d117661c885d88e5b1b44a30472b89423d7a394c48915a91c9635090408e3314c4af8470d8ade5652384c15d2b3d167e2cf92fa8def1494b2446f397422ed42c28bac8ad303c491d41218ad20482378c05121011ade1e583f08d0b0af489f46638d124f4a059c0b31c66108c20f841b1a1102ce05986630852109468846639f5e10ac68240b381663ec232bd4391f25192e16682628c930fa42918dae8c7f1114153463183d63452216c7bd085918062c286008c5f1954a0f46298d324952311d03b063118462cb92188c1b0bbc22295a48c0307ac5bd45ff83de14942d945f98d66562417f838f29b117de2e9900d26cd179e2e985f8816702cc7df45ab8266066a2d2c0990ee20a5a2cfc5330a3e14ac5c9458fa99659245cb851d179115ae0a582a884530a14114456580a613bc819813c8a071e2494444d7867a0cfc166805689ab3aec724815f19b113361bf83f987f2575224cc6a706351236119848390721b4c40787890905122e11a880b0f02120e74385e682e3017402d8170889b190c26a4445847644d411f443fa37218f221dc51f1231102e0958131138d10262e986a50d09101e3048886880b1ac42c986630dcd0ffe34c90e287f30ec41d78d530dd10f6668484711a0d0f066a48e6e877f025c1468f5c86e70f4c206422787d2089a1b1c12b23050cee07880a8866b135c35f43338c9e507a195c0f726c50ca624b846485cb0ae4134968485c320cc33c85e485bb0fa4aa442c7a32e55ac1ad42bf8226062a159c04b22c90ab608981cf03150aa6095816d2cb24c8a13cc3d3082109de251939e84b755f4616420b8466082c188425984b2096c65d82691d71096e1368267197109667558cb704d63aa212bd0530bcd094e2cd824983c21e42121c281054908861ec846a843f0dfcb2b4119a9a24a7c1bc811925e60d0a10bc64d0801084632991f4841f079c8a741bdab5e06f434d869d164e1a54106c38f0dd1082e99485e883e308cc54441bd837a56ba0ebcf350c5106f634d86990caa2fca0c4c02d003a04da0c0c1310256279a0a6cfc1029a14ac2988bc882ef15fc977414d9f822ffc7e08525179d051e7328e0702b633da091cbf30b0a303a090c1db2c55043eb00810f1b5605a4650410f82c6057464341038d121a4419e40e3aa1218e205bc2ef075d02d668e8d1f0dae3402059ce33084e344a057c6af00e34ecc19e406d92ce32f2020d00b2b0500ee05381b680671304a93401183c2168a007c2810c79003634786870675002624381cd1009001e09d93f4800b044c35b400383b25772000c00d1a42010463296830002001407e89271a59000600280012ba600346908041202500060018d2900020034690804118ca057c6978d25064a472a001c0031a4e083400480070e1243141298001000a036c0208c6500b6051c0088804800f000c693804118ca00e4004800d1a42001406292c502be349495f80b306ea003c6994003801200346908005017e0104632800702be349495f80330e1202cc69980030eb643bc85d87b90076022c0468d2b1c7e34da01dc04118ca00140068d2102be349495f80b31a664b1406d805b0f664e5c05a8d3d28b634d421091db06e9000e0048005001a34840208c6502be349495f80330e1202cc69980550006000469783a9258a39e41294003808231940598d33000a02fc05e80070416000c0188375079234d2019c001008231940068d210012001406d805b218a00444028147038642cc9e84009801a3484002804118ca09ac0044011811602249e8400fa47a34d2000c00d1a4200140208c650002002669680fd2d050006000804118ca0024136826b015e349c10b8d288013001406d804118ca016c0068d211a62072400487b321de20143848001018a00ec69980111a520c5c83f920d00da17bc0388375001d0046000800d1a4234c40e4804118ca016c00280db00122014384803b1a66030c00380e32cbe3494a2080331a4d00260008d31001a348400280c3017e001c045808d001234ac69b80111a4e08643aa8d33015e00ec38490c5016e510469440b7862e094a057c00501860104632826b04ba34a201dc0050082319400380e301664afc19a4011800200346908d310082319413680111a520c5c4544011ad1200066988001002234a2019c005018a00ea008c0110112348c0468d37011634ac00280c525e634bc30186b506421a4c2b5957e80230c4c0068d210392001406d80c30082319402d88050f661c2486e806d002200cc6968d33016609b469393a525d234d42f783c080db001406d804118ca016c69c92bf020234947bb8d2c8067003469081c90082319402d800501b6201438480c5017e02f400384ab002234b40818d2f06420cac0198d270077518c2d58d348067085c9564011800a01040bb8c64801f475469a4001862600346908d310392001406d80c500823194962815f1a4a4afc07e8d2d04d6003c699923d1a6a10840368001001248540f8400f807602cc21385f70e12002486282528017145c2918b5c800b003c69a8011000a1294a2c8d3c800b00440078d3500d2) (ReplayFast.packedGroup 6 0x16405f806900ca018c00f8015027a00dc9fb810f026207ec8d883c2835f4ffc49588dd00b2019c032801f002a052c729941300e6019c03280630296504464e407383f604da02cc073222a4f0c02c40cdacce37f202cc0590be6018c0668cd3087621cc67640cd819a17cc135887310dd033602c85f3019a019c7e28eed066e10ec79c40598be6033439a93c3066e0164437826b04da503202cc7350be603349e1833700ce01940318059193e051664e82671935016639a85f3019a4f0c41e8337017e07fc0d781a3031a00dc0a2806900ce018c02c84f519ae33746568c6b281a0b6c16b8089038600f43888805090a1bf42e28eea89eb1cd42f980cd278620f419b80bf03fe068c0c684f500e601a403188af04ce33ac65784fb0c0a0c4c127834f0c36252a457c7350be603349e1883d066e01cc05f81ff034600dc27a814500d2018c6678cc9195613ec16d82d70112070c085861d069e0c4c8678491090a33542e28cd0907b17cc066806500c6504c4578337107a099ca0d48af82d2058c1348da6907b019403194168e6b01940318021115e48e441e8734915f21cc2f9806700ca018c12cc25912c205ac0b080d104ce3272439c03709ea19b42ba934089eb00dc2bb84f490df17cc033886f02c63bfc1348f3890df019c0328e3d105f09a472347f78a92119237ec06900ce018c671849119b917ce2f986fd11851cd603280631b4a32640ae8c7e8dfb1874a8544f5828a033405f806500c6007c00a84f48df70be492645f3a23a01ca27ac1ff110604dc09587f72b4110ee033806304da099c67042e58da220ca067c3e9270d01ce067806900ca018c00f801500e6134409e810f27ea340c2e182e512a604c41e1cdab1c06140470542e580ca018c00a801f09a204f4087850b297d01ce21d8417028a0334034806700ca018c00f8015078601cc09e886f021e4fd428581e321ce051c4958fcd1082212c3c087a907420d9419c88dd264650ec0a58369025e398c6508e49090a0b92039c3c300e610ec0a280cd017e019403184f500da043c0ff8125035e068c0c685f30d3a345a2f9c06500c6043c0928967192a34ac470851f1cce364c75191252a261cd401e43c380e610ec067893b078613d629a80368787033c4a98c97019a02fc032806300da07fc08781a3035e049406788730876105c0a2806900ce008c00a802105f24c8c354814b0efe311c7318ca11c92399c6a3878b09ea13dc06e803520d61bec734836505720da41e185f30ed632ec7328e6b06be121437e87b5047e0b9478340738876033c06680bf00ca018c417893b00e601b408781b103fd20be21d814500ca018c41788af00da01ce29a8072915f033405f8575040d20be033806500c6007c00a813d127e043c9fa86970a16078c35f9273109623743d49267067110ee21d80cf2a0a4fdc092810d00ce0194031806d09aa4f3c28589190d364ccc17c88d9067255bc64a8365124224a42fa882e8877033ca82810d028a078c45788d908763eb442587a928760e9411582d31a6522be032806706720d9408690271231198e2779476819f019c03280cf0cc625e4a5d4701921e3c12067c145019e033430e890907321c0430b88af06d6541a457c10d00ce248494e88ae8e0318743804d358d5a1b2a699c06700c6557a484c0371fe6033405f853727e24fdc2bb81fe915714ec01b484799d236c46764145aa06051430c8908828b05140348067108e4f0c45589139e0a3b9c487c5f51e1d22ae11988aa91ab12dc3374847921e01940a2806712260d9419c88d50c821a64455824f298e174c42349138c8234cc46a8c95121e213c4894d33828a22ac127866927864f2a487d5030c3a243a698c26d19c105160a283509a5f131c7e54d2d86b21a4a266c37f2be61332695c69b0d3a2382694d2f32865349e77b86c91dfd349647691752909348e9c3830d0cfa1a0ca614d21825a426a68fc38f24b134569b589370c493446688819303223732688c001031e35a24fac9ff13ea1624507409181225252684cd091b2203b46c24d0981be03847b5428b851635b2683c3c9086e4b82672c087011a355a3bcc69b0ef132ee030849321bd0f066a483c11976352a65ec0472cf932ee23a8e7c996714442918a76994b12242584c65801e128c4c14c3b809a08fa60bc4bb0cdd303e82d8cee97930a041514b87826632323dac4a30f692cd6049945e95fb02248a64ad58b0215fc5d54a1f86fe0d6a4f8c6cd1129271e55d8a9d0ad626ba4c5c98b0a2614ac597498b9632147c591496da0e60002493c6e91aa61baa492d5570a322eea47cd387061923a6940948a84af0b64118825691cb0fa4aa194cc9183555c5d4852f17fd22fe6a8859c9163031406a81fe9153174c9b348a186e61852447c64f0dcd21ae1198afc90bb193c4d9485b8a5e56aa42cc09720e108263ff87a303de082483e48579e163db41338f44841308242d948558946119241ecda502ce24ba41dc08f05411fe6098812b13e11fde0f38da518fd1f46174866e859b040c16686628f87066c3a28741209a417496d47c182e601d454347bd82663ecc2d547b9825638e23dbc8250ffe0f8c257852108f616e40ca935c8f6304aca9a868320dd1ebe0f5933e856b0ae415a8f308f5727140f789dc8f37046c88f47798d3a1a5c59847779dba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36600a80d8806300540184703802a3eaa2f9c3e90be5192632782810c910486327898305021a3c343920706c2048437343d980ce143c1ec46fdabc21ba219ac0652acd019e381833502661aac1f4878f071e529c3c892590b22179403384c10dfa13723c7c1330d560194960850b08f51cd67098e1b0a0236b2381c57713b204c430a82331339019e5d78067177d1bf6a7494528cbb20944198841209a31f2324c10d0dcd0cd62bb806510a620cc3ee8843066a0cc44f1812d09ba130c2b78bb2866b14ac1f483348c471644a534615a91e50ba302c1e7074917cea5b8bac8bcb2e9c0338ba08b0f0c644c1455b8afe188a2a1c53f210913d640687d90802503c1139452891f01945798aba88bb401c30a43d987d2019441992f70fb219d492a83d888032edc9de8ba487b32eec9de8ba8877b0fa432486730cea565c2f243ab9ce2423a17ac2330ba60be4ab98f6e847b115c62241af802a58a492594ec821b481c0868142819f176c6228d511fce11940178bc4817f116c68a406787d2116c5a096431a29019636680650da22ed42b8806680e70a04ac8800e80cf01943668b9f0da22ed433c856f177a533440887dd277a2eaa032c3d90d9e01945cd867d249a2e9a032c0650d560f64033867d0cf208f4039864f0ae6496430b80bf071e098c17a80cf10d6295a067c3ed0a1a0eac0d78133019d01ce03286ab047a0f6403380730cfa193c2b99259017e185c1b2838f07da098c17a83bd169e275c52b81eb04661e0a1dec679075604cc47243ab93be26741d589b685eb2e5c4ee8b0f07d239549c3858280cb0f64367806517864c4c03386cf00ca0f645cd82f5026615cc4f0406587b21004287853d00ca04941f68c5b1e4e0cc61f48b9c80cb10041ec80670d9e1b441f680650aba156c29e850f2b12317c62d83bd0c9e31149038c6323e23f242478c5d18aa11748b8833080cb10041ec850f294e01941ec806707da1004368864f0dce52d429e868712e6158c6218c5b18c2318c0a18c5d189e12547e483bb0212071c62a833122ee05ea200c56f00cd0f662b8806687872aac4e381e7135d0c6600a91b885eb1b3c7a68bc2835f2c2c4ec8583172504e632e8400817f16443734033a99a53a401940678da21b3c5d881af02722eb40398b5306321e9440082f505a619bc255806706ca0e749a891a880cf0c643d286d1035e04e45d6807316a60e840f589db0af22e5403390630a7a520c62c4067802a1b443678bb10af22e540d783190f4a0bd4169866f095604e45d6807316a619c41c8839307862ecc29180bf207a04942be86e7296a1a1c869863901ea019a1e1c6d1071e2c341c88579172a185c52d8263175e0fb41d5c3e9049e314a18cc6d1035e19f433888430f1e1af45d990630c2e0d941c78a5b175e419c58642f58da21b3c5d881af027201cc5a9839f06ca068e92c91a90d161a1c0d1835c835f1b44367864f176104e636886cf1762193c0d7868b0da21b3c5d8813907220a0c1ad4139802a0bd4368891d02721bb42ca80d9035e1ac43678bb10d0e260c55e8baf0d662c342bb8143182e276c7e480f314b6093c04c8c3c8273005417a86d1035e01cc5a986ab17662474338813885eb1b443678bb1035e1a1c4c18073018a0bd43e341af8da21b3c5d8823d035e164c904423d8722198437441af802a1b440d78bb300e62d4c3678bb1123a19f4338864f24b2185c52d8365071e0e4c5d78b0d01b2093c60b831b05a641ea0d7c0150da201cc5a986cf17622474338864f24b204e61b2839301b254fc60b410d8bba217a039c6cf0da20dfc039810d0b222ec492c801500e604342c886d10d9e2ec42c9859506fe57cc3458a1f050603640fe904a821b1b4408686cf176201cc09c868b0d0e1b7c81681a3824218da09cc6d1021a1b3c92e8bb0821b01cc1bf95f30b2e166409c810c827b24944604139802a412432783b3228619ba086c01500e616642cb857d06fe57cc3678671177204345e18abf142e4232086c0150d9e2e9c1bf95f31b9614641a286cf174e2c4c0aa814b0d92312a039c37f00e615bca53952f25520dfc37694850d9e193c5dc8ba717862afc58985450296312a039c6cf0da246a45d84069a10616e2033c36506ae3cac1d040658cba4dc2031c6d11fbd01660e781a303fd00de1d5942c8043552c0a8401f87b231c200ac0370aea01cc034810d00b200841a28037003e005409e80632826019428981af0c36245a032c0210b0e2462031c01500b20084034801f027a01cc1a280372786019403195a1027207ec9be8db300ce4f32039c0690d920082034c06900e600da034c037004214dc4558068827301640328063021e0eb4ad040bf8ce219ec3814021804215dc01b40218042230c010813926fa425445940218042541401080bf027315d401b40bfa91a14ac08680590a86246418c88410fae348444180bf03f600da05fc06500c6007c00a813d2b41008e7568f0d0b5a3c22010c0370042016405f80150aee431c3064021896e15d42bb8d0f002a008c1fa8021047a007c09c937d046637746f184750001019e0338063078613d46418267190913d6134826d1bd510ee0958e748787019c0318dd3190209ac6eb42db9bd632141348dd680e7016400a806500c6043c00f807300d90b5e0a582f9106901a6a46810d1232) (ReplayFast.packedGroup 6 0x2ebe0ee966e84eb039c13a45d981a617625d6c3e322812eae3679304877f0b4c1df4ba981d258625d3c2bb186d07ce0e081f28a4f57cc2934ba5839e20f2579caf30a46551a0a7c689029d2e8ea3c910b0a62575a5cdc15d063d145e28b8b9b1639145e291851716312e8617c8b548f270e743c94b9d80a206da4e8c52313a12e6e2888b28972b581429194da830b00b400c8527116609ec0c280d8972716543764b578d322d5a091c1230b0252c25bdc34d075d23e617c813307d223e25adc17515652d6604c8d6e96af1a6c34e8b2a957b2af414f4b558266137a5a9c0f10545123e0ed848e96a304ec0004b358efe1e2c81c4b15853e0a8c2bb91d0962722c42e74b0fa3be47cc3734b0d81e6480a173c2e72c252c2e1ca865b27391c1e38386a093c332cc4f040e3a5e6038a45fd3b3117d2bde06190c68017002c5b6851116c12bcea9189e895b3079c4624abf83d6538255ed1d105450b0616089589577031406a820495571accac38f35130524fe3598397127d2986140836506b5287e97992e9053d040e0818056942f0304b1341d785fe0de4a68929f29ae075a4f1c4b3097203624f0ca670a2e29aa4efc39501b127761c5838d01b1276e732815f19ed01c617f807106b9276614f8c3b0545271e28f8531180127160f080d8936f4da4254941e935f0bfc1bc94d929a10d0e1a193b32769260e17f9589071e259e9d9834280130abc004491f8d9a428245fc11113a90cfe088833e87070e0c06c48a183c6451a3d5c8ed1ccd142637985810b122e8a22ec14b0a110cf62c08b7a827b117491a406780ce04f419e8571043f1aac10f857506fe4964aea84f51ffa076c8a395da86972674519856b14b10cf609e86ab00ce2b9c1a5838f294e1e4492c85750a8a0bfc1c786ab171e131ca5d904702a20d0c4ac833c8a8b0bfc0ed835c87b30bfc2bc835b06ba15c497983c3a9ae0d0a1a5c0670ae2151409e86ab00ce08ec960850b0a6e34942bc83c30696080c1a383d904623ab43d581eb12cd151609e86ab00ce15e42ba82030a8a03041c98081290a4b041a388ed09da4fd22a2c13d0d562b9c033861704c61924afe85750af205545c783650a8a22845a98b57148a2bdc5ac92c7049e116c72748a184060194a9c8bb714ba2e8c587824f0296247a2a2c54513b50d2e57b834b13890f660328a5d14b62964889857f267d0d2e5a8856b16a904f6033813d07b20dfc1a585750af2068caed8bc30ab622fc58a455b86fe1acc9b4855b283d068e32781a286970f6409e806706fe15c41a588a1162a2f0c45fc2f923f62a9a450d1470c9e46a4800925a8ab7374494f454593be26dc4f089d9133a116c0a5824f1c9d0f6609e837f06961e44032961100ca42e4588434b870a1bf2129d37304a622fa09ec3d9031a26bc101855b16b6079c5dd8b5b00ca04f42a28ed106961acc450455b87b226bc033898316aa07a4298855a9307260c1ec455b96aa2d442ad857116a526be2ba80668fd71fac2aa498380ca079c412914f10820d947e694c70f222e921ecc9af138e27144c182030f5627741ec86b30696151476849c78af2019a4d7c0650aee278c4ec869b0a3e49522b5c1e90a3215aa4c6c809103659924c1c9e30a6227724bcc4c51565259e5d18b0f03ce44224b0c0c31fe1060e0fc81f51ffa00540c1835e81a303444b08eb302c638ba4b0c0d1196d11ce239895392a611c42378d8a92a73e1c23a8d8e803f007c63b846f08ea31d2239cd911f3611cc7c4494b85563cc249fc5950dd524ee53080bf14b524ae17f838f17fa2b645c748c38afe41da450c82504110b5e35482d68def2edc28b8ba4829f1a3434888a080cf019c1bf95f312561aac494834524b2053c52b8b092cc62e6a0a7c06706fe57cc4959063290a230c10f86ab24b2031c494834515ce04c40a7823b2bb6076c6e8878f0766078c41e86f70a7e36244e3414f86fe57cc8319485118624a410f86ab24b2031c09d8ae7068a0e6c36a828905de451c7f281d5107a036cad286c9280a053c2bd855d0dee38446fe8dc11b66070c3c948c38b2a1794b09890e818f0dfcaf988c303ea451c06345e585e61792495c92b00cd19de17982eb03ee243c33b80d8823315bc35994d126d204642ca818a92570dfc37ec7910c3d17ce2b9837f2be60eccae381f5121e13d499a86ed0d0e126c3e38e7e8bcb1e3c487867689eb0dfc37e95d4891f159c0c583072089019e0338a57080308cc032848287b30f6410442578132095a1ecc0651049019e03383d900ca1004286848d14b1100603283e929e629721ecc06707b201942478833101a1f6427a8a0b0c2e100227ac99d044e2632247c57300ce0f6403285e50be620cc30b84f5091d179603281212ca6179200ac0151669024600a8090899b005426646f1802a1bc2493c015124d24a600a8dca87f300541fc443f802a10fa492c0152095084600a82108eab00543aa4921802a3b0248ec01518f5149e00a852685cf00541734919802a587248bc01521ed1b1e00a86c6921f005493b4909802a57621edc01507b5238600a95c091bb00548fc48d9802a5492461c0151fb518ae00a862a91830054af648b3802a57da457c01526c522ae00a916e9107005496b4873802a4ad2437c01525b121ae00a916c907b00549204835802a492a3c7c0152091)) (q (ReplayFast.packedGroup 6 0x140cad245e5a64e17945e695848bcb4c9c177925b182e12d425b89190df9140e1bf827b228e38d441e865919ba496a08cc11905ba0dfc0d18d611b6a289c5118a2b0d9e540208cc6b905ba0dfc3c895f30232140c2f280d5069a3642281c34d1b710b76281857905ba3714a6783bd9b5a08cc1de85d5172a2b321decc2b077a2fb2281ca2f05bb15dc2ba8dc5299e35844d68a73153204ccaa082dd0a06204a6e4cd611b5934ae1408ef5003200742b88ba50d1e34ac9434ba5801e31942324a2f945e1ae43ad95a51b920d3413d8ba49b9350c405b901901e222ba5d2c37929a2451c80c8ba49b8b28bc17790c29b832a341de8a6e9b630d343ac4daf8c82592a517d4cf1b6a35845174dad94e60ef45484b9f87d20f945cf4dab99961074782474f8e9e3f4a6c9c2332b013646af983b103ee1e3a6c7c2351361362e015818a9a53406c00a4d1f8d66347a1a1c2ff06852b8e3688ae28d331acc1c78d292b0d1976885869b0d3227dc32e8bca9adf32fc2ed8cce9ad34a7ca6892f329ae0ce26b2c3850d660fe2542c6cf1509355e09990230b05354e07c82a69a970dfc0d14d499e1633e41368f6c979b07dc5e64d3f83fa084269ecef5009e090a69dc22f1d7d34e6338928a87870f0c1ae4d37a5e658ba699c519249d34c633380b299d7305c06c4ce3811e311c6c485b0974f444c5d349dfa77e2b8228fc51f27f10e5e1cb89de99bb127424d86ec931b338c53e8519151d1b8e4d580991459176e65f8cdd04ce33aa09ec64f0d6218642ed813c8c93263498f41af8dc61b940d745dd850217743244d2ba342062a330d0090bc1197e330865f01b11f9e35487e69a4b030c17482c9157934861189516967b2c841de8b3c9a2f130c9314d15a2ea05540e8914699bf2c8c66f8b2e9a1f0fa472647e78fce4c6a681c3870712278c92d4ced81322b5a672d4dd17bd2b466048c290a1a2faa28fc5310a3e2b42671c5310a3e29da66fc50d167d336e2868b228447098445b82230285335e4f08a8f14fa14345384cd5941a27bc28689fa99a30fa45f0494785a6251a198c3e506612b06565809913dd26fe56089bf00011776343814286eb18e431d85dd08c900e601c8374997725b46ea4c5598aa0d72659c1e7033501a60f780689943328465981ef141932deac586432ca2218a633c6cd0da230825d3ccc11d923b9475e8edf1db2319c20e8ba6996732844e9428781a60a1c8d04caf87d253aca6643c186b646841cc401f98f6007c0ad83c0995b054c087477181ae5432269cbeb17ce190c5f7447b907211ec97b880f09a5048e091877099571b343688bda994b3ba414f4ca183d2079c5c24c4b9f8608446254c97ab2649d264acc290b0a3022648c1cb1d49317e26182dc984f2f9c2928c248247048c60d857f180d1dc60918c2684b755f412d87710afe3032607cc0f1cbd2b5662f8ad4991f13bcb23429781320a5a642d4271c2e107470f4c7da816324263dce2525fa385263bcc8104ce320a638c57907d931569d983388ba3174462a4c5398a63362635d0192285318e6858c7908ea3462627c59b189d262e7a281631c91084e109898a98c3337420d8cda98bf317c66f84291ea1317e215842519b531767ab8f5308323d6262dc01d082131665168a27144656f45174c559f2a323c67c4c539e7e10847a14c4f8a123e8a625c6390c76025418c42eb85d60e9c143835a988f311c9fe8cd304d63bfa623cf391a623bb261eccd31e4a10847904c379ef209a42138f1a979b07f448740cd979a09ac0664bcd9bea056c7294bc387da02ca56acad519c12ef678284211e112b567a984271eb1182e56a8ce086e7182c1b94bb99eea09ac56acf53083a3d5a379c0c301a6080214cc2992bbd142628486f315aa2ef24f2c50b0852108c7ba826d1e2d195e32b89e51aca33da2e8c5d119ee107c67945d1884617425d1c5011f312d5e8f892d11365262e4c58f8a965b01d40b74b03946a052c53349f997fe07a44fd49e5a7f61064678498b99f210747ca475f8ebe09c2424d4c1198109d624382748a2f145ca3c47798d7a2104421880b05c11d9e33f84dc8a2314441d542b788b60ada35dd09110d6372406c42b7a4ae189492482b70ecd146e296851b17f510ee35d843b0ef2147c59647798d7614ac28f843b0d3a2f3435e88410f0215e499289f88877212435d851f08762bec28f89bb03ce1b3c885914f16ae4d2c3bc48498d7610ec35c8579131502fe1f480be8877212435d8b030a3e14ac34e843b13c92c0e2ba8b0288770be421d48498d7621242bc852b0a3e1a7435e884b0f5220fc3c588410f020be4ab0932302ba059c18f83a504ce299a581c6cf1745212635d86b90af24cda35dcbb90d7628fc58186c110961ea4424873310821e0461b8bc3138130de5dc86bb0af2586c59046bb986e2ee434e86bb10821e049928c3baac208cc4d44c378d3a1aec420878112462ee42bc8bc514dd2ff63c08bc5846655825e1c1e70c0a04ac188826d02e52efe130801b00fd2eeea0488870cdd2ee63679478976f0f9c26d4b9f80ce2e7a2a2c1552552441406081d10075061601281848a470e342a243bd8a460ef2076c0ed19491dde34d877683e703ac0f9476b81fe1daa3cdc08919c913b6197879a836306c4276813a97631b3c93640af868a02ba436c6cd10d9) (q (ReplayFast.packedGroup 6 0x2196351831b10ca20b26afc2f906d64a8a6a3c1ef25d9351683e93e10db9333e098852528fe082252cc2ff1a6e0d0a200c40114b110fe14082ef0eb62f244ec9405048e013410e9031087e31949dd4ba5848e2e9261ecc3d1ae210ac20f8cce9993332477d84231dfd335607b8fec98830a048fe4af38d9a1fe4620475595e63352349cd47062e35ca08fc6932012047c3aa42cf859e18244ac4d019bb6056472048c58c3a4dba225c44b2b951bf646286fd03d22e0267acf731e9609ac680424ba606092a65fc03f087532c667a8cfb0a9632c24abc95715d221c45704c9f98322cdc1278a868c9b193430f400fa50e1a3c0074c9b87d2434264ccd63255d20beb1690088bb7054c0aa801901823fe227dc82f1932326c13385db09f6327264dcccf09f6326a64cccbf04da09ac71d4c7f83a60754a42492f82d248840b18da88e1356846d2892f0e12059c64c492f9b4a24bc63f4c95992a39646a284751cad32560b08d5e961f0f4c587482f992a13ec71e882f193d357e7638d5f08ea3b1212cc259188d36ae0a99641003200b441f4ce993ca325420d8ce89b234244064491d8cd624726b4d01b2a292c4e8f8841317062c4a5d3cc47174d356645b9409054134fe9ca84649a7328ec0a58a76939b42fc6a98080850f0a1c0c589cc9a23030c9024d0381661b1413c4ce58586418a64ac5db1df53246325888720c53216127814b1b5128262098411018a282246cc6af0d950cfe0c4813711b20cfa63ed1f125a21b9a626c4111f2930ee6d58f0286070c0c828484d909a0eda427c689109d30ae79f84911e8d302e7038e010832380a5fac365016d169616c85a497db26fc4c984191a223a3c6888d591b7d2f5e4df89d50836264a5e6c83d054d2e56979957106b529ee53d83b096b706249d44b5396a62af259ed29920f24c6255ac5151569230e36888c2962b2f04602903717cd261e095898690d3097cb16805687470a0493083a306ca21a436e4ae3a3da1a6256cd04f03412b3650a813317d526be5f3813314251ad66b486b5135d2a660998a70950b2b2c09989b494f745ac1d74a319ce21ffca7d447b948e0f9c522433987ce11ea081c6af02060ce24b6c00112da0a446fb4a2f8d9a54b2510cc8518f928765f081e913dd27f6010904702a102be17f8379015e53424f0d39508d5274684c8a1492af2ba40f489b4911751d4aff45e787ce179a427c68d0d2236ea216c3e5085a22a241fc3f109e520ee1f2953c90331304a9a45e787fa1a9481a8c4d0fb615f440c85e70dcd1a7e17f92608cf7148434f83fd0b0a313223dc47b0cf219ecacb85ea904f0fa451746f785fe0e3c93046f1992a30d22f3c6410bcd146e28d86f68ccb09f4661465d81a6035433245f386f250ca2f2c0931075175e0bf8360877b2744672431d894a129c37641c38386324471541c38386071c734424b8de2091e01794a2820f255c484403f89ba1ae401f89e105de17942f9403f89ba15e435c89e105de197408c8b7b04560d944fe83bd0d2e44044278df1108220fc24a880b0f021e2c98f8dc1167a0be4ad194f92aee3f642f6888b063a092c123803f020e175c32288270dea05741d5893893fb1ae44f082ef1b62137232ec4dd13c20bbc35c811916f60d942bb865d13fa187c50e8641109e372250ed32f24b612cc46e49fd85024eda4f0c23b0231270611a8fd693370a041e04957850a149a425cc3b1381206e1a680b68f4b1f8c2344779816e1864a18932703a61bcc80c89e30cca496a37fc1f71a7d1be6016818a8ceb1b343688a888cbb2614140823a8a2301448df813689bb04a41f0c22b08d108a61828228856f15bc15b8ef50d1e00745d243698d3614421b3c3e909b90b763d187a51a72209215bcef5250e498400c81d918ad0a569309089218508b6118829482530adc1168129071e0bfc6b085710aea0b741b3835d02ea0da4a808b7f15090da62b883690da21b3c5fa43698ae2358488588510cea417453d8fd514e90d9e6b0838f05fe582c885835d0cea1a6c0de8b5b14f50b760948d1f04590ade1168db51ac204a41c782ff0ce60fa45109261056e29bc36782dc856f0bfc1c792610d66188c9ce8bd70786182432e412986d2533c6da846913c219cc11b83e10ae20d9c69595b92216214434d881b13fa255c6058bf902520ada1b3c5711b6a533c571836686d3533c6b0867307d229ca1b3cdb5299e42a4885422d9ac208b209ec985116e04f2116c36908d208b411b867313c20fa41f083090df21bfc34e96110d7a1b4441f878b11160d9c3bc85710aea2a023bcca6b0ade29a237fcdb5023210ec51a8d2b14351be64cf89990ae2584436889a286d3046421d8a310232266c6da88f9143a34ac52343678d3a1af442587a910821e043a182fd2952253483a80130df20da41b3877d0e7605ec37f92528ce71de43398671261128be1f28b989457471c91d845493c35324338867d1ce9185609886148453177c11441838952060a067c64d019d0b9e05e82e69233030458a40eb81d6505237ec39b15b1156e2ad94d08cb31acc4c14387831a060216ec9e128f1046616e8119070e031e4db941f0666031c9b4438785ba046435c865905de4c9ca4e8b7b07120e1c48789211a061ac430f46598232196414986591a960b7232cc57702330b7408c85038eb6) (ReplayFast.packedGroup 6 0xdec1b28623276a5224ac38c1902ea15f413985e286f715d45f38a930aee284c1898641046604cca27831110c61e14407931f185e193c61987510db50c4e187857517ce0c4c06284b50cde0b4c2b785771832284c261837b18661774b148593185e1acc12089af08b62d141a48d571f3638141ee920312a50dee368830f06fa2e22189c57517ce0c3c5c4898906260b4c435856f18321b44261837b18660df6a4b964b185e3f842c48c0486f70e4c5c943138aea2f9c4c4866f182e12ac25b8bc107c60c4c6198b150fb61f7c3e4878908fe025c15182a704f608ac06c9561127e2d12189c6cd10661f6458a430f93120c3c17784fb0ad2496c1898c25182e12d446e431389f60dec4c4837d061e15a492d89e31782147c5098313168a0dfc61986a30d9a0d94ad387b7093e30622b4c4fb06262d141bf8c330d461b341b286412141147e187857917ce13ec1bf8c3305de0c4c1a6813128621d640f18c25184e2cf427ec573183113ee1878313103513de13d82a2830b061406c818b04f60d7a24fc57117cd1246095932503d22b62187c491061e1b343678c331a9630ba248d00b15da0c4cab18b44861f49a41898b4505f212442ba8be7135e4eb418794d30f0e17ac24dc7dd0ecd124e15580ea892315e45768313168a49a49d68e232ac50dc641e95a486270de4a688313152615dc0ba8a1302560dc43a2904d04660c421b8c19b033e078c04c914715d90c4e0068379062630143598c3329a205d46128367142607a44c38d3286cf0a4c0d3914686274a7c1bc92f30be509d67d38ba31cd507fe5e1806683ef3d647bd826b1a3103962bb85cf03fe04a405281f704ea0c4c1b3800101ca386423a8e2686cf15dc2ba813a81cb07fc35c80e50aea167a189c0e504ef15d41f642758aea15dc07282d083ff03942bb85750b9e07fc76d827504ee0b46098812b13ad09de07281ff0b9e15d42bb827684eb0fb413a42778cd20fb4a02824704762d4c748912b0f6a31ea13ac0771a6108de4e18133164507fe2e785750aee03940ff833107da15bc0f18641046e09d411983511e0509d653889ab150e04cc261935906ce025c37187db04860a94410964f152d08de2bb85750b9e07f409d87b90102377470d8e171c32322c119823704e907fe07281f70802039433485cf00ee07dc13b86170ade15d40ff82d106e20c4c24090eb19cd0c4e03282271c9a297a0ffc0e50cd2173c03b81f704ee185c2ba83ed0ade15dc189813b03fe194c1b88481044e267452b81330e690dc65dd86af10d107fe03386410cba53c41b881ff210a221c240c4fb188d0dc6113893a86270744a6b8151003200b44594277a8e2173a0fbc5cf01ca01dc2ba83ed28e202ca072c5cf0aea15dc18980e506e204ec2b7848104ee424433482a716a6187422080f1059620f48cd81f706a2043a13bc56f0b9e15d42bb831301ca12047f3833b027604a430e827689030dc409d81290c3a11543dc80f7238e3fe400e846518f50dc609d8129018a129c251861d145609de3dc8c7a81cb15bc13b85cf0aee15a42ba813b062604a420b85a70cd20a9c30e844b00de1ee4ad98ddf1bae378c6f28de71902378424880e509ee3fac1b843138cd215dc2ba85cf048e08ec30c922d16a6086411f804723be1152179c51d210d04260c981090112018424982b101761cec3fb81788507126c4e241f992da32ea0e4c01b241d06fe2a4859a82bf003414940b982763e943fc8e08801b39ec11d811902be4a7c14194d106f2003431981bf05fe4d243c78187066607241798e7b04760a14057839b2b6607e405c8f2f062615d412d431382761ee46f441f99e02158ca6b83ad1d5e11940c48d00837f19bc36383b28173188418981bf017107269a48cff23161e3c67541bf857a12548ab86d72b6102e615e86210626158ca6b8e4503920dbc3ce879f0172124c7f38f2281730af417f8645017207e20afc2f3253e003431986351cf608ec199828529a20de417f80af0c420e6c18980c501aa12043e3849f0942118408c86b529ae062cad983ad00323fe40af825b1e5e06fc78a42f3a53e003431986351cf608ec1998283050a09cc17f934929a20de4057862107360c4c741817d012212043e3849f0942125c16981190aee319cad981a709fa06fc7978f2905e63ada27eceaf1e2a3c44179c5ad13822ba20dfc2bd03f220a43cc836f0d0a06fc75a41f9857a191c32286d70bde3c8c5ca85f51ddd024649281f901b1003617f934929a20de4006817d01221944108878f2b8d024694f828505fe31145ca83790e0618dc3438a58801b4a7c14282ff188a2e541bc80910d0e29640064091a53e0a1417f8c45172a39ec11d833305064d24a688379015e18dc32086510122061c2b8878f01b20ecc37f80f702760464ad987b9187e374c6408dd704d63692048d29f050a0bfc6228b951cf60ccc141934929a20de405782f306f2194494f828329a2024427e415f847615d409d81190f7256cc6d38dc302be3202179d4d70ca2190462280c105e646640c582bf076600b407f86ff107a03dc20a801f0c3e08ec1ee84470a3e311c62a8675024618a412d451f8a3e26349a384fb0252203c1fb8c0c98ab311c6d08c588be729642f9470386f20bfc62a4135826a1c0a6d4c55d0b3536965478a9b0e0e29f26b8c24708c9)))) (q (q (ReplayFast.packedGroup 6 0x1c5405d875305aa026a0ddc3550071064608d9130829f00847a38039038e072c0e68e951c923cec19792a880bb042c6b985f31e8600e40f1814f1e7613b472484751e7a05646f684d502c201747a2414f80423d1c2f98f4303c600e4060814f03e60e7479980f909aa046c0a8414f80423d1c2f98f430c521d3a085c5f31e8600847a384870072036c07780f301e233647998ebb00b6042c2768f3b073a0abc0f986b70e99042e07880ef09a90086010810a8213011481240218042042479e405d88924dba010c14f19b203bc6b980211e8a1124311402180ba3aec01c868f0d1603040b080211c9105e610d823e829f01ac085c5eb00bb00e4347868b018203dc66c805d1e7a0084724898b02b6170c6f684ef088e14fa02ec0c50186030441e805c809f00e4347868b0d220a346968f30807300e466c804f1e8a262c0b48ded018243c201cc5f31e8603bc6b98039020b11d479e40398072341c79f403981de35cc07b8ebb009e3d1401c85f31e86042479e84711e820f2c49981e50a923a540c881bb029e05e4082810b226e39220a7c73f0fa616ba084c0ef00bb01746b9404f829e35cc0278f3d00bb17cc23a8f42809f017407b8ebb01f23ccc0a78d73010e17cc7a1804f1e7e1214030803901b60314024844908e23d041e5893303ca0fbc2a48e9509de06ec6f6825102121cec7a480bb0772252a02ec039029e35cc2f98f4308e23d0423a8f3d113202f406280c300ba3aec44192f5235501760f1805c829f00e407780f100b903ae6f684470ac9017675d861319b1013e01c80c5087a0dcc8f840398be63d0c0628f47007216a47a2804f1e7e10f403b8413029e4042027c0c1018603142f98f431e8e16b475d883d1ae603dc66c803501fa3ccc2d48f450c52013c7a0847501d63cf47a483cb0562017443a8ce700df111c8b4405d9e8611d479e8f3305120a441468ee71e620154893404f8be63d0c2d68ebb0182030c062883d09fd00e62f98f431e8e017479f80391ae601bc75d85e3009e03ae07e8f33010e01842f98f43090e036c06280c108ea0ee479e8f3107964e7c15584670c4203ac3b287690e364e5c0e38e492a8a3a52075c3cb255648c4773406f810e01842f98f430c5203ac02785f31e8601bc66c80f91e660aac79885e30be63d0c1dcc4750f6a0f2c79e406f80d6078c037404f9e92013c076cf3301f2336407e8ebb00df03042cf404f810e01842f98f43090e18a406d82b101da1f344028afd0396164201cc05d1e7e3d1c0378f410be63d0c7a3846f1e7a3d0404680f11d7603cc79980610be63d0c314803909263cc201cc04f01e603bc2f98f43077244a466c8ce700723b9a1dcc70f0fa60ee2037c5f31e86121c31480db00de12c21dcc6290be63d0c24380db096101be07880ef00c217cc7a1848701b61f3c3e690dd09f203cc79980ef19b217cc7a180c5055e0ac41558f3b1e923cc4319846707724e5441b86e10bde0b1a02ec05d00de3d041e8843719b203e42c58f32886f01bc7a086751e6603f475d843702ca37b233ac3d10b170ac41558f490f6a3cc221bc06b018210da037c5f31e8601bc79980f309ff11c46b94437a1e21352037c5f31e860ac47a4806f269d01762f98f431e8e121c02e8d7301de03cc0788f33086e336402d85f31e86121c06d87cd09f32bf435a84d4886f18a42f994011e8501762f98f431e8e121c06d80c5010e10dc724805d03961c8c3fd847508e23cf47a08fe70a92162c27c923d1e8910de2f98f431e8e121c06d80c5018602f421b8ebb01ee13fc66c8f3300b619d435bcafd0d6b4ecc74a468582d237b233ac6290be63d0c3e680ed08ea3d240378f3c8bc711c47a044378be63d0c062847508e23cf47a0923d200e3d1421b85e28c5317cc7a180c5082e18a47a28425083e3cf48f08f3e8c5318a40628675247a3cf233ac5f31e86109c66c80ef0cbb11d46b9464588de3d02314c4170be63d0c6298f3f01de10646b986291e79188e02485f30c463d0a314c0490c4711c435b8f408c2713540b291391bd917ce07f80fb0bd7030466c8ebb0b3f13540b2859e8bc705ac66c459fa1e237b22c8ce95276639222b4cebb19b213540b287571bd9147e0ef861289fb00b42b8846486f70d3453d43138256267a187c2ff276a562494383652c4a54e214bc1eb0f521d2c1d289472989068e14b831306f630940d18a1309fa2f9c14b830f171226bc28f8c2f0dee2d142c194ab0f0e0b4c3a48bc9012e531228fc4fd034626bc1878b89142630940f58be70d9e54e4a4987bd06ca2d140ba93b489fb0dec2ba8c250ae2306436882970bba30bc22d885120ba53fa27dc2ed29590a5e5498aed0346284c1878b8905b21814576822f061e2e2416c81a314261e8c3b682968347068c1bdcc330d9a123454941a386f613ec0d1838f168a15cc60c85dd05ca1eb457644fb86f630942bc8be7185e1b3cb34449f8d1e068c1a9814286fb0e3c35995870cb2496479a437b89fa1b4436988330f122034189926906161a042f5857527590c4e1878b8906f60d94189864106fa30cc1b58b450d3e0bfc617835b04e62eaa1bec37d168a0c4c3278c2f0aea2f9c1bd8365093e1bac345835d0aee15bc0ba8a131832583ca528582893f30142ba8be709820c4c3278c2f0afa16447f08c1886fb0c4c3278c2f0c82) (q (ReplayFast.packedGroup 6 0x199c09f41f3846608d450d41e5942a270cb3189aa83bb265ca7a81eb261507465c88c2d03d628620e6c22b0c91072e3dc8b50838f0dd43b8964a8377190432441b982ea539a0c9c24f00110646ae290c11155063e05082a2829f0ef4568414199fa09ac7b8413f92e233f208fc14f14d608cc0c7811f027e2f7c553931f0d06202482e9589294e05d42ae8140827f063c09f86f71589047e08f8b970c2e2f745f186cd0bed063e535813f158a047c58e8193032256d411982ef031e0a7c15388b70c3a2e5c9c7807519890656ae689cc8327047c30b8b1d14d6064c5fe878c83272d8458e813f158a29ac5ee82f9046655640c9945d17be0d945f1849f24c1064e5ee95b50931064630b811e831f2f7408f818f07660edc1b28345163a1a9cada82f906361e343c0932513d20dfc2b98be3297221920c7c18f029e150c08f418f97ba29ac58e93db0d4e56d48c7800905f2053c5cb807504de3d6c3ae90050f162e6c670414f8c3a047e08f8a6a82834c345e9413f94d608c409f846917c104fe08e8b61027e02bc58e413f94d608c4ac18785101e185c94d8bdc823f35845f0411d94d6047c08e80411639047e368867917a615cc535825713d10476535811d17be347c5f186cd045e0b6417f8ac7254a3f5a08ec62105120a4c4f486cf14d60b648e2860482170dac9f14109a536204c3c4830b0cfa120a082d0f102a2047427940eb886a429206ec42908563be42188efc81b715dc094409b9bb237e41368c8680f31714a8a405d90c22ea43ba405b8aee471a02cc54908d9013e13b84bc807b12a406c402185f22cd4991400980423aec0278cd900f201646b9804f19b2037402d8087007a3d0c0108ebb0012173402e8201236206e40e981d11e8e3cec724809b082e10e42218f3f18563cf428083bb080643743d982bd055e3d243358f328137008475d8009007a3d0c2e6805d2b92080202ec18d00b235cc0278cd9006a037402d8087007a3d0c0108ebb0cce19b47a48f330562017404d87110e2e1df4171839b21ce1dac0dc92791e8d0176144829104763b9a027c03d1e861144027405980423aec0d9803d1e86008475d8009217e336402c82010b9a3d144c5816901b637b202cd0bf19b2008475d81d11c92056c02e403d807a016485f8cd880b303ac01e80211d76002402c82010b923d14901868480b303ac01e80211d76074c0e880591c92080c0ad83af239237b202cc03d217e016479f80211d76074472481d51e8e140407584ab19b2314c4c5815b1bda04ec29a840081d700f401081b31d75016601e90bf00b1036e025902080b300f40108ebb00b201761a08dec80b333640b48f4500b23cf421e90070c89016601e80211d760d046f6815b02d239247a281d1032210cc0aa884f2022429201ec65d1e7a017401e80d500b233644c5923d0cba3cf402e805919b2262c72480211d7600f40ea8f4709563cfc6298501088e100202cc65d1e7a00247f6403d80ba197479e8009007a262c7f68cd8807b197479e803d00ba39246b980211d76002485a8cd902b637b4029803701b601642388f41079622ca06dc0211d76197479e803d00ba392485a8cd902b637b401b84ef00a6036c942814081b700f40108ebb00ba3924004865d1e7a42d466c815b1bda00dc950820080bb00f432e8f3d00423aec8978ded00ba33640b480db1e8a3cdc0e88151005a00640aa888b1daa48aa02ec0211d7607440a8801900b9036e0108ebb225e37b432e8f3d02d2111c7a2403d8cba3cf40108ebb00123fb466c80790012197479e8fed0956008475d80eb1c92074401e841718a60f240c8841102aa213c808403d81b606346b980090cba3cf47f68cd9006a3ccc0828ee719ce00f43899402820b197479e84ff1e820f2c03740eb8012197479e8fed19b2056c07540ed8222198a06dc0090cba3cf47f68cd901b6111c07640db8012197479e8fed19b2036c076cf45131605a46f681111871036e004865d1e7a3fb466c80211d76323c6f6815b1c9207442e4820080f33d144c58169225e37b201cc72f02e50086004802119b200e47248159229637b202ec0091ff100e60108cd9007237b40b38f45216a3cf4027844f1e8611d485f8d72809f002404040398042336400480788043008403581e309aa00e402781dd06b9013e03581e30b3d00e603581e327661352010c06b03c605946f684d505fe4412004c0bd018200e4345804f1d7600246b980ef19b200840c681650ad237b4025833e804300240858d72801317cc7a184751e7a00242f98f43018a11c4010404f8182030c062883d1ae600242f98f4308ea11c479e8021a73e3d02004c5f31e86152400480211d2a013c6b981931bda0174029810480bb00e42a4800900423a540278d73032637b408a857123ad013e01c8549004215c474a8009031a03c475d818f1bda045409f40218072030417f80211ae603bc0788568804303b401c8009031a0d64798808b06aa3cec15a80211e8e0734169804f19b203dc75d8195021237b2027c5f31e8600847a3848700721a3c34586910c5201ac01a968508e2339c7a08475023e3cf2004c5f31e8600847a38487007218a406d810b1ae6021c02e8ebb01ee03f466c8f3300b600d40a781911c92071c49a8e95009e06ec04d8f3b00121c420e3c03500b6021c39c873b0e16) (ReplayFast.packedGroup 6 0x48c2e983dd062623d2309d1030c25182e3058c610852108c7a7461389e643641db4123862634d47f9908502460a2411d9553168e1dcc17c8c5120dd048e04d86cb0d2a34d47f9812315162a545148a790c0b161430e9431016e0cd40f183651569048e04d8d351fe6421409188f116562d1c59d8aa5046610fc5a1931f10123f3c5fa86dc8247026c1898d35046653e43c2880f263e048c4ba8ae5087e308a091c233062653e43c2880f263e513c43186050a32026c365868b1a6a3fcc6038ad31806298441681230ae215cc5e588f913ed181678594050626382402893aa8b5f18741f644a180123c341348cfa813715d404d83b5a862043e1778250813718142bb813b04761874189908507da043c309809b076a02a433685cf0ade58f463d410fa36e043a1dac6cb269a181430e83130d0e421404d866d0cd2173c31b83b103c21284315409b876a026c8ba85ae8c2703040aa806c8c0b1874881808103fa0eda189c613062634d41b185770c3a163c1f688271f150c4e30286cb0d1634d484281310626184c3118a668c27187436581250d124214309460da46633541db43138d9604943449085062613cc30e860c8c47093c32280088627188c0c681310c0a1b2c3458d35210a1914004824f062519167e486338c960d6a311cd35210a18a431986230262181469a8ff3210a0024127899f0aea15c445c859b28f614647d146238262181469a90850aee15e408f85850c5200241278b030a32188a319c1310c0a3fcc31985790c8a29ca319c6051a6a3fcc84286331359191669a90850c67093c00486298c9650241d746238f563e8a302c61d024a1b2c34490850c0a184e279860d91e6112c6564605a10a04c430e8b091a6a2c7c58c842d023e15dc09589b88be742fc023860c889f421430b82ef2b4a113c85f8c468bd74f6c20882ef1772329c68e85011a25179e43789268a9b19b4150452b8a5632fc2a694cf138e178e3599589071e561ca5381db1a521ba2295c5750a9a4ce4368910b091a1a6c2958a668a9b15c435c856f0299127e2bf8a0685b7479c1e5854d093d0b0e48780d90dd20b0c337414584d624bc2f1815d028909ae16d8c7704da09ac6e945e3925e505a2e2ca51135207ac54642c5858a33922e1cc951d92396c0ac8dfc8b7f099c66645af87da089c97f459f80ea2a022c8c0c32c8a0ba432d866f0b7a1874a8a458b8262348a2c3c80f253515a67ba88468a931b3424645438ba62f14119932a84a317241284535848e104224dc133041708cc188820b09361e1a27fc80b046623ba27dc131062513e60c4954c89ef08ac35d44ed885a135630e833488f711ec08f86170c3a29b4216833488f71abc99e90850c2e187419a852909aa28c423d44d58a5242142608a4d206e4db4926861529ea1f7c54682f704561ea414a447b866a291c23d8a4f0bce19ec52a44d1934e28f45d08a6c895704cc2908abf07c650d2254d3db1ab10b5608d82d480f303fc03c4245848a30da24fc6d10fcd12660498ce2835f16540d744938d9a1c1a0c1c1fb03050c861908d3685cf030417341d7801a075a245c525299a0fa46b544878cce35a43734335866a15dc2438a3308020cd452e806714ca580c2bc8a56890f100424380af148a122c1b2838f14ca124c6a28a5c892715dc19a448b890e1abc038849314b10d2e88195c701010cd60338a65069629144ce8335293e28ca19ac33514ae15c40338a65069629144ce812b03ce0bfc2008a5b0b121f0c0ba834b148a26740f380652506453a19ac33508010d2e243834b14ae100437d849886970d2c4ce848709a210042458499815e28ca1a5c34b14ba121c8428a33133a4c943bf80650c2e297c2e995730ade296c261857514ad0d2e24390850695124e30b84868917295c24385370ad62972243ca6300ca019c8888a64860b0c144ec447f8aee266c692926088db50140c5446785f253bca3489f1207212540e08d1a88a3511c59f444fa7b63f243ad44498752192c65c8ce102ce058464191331939110e27583ec868b0d146b2443d977a332a21cc2e909ed10deb188342886b08cc16c848b0ebd10ce1f282331c462f12218c615023d100e67689fa87df13743dc43d184662a1a1e4c65f0b0d0bb62bc85390a6a0bb41e483d118262fdc502856b02562cdc7d9959b03350f4629c853505da0f2428583d08793078c6508619079256121e8c6d1106641344298749104a1ffc1e8812b03364c940ba9589167e21c459743d1941a21c44fd42ed8a7214d41e88ca108060fbc5fb8a0515c22df4095856b1f662cdca628d1f2bca0bb21f7c5390a6a0f4465084030a161b444128833267e1ffc826857d0afe0fbca5384308807304c5c28a0d15d21b4409584fa87a314e429a850b1a96576c2ad95e502ea209441987ff209a0fbc1e8840312f210ca1e8cc09185230742bf83d0886714e4218d563165d100e5029325166d0fbe4ab8ad687a3274461443cbac7e4c6a1e4d3271aca1acc1c28a5887871b34a8b43bda06e53a445443bb90b2494a1dcc00d007d0dce257847f26be22a21a0c8b7215e0a7a19fd1b722ea0eca197cacb150a348a18dc6690dd90b8e0998d2285ab0c8c0a942bda62e4f741f18400856b2f642948bb285630bfc1e142ab8b2616543c742578b2a2c2c41a42518b9616fc072866e8437))) (q (ReplayFast.packedGroup 6 0x6820fcc61704c506862bb809b210a068487691b711da173c33683b28343185c30e81a11eaa401c20990a508222e0c062801d218e04ec00f41a18276187400980a7210a07e41b182d70a3a09ac85f95cd22064dec15381a085af2e6437d8b1084d701d428e8c9283f318740fc858d0276172c38441f9813604ec30e8013210a07e485f83ed01660b4438483ad014a09ac19d41f98c3a0fb430e81f9013604ec00980a7210a57349ed80b30e120b5c64283ad1612144c0a441f9813604ec30e8013014e421416d80b3028a0b4445b9409095207e455c86fb15390b6e2b7813b0c3a004c053908528e2020403f85cf01860074131885f18f60b5e1a58363049e052c7258d4108ea394212ace291d02056477142159bca3c4c3fc41a1845e26c46fe826d04ce324c5df8df482930b440668c92825f144c28c811e824f186c8f940a38026029c04d9085075a1bcc80c825d081a1202009d085014e0684009851d066a186c2f7851909da028c097857505f226945408a8b02564c8c36884c50ba6473a051d0850342029c00985190aea28ea009c1a10aea004c05181a1025e04940539085024e28ec0f48a2f043e290a093c2f90ad64c8c540877f098a1e2c3f082d720d61c942be8365290a2a42051c01309da128400980a7042a004c0d080a7210a04ac6d981490146373c0f485751a71028e04d80130256028c144839b07520eb47088dfd055e0dbc3cc877b05bd028e00981a109da029c84280a3024e04ac2f44215829604ac6d94127ac82054c8db88bf26aa13ca051c013034213b40539085220a072441880a30296390c2b5857529e9028e842812503e60c443c2880f0146186c94d8a3c814742142768013220a072441881f314364dbca0e80a316b1004e2768127134a029c84289990026049409789a3098a15fc16b412f8ae20682093c5750341004e276908513320be405381a10ae2268c26a812f024e004c2ba89a48027052c354887910ee4c6c16d83cb0fd20f14382906b063e0ae410a80132176174c12a44d58ae2268c4cc814b1b6623b42ba8e290afe2692154c56b0df6047a0d0d0850136029c27684d5055213ec09d942f0faa1e2c0d0899902960be48358db306ca17ca0d0c0a7210a13b426a82a9285e1f7c3c4874b09f604ec9918311045612840d080010132569450d41a1812e42fc0d081e30e1112868428153236e128445f42a989f604ec4cf8b03146a0aa46d981e302a6055445f801922a1135626a80a689db029c27684d58a3a13522f9d2a905aa0d722f7c6a50d5228f2276c4ed0af216ba276c4ed210a151473985790c3a089a2a2c1531a2a00642a244ed8aee029c0a590851a724214053861709da28f22f4c23b1b6637940a581f2814f029c2f48a670c2e29e42e98131195e239468b85250ade29da2f4c5790bd2187420045e9814e421451b861714f2268409593230b871e1440788a8814f185c05345b79e423c6c20c8f248a1317cc11d41458e120eb40a240a78c3a029a250c153067e0064770426b84d6098413184a900362bda224c001047608cc6f184751bb90d2e095813113710c4e177823a81ef3f249f78632814f100418980a7210a01d41a58509049e1124ae580811412176c2c680c301ee098c62e816702ba38c2224c09b210a11242508ce102ce057465c91b71939142609589ba8697100403a8313014e026c842834b0a1216dc0c48411039209842e1824f13762ca429781e90682330439783ad0f02515c62345c3880213e430545b780ea324c29786c51652093c64182630b6e1bcc38445098802440cae5938f01024dbcae685db0b1a030c07b82630b8614241278267165214bc6f245099be637d42128dee8697100403a8313014e421428489bb049e0be41a5450988021424ae5938f01024dbc03f8a090b1a03040fe801918ae2fb2284c40100ea0c4c053809b210a15d409d8c930a522c641278449190612867e493ef06b50d2e1198f5a868307a442d4313880242142198b2a814f42140538617165618742198400828b051462340a78c3a029a122d03f243e496a053c5ef06260d04189801d00fe42142f7802f04c2100420992d1214a2e0c2bb80c50af2496c56a858f014e08ec1228c628683100400e807f210a00bc13085790aee163c1f680b30cda091c6234313868215cc1894341813617bc20084110af215dc2c790852206572c9c78195069602049b795cd01f60ea43258c5d036e093c1ab8d8915410c4e04d85ef080210442bc85770b1e31c405986c50cda34444348bb907ca342a109c09b07520e9c6239405257a42dc3844123854e011c222409b82461b2c3448d351fe6421430e83410426026c2c784f30ae2184c2bc88450312166c208862919ce128433685d10a11084e1a082330c3a048c1898d351fe6084c2bb8575076a04ec11d8de4842708cc1098c4f1c123c2c2b8940525790d0630e8123062634d419a82130a5214742978a670aea29da109ce0926de084c5c192d48247188c36586951fe6421430e860d02460ed405b82ef068217a464c8ce68bd328dc52186051475048e69a861d214a42147f9860d0c46048c2e983dd047607cc2f488091f9e18a43228ce7076e0ebc51b8a43066a0d9461e86dd0b9628ea322d0850c4618747f9860d1a6a429411d81f3062619b461e8b170c57554c54e462385f2) (q (ReplayFast.packedGroup 6 0x8747f3808701620004116822108d643942bc83d709464e8c10a94bb036e09141ac89e10d5a11e47e48177026252e2122c0870116360c6c086d71af108b6121964b270a2e9210ec089010e022cb1e918b0502353a0d5c0ad010e15cc046808b1af61e6c1ab828102fa36545c781ab2746359c2bc8215043a36a46ce421d81120234043808b0dae367c24e8d9b0b5a257c3968976835702b4043808d0f36022c6bd83571b2a05f42b980850b4236742bc886b042a069c6c38d67073a24142c08906816302b4058814583561e6a058c573015a02c40a2846b0af253f20a2c24308be01440a240b1a1ca090c09b9238815b06b410e86ab0daa027c14480ad01620214044808d011615cc2c885dd2bfa06cc74b8e8d05363a6449083930f263a9a10ec1ad0af215cc10a8089011a021c10e895f1216047a10ec08d010e0874aaa8930843b0224046808724fa16043f887f30f922084433847d24ae0fa447d893928d24a1c17f88de842b5134044808d12de53944a041f98b1225220bbcd751b4617d46cc412d845e22d2079c0f30aee03cc09681f9002614ec285856f0112021c098927b057a22440bb87de83f303cc09680130a6e02240438889015e514446f4199810e022c116412d825a03cc2ba893d0ade226c044808d010e25a492387f502ef1d2c938412d8aee03ce09680f3033225a40fb893d02ee07a42bc889a82ef03cc096819912d202340bb895483ef04c4292927a833307dc0fc8013042a087429c8198843b023404482150aa615f47e3927d0026021c29f895b0af24da410e888c842b02243f787f50fca1d2ca94821508f20954122808d098a15fc1e582f3015e236a12ac013011a14e449680af04b1085612a861b042909661e588de842b08542004255882e0854122c92d0af2223210ac013011a0f2c29f80af0af221fa0fcc08d0112004c285905e83ef25140fb8931015e239c2b58579112107dea1787df0f1202bc49188e68333022404692471f8e24b2096c0f312f6257c4a480130a160224057812d11d61aacaea857d182904b64c080af11d62524009850b01123882079c0f303ee02bc0fc8573042a04b444f888d2c0621fa096c089010e07a409681990e8a1f64949821d8922238a10ac089010e23aca28889283f307e4109c571023d07e60578571010e237c2488573111107de0fb80f3132a1b340ea81f58ae224f20eac089010e258a079c0f303aa25540fa81f78ae6226a0fac089010e15c449e813320ca49c20eac0850ae607541a2857110fe222435595d50afa415444641d58ae20224043812b033e1d143ec904d0026142c0429323061a1a0c26c834511bd03ce0428089010e25ec2b98893068a5144475409b83de4a62005c03f01e6068400581d51b6a57ac42081f501360da4556409b8fda32fc26e803f06d215cc04d8b5e83eb06840ea8369023d026e5bf809b1f8d075601f80f309ba07542b98b6a83ab1b44079803f16da57a4298925481e703cc0d0c57909b903ce65f84dd1b6a19cc23482dd07d208ac0d086d101e615cc56140f38ce215cc0798caa8343584428b40f38502430c121829521220b4c07980a1060e422c1e4836527d1026e0ba8457001d024604d809082ab0e041c141498a4e1be41af4137805e177c09b4145847e087409bc27f0c72215431e4115a71e354c03e40cd94a626ac0f58a8e816b294c4d58a9b151e1b34a9c40ab9ed23e041ce8ecc814f199414940a38ba6348204dc1f5076500f60ea803c803f3b743bb8c0c8027185c009809b0c3a440ca3893d48027026c28480a70342007c09790850bb6004c119861d0226390c9b7808128e23c8450b850104a9026e00f85af003e068400980a7210a028c055861d0b1e3444ae4826301360454a02823b26064af417787090426033403c891719ea418c05a8ca719c217ac18b8b16822b421405381a1014602ac30e8b831a22098c009866d0901026e04d801f002653f412381448157055430e95c88147007c009809b210a1874051910505aa054c2a28d151a06006405582d10891028e30e81a1003e163c009908501464f6ca02823b048e0c4c95e824503ee02cc0a48709019a06cc63c84751a15028e04d86c5014e068400f858f0026421422780a31a0602cc34793ef23e2104403b88a5082631f4623802f005a0074a7e80c501aa0e9c9678c4b25be08cc10a40a38b1e08cc7218f1b19a6052c5cf815b0c55007e2bc80a3003e03de85f8047231a111200fc0a3003e029602a82470c3a0fc200fd0850342028c30e8b5b0ae221146d58709203202948a18465003d028e07b82d7013609ac2b881a10026421405184f32c8204540a287090de607e208ac1a10026029c85f90f3022608cc9bd812b05be3c72089c4411ea9028e46280a3210a4414009823301a1028e04d81c90312029c84291050342004c1d686f32032028c12e861b082a120207bc09b01ee0e9c16d83eb04b204dc08a811306b909662259085013603dc12c8013074e17cc0a242df93ea161424f42dba10a03dc12c844b09f20b6c009814501350966a04910d0c36358a07bc2590c2e421407b809a84b30cfc22581a10026029c84282df04b10cfe842833e85bf46dc80c91e509010b6e8828daa85af09ac35595d484d706842b8901b1fca166c9ea81a10ae2026ca12859a824f049c8f741a18aea) (ReplayFast.packedGroup 6 0x13492b40858a560002026c81f108602b201dc001010a04d4026803b007e022c880808d13210216042803a826b08ac119823500020134880803b118e140c451408980021a5c044411780021a7434d88e2811b0ccc317852b212e11e2044c6bd0001013601d8841009a15c440e874324ae0222043c08d010e497a044c001007e02240438e830772225c9388938809b0004026803f001a4a7ca688379053250141d981cf034e062a042c00d007e0002026c119000100ee01d88810aee0134042808b121903ce00080ad8a561b02045d31f126e495a042c90700762204000800b1b6a232c17f8d1f0ae6498448a890506ca52ba026c233115900ee0c6800389ba0006001800101e622b401d88cb0c2e11e40cc9661281d0006026803b0002022404381e70256065c3a2904d28560c42000c03b000221ec026c003010e022c30b8479288608d42e994230edd00ee000808d0076021408b804d015a2244449888d0afe3f1c26287ef209a178c43f95611fc208ac6958896815b021408b803b010e02b44af85e30922239a056c0f3022e022404380ad120e24042bf84c503d24dd2056c085022e000c044808d010e04d40568948826b0224046894d03d61d043a4905d0f4e4e0c2a941178aea0136044808d009a1d143a0904d20ba045c00180850d5600ec0008891126204cc99188e70bf25624a5386590ace0b3c106404d807600040448087026a01344489271126104d600080f30112021c440927111f501360008089010e0134444813124f6144c4464117a48e1554262892c810b0214000889f01e6245401d896f01120234043895b015b13140f387ea810b045c042803b0112257c04680ad0aae2522056c03b289a3f72042c13500765134042803b0aea07544984085815a04d401d944d028a06440448087010a1b4a0a2c089154630441b28dae815b00eca2680ad10461fcc9328144832303cc48040ad800600ec7ee80ad028b022404689650aae2542056c08d011602b209ac001028a1fc4410813524ae225a09ac001022e224c0a287f3026a06420a2c03b000205144484191800221fc07988810076219ca7782810c82071a0bbc77106e904d601d8001112205143f98134828b02240468557111904d600080f3110200ec4488089011a1e1c3d382ff0d3e0a542ba8365045622241d0966b20bd045e01d944d000202240468135113e045c448413581e600ec044808d010e04d44b7891503d61fac262895a826b00eca268135129a1d2c01d944d0da504d601d80f30112023448281179fba49f201dc03b022e02240439450807700ec09a80f3122a045c2b78981129a15c43a289410fb204cc949895a826b15bc09a812511d504d62b8811701e6049446b88df129a04cc3a287d92526238a08bc571022d0496ac4855d294d045e0798001110200ec44f856f1126000c3558ccf111100ee01d8125022e25343a59568822f000408b81250006023410b847926c2187444241258d9a15bc046808710721f2423e83e9042502b631680ac822f00ec3668001024a225c2b7811712ed0496366812500020224043856f0ae2224c4b1811e824b00043668003011a045c4468585140602b208bd281129900ee366800101e6022404388810ae2258c47d400381e62444000889b011200ec4bd894d0e82417408b800312d1045e000889b01e6244401d897b129a1d1c3e4808d010e11f41f481f4807700ec2b78968807703cc488800111360224043803b0fea02163a5804d83ce0672000c577000100ee044808d12aa13142aa4001800225ec2b989690da23f740448003a2362552000c0f3011a15dc2b9800112be15e44988bad0c3a246a000c0010112023436885790006539446f4003800600042bc86d10076233402088b4807707dc044808d11a223ac2bc811f248e1fbc8269583117900160988d5e800315cc00182930d5e0bfc0028579007600049ca80848003001408b8357009a05dc001808d010e04940008d95026a069c6b34135811a021c1ce8d87032203e40b28c74824b06b408bc04d05fe0224046835d022e36f43cd8e9f064e42fc716815b1969045e01d82ff0d5e4e542bc857300060a4c00280858c6a133ca5d403b809a001437782ff0d5e15cc0018293010a00640168107071a05fc0428089011a00ec69f80d91b7a1e6c07780f1196a0594746403b82fe006406293a3007502c63578a58809b000c1498005050a013441886ef028a0494044808d0352448c85f8e99196a3a4c13681aa809b000c1498005050a0bfc3578573010a4e5431a94bb022e04d4267400585fe15cc001808701160d84a90835b009a0c9c0588005055a350c6ae81610d9235fa058c2ff06b6000c2b9804d064e54841b08087011606b40008d430162229c0ad8c6c8163021c000808b02b23572026c2ff06c2561c357808d010e022c7b08d77272a1cac0d28f65009a3bc419480b128c9013604580871aee01348af80b1130207e44af41ab810e022ca5e88a282ef241c2b9890503ee15e447d40b19b6e3d8a056c61708f1000e2b980ad0356000c35595fb2bfa34fc140822d06aa1cf2001c1ab016215cc0568087011608740bb8003042a1cf46c083550442439469f8bc90d5e4942110c0ad010e00040458497274635f46ae85ad0af204c408f421586ae0a040db93a321c905de05685730356))))) (q (q (q (ReplayFast.packedGroup 6 0x2d8c5238a0b101e085c1fb8b68842f0bfc357810b15c60e3cac4832112cd06165238233030a2d9c10b8af9045a2104405810b25362d8a10bc18516ce042c6c98b62830b291c30e8b4f00ea042c5b1825d16ba4d6c35283fd046609ac0c290a5082228241238216830b06140ca818c84d709bc2fe88150eb90976556823502162d8c523940f10261e2418885770815085e1f28ccc8217185c5b3825d11fa291c119826b155a042c5b491011082085c405931f16c9042e3c89373035e0e54085426b8c2e36d45b3425d84ba1e441c7800b0c2e2d9a12ecb690d9a185c8888b6684b3174c3538bfd0f1a205c83493d90bf5095eae68f2084ab1aa40a5878b0fc241acb1b8506810b0d24042424d99b62cba124cd6114f1091637b8aae845b08b435e869b2202358453f422d8d82347c29540018002119a02ec00100b908860008b38843f0004394421d8002346a05dc0010175085600086f483bf000485840dd87d2082a042c085034500463b88010819350c417788af16a50136026823b0c2e1f8c06e86d503560134064891d2182571406386ab03be085416180f90879085648e86ab0d920b0c07c8c3c83bf1b54063841716ad037636a80c703be06ac06e82150a3a29d210ac51d00ea10d45b540dd8daa031c20b8617009a1f8c06e81df16ae08ec0d58d27043a0854790421d809a1b5411d87e31a4e031c20b861701ba077c5ab81ab0d923c1410ac3fd14ea0b645b541df8c2e013410a81df0d921b540268a2503562ac43f1823b018e01d419c8ccb158646b429b8ead03de2b6a0efc6d5009a085451281ab15621f8c11d80c7082e01d419c8cd3158651c49b785751aaa15e40ef42158daa031c20b938081bb185c0d5804d0daa031c5bc8add046a08ec541843505b201ac77b86c91a4e0374664420d84924dca0d5c6ab035613320fccc7f0712451a0e3c1e903ce2dda0d6c6c90cad01360e386d5009a07e40d6820d018d084e49f8346841b185c20b8b570d9206542ba81fe83f301340f0c1ab0769013635581e109ea01320f0cc7f03c201360d6804d068d07860d5943083bf27cc500842d13fd071e36a80c7082e07841f681f72b92077c30b80fb082e2e0c0e341f78b7a07c20f0c1e1043e06b20f0c6d5018e06ac1a3841703c207c633389b283c335a412b8093011e4c0c2a641df897a5454a5941c7882e031425d859d0a7e34c44d941ad9fe606b433390631366078439041ad838e0e4c36a80c70c2e105c0e385dd2bfa31fc060948523e2077c0f885790359071e7f986d50c2e031c20b81c70c9e4c0497a89b310d60bc48f895fb03e213ac0408656838f57f40e381f18daa031c20b83ed0c2e2d5c32b938f08e5071e36a80c70c2e105c3558ff30a6e15e44fe8b570406071c17881f10cae07d69c795cd054d07c620b84f903ab112c9fa41c7882e06b6040865709f24fd20d5c6c9002506a65e28a68833314fc0cbc013258106461f18b54831b1b24689418599e657348818f0504ce3da20bbc5290671051629b8012825b01d421784ff0f75031e05680c700ce051430e8619025a352c98086190c3a12dc97a812d05560dfc8d4412d9a3e088c0964145815a031c033861d183a54745434139983e4ef209acc13198e2df2096c1a3150e0d240c98b36818f04b4063803f0d660e1458583330c5e04d41778a1f056104d66da8a252a3a2b7a063c0c7007d04b63d2812d0d720d44571412d8bba10ea08bc46d29a1005600a815f0ab5042e09c843a81fb0e1c1a580f30df627ca079cb1b13ce0aa45e340ad81e63084056861d176903ce0f88468815b2a240568d61184102b630b8a890466306c2e180ad17b60c442bc812b140d02b654482330c2a2fe2054c28d05223bca046cf5d077e0a3c77b408b8d661aac1a68087810e1ac4359862900120ec41d780fd0d56022c2b980b7015208ec08c81a32b66093c3718d6c8117021c2b786b10d6618a400486ab011611445208b2f046615c40464087875e0ec4af98677010e0ebc2be831a8113068c64f84510afe0212043c6ab011602b43598a410d6218a405b8a2d010e02240048c9f2ac61aac3598a4105f213143688789081102b635886b30d5618a4004808b076202dc044824f155208bc11d8f0d1ffa1b7c18e8700811b2c8c098824d0621022e359803e81131aac35986b1007e068a043c629010e068c53c8ad31a762caa043c03f010b2cbc0c98a7c809b0e3ca538523171d005649f941f070a4da44db929f001a00541738aaa807757cc0c240038d9a1692000c0031b6a0002001c0010006210435e869b119e00ec02686f70002000c42080868077000c420800121fa00ec0018841011223da01dc04d0002000c42094c7027a11e2001c003010a0134000803b0dee021e880808b0d7900ee02680ad0456000c8618087000204a42b981170bba00ec169808d0c8215e446f810b1281000e0568003010e04b446640878f8a021a056c0850f024d9400040038af2000a045c69b12b502160008085011608ac2bc8128811711a4000408590861f14000808701160214005408d809a00ec1cd82812c9615cc0bb408b8f8a021c0268001011625046da86f71199022ea678000810b15bc1728930809b013407988410f8a02140438938810b15d40268001007625dc04286c110821d0c3f6894d289215cc44b404d8002) (ReplayFast.packedGroup 6 0x2b4366848d149503ce00a80f309ba2df2079c0f309ba304a079c4dd140a00540eb95e5183a04d416989df140a0054a9c8365104a1ffc36987890e9617540f580f304e62ec4a3e81ed015a56dc36b830f0b6a05d4238925283db1b543c880c70bee068a0ebc4dd03ae2b840f68121015907b650281ed166e18045fb41ed85fe0e8c5fb41d789ba281400a81d7277e04d20ebc2350cfa319c18582530f0a161c0d140f386b60d7c17b817507760c2a00ac2590c4207b407981d7002a08b44208781025208ac18582f7253e086491f828684b307b40eb801501e60964056800d19522b7a0f6c0f329a2075c00a8129022f57d40e7811683c739c43ff41d7815e03ca0c8cc870226112c8798c0a802b005450280f329a205d41bc9147150e078c119812b03da0c4200aca0501e62b840c881a3001a4a7c00a8c1d04e602b4543844d045e207c826928c8323075c07940fdaad2031a079c4dd01e62cdc07e896b150e598c21f8c1c82df4d2c0d140fd81e62b8459b8a8701fa1b5421980c681fb319c02040f3802603f429b80f300ca142c0b78b2713e62f1c17c819082df09d400980f300ca142c0b78a3904ff08cc19c4275802603f429b80f300ca142c4f38b1b070e052c992878704ea29a20b7c1310982248c3c387dd176d03f60b780fd03d109d63998b2c83d30134056416f81e601945938bf113e64c940f4812b0f0e1ccc42d8a7481fb03f4366816f025612344d1416f81e60194009850b04de26f40a593230f0e1ccc0b78075134509be36692b91a6503f607980650026142c4ff8b3302564c940a587870e66167c0b740f38026105c29c853b018e03f4079826f0026142c366953284df004c29c853b01e6105c06386cd0a161ec44f9426b884a019212ec3e500c9093625391e2846303fc4574223848e103210ec3e914e107f644a8a40800708c400141ab904a1b4c431821c83071b4c3c488250f1a4c8c1b5929102b2453a0bfc6c91e05050e04f80a10d3e0bfc4ee928718ca05fc18c406580ca123419a40e187ca3c0a033c14301c22fac4f6811f221e29bc11983110f0e1ccc1a0861d00cd050e0a18183035607ee1199607091906ae4d485c52b361ef20a1c14303071e14826880f07d20b820a1c1430266212a0a1d323062208cc51f40e189ba0236070808d0015039e2b985dc81c32b24046c577025208ec0468fff011a2c2c01b9629127e15bc43580d9182e195409492e9071e0ac2046c56f006e06ac92c96292602193c3738595035e04340618872806f023401b40db8da2343a02dc22b01b500de0fd86870c9e18dc019856f044612dc97a805b088e24cc8d480370b9d016e0fd8033044615bc36a8417018e193c35886870c6e229422b86b302863f240fe86ab0346060c02d834d0262144c004912d0bea15f4706910504e9016e0fd8033044612dc97a864f082e1ac43438637114a1acc0a18fc90d5618840c1805b069a04c47c98e0325ba11d46c6405b8b4e1b547a78faf1f6a122415d86470f7e1f3425880e701c2341402d8d9684471aac35881fd0346060c1de806683fb1aac35881a30d662cbc2a18a7c83f71aac35981ab03fa07ec1198a4083fb00cc2bb86ab0d6606ac2b786b10346174caf29531030655cc3bf858303c907ee35586b30356060c30a8b2e8357096421d41838d561acc358808d03462c8c2a18a70811b00cc043c57709b900ce01986b3001501c601d95e68067021c04686ab14e229f403886ab0d62068c2e98032811b1aac35885430345021e35586b10346174c03886b3164600cc59740718d66002c3558cd70d6601c412686b10346021c0a782230326352c1a440878d9e1aac66b82332a3101c608f86ab17fe13043598b3f0d62068c28784170daa334403886d1018e1aac3598b3f023e15cc6ab875480e30bd4547403b86fe57cc038856f03f607f401d95d50dd2176401e403b80e207ec0d582590ade021c1bf81fd1c6a1a2c81682bf0316006401690c708d615d43dc81cb011a00ec66e83f518f5023612c95e51582100c2898c9680e306ac1bf807126d20974aea407186fe0234359941f00e20d0c3048320811b06ac1bf808d03061ba412ec25d16f502361bf8e3506f5022e7ae808d05163612043c08b06fe021c92c408b8752022c92c425d875a021a12cc37f2be61ae404582590dd20d34006929f05fe260c21b827d2339096604583f8819b03340d18451049e2c140f589c2849314b42908bd8842f0d34426403f825605ca000c24914f20974000803f071e02c201fc699000309645fd8b2b05f200044fb85730af22fcc9888bca800309645fd8001180e002c0d1803f16de187410b42598ade2fcc59582e5209a2f1453c421da9de51a424a836b05f21ea43c48705073e0e84ab0903901d2070410e4001807e2dbc595836b0d9a1b4c4128fe3229e1c1443180e90001092612481a2807f29e401f825904bb1524603403f84ba068c01f822d1082202c98f800d180509761198a7884b3004c4a786c91251085e0f58401042e1b445f9857109562f2a10bc401104a20e43ff87c9042e2fcc2b887b71795085e20085a7095e0f94a7090772932146c2be8c0310ba068a0c2c2350905042e523823302162d8c2e98185042e2be40058b6704b20f0c5b4425982162d8c12c8a46842f042c5b185d3042e55d45b342178216)) (q (ReplayFast.packedGroup 6 0x1e1c3ee8067185215bc00683e92ba1019e094812d0736169c033412d80162d2417c812d18523024354800b181204a450a8571001a579426295391a9a05ba096c00b169215bcaf286d30f123872094c577001615cc00695e50af22fac1f484c3029e4bda093c4c70019047645b82610c96330a08bd327087d021e1a683b6802b53442b8811680170054043800a802b0f8408e822d1086005208ec573025104662b8800c81f7074c4378bcc81e70a8c1ab81b681d314ec00940e184560464119821c81531b4426285510d4a4162052c37f0076451a047c4e92c7501ae03a806480873e347c3854b1d35009601285bb004a14ec29b83ed004a26cc0fb853b00ca14dc052823b0d9201dc32b806b26de06442bb8d8f01c1009630e82770c3a019401280e91fe6004c3558347127e2c2c30b962916ae02cc698866d0976418c06c8569004e024c04790c9093203cc2d88c69084610a40548d96804b044c012861d28e1009635580251fea03ec00b866720c626cc5738282804b15dc2e781270ade04740128593014a010c7f9801304261aac30e82c326de03e40968c170dca123a08ec0a5132e03a408e8252825b2f5c12941278c3a3fcc009821318ae15dc052804301d201949b78bd7132e04762db811d1e32106c78f411d883e109478b40e98476029607489b30b7a0292074c667014b02940748247024e09344d940a5825a03a408e80a5016702cc22a8064825b03a42b786ab008e15d4417823e823b03a429d95cd023a17040f8411d81d214ec08e8b57080a088a08ec5370a7601941f681ac81d303a417880e90d5604740098ff30cda084c30b861d2c5221ac7d48c7d00ca005c03e80b2823b03a435585bb0dd658a484882c507260362074c2a7023a3fcc009829f0bca04b4109815f026e164c074415f8bca0a7c08e861700263fcc09680c301e2057c97986ab06860d1a0afc1af0b9d04de06c88732cb904b635580f50b7a1bac4d9849d072e0d1a08ec5750aee17242e386170a7601948e386ab18fa06b491d903301820544364800681e7182c6238d6f19d2279420d85be81d303944d940ad9492031c0748b710c2e0004056854314162bec40783f7048a2dd2074c6cf091a2922056c0c70c2e0a2405680c7000203a457d8a492616503c409880f0f120fdc1888b75125604ac4e440e9aaca0002056c0ad0c2e031e5b986b901d2031c08593371cee08b2074d5e90d72031c08593370755031e35c81a116e502b65248233000202b45b983ff05f22bec11688411016282a056c0ad0aea042a056c233023901ee2b7800c809b3ad4742854b1d610056172800d802a031c03d804d001901ee07980e900f601940568b3308662a02056c0e900ca12bc00680130a160f940968a7501d20194257800d0026142c1f2812d015a03cc2c2906d0ffe200440587e5147203a403290430cfe4d9a09ac65700c903ce00680af002a031e0748065149601ec5bb852f018e09fc085408d8d9a060a00ac0f3002a02343669537018e1b34ab68a6881e701ec079411d82ee094a079c015011a1b3411a94df018e0472010c14304850056010807b002a03a4a03402180f600845f88a810466031c218402180f603cc063808d00422c6c6a38b2681e7023436a807b0b3603cc00680c70c3a06540eb8065299601d413f94b91a3903f6297806481e701ec0468adb159e351c0638ac281d31874006408d83d20032010c02106d6357c83e81310f461e040d4402186d6257408f86fb124604c43bf878100423f3c3d194ef28d20e7c1d082bb038212540748220801b005407980ad001a15e404640f3a99e0032063c579002900361e8800d002a01ec609857917b2092419c400d818e00344f88b36801b031c366800d183a0054b26857917b100360798281026e003434f89d914222df2079c01500f6304c0798b3701fa2df41498d1f18ce096c38c963881fb03cc59b807b02be0052079cae1046a55843c480fd15c208d4ab087850f92203c17c807b18260f9425788a9231211dc0d1823d183901ee2bb801480b70f9c032401589ba016c032861d00b6031c00a8b7d140a04ac0f3949f166e1b34369874b041e06e40cd405b81e615d409a838700f6105c00a805b16fa0ad45ec81e71ce21cbc3e0405b826a0e1c07981bd0a66016ca89413580f628140de85330d7e21043eb81350302279c9998683176d04d62ba80f280f701ec09a89f30a3a005407984170c2e2c4c50083fd1f2a268c03a823304ae063209ac0f30aea04ec095807b01e6105c0f68075026a185c2948bd5009a32ac2fb41ed827604ac03d841714d214a40e3c3e707da386209acc93271e01fc040947113aa00640608c5680f703cc00a850b0a6e01ec09a81e7021609fc525413581e614dc28589a304fe279a03dc01501e614dc09d81810d92105c6e388b1236604d46438ff700f631cc6054135882e01ac96991e1062903ce07989a30432152405640f3802a071c0f68135025603cc54082ff04660c443c387810e921e8c1d0836506ba05d465940f3826a0864056812b01e6019412c86cd030a2894241822b052e1b4a12cc12b0466596c1a040f38c3a03ca129c61d00c9086602680f283db03cc0268135015a07b44ff89bd05f20dac22e89f283db02b40f68b3304de2c9a0f6c0ad293e04d20ebc47b14e904d600a80f3009a) (q (ReplayFast.packedGroup 6 0xa042bc807506ca002c02082d30d9e3f8c07f40b581c2019403a828100821b3c0058365016a01d4140800f05320104367827d001602441b2838f0c320d2488681e50012033415a8ead2a7208cc0a740e1850220ec020400f85020104367800f1c1e019205bc5730019027e140804104e6356a049c10b2a7204a2043c5d50d9e4702007c27d0122003c043829d047e01440794087801e0a0400582a7013e021c05b8040810f0e4c043400f8c324bcc14082c9012609cc005836500ea03841c989e30cde03bc487822b0192003a070c0410d9e02d624680b4801f01043678365071e0d240f2800919ce0ad4a9c814e801715dc2b78575001a003c140800a801f003c070829f060a501438640e1801e15d406a8393123209cc140835301c212dc14a953d00810386020866f0c820b1c5a586190529003e2b785750aee038406a81d901e2003c005800c81e315bc2bb90e508ca091c15b40e181e215dc692856f001a15dc2ba807501c2002e02086d1001503c61c980f1265e21aa07fc23d029e042c0568233027103c6b148575006d02460e9809100ea0cda005c483001608cc09682bb18bd03862b785771882501415b40b781c215cc12d4091816e09440e98075265a02444b08205157603c2048c0ff059210e414f818f012103fe99680b704a2074c03a8207274603c607880fb05462f24115827301df01040dd866e81c318640d18cb72a3a07a205bc25103a601d407f82068123069490b4087a65a0e442bc8033124101d603a82ef010e09448a34087812200541f6829500ea15dc03282ef010e19bc05b875b0546187c8e394050c0e3a441f78a20816f0bbc3378641012209cc5a5864d0081021e03a9327096a12ec0aa82ef00ea15dc25d8abd096a0d3405b88af286101d600a809100ca151c2878195010e0fbc09d8c9300ea071c0964087802a02442878547032a0194177857318e2003414a8d0b00ea07b409681772c2a08ac8618040802b15e404385750029021e04882ef010e19bc30f860703ea01941a685d109d6195a043c2ef01c203fc04340e185de085a048c091022e0102064c0ef0245024604880e124b612e425982ef016e50c4064823103660a8a070c61901220bbc46a925b096612e41a69327283e05548a380e10402073c9da40e1a28e068c2ea862105de15e42b981b3001a0a8c13980e10c860a34245819081230bbc048810f2b860eda070c64901c22d2a087c09103a60ea417786210c321904993820f121e043c3bc81b30546569413981cc8123188430c91470122083e01d94f0812302dc8a386210c32024406a810f0402069cac74091a28e4c9c177820f012206cc16582a2841f2af401d9196802b4a7ca68837904f6451c00a9019039e0dc20dbc0410ae205240069187048904de0a48137048a15c40db41f7846607b209bc0410d9e0e6c41c880f0292175409b936700c905262b8825a826f01042bc86cf107220842ea96550ae200344e5859b026e4c5422d8fe107d609cc7ce84bf09e6556c1a7413780821b3c412886310a61fcc006825b035606dc0cd80c7026e4c54a34953904e609241b29521029106de0069187008106ae624824482bf08cc0f44041835601042bc8222808306ac2ba8067008209d411088250ffe1b4c3d481f7036e0a240af820f04260aa40f59539092616d41d2836d091a087a0d5c1ab001a15bc10e806704ea59a410941b9837254e20dbc06704ea06140db41ab843a130c03380410442057c13a82c304320dac3518ca30356214417c891f0be25282161c2ff00ce057c13a885120ba07dc2c4950f0abe1542005c00b1d1107f600581fc819b002c06642bf8016337a042c00b01090af60058ac08577002c54c40898016022200fc00b003d02d600580b4856b002c22842b180160bb20e5c00b03950ab6005832e83cb002c0f241d18016074211bc00b046d068e00581a28557002caae42a980161bc214dc00b2b650a5e0058a1c852b002c1984291801654c2147c00b18cd096e005825a851b002c269428b801627e2143c00b260d0a0e00588d284ff002c313427580165892137c00b2bc9096600595ac84af002c4be424d80162f3a124c00b165d09160058bfe847b002c5c2422f80162832116c00b1369088e0058a148443002c5c6421d80162faa10cc00b1691084e0058c28841f002c4c741f7801630220f8c00b164507b60058a8e83d3002c54d41d780162b2a0e0c00b15d106f60058ab6836f002c57841af80162bd20d4c00b167d06860058b908337002c6064191801630b20c6c00b1699062e0058bee8307002c4e94181801628620b7c00b15ad057e0058c34829f002c5294137801627ea096c00b14e104a600589ee8083002c020857917d604c406e8a968083002c50a804100ce5894369878926490106005804116920de4450800b169253440ba8129142a04ac7d9819a8253002c5a494d106f215dc1b34041801604b40948041185215d40058beb159a0372096c00b008215dc614412980162a5a020c00b15e2169c1498a1500824a7c1398a970016019cb12822f252901060058b49152e002c0338af12c4a0102033c00b152e002c0338b8d02520dfc3c8803b0346451c2a1855b1691019e0948067024b1acc1c794890a461e4417f835d0ace0494181818a80cf002c0948a15169204b45f58acd0b06) (ReplayFast.packedGroup 6 0x125c3fb40cf84b206442bf819a819b1614042960880cb0fec03240cb88320192064c4ad00c9031e20f8064817f107403240bd88420192054c42300c902962138064814310a4032409987be019204bc52900c9024e20d8064812310ac03240898a3a0192043c3fd00c9021628a8064801b15b40064071830e003201ec463001900de2b1800c80671584006402983c201d2010c13b15e5007e0dc88e8802f08b40f581bc8023004430e86ab002e003c00f85790331007e00b8573001e178a008c0170af200dc00885730016039c13786e90082190433487a11071004600b85790022068c1be8573001a007c0f8959903ad007e06d800c802f007c032801707ca08cc2f688130f1207ea00fc021003e00cc008861d0476068c14d83490ba63144a8b4017803e008400b803305360d2411d8c5103f9005e01e8021003e0044007861d00ca005c4cc8a1b005228ea00bc0650ba63b5c00b403d8042007c00881a30c3a28a451e92cd00c900ee032823b0406572c21e81dd191100ce00f800f1a960dfcaed807100764f5433486e90dda157434581db1b160baa014c3e501320dca010cd1f0249007e00f800f0241007e008800f003e1a2c35980330d56002c0d1804100ea174c1ae835b0ae205d47e4800d010a0d240f28009056a0224066911b01521f0c3f7830922b5007e0928ae7265e003c010857b0c22029400f80290dd21bac33485990aba03641ae80c9060e055c1a380068053003c010857b0c222b9c99780110726002c06c886b0c3a03240328b5707da00a4308932f072621ac57380d90022199c07a86e705460a9c2ac8353048e198200fc00f004215ec308801115ce4cbc2f38b53003e002c07d823106561874123922d16ae01940d681fe803f003c010857b0c224cbc2f38b5304e6029457380110dd21bac333803d25620324153822b048e48b40778415003e094a010c00f0ae2021c01081f909e9008600781250ae2021c30e848700ca00445ab809305e202440408020812704940498086812b13941e785e08127003c2b8861d090e19bc0fa806500222d5c00f809188864b02043c5710022003c005861f0dd21bac3348087203609cc55e408f9d9a1b2476f40878c82004430e81a30082174c5d840678aca0752014c01f0cdd00860d680b2803f06b469840179446289c2168a2880231e441bf80110c2e002c3c8401180224c0430b82832a36019a008c61922aa004432a879126e6003c00b866f1a220fca00bc617053608ec008879126e61954007801700f2019462886b1003e339c301860f065a30ec1e6808f175e4fd200fc38f03f9005e03286171e1210f4155860f19cd004630c820d26e6019400880170b2e21ac30b801f1a3e04f200fc29b00ce0f940434017801a4dcc032857d001e185c00b8d51008209749b58809102241743e581ab095e526200bc0110c2e00343688065041a21ac14d83e5201d0046032800f002e00a404a80bd01964c0425e8011001a185c12b804107e212bc7db40118196003c05e84bd005210342b880170c2e1c7c29e81fe801f00942ba80370022497400740118ade0034012804108b615d41488037003e1b9c2be854f0fde20345a08011263d007e012856f001a01042ba864108b6189440f880d263e02fc008c2330259003e007864f0ade347c2ba8037111e1ba4086839106a60a140678265161e068c11d829b0692244a007c56f0bb9002e0488075001e004400f804100160e4c1c7857900420a7c1528ca5238e2c3400c8349223e4fd2010c5710af208ac06e86910d160c1c04383dd07ca0194158824b09e5002e008801f00160d9403a813702920684a8f80c6803f002c0078121130a068c00f8c6f071a0bfc1b081750ba600845e4824305e221ac11582110c76115c230800d04b6154ca1187ee804300442b8800b00220484007801f18de050c695838b071a01d4ace401f80160044090807524de007c2bc91d11a55007e0058011024201d43b8800f0872090c1e0868f0c7a15c46b8401180160044090800b06ca01d400f86cd02be048a00fc00b00ea003c008898503460d940108573003d00866878092803f003c0088985034603c42e9829f05d24244005836500ea008400f83c08023028402086cf00ea003c078829f054a025c17482d3001603cc07083c100221a441aa82410ad903862b980e081e7028402085d50d9e01d400780f1053e0a9404b82e905a6002c1b2801f0782038400580a1001e0d9402086cf0baa007c1b080f11f75007e14882f705fe03cc0c6801f1945028600780f1053e0bc415290910016024403a8393071e00cc487834910d61b9c308963d094a15ec0878fbb014206d40ab836127ea48cc1ed40f1801e002c048836500ea08ac0788393071e00cc09080410d9e03fc03a810f0ae6055c417823f0692014402393f4822f12bc03240f1801e002c1b280f100ea08ac08b81238d9a19f414781a10f0615cc0e84117930a068c2e9822b2a2d03c603a8365001608ac020827501fe15cc08b835501e1045e03a8365001608ac020827501fe003c048836102f202845ce410f860e175a07fd64d012503ce006825b04fe007c43640f1801a09d4005800f06c205d412d827f21fd03861b282ff06c21b4c7f181750e96060c143819e81bb11b41b040938126047a05ac1e901ba062a007c00f016a)))) (q (q (ReplayFast.packedGroup 6 0x142c02084fb2a7501ce78183dd199601cc05296991e11027602d820a80e73c1478180bf199501b60358c8680c7103c09a40558006011402080130aee14fa029cc87017a380a020c003008213ac00940418006004c29c80410006046430b80130d9215e429c8145002206fc0298135200e104c20880d5005a23fc04e40538006051400985390af231ac00180130d9219b41db4043815e000a00fc01f008501362088134807304c47388038809733bc780826d1ecd007e65880bf003d00f600186170825005e001861d0006012c00b86cb0d1213cc3579105002615e42ba820326de01b200bc0030096004c2bc857504062d6c01e8017081a03540898062807b000c2bc804b16b600f400985750406454c28884e70392185c208805526de02ccae4866d0cce43c4005812101a1005e001804b09e615e45ad803d002615d41018119002201cc8e380810182031469781050fee014c11d81bf0da2005c4cb808926f601340ac8e4280e7000c2798579002615d4101807300c70414384404b8006139402586c500c61a3ca5d8196812b185c0014063800613c4272804b0d8a0f3c41f80490af215d430b819700c643b405840638006004c101870880ab15d44ac82c1233a53da025c00311e6004c2bc857504061b2c35781532b9601b201ec03d009615e40ca806280a726fc4ea8093132500f62728d63007a08fc001805309ca00f42bc809f002615d4101811500d9014e0018d630d8a326430b8052809713cc2bc803d00960acc336863e8097000c02284f30af200f402586ad00aa3fbc0fa405581660624208404b808a13cc9b780b30096404413c404b89e600f42bc868f1285011630e8002807b000c30e8003003a00f427980450096185c208403d8006185c02a80490032006c2ba8579007a014e00180130d960d1c17f85791a7a025201ec00300261abc362803c8097014c028804b016619b4153409f80060fc447981530d5e03fc19186ca80c7000c30b806280e71394ae480b280c7000c34485750026080c0cb86cb07b2139c1938708802f12344d0400b8006004c1018ba68007000c0318011030a04f436680e68007000c008800b00e6018c0d7829b0d9a002c428905d000605bc80781190aea54440e0846f002e230a00accf91f1602fc7ca400b80161864001801504ba028a03ac25d1c99002e00180150536068c2e981392a2d000e031813b0016000c1f78541029a373c62182972a660a2a001c00300ea0cec001807500160fbc0e58541029a310ca9d82bc8017000c03a801100520a6caa880b48007004404f80030016075a001c011013e062c36680031a19027e0018011013e018c36680030022403c11a800b0559027e17180630301000e03183e9013e04b400880030315027e008800a8007075c08580030251027606e807180860294658404180261b24a388fbd076d00f60a9820300d900de06e8cb1017a007e7cb8e9d0a963e42006c00d19e202f47c2400d81960294679400b80e600f4038807b006e010413a800b019e0034348835d02ea027c00f86d30e96027412695bb0159027e01b8275019e01c403d8073045e047c0fb8b86801b00dc13a80cf00e201ec41987d900e600f4006822f1936047a006c0cf001a007eb348128801b033c03d804110a6200c369874b0baa002c04e801f01d20234b0481eb28e615f4006809e81d3042c143953a803f007c056400d848216ac0ba800c803f010403d86d30e96175404681eb003e15f4120800d02ea16ac126401f83d6002c83b809f0266007c15f409f83d61b4c3a581f105fe4ed41ad817504e60674238928e813b21447e785852b16068c04e86190a1d02763d78819021501ce01e807100f600dc13a80cf026e06dc4298183015a200c699403d80e201ec01b81a1026e064403980cf006e09d401e40738342033c0c0803704ea0522038c00b00e20bfc04f835a80e301cc0ba8037008209d4067809d00e21b4c3c492891565027601b80410baa15d407d8137015901ce01b80f280e308dc143808d01d100f60748142806f002c067828100e6592c1af8651006e00f40778070807b592c32895f3042221ac01e8bc8806f1944140829f04860bc401b90c7003a1fda01ec28106b60c1c1af80730182027447f803d11810526074801e8287524c0c640e981d2062a09ec235090619e45f240a3814604e63688118824b39947cf816302c233dc86c8ece82474c2ca7a877303e6077419e412181fa53d2087c09119e504363d4961681ff0f3c5ad40638af2018c06780b70da20fa4051c29b201d018e06781d7016e1b4409680630146068a031c0110316033c0eb80b70da24b7c2bb8c45023e115c2c082350da6464c03140fb8d9e131422d883300c620ac2bf81a8819f00442bb80b7019e03ec140800b06bd03ee06780f38082002c22d85d52b51033e0ba80750016033c36680fb0082592c34f864101e61b6442840fb8d9a3f7422d927d2a220912067c0b70da2033c020828100164984b25835f05ee1944329817d09ee4d4a067c5790316130c0678fe081bb03747cd40f3832208f404681a881e3321c05f8e0281d304cc0c040298aee15d407480290aee15d41f780131b1e08ec1f783ed04ba05fa077c2470fed03a607483ee81cf04ac0c040e19cca056476740dd9f42152c75040db8b0a0be40a5871c81b3) (q (ReplayFast.packedGroup 6 0x38404f800b00d615dc09d80311bfe003c076811327e900c6005806b0aee04ec070800f006200cc64380a3001e002c0358577006204ec070803300a6010c2e693f48067027c00540318ff20d2c1b580fe804b3dfc0658f80802b002c03580e107d9002e0228025001602545c190f3096a12ec027801480170254021804500d200cc005803f006201dc01e80f103e603cc1b58017044e0fb47bf8f8b0206031c2098f848063010c022803300d2002c119803e8017465411c90a3247e011c0058030807f3c2c063826b1e0a42947814033808a025402e90f3008600cc05080f90106031c135803e806700cc8ca8047001608fa019d38f054d00560198014807b0114024803d0112033c0504049807a012433680428093025401e826b018e01a407c8083007f01f462d8f84807b00f40678088807b0114078804900da00d404480250d1603445a39663186200f416c810b15dd00f602280890d0e03c4024803501a22d1cb318c310f8e00f45e287850ec208cc7b6803f04e1012607880350092018406b80c301e200d4022803d0112034413093db1ac6006c03e80331a910186030826300ef0344044406181e200d4024c009049e01240788035008a43cc044802501a22cc403d8087046619bc03b80e51e0a039c76d80aa80930124022866700d2010a024c0f1006a339c02480450a6901260048141027e17d49e2402580ba0124879804300c2031c135808901a203c47c2803d02060092030c44b00bb012404a806900862e0c0498032809302540788045011203440508f6d0122199c03b840700863e54242806900c2032c7c58fed0092335400580ed047e3b447c1885700b90286022866d008601a407c808300fa3e2c00e80cb18990246022809100d2010c5c180150127005c1f64091a1e619ba034c09100d203ac0878f948123024c135809119e1024e7c580a519f100960638f85094e12947c68f8f0b520092034c0c7017a33e2019c03319e602847c24033812602a4678400b803601fc0054027805e009c00d80688017005c062802f012a103cb0680b30cce03d4091801102020304015801b0c7e002c29388b3050a0a4c47f80b900660892005c0c5005e0254207960d016603d4080801b088a18fc3338123002203b40688089064a08a42c792df001502e606280c101a2037c2d180ed0b1e02e2080c0c5005e025420781010241048e25d8277016504866b180b2804300844f540138026048a01dc0130075000e12a8002822b004c37e4113802647fa088c0132935042e009847e820f004c6c841059922000a081c0130ee103fe009840a81fb2bac00140fb8026444a079c013261503c67f9800281df004cae240ed802649ba074c01321cd039e00991c281c314ec00140df8d8a000a06ec6c3000503463578002819f1ab400140cd8d56000a05fc539000502ee0098b80816b004c4e740b18026042a057c013073102b60098202814f004c580409980262932047c013149d0236364800281131b2c001408580262bfa03dc013160d01b60098b8a80d714dc0014069820e029a032c01301590156008803480870154767804500ca010c0a381b102490196009800300aa3b3c0218cf7225e381c0b48f9f00ca14dc2bc820280cb015476780450b9214fa02ac045008633dc0b5816513b63e7c70380ed022204d489b9007276643c406e80d5023253f4206404380863b3c02a8f9f02c2059c73291071c0d0156229804326de01fc0408e07003203040a880e08087000c02a947100ca14ec02140658026000ca38949b114e22ec0e9861b0205015688b909f28e2381c732815d08a63e7a021c0031f3e23640218e07220a39940b0816319ee445c767404382ce05a40ae8ecf19ee427c73240418006142c364808f109202fc765403f81523da201ac0030c3a004c52a803f14e629fc0448575004a07bc08b80350af226b201fc25d0b15009612e80130082009454884ff00d61cbc2bc8a0f113a00fa020c11f152204c404e4035825616e40348631290e1ffc40087fd055e07143a187810e62531499282fd061a0bec0b8817302da037c01a83770d021a0c3cb87950f321c9c10a873701764e4404c8065078e11640bd4025811203f46004021804201b401280430026047c08581eb0c02011404280cd24d61ff440383651f9e1ea43508641146a004c08581eb22322a7cb258040808700440368b25004a047c2b58020804b000c012804300aa29ca021c04300db004c0858055002229cc366802109f6079c03d806d023e04bc517407ba34e3232036c01114e601ec03684c50b123f8453740558026000c30e810b03ce0084095805480db0bfc34f9287056e0e34a028c5680ab08cc044806b20c20c42021c01302161b34046848d14690086010801117a10106a8e8b208043152453340138006004c3648020805328ec37d8a768043000c0208013004200a499e402180061874001804300da008402a804102760254009850b013e321c0518e0301e2021c268406d80060154020813b012a01b400940a381d65a6470080a51c0d00860018055008204ec04a80130042028c533806d8c3a01b2051c02100aa010472e402180061874010406d813e01b2010c00300420104009853f0052027204fd5cb1192020403f8e011c0e031400e80cb081e380a010c01100aa010401080030026) (ReplayFast.packedGroup 5 0xbfc913400380064aa48ba91a502a5001e0218c710019001693f903480070254003800b0026003c05f80050046000c03280b120aa002c28580a70d4a50bc3ea811d1f9e1f8400485050bea1a8401c4003800e004c00780050046002c05f850b000607bc2d987ff0fae007451b942f14690076005850b03de16cc3fe8fcf28d20152001c0070026003c0028023003a0094001800101b600c2012c00b017e142c01386cd2c7100760038013001e0014011800b0a16078c2ff4003800e004c0078023003a000a011c00b017e047c012802900460004594801d00650016003800b001e02fc0098005023e00f40128029007e000400e8b28807f047c0118028804b02ec04c8025010900f600580bf023e00a401e8033980200040198b28807b002c05f8023846610c2002c00b001e02fc009800500aa000e005800f017e008c03280b1000600e6008807a8007002c2858002806704140c9400385f21aa4260814b285e21f43ea878d00060c7c127806c8047003c01180318016142c01880cd17fa0822018c00b001e02fc01280010df62fa2012c11d0325008e00580bf004e008c2858024804f0044592402583de4ef430a80390fbe09b4086402396622c640668cce800b1b342c280650002001400e966916310076127836b00620022002c065146e0014533400f8026003c00e800b0af20fb41138cf1004606c4a2240239cc233c40ad8e00803b003c009800b003a091c0378023004a04d49d3866e804b02dc005806f260600440038d112b92487c06c80af004e242402893f500f2069c00f4023801601bc336804c803b003c6388007001e004c00e8ce70cda010c00580dd0cd2041c0048135004603bc20880b7001647c44b983d300e609a465883591f75008e8f88973081e0f5405b863725be21ac0be8070803b098c13080d71a2200bc6b180628027003c07b80110016232402190bf216a40a400d801d04c201149dc80c30182031407686bb081e00cc0f98f0501963c0a007c0070016003c05f80ad012a00f47aa938f26de440c04090b52b9a01fc46481191a12030c06080c50032010c47f92250022098c4bf81c301da002445c802500be032476180230572099c009828903bd00f604a800b001e001c05680bf007a07240c484ef108a09842088135008201cc00480fb022a09a410d403d800e02b49fa40338012002c01283170d2611d407e400f808a001c00740318c9650249ed804a801f14fc0054007812a00c4019800b00d615dc09d800f000e303c07681128067002c035857700660d2c1b180e1007a002412784fa807b4e3c7e48cbd0ec6022c15089b08067002c03585770276))) (q (ReplayFast.packedGroup 4 0x1c047849b016900060008117001100060038001000900260038005812a02ea000c011000602c402d8095000602c4003806d000a0002003c0070012002c001801114e5002e1198108801304c4005804500b6514c40887dd00121a0c26d400b808a025a004c05b09bd000e0018016800f1b3402280748007023400140058a1a0012001c0110016001c0708095001a000c00485c70269002600a80068007000c003800b01c2025406882ff04f1001e04a8045000e57240038009001600342b280e912064fd2004c00b000e5a64006853f00124ecc28f8119003e125c00784fd02a1003e006800b000e5a64004851f276614fc08c801f01823cb2004c0090006034417f84d68013003c001800700165a64006853f0d1a13242658127109e06fc12f80e300120b32007c003001614fc068802b0602489c270909c80134ecc0a8801f01aa0162003c003001a002c29f80d1000e0024015802f06021044913813509c6015a003c003001a034406980d70222104c09a800f13fa001c32987d10075003e00580670269002600180d104be50dc001825f0012213c005853f001a03449d9800f005a046c1818411250e15e401d8134801f4ecc0a8913701aa0464209813511c200da004c00301a20064004400d80060344040807f0186006c00c825f0013) (q (ReplayFast.packedGroup 1 0x140008007013a39c401a87ff0aee026c5454003800629b2004c00317d100160018007012a008441383631a45000602280010aee025400180b100b6) (ReplayFast.packedGroup 0 0x228095000e000400880090d9a123400140018022001405b8131012e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37321 : (runProg 6 (evenMask 217) (s37321,get4 s37321 0) p37321).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1.H4 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h38 h50 h64 h76 h84 h90 h93 h102 h107 h110 h114 h116 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u46 := (R u110 Z2348 110)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u54 := (R u62 (R u50 (R u38 Z2789 38) 50) 62)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have good : Claims4 f s37321 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3760,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z806 u76 76),Z5031,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1782,(R Z5801 u107 107),Z1782,Z1782⟩,⟨(R u116 Z2642 116),(R Z7129 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4071,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u93 Z1058 93),(R Z5165 u84 84),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1977,Z6734,Z1977,Z1977⟩,⟨(R u57 Z2946 57),Z7287,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4435 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1276 121),Z5438,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,Z6852,Z2207,Z2207⟩,⟨Z3333,(R Z7522 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z632,Z4671,Z632,Z632⟩,⟨Z1584,Z5633,Z1584,Z1584⟩,⟨Z2404,Z6979,Z2404,Z2404⟩,⟨Z3564,(R Z7734 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3806,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z851 65),(R Z5063 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1825,Z5837,Z1825,Z1825⟩,⟨Z2719,Z7154,Z2719,Z2719⟩⟩,⟨⟨Z290,(R Z4122 u84 84),Z290,Z290⟩,⟨(R Z1125 u118 118),(R Z5213 u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2018 71),(R Z6754 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3030 57),(R Z7357 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4494,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1369,Z5469,Z1369,Z1369⟩,⟨Z2253,Z6884,Z2253,Z2253⟩,⟨Z3388,Z7548,Z3388,Z3388⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4912 u84 84) u107 107),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5672 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2451,Z7031,Z2451,Z2451⟩,⟨Z3614,(R Z7760 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3859,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z5100 u84 84),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u116 Z1854 116),(R Z6131 u28 28),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2825,Z7206,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z320 71),(R Z4176 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),(R Z5268 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2086 57),Z6789,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7424 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4587,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1392,Z5493,Z1392,Z1392⟩,⟨(R (R Z2291 u76 76) u107 107),Z6904,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3451,(R Z7591 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u7 Z714 7),Z4962,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1674 1),Z5700,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2485,Z7064,Z2485,Z2485⟩,⟨Z3663,Z7824,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3881,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z967 u84 84),(R Z5134 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1911,Z6691,Z1911,Z1911⟩,⟨Z2866,(R Z7249 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R u7 Z338 7),(R Z4334 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1205 u56 56),Z5290,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u110 Z2163 110),Z6814,(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨Z3255,Z7471,Z3255,Z3255⟩⟩,⟨⟨(R u12 Z553 12),Z4630,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5610,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u110 Z2328 110),(R Z6936 u28 28),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3512,(R Z7646 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z751 71),Z4998,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u50 (R u38 Z1718 38) 50),Z5772,(R u50 (R u38 Z1718 38) 50),(R u50 (R u38 Z1718 38) 50)⟩,⟨(R Z2556 u114 114),Z7089,(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3775,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z810 u76 76),Z5037,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1791,(R Z5812 u107 107),Z1791,Z1791⟩,⟨(R u116 Z2646 116),(R Z7133 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4083,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,(R Z5171 u84 84),Z1076,Z1076⟩,⟨(R u7 Z1987 7),Z6739,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2956 121),Z7299,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4450,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u26 Z1296 26),Z5444,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2213,Z6858,Z2213,Z2213⟩,⟨Z3351,(R Z7526 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u93 Z644 93),Z4704,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1589,Z5645,Z1589,Z1589⟩,⟨Z2413,Z6988,Z2413,Z2413⟩,⟨Z3570,(R Z7743 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3822,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z859,(R Z5068 u84 84),Z859,Z859⟩,⟨Z1833,Z5848,Z1833,Z1833⟩,⟨(R Z2743 u54 54),Z7167,(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4131 u84 84),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1129,Z5220,Z1129,Z1129⟩,⟨(R u71 Z2023 71),Z6761,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3034 57),Z7398,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u26 Z446 26),Z4510,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1375,(R Z5474 u107 107),Z1375,Z1375⟩,⟨(R u12 Z2257 12),Z6888,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3427,Z7560,Z3427,Z3427⟩⟩,⟨⟨Z683,(R Z4917 u84 84),Z683,Z683⟩,⟨Z1638,(R Z5678 u107 107),Z1638,Z1638⟩,⟨Z2459,Z7040,Z2459,Z2459⟩,⟨Z3619,Z7778,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3863,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z921,(R (R Z5118 u84 84) u107 107),Z921,Z921⟩,⟨Z1859,Z6199,Z1859,Z1859⟩,⟨(R Z2850 u56 56),(R Z7217 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z325 71),Z4194,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),Z5273,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),Z6795,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u116 Z3117 116),Z7440,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4595 u107 107),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5504,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2295,Z6909,Z2295,Z2295⟩,⟨Z3456,(R Z7596 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z722 7),(R Z4982 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),(R Z5754 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u110 Z2493 110),Z7074,(R u110 Z2493 110),(R u110 Z2493 110)⟩,Z3675⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3886,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z973,(R Z5149 u84 84),Z973,Z973⟩,⟨(R Z1921 u102 102),Z6717,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7254 u28 28),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u7 Z342 7),Z4342,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u120 Z1212 120),Z5296,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2171,Z6831,Z2171,Z2171⟩,⟨(R (R Z3259 u125 125) u128 128),Z7494,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u12 Z561 12),Z4643,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1559,Z5616,Z1559,Z1559⟩,⟨Z2336,Z6941,Z2336,Z2336⟩,⟨Z3524,(R Z7690 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u12 Z771 12),Z5014,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u50 (R u38 Z1729 38) 50),Z5782,(R u50 (R u38 Z1729 38) 50),(R u50 (R u38 Z1729 38) 50)⟩,⟨(R (R (R u50 Z2584 50) u52 52) u58 58),Z7094,(R (R (R u50 Z2584 50) u52 52) u58 58),(R (R (R u50 Z2584 50) u52 52) u58 58)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3782,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z823 1),Z5047,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1815 u107 107),Z5819,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2651,Z7141,Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4091,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1088,(R Z5177 u84 84),Z1088,Z1088⟩,⟨(R u7 Z1995 7),Z6743,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2963 121),Z7303,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4463,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5449,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2245,Z6864,Z2245,Z2245⟩,⟨Z3372,Z7534,Z3372,Z3372⟩⟩,⟨⟨Z654,Z4719,Z654,Z654⟩,⟨(R u93 Z1594 93),Z5652,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2430,(R Z6996 u28 28),Z2430,Z2430⟩,⟨Z3579,(R Z7748 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u50 Z877 50),(R Z5089 u84 84),(R u50 Z877 50),(R u50 Z877 50)⟩,⟨Z1845,Z5865,Z1845,Z1845⟩,⟨Z2758,Z7189,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z308 7),(R Z4143 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1139 7),Z5239,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2055 u56 56),(R Z6769 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3055 121),Z7405,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),Z4559,(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨Z1381,(R Z5480 u107 107),Z1381,Z1381⟩,⟨(R u12 Z2261 12),Z6892,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3434,(R Z7568 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u110 Z691 110),Z4927,(R u110 Z691 110),(R u110 Z691 110)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5683,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7048,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3644,Z7799,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3873,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z935,(R Z5123 u84 84),Z935,Z935⟩,⟨(R u116 Z1863 116),(R Z6363 u28 28),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u120 Z2854 120),Z7222,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z329 71),Z4227,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),(R Z5278 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,Z6801,Z2136,Z2136⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7449 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4607 u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5589 u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2318 u46 46),(R Z6922 u28 28),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3498,Z7607,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z736 71),Z4987,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1698 65),(R Z5760 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2507,Z7079,Z2507,Z2507⟩,Z3694⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z3939 u107 107),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5155 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u38 Z1928 38),Z6723,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u57 Z2938 57),Z7267,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4352,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u120 Z1224 120),Z5308,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u110 Z2180 110),(R Z6840 u28 28),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3318,(R Z7502 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z4654,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R Z1576 u29 29),(R Z5621 u107 107),(R Z1576 u29 29),(R Z1576 u29 29)⟩,⟨(R u126 (R u110 Z2380 110) 126),Z6956,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3531,(R Z7696 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z778,Z5020,Z778,Z778⟩,⟨(R (R Z1761 u102 102) u114 114),(R Z5789 u107 107),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨Z2626,Z7100,Z2626,Z2626⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3789,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),Z5056,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1819,Z5830,Z1819,Z1819⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7148,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R u38 Z267 38),Z4114,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1103,(R Z5189 u84 84),Z1103,Z1103⟩,⟨(R u71 Z2010 71),Z6749,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3020 57),Z7347,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4478 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1361,(R Z5464 u107 107),Z1361,Z1361⟩,⟨(R u12 Z2249 12),Z6874,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3382,Z7541,Z3382,Z3382⟩⟩,⟨⟨(R Z674 u46 46),(R Z4906 u84 84),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1604,Z5667,Z1604,Z1604⟩,⟨Z2443,Z7019,Z2443,Z2443⟩,⟨Z3610,(R Z7753 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3840,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5094 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1849,Z5963,Z1849,Z1849⟩,⟨(R (R Z2767 u118 118) u125 125),Z7199,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4158 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1146 7),Z5248,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u120 Z2075 120),Z6780,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3071,Z7412,Z3071,Z3071⟩⟩,⟨⟨(R Z488 u76 76),Z4575,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1388,Z5487,Z1388,Z1388⟩,⟨Z2282,Z6896,Z2282,Z2282⟩,⟨Z3445,Z7584,Z3445,Z3445⟩⟩,⟨⟨Z705,Z4956,Z705,Z705⟩,⟨Z1659,Z5689,Z1659,Z1659⟩,⟨(R (R Z2480 u46 46) u64 64),Z7060,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3651,Z7808,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z88,Z3877,Z88,Z88⟩,⟨Z943,(R (R Z5129 u84 84) u107 107),Z943,Z943⟩,⟨(R u38 Z1873 38),Z6587,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u120 Z2859 120),Z7243,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z333 71),Z4322,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1193,(R Z5284 u107 107),Z1193,Z1193⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6808 u28 28),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R Z3232 u64 64),Z7464,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4618 u107 107),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u93 Z1490 93),Z5594,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u110 Z2322 110),Z6927,(R u110 Z2322 110),(R u110 Z2322 110)⟩,⟨Z3505,Z7623,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z745 71),(R Z4993 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),Z5766,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2518 57),(R Z7085 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3710⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4051 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1049 u29 29),(R (R Z5160 u84 84) u107 107),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R (R u38 Z1946 38) u46 46),Z6727,(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R u57 Z2942 57),Z7274,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4422,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5433,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2196,(R Z6844 u28 28),Z2196,Z2196⟩,⟨Z3323,Z7514,Z3323,Z3323⟩⟩,⟨⟨Z621,Z4666,Z621,Z621⟩,⟨(R u93 Z1580 93),Z5627,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u126 (R u110 Z2393 110) 126),Z6973,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨Z3547,Z7714,Z3547,Z3547⟩⟩,⟨⟨Z798,(R Z5025 u107 107),Z798,Z798⟩,⟨Z1765,(R Z5795 u107 107),Z1765,Z1765⟩,⟨(R Z2634 u52 52),(R Z7118 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3762,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z807 u76 76),Z5032,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1787,(R Z5807 u107 107),Z1787,Z1787⟩,⟨(R u116 Z2643 116),(R Z7130 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4074,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u93 Z1064 93),(R Z5167 u84 84),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u7 Z1981 7),Z6735,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2947 57),Z7291,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z386,Z4438,Z386,Z386⟩,⟨(R u121 Z1277 121),Z5439,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2209,Z6853,Z2209,Z2209⟩,⟨Z3337,(R Z7523 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u93 Z635 93),Z4695,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1585,Z5634,Z1585,Z1585⟩,⟨Z2406,Z6981,Z2406,Z2406⟩,⟨Z3566,(R Z7737 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3808,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z853 65),(R (R Z5064 u84 84) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1827,Z5843,Z1827,Z1827⟩,⟨Z2735,Z7155,Z2735,Z2735⟩⟩,⟨⟨Z294,(R Z4123 u84 84),Z294,Z294⟩,⟨(R (R Z1126 u94 94) u118 118),Z5215,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u71 Z2019 71),Z6756,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3031 57),(R Z7358 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z436,Z4495,Z436,Z436⟩,⟨Z1370,Z5471,Z1370,Z1370⟩,⟨Z2254,Z6885,Z2254,Z2254⟩,⟨Z3390,Z7549,Z3390,Z3390⟩⟩,⟨⟨Z679,(R Z4913 u84 84),Z679,Z679⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5673 u107 107),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2452 u107 107),Z7035,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3615,(R Z7763 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3860,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5101 u84 84),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1855,Z6155,Z1855,Z1855⟩,⟨Z2836,Z7211,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z321 71),(R Z4182 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),Z5269,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2089 57),Z6790,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u116 Z3105 116),(R Z7434 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z493,(R Z4590 u107 107),Z493,Z493⟩,⟨Z1393,Z5499,Z1393,Z1393⟩,⟨(R (R Z2292 u76 76) u107 107),Z6905,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3452,(R Z7592 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z716 7),Z4964,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1675 1),Z5703,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2487,Z7068,Z2487,Z2487⟩,⟨Z3670,Z7827,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3882,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z968 u84 84),(R Z5136 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1914,Z6699,Z1914,Z1914⟩,⟨Z2868,(R Z7250 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u7 Z339 7),(R Z4335 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1206 u56 56),Z5291,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2164,Z6815,Z2164,Z2164⟩,⟨Z3256,Z7483,Z3256,Z3256⟩⟩,⟨⟨(R u12 Z555 12),Z4631,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5612,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u110 Z2330 110),Z6938,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3517,(R Z7647 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z758,Z5000,Z758,Z758⟩,⟨(R u38 Z1723 38),Z5773,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u50 Z2570 50),Z7090,(R u50 Z2570 50),(R u50 Z2570 50)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3776,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z811,Z5038,Z811,Z811⟩,⟨Z1797,(R Z5813 u107 107),Z1797,Z1797⟩,⟨(R u116 Z2647 116),(R Z7134 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4086 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,(R Z5173 u84 84),Z1077,Z1077⟩,⟨(R u7 Z1990 7),Z6740,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2957 121),Z7300,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4451,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5445 u107 107),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2242,Z6859,Z2242,Z2242⟩,⟨Z3353,(R Z7527 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z647,Z4706,Z647,Z647⟩,⟨(R u93 Z1590 93),Z5646,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2423,(R Z6993 u28 28),Z2423,Z2423⟩,⟨Z3572,(R Z7744 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z864,(R Z5069 u84 84),Z864,Z864⟩,⟨Z1836,Z5849,Z1836,Z1836⟩,⟨(R Z2744 u54 54),(R Z7178 u28 28),(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4138 u84 84),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1132 7),Z5235,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2030,Z6765,Z2030,Z2030⟩,⟨(R u121 Z3045 121),Z7400,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),(R Z4554 u107 107),(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨Z1376,(R Z5476 u107 107),Z1376,Z1376⟩,⟨(R u12 Z2258 12),Z6889,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3428,Z7561,Z3428,Z3428⟩⟩,⟨⟨(R u110 Z685 110),(R Z4919 u84 84),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1640,(R Z5679 u107 107),Z1640,Z1640⟩,⟨Z2461,(R Z7043 u28 28),Z2461,Z2461⟩,⟨Z3620,Z7779,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3864,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z922,(R Z5119 u84 84),Z922,Z922⟩,⟨(R u116 Z1860 116),Z6219,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2851,Z7219,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z326 71),Z4203,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),Z5275,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),(R Z6796 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z7445 u28 28),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4602 u107 107),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5505,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2310,Z6911,Z2310,Z2310⟩,⟨Z3458,Z7601,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z723 7),Z4983,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),(R Z5756 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u110 Z2495 110),Z7075,(R u110 Z2495 110),(R u110 Z2495 110)⟩,Z3677⟩⟩,⟨⟨⟨Z141,(R Z3903 u84 84),Z141,Z141⟩,⟨Z976,(R Z5150 u84 84),Z976,Z976⟩,⟨(R Z1922 u102 102),Z6718,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u120 Z2914 120),(R Z7256 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 Z343 7),Z4343,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u120 Z1217 120),Z5297,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u110 Z2173 110),Z6832,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7496,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u12 Z564 12),Z4644,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1560,(R Z5617 u107 107),Z1560,Z1560⟩,⟨Z2339,Z6942,Z2339,Z2339⟩,⟨Z3525,(R Z7692 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z774,Z5016,Z774,Z774⟩,⟨Z1753,Z5784,Z1753,Z1753⟩,⟨(R (R (R u50 Z2585 50) u54 54) u58 58),Z7096,(R (R (R u50 Z2585 50) u54 54) u58 58),(R (R (R u50 Z2585 50) u54 54) u58 58)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3783,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z825 1),Z5049,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1816 u107 107),Z5821,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2656,Z7145,Z2656,Z2656⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4095,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5185 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),Z6744,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7314,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),Z4466,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1341,Z5450,Z1341,Z1341⟩,⟨(R u12 Z2246 12),Z6865,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3375,Z7535,Z3375,Z3375⟩⟩,⟨⟨Z657,Z4730,Z657,Z657⟩,⟨(R u93 Z1595 93),(R Z5663 u107 107),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2435,(R Z6997 u28 28),Z2435,Z2435⟩,⟨Z3606,(R Z7749 u28 28),Z3606,Z3606⟩⟩⟩,⟨⟨⟨Z35,Z3833,Z35,Z35⟩,⟨(R u50 (R u26 Z879 26) 50),(R Z5090 u84 84),(R u50 (R u26 Z879 26) 50),(R u50 (R u26 Z879 26) 50)⟩,⟨Z1846,Z5868,Z1846,Z1846⟩,⟨Z2761,(R Z7192 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z309 7),(R Z4150 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1141 7),Z5240,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u120 Z2062 120),Z6772,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z3057 121),Z7407,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u26 Z459 26),Z4562,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1384,Z5481,Z1384,Z1384⟩,⟨(R u12 Z2262 12),Z6893,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3437,(R Z7578 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u110 Z693 110),Z4933,(R u110 Z693 110),(R u110 Z693 110)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5685,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7049,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3645,Z7800,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z938,(R Z5125 u84 84),Z938,Z938⟩,⟨(R u116 Z1864 116),Z6419,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u120 Z2855 120),Z7223,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z330 71),Z4248,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1182,(R Z5280 u107 107),Z1182,Z1182⟩,⟨Z2145,Z6802,Z2145,Z2145⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),(R Z7450 u28 28),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4614 u107 107),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u93 Z1484 93),Z5590,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2319 u46 46),Z6924,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3500,Z7608,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z739 71),Z4989,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1700 65),Z5761,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u50 Z2509 50) 57),Z7082,(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩,Z3696⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3967,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1023,(R Z5156 u84 84),Z1023,Z1023⟩,⟨(R u38 Z1931 38),Z6724,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u57 Z2939 57),Z7268,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4362,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u120 Z1228 120),Z5309,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2186 u122 122),(R Z6841 u28 28),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3319,Z7505,Z3319,Z3319⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4655,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R Z1577 u29 29),(R Z5623 u107 107),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u126 (R u110 Z2384 110) 126),(R Z6961 u28 28),(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3534,Z7701,Z3534,Z3534⟩⟩,⟨⟨Z782,(R Z5021 u107 107),Z782,Z782⟩,⟨(R Z1762 u114 114),(R Z5791 u107 107),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2629,Z7102,Z2629,Z2629⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3801,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z845 65),(R Z5058 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1820,Z5831,Z1820,Z1820⟩,⟨(R u116 Z2700 116),Z7149,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨Z268,Z4115,Z268,Z268⟩,⟨Z1105,(R Z5192 u84 84),Z1105,Z1105⟩,⟨(R u71 Z2012 71),Z6750,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3021 57),(R Z7354 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4483,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1363 u28 28),Z5465,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2250,Z6875,Z2250,Z2250⟩,⟨Z3384,Z7542,Z3384,Z3384⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4908 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1606,Z5668,Z1606,Z1606⟩,⟨(R Z2448 u107 107),Z7022,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3611,(R Z7754 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3841,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5095 u84 84),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u116 Z1850 116),Z6031,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7202,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4162 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),(R Z5249 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u120 Z2076 120),Z6782,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7413 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4582,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1389,Z5489,Z1389,Z1389⟩,⟨Z2285,Z6897,Z2285,Z2285⟩,⟨Z3446,(R Z7588 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z707 7),(R Z4957 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),Z5691,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u110 Z2481 110),Z7061,(R u110 Z2481 110),(R u110 Z2481 110)⟩,⟨Z3653,Z7809,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3878,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z956,(R Z5130 u84 84),Z956,Z956⟩,⟨(R u38 Z1879 38),Z6615,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u120 Z2860 120),Z7244,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z334,Z4323,Z334,Z334⟩,⟨Z1199,Z5285,Z1199,Z1199⟩,⟨(R Z2160 u58 58),Z6810,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R Z3233 u64 64),Z7465,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4619 u107 107),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5596,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u110 Z2323 110),Z6928,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3506,Z7627,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z746 71),Z4994,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1706,Z5767,Z1706,Z1706⟩,⟨(R u121 Z2544 121),Z7086,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3712⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4055,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u93 Z1051 93),(R (R Z5161 u84 84) u107 107),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R (R (R u38 Z1948 38) u46 46) u54 54),Z6731,(R (R (R u38 Z1948 38) u46 46) u54 54),(R (R (R u38 Z1948 38) u46 46) u54 54)⟩,⟨(R u57 Z2943 57),Z7275,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4431,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5434 u107 107),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2198,(R Z6845 u28 28),Z2198,Z2198⟩,⟨Z3325,Z7515,Z3325,Z3325⟩⟩,⟨⟨(R Z625 u29 29),Z4667,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1581 93),Z5628,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u110 (R Z2396 u102 102) 110),Z6976,(R u110 (R Z2396 u102 102) 110),(R u110 (R Z2396 u102 102) 110)⟩,⟨Z3548,Z7723,Z3548,Z3548⟩⟩,⟨⟨Z800,(R Z5027 u107 107),Z800,Z800⟩,⟨Z1767,(R Z5797 u107 107),Z1767,Z1767⟩,⟨(R Z2635 u52 52),Z7121,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3763,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z808,Z5034,Z808,Z808⟩,⟨Z1788,(R Z5809 u107 107),Z1788,Z1788⟩,⟨(R u116 Z2644 116),(R Z7131 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z194,Z4075,Z194,Z194⟩,⟨(R u93 Z1067 93),(R Z5168 u84 84),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u7 Z1984 7),Z6737,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u57 Z2948 57) u58 58),Z7293,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z387,Z4439,Z387,Z387⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5441,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2210,Z6856,Z2210,Z2210⟩,⟨Z3339,(R Z7524 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u93 Z637 93),Z4702,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1586,Z5636,Z1586,Z1586⟩,⟨Z2407,(R Z6982 u28 28),Z2407,Z2407⟩,⟨Z3568,(R Z7741 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3818,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z854 65),(R Z5065 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1829,Z5845,Z1829,Z1829⟩,⟨(R Z2740 u54 54),Z7158,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4124 u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5217,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u71 Z2021 71),Z6757,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3032 57),(R Z7359 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z440,Z4500,Z440,Z440⟩,⟨Z1372,Z5472,Z1372,Z1372⟩,⟨(R u12 Z2255 12),Z6886,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3424,Z7557,Z3424,Z3424⟩⟩,⟨⟨Z680,(R Z4914 u84 84),Z680,Z680⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5675 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2453 u107 107),Z7038,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3616,(R Z7765 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z917,(R Z5115 u84 84),Z917,Z917⟩,⟨(R u116 Z1856 116),Z6183,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R Z2848 u56 56),Z7212,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4186 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),Z5270,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2095 57),Z6793,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u116 Z3106 116),Z7436,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u12 Z497 12),(R Z4591 u107 107),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1427,Z5501,Z1427,Z1427⟩,⟨(R (R Z2293 u76 76) u107 107),Z6906,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3454,(R Z7593 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z719 7),Z4979,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1678 1),Z5704,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2489,Z7069,Z2489,Z2489⟩,⟨Z3672,Z7843,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3883,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z969,(R Z5137 u84 84),Z969,Z969⟩,⟨(R Z1919 u102 102),Z6713,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2877,(R Z7252 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R u7 Z340 7),Z4338,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1207 u56 56),Z5293,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u110 Z2167 110),Z6818,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨Z3257,Z7485,Z3257,Z3257⟩⟩,⟨⟨(R u12 Z557 12),Z4635,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1553,Z5613,Z1553,Z1553⟩,⟨Z2332,Z6939,Z2332,Z2332⟩,⟨Z3519,(R Z7649 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u12 Z765 12),(R Z5012 u107 107),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R u50 (R u38 Z1724 38) 50),Z5779,(R u50 (R u38 Z1724 38) 50),(R u50 (R u38 Z1724 38) 50)⟩,⟨(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58),Z7091,(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3778,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z814 1),Z5040,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1813 u107 107),(R Z5816 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u116 Z2648 116),(R Z7136 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4087 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,(R Z5174 u84 84),Z1079,Z1079⟩,⟨(R u7 Z1992 7),Z6741,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),Z7301,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z401 1),Z4455,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5446,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2243,Z6860,Z2243,Z2243⟩,⟨Z3357,(R Z7528 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z652,Z4707,Z652,Z652⟩,⟨(R u93 Z1591 93),Z5648,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2425,(R Z6994 u28 28),Z2425,Z2425⟩,⟨Z3574,(R Z7745 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3824,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u50 (R u26 Z873 26) 50),(R Z5071 u84 84),(R u50 (R u26 Z873 26) 50),(R u50 (R u26 Z873 26) 50)⟩,⟨(R Z1839 u52 52),Z5852,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2745,Z7182,Z2745,Z2745⟩⟩,⟨⟨(R u7 Z302 7),(R Z4139 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1135 7),Z5237,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2035,Z6766,Z2035,Z2035⟩,⟨(R u121 Z3046 121),(R Z7401 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4555 u107 107),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1378,(R Z5477 u107 107),Z1378,Z1378⟩,⟨Z2259,Z6890,Z2259,Z2259⟩,⟨Z3430,Z7563,Z3430,Z3430⟩⟩,⟨⟨(R u110 Z687 110),(R Z4920 u84 84),(R u110 Z687 110),(R u110 Z687 110)⟩,⟨Z1649,Z5680,Z1649,Z1649⟩,⟨Z2463,Z7045,Z2463,Z2463⟩,⟨Z3621,Z7795,Z3621,Z3621⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z924,(R Z5120 u84 84),Z924,Z924⟩,⟨(R u116 Z1861 116),Z6231,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u120 Z2852 120),Z7220,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z327 71),Z4215,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1172 71),Z5276,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),Z6798,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7446 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z519,(R Z4603 u107 107),Z519,Z519⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5508,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2313,Z6912,Z2313,Z2313⟩,⟨Z3469,Z7602,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z725 7),Z4984,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),(R Z5757 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2498,Z7077,Z2498,Z2498⟩,Z3689⟩⟩,⟨⟨⟨Z153,Z3915,Z153,Z153⟩,⟨Z982,(R Z5152 u84 84),Z982,Z982⟩,⟨Z1923,Z6719,Z1923,Z1923⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7265,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u7 Z344 7),Z4350,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1222,Z5305,Z1222,Z1222⟩,⟨(R u110 Z2175 110),Z6835,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7497,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4646,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1563,(R Z5618 u107 107),Z1563,Z1563⟩,⟨(R Z2347 u125 125),(R Z6949 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3528,(R Z7693 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u12 Z776 12),Z5017,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R (R Z1759 u102 102) u114 114),Z5785,(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58),(R Z7097 u28 28),(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3784,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z827 1),Z5052,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1817 u107 107),Z5822,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2665,Z7146,Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4103,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5186 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),Z6745,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3018,(R Z7322 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z421 65),Z4467,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1355,Z5452,Z1355,Z1355⟩,⟨Z2247,Z6866,Z2247,Z2247⟩,⟨Z3376,Z7536,Z3376,Z3376⟩⟩,⟨⟨Z663,Z4731,Z663,Z663⟩,⟨Z1597,Z5664,Z1597,Z1597⟩,⟨Z2437,Z7003,Z2437,Z2437⟩,⟨Z3608,(R Z7750 u28 28),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3835,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u50 (R u26 Z882 26) 50),(R Z5092 u84 84),(R u50 (R u26 Z882 26) 50),(R u50 (R u26 Z882 26) 50)⟩,⟨(R u116 Z1847 116),Z5871,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2764,Z7195,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z312 7),(R Z4151 u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1143 7),Z5243,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 Z2064 120),Z6773,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z3059 121),Z7408,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z484,Z4570,Z484,Z484⟩,⟨Z1386,Z5484,Z1386,Z1386⟩,⟨Z2279,Z6894,Z2279,Z2279⟩,⟨Z3441,Z7581,Z3441,Z3441⟩⟩,⟨⟨(R u110 Z696 110),Z4935,(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R Z1657 u128 128),Z5686,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7050,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3647,Z7802,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z940,(R Z5126 u84 84),Z940,Z940⟩,⟨Z1866,Z6435,Z1866,Z1866⟩,⟨(R u120 Z2856 120),Z7224,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z331 71),Z4318,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1183,(R Z5281 u107 107),Z1183,Z1183⟩,⟨Z2151,Z6803,Z2151,Z2151⟩,⟨Z3211,Z7461,Z3211,Z3211⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4615 u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u93 Z1485 93),Z5591,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2320 u46 46),Z6925,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3501,Z7613,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z740 71),Z4990,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1701 65),Z5763,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 (R u50 Z2512 50) 57),Z7083,(R u57 (R u50 Z2512 50) 57),(R u57 (R u50 Z2512 50) 57)⟩,Z3707⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3971,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1044 u29 29),(R (R Z5157 u84 84) u107 107),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u38 Z1937 38),Z6725,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u57 Z2940 57),Z7269,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4366,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1229 u84 84),Z5312,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2191,(R Z6842 u28 28),Z2191,Z2191⟩,⟨Z3321,Z7508,Z3321,Z3321⟩⟩,⟨⟨Z599,Z4656,Z599,Z599⟩,⟨Z1578,(R Z5624 u107 107),Z1578,Z1578⟩,⟨(R u126 (R u110 Z2386 110) 126),Z6968,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨Z3545,Z7705,Z3545,Z3545⟩⟩,⟨⟨Z787,(R Z5022 u107 107),Z787,Z787⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z5792 u107 107),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2632,Z7103,Z2632,Z2632⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3803,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z847 65),(R Z5060 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1822,Z5833,Z1822,Z1822⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7151,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨Z285,Z4118,Z285,Z285⟩,⟨Z1108,Z5210,Z1108,Z1108⟩,⟨(R u71 Z2013 71),Z6751,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3022 57),(R Z7355 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4484,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1364 u28 28),Z5466,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u12 Z2251 12),Z6878,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3385,Z7543,Z3385,Z3385⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4909 u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1614,Z5670,Z1614,Z1614⟩,⟨(R Z2449 u107 107),Z7024,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3612,(R Z7756 u28 28),Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z5097 u84 84),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u116 Z1852 116),Z6051,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7204,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4163 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1149 7),Z5250,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2078 u102 102),(R Z6783 u28 28),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7419,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4583,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1390,Z5490,Z1390,Z1390⟩,⟨(R Z2289 u107 107),Z6898,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3447,(R Z7589 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z710 7),Z4958,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),Z5692,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u110 Z2482 110),Z7062,(R u110 Z2482 110),(R u110 Z2482 110)⟩,⟨Z3658,Z7812,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3879,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z964 u84 84),(R Z5131 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1897,Z6639,Z1897,Z1897⟩,⟨Z2862,Z7245,Z2862,Z2862⟩⟩,⟨⟨(R u7 Z335 7),Z4330,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1203,Z5287,Z1203,Z1203⟩,⟨(R (R Z2161 u46 46) u58 58),Z6811,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R Z3234 u64 64),Z7469,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u12 Z550 12),Z4621,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5608 u107 107),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u110 Z2325 110),Z6934,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3508,(R Z7633 u28 28),Z3508,Z3508⟩⟩,⟨⟨(R u71 Z748 71),Z4995,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1712,Z5769,Z1712,Z1712⟩,⟨(R u121 Z2550 121),Z7087,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3713⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4062,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u93 Z1054 93),(R (R Z5163 u84 84) u107 107),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R (R u38 Z1949 38) u46 46) u54 54),Z6732,(R (R (R u38 Z1949 38) u46 46) u54 54),(R (R (R u38 Z1949 38) u46 46) u54 54)⟩,⟨(R u57 Z2944 57),Z7278,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4432,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5435,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2200,(R Z6847 u28 28),Z2200,Z2200⟩,⟨Z3326,Z7517,Z3326,Z3326⟩⟩,⟨⟨(R u93 Z628 93),Z4668,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u93 Z1582 93),Z5630,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2401,Z6977,Z2401,Z2401⟩,⟨Z3550,Z7727,Z3550,Z3550⟩⟩,⟨⟨Z804,(R Z5028 u107 107),Z804,Z804⟩,⟨Z1773,(R Z5798 u107 107),Z1773,Z1773⟩,⟨(R Z2637 u52 52),Z7124,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3764,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z809 u76 76),Z5035,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1790,(R Z5810 u107 107),Z1790,Z1790⟩,⟨(R u116 Z2645 116),(R Z7132 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4082,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1072,(R Z5170 u84 84),Z1072,Z1072⟩,⟨(R u7 Z1986 7),(R Z6738 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2955 121),(R Z7297 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4443,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5442,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2212,Z6857,Z2212,Z2212⟩,⟨Z3341,(R Z7525 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u93 Z641 93),Z4703,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1588,Z5637,Z1588,Z1588⟩,⟨Z2408,Z6986,Z2408,Z2408⟩,⟨Z3569,(R Z7742 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3821,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z856 65),(R Z5066 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1831,Z5846,Z1831,Z1831⟩,⟨(R Z2741 u54 54),Z7163,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4130 u84 84),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5218,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u71 Z2022 71),Z6760,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3033 57),Z7364,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u26 (R u12 Z443 12) 26),Z4506,(R u26 (R u12 Z443 12) 26),(R u26 (R u12 Z443 12) 26)⟩,⟨Z1373,(R Z5473 u107 107),Z1373,Z1373⟩,⟨Z2256,Z6887,Z2256,Z2256⟩,⟨Z3425,Z7558,Z3425,Z3425⟩⟩,⟨⟨(R u110 Z682 110),(R Z4916 u84 84),(R u110 Z682 110),(R u110 Z682 110)⟩,⟨Z1637,(R Z5676 u107 107),Z1637,Z1637⟩,⟨Z2454,Z7039,Z2454,Z2454⟩,⟨Z3618,(R Z7767 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3862,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z919,(R Z5117 u84 84),Z919,Z919⟩,⟨(R u116 Z1858 116),(R Z6195 u28 28),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R Z2849 u56 56),Z7216,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4187 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),Z5272,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2115 121),Z6794,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3107,Z7439,Z3107,Z3107⟩⟩,⟨⟨(R u12 Z499 12),(R Z4594 u107 107),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5502,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2294 u76 76),(R Z6907 u28 28),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3455,(R Z7594 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u7 Z720 7),Z4981,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1680,(R Z5753 u107 107),Z1680,Z1680⟩,⟨(R u110 Z2491 110),(R Z7072 u28 28),(R u110 Z2491 110),(R u110 Z2491 110)⟩,Z3674⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3885,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z971,(R (R Z5148 u84 84) u107 107),Z971,Z971⟩,⟨(R Z1920 u102 102),Z6716,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z7253 u28 28),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u7 Z341 7),Z4339,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1210,Z5294,Z1210,Z1210⟩,⟨(R u110 Z2169 110),(R Z6829 u28 28),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7491 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u12 Z559 12),Z4642,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1558,Z5615,Z1558,Z1558⟩,⟨Z2334,Z6940,Z2334,Z2334⟩,⟨Z3521,(R Z7688 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u12 Z770 12),Z5013,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u50 Z1726 50),Z5781,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58),Z7092,(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3780,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z817 1),Z5041,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1814,Z5818,Z1814,Z1814⟩,⟨(R u116 Z2649 116),Z7137,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4090,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1082,(R Z5176 u84 84),Z1082,Z1082⟩,⟨(R u7 Z1993 7),Z6742,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),Z7302,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4462,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5447,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2244,Z6863,Z2244,Z2244⟩,⟨Z3359,(R Z7530 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z653,Z4713,Z653,Z653⟩,⟨(R u93 Z1592 93),Z5649,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2427,(R Z6995 u28 28),Z2427,Z2427⟩,⟨Z3575,(R Z7747 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3825,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u26 Z875 26),(R Z5072 u84 84),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R Z1844 u52 52),Z5864,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2757,Z7188,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z304 7),(R Z4142 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1137 7),(R Z5238 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u38 Z2041 38),Z6768,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u121 Z3048 121),Z7402,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u26 (R u12 Z454 12) 26),Z4558,(R u26 (R u12 Z454 12) 26),(R u26 (R u12 Z454 12) 26)⟩,⟨Z1379,(R Z5479 u107 107),Z1379,Z1379⟩,⟨(R u12 Z2260 12),(R Z6891 u28 28),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3433,Z7565,Z3433,Z3433⟩⟩,⟨⟨Z689,Z4925,Z689,Z689⟩,⟨(R (R Z1654 u94 94) u128 128),Z5682,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2472,Z7046,Z2472,Z2472⟩,⟨Z3642,Z7798,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z926,(R Z5122 u84 84),Z926,Z926⟩,⟨Z1862,Z6279,Z1862,Z1862⟩,⟨(R u120 Z2853 120),Z7221,(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4219 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),(R Z5277 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2131 u107 107),Z6799,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7448 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4604 u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5588,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2316 u46 46),Z6920,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3475,Z7605,Z3475,Z3475⟩⟩,⟨⟨(R u71 Z733 71),Z4986,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1695 65),(R Z5759 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2505 u128 128),Z7078,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3691⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3935,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5153 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u38 Z1925 38),Z6720,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z7266,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),Z4351,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u120 Z1223 120),Z5306,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2177,(R Z6839 u28 28),Z2177,Z2177⟩,⟨Z3317,Z7498,Z3317,Z3317⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4647,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R Z1574 u29 29),(R Z5620 u107 107),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u126 (R u110 Z2377 110) 126),Z6955,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3530,(R Z7694 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u12 Z777 12),Z5019,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1760 u102 102),Z5788,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2613,Z7099,Z2613,Z2613⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3786,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z840 65),Z5053,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1818,Z5828,Z1818,Z1818⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7147,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨Z247,Z4107,Z247,Z247⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5188 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2007 71),Z6747,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3019 57),Z7337,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4474,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,Z5453,Z1358,Z1358⟩,⟨Z2248,Z6869,Z2248,Z2248⟩,⟨Z3378,Z7539,Z3378,Z3378⟩⟩,⟨⟨(R Z673 u30 30),(R Z4904 u84 84),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1598,Z5665,Z1598,Z1598⟩,⟨Z2441,Z7009,Z2441,Z2441⟩,⟨Z3609,(R Z7751 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3837,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u50 (R u26 Z884 26) 50),(R (R Z5093 u84 84) u107 107),(R u50 (R u26 Z884 26) 50),(R u50 (R u26 Z884 26) 50)⟩,⟨Z1848,Z5959,Z1848,Z1848⟩,⟨(R (R Z2766 u118 118) u125 125),Z7198,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4154 u84 84) u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1145 7),Z5245,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 Z2073 120),Z6779,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R Z3069 u107 107),Z7410,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4571,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1387,Z5486,Z1387,Z1387⟩,⟨Z2280,Z6895,Z2280,Z2280⟩,⟨Z3443,Z7583,Z3443,Z3443⟩⟩,⟨⟨(R Z699 u94 94),Z4954,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5688,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R Z2479 u64 64),(R Z7058 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3649,Z7803,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z87,Z3876,Z87,Z87⟩,⟨Z942,(R Z5128 u84 84),Z942,Z942⟩,⟨Z1871,(R Z6559 u28 28),Z1871,Z1871⟩,⟨(R u120 Z2858 120),Z7240,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z332 71),Z4319,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1187,(R Z5283 u107 107),Z1187,Z1187⟩,⟨(R (R Z2157 u46 46) u58 58),Z6807,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3231,Z7463,Z3231,Z3231⟩⟩,⟨⟨(R Z545 u107 107),(R Z4617 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u93 Z1487 93),Z5593,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2321,Z6926,Z2321,Z2321⟩,⟨Z3503,Z7614,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z742 71),Z4992,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),Z5764,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 (R u50 Z2515 50) 57),Z7084,(R u57 (R u50 Z2515 50) 57),(R u57 (R u50 Z2515 50) 57)⟩,Z3708⟩⟩,⟨⟨⟨Z164,(R Z4049 u84 84),Z164,Z164⟩,⟨Z1046,(R (R Z5158 u84 84) u107 107),Z1046,Z1046⟩,⟨(R (R (R u38 Z1945 38) u46 46) u54 54),Z6726,(R (R (R u38 Z1945 38) u46 46) u54 54),(R (R (R u38 Z1945 38) u46 46) u54 54)⟩,⟨(R u57 Z2941 57),Z7273,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4367,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1235,Z5431,Z1235,Z1235⟩,⟨Z2194,(R Z6843 u28 28),Z2194,Z2194⟩,⟨Z3322,(R Z7512 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R Z620 u29 29),Z4659,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R Z1579 u29 29),Z5625,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u126 (R u110 Z2390 110) 126),(R Z6972 u28 28),(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3546,Z7708,Z3546,Z3546⟩⟩,⟨⟨Z794,(R Z5024 u107 107),Z794,Z794⟩,⟨(R (R Z1764 u102 102) u114 114),(R Z5794 u107 107),(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,⟨Z2633,Z7107,Z2633,Z2633⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3805,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z849 65),(R Z5061 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1823,Z5834,Z1823,Z1823⟩,⟨(R u116 (R (R Z2716 u84 84) u114 114) 116),Z7153,(R u116 (R (R Z2716 u84 84) u114 114) 116),(R u116 (R (R Z2716 u84 84) u114 114) 116)⟩⟩,⟨⟨Z287,Z4119,Z287,Z287⟩,⟨(R (R Z1124 u94 94) u118 118),Z5212,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u71 Z2016 71),Z6753,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3029 57),(R Z7356 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4486,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1365 u28 28),Z5468,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u12 Z2252 12),Z6880,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3386,Z7547,Z3386,Z3386⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4911 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5671,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2450 u107 107),Z7026,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3613,(R Z7759 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3858,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5098 u84 84),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1853,Z6115,Z1853,Z1853⟩,⟨(R Z2771 u125 125),(R Z7205 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4172 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),Z5257,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,Z6786,Z2083,Z2083⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7420,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z491 u90 90),Z4586,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1391,Z5492,Z1391,Z1391⟩,⟨(R (R Z2290 u76 76) u107 107),Z6900,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3449,(R Z7590 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z713 7),Z4959,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1672 1),Z5698,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u110 Z2484 110),Z7063,(R u110 Z2484 110),(R u110 Z2484 110)⟩,⟨Z3661,Z7823,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3880,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z966 u84 84),(R Z5133 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1909,Z6659,Z1909,Z1909⟩,⟨Z2865,(R Z7248 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R u7 Z337 7),Z4331,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1204 u56 56),Z5288,(R Z1204 u56 56),(R Z1204 u56 56)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6813,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3254,Z7470,Z3254,Z3254⟩⟩,⟨⟨(R u12 Z551 12),Z4623,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5609,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u110 Z2326 110),Z6935,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3509,Z7639,Z3509,Z3509⟩⟩,⟨⟨(R u71 Z749 71),Z4997,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u50 Z1715 50),Z5770,(R u50 Z1715 50),(R u50 Z1715 50)⟩,⟨(R u121 Z2551 121),Z7088,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3715⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4063,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1056,(R (R Z5164 u84 84) u107 107),Z1056,Z1056⟩,⟨(R (R (R u38 Z1950 38) u46 46) u54 54),Z6733,(R (R (R u38 Z1950 38) u46 46) u54 54),(R (R (R u38 Z1950 38) u46 46) u54 54)⟩,⟨(R u57 Z2945 57),Z7283,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4434 u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5436,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2204,Z6849,Z2204,Z2204⟩,⟨Z3328,Z7518,Z3328,Z3328⟩⟩,⟨⟨(R u93 Z631 93),Z4670,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u93 Z1583 93),Z5631,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2402,Z6978,Z2402,Z2402⟩,⟨Z3563,(R Z7733 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R Z805 u76 76),Z5029,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1779,(R Z5800 u107 107),Z1779,Z1779⟩,⟨(R u116 Z2640 116),(R Z7128 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3759⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37321 ok37321)
