import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s33563 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342673) (lf 57349) (lf 57349)) (node (lf 15100813469) (lf 117654589980683) (lf 15100813469) (lf 15100813469)) (node (lf 15638143175) (lf 8265105215404137693238) (lf 15638143175) (lf 15638143175)) (node (lf 13134604257418382180388) (lf 828753600833699860) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 106507) (lf 3219847) (lf 106507) (lf 106507)) (node (lf 11745452195) (lf 1026915283510263852) (lf 11745452195) (lf 11745452195)) (node (lf 12396716473473078771728) (lf 8855401031261475225664) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 132507192074417) (lf 8781650062872800903194) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1543675923) (lf 123154631229480) (lf 1543675923) (lf 1543675923)) (node (lf 864788446912544912) (lf 1008900880973791272) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426882133) (lf 936833392740794394) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153058410315055288) (lf 891817190964641830) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14563942537) (lf 116553870163979) (lf 14563942537) (lf 14563942537)) (node (lf 864796144030826654) (lf 8855256905078282829868) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510338135) (lf 8191020978444014092300) (lf 6510338135) (lf 6510338135)) (node (lf 3178785) (lf 1071984267951456326) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597573) (lf 3473755) (lf 1597573) (lf 1597573)) (node (lf 15235063971) (lf 1026943867054456843) (lf 15235063971) (lf 15235063971)) (node (lf 1044953874094915720) (lf 9150611981338590085174) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16712016101) (lf 855775198732140566) (lf 16712016101) (lf 16712016101))) (node (node (lf 774704907278172292) (lf 9060532235) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 97318390292621) (lf 117658213859386) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698602707) (lf 963886875335639124) (lf 14698602707) (lf 14698602707)) (node (lf 9445818463007429755056) (lf 891817190561988640) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1243039678052057092) (lf 864785690750451723) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12013838485) (lf 123151745237032) (lf 12013838485) (lf 12013838485)) (node (lf 15101272277) (lf 855765302187819016) (lf 15101272277) (lf 15101272277)) (node (lf 17249018081) (lf 936849889374634032) (lf 17249018081) (lf 17249018081))) (node (node (lf 711654513434574986) (lf 131950724382778) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 869299194036617376) (lf 9150449846254446313516) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1008928926708908190) (lf 1044919785340747788) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3244331))) (node (node (node (lf 2483134469) (lf 3457381) (lf 2483134469) (lf 2483134469)) (node (lf 15369347237) (lf 1080989264223535204) (lf 15369347237) (lf 15369347237)) (node (lf 6241787917) (lf 1080980466318344250) (lf 6241787917) (lf 6241787917)) (node (lf 1941613) (lf 8781623039076013375510) (lf 1941613) (lf 1941613))) (node (node (lf 1433739) (lf 117658214260822) (lf 1433739) (lf 1433739)) (node (lf 3154468903) (lf 981901277469032532) (lf 3154468903) (lf 3154468903)) (node (lf 990910679573217428) (lf 981902373356781654) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1728691) (lf 1044928583044513828) (lf 1728691) (lf 1728691))) (node (node (lf 14295408773) (lf 1116987273641295879) (lf 14295408773) (lf 14295408773)) (node (lf 105015642742935) (lf 1026937269984591912) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610379350219) (lf 1044926382142177288) (lf 122610379350219) (lf 122610379350219)) (node (lf 3514795) (lf 107764891713604) (lf 3514795) (lf 3514795))) (node (node (lf 990879889489035404) (lf 1026926274868150283) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15235342531) (lf 8412724198492798189612) (lf 15235342531) (lf 15235342531)) (node (lf 123710025212121) (lf 7305676342096147333132) (lf 123710025212121) (lf 123710025212121)) (lf 3391803))) (node (node (node (lf 73735) (lf 3482023) (lf 73735) (lf 73735)) (node (lf 100066766635142) (lf 105563585773608) (lf 100066766635142) (lf 100066766635142)) (node (lf 6375989319) (lf 1080989262411497530) (lf 6375989319) (lf 6375989319)) (node (lf 7584211023) (lf 7674638252865355120666) (lf 7584211023) (lf 7584211023))) (node (node (lf 5435957257) (lf 136349911810055) (lf 5435957257) (lf 5435957257)) (node (lf 62126769446959) (lf 1117012564825276506) (lf 62126769446959) (lf 62126769446959)) (node (lf 135804250415303) (lf 1080983764853375066) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130743) (lf 7305703377987562766374) (lf 16712130743) (lf 16712130743))) (node (node (lf 10134659209) (lf 1008906381149601846) (lf 10134659209) (lf 10134659209)) (node (lf 2039993) (lf 123152148201512) (lf 2039993) (lf 2039993)) (node (lf 761947) (lf 127556100620296) (lf 761947) (lf 761947)) (node (lf 3326223) (lf 999913478834339920) (lf 3326223) (lf 3326223))) (node (node (lf 14966579351) (lf 116557293076564) (lf 14966579351) (lf 14966579351)) (node (lf 12027664488512300269574) (lf 1080963973643714614) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9445746397716005126304) (lf 999903580276899852) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3227975)))) (node (node (node (node (lf 548869) (lf 3473749) (lf 548869) (lf 548869)) (node (lf 15100813457) (lf 1080981567642140758) (lf 15100813457) (lf 15100813457)) (node (lf 15638077637) (lf 9150548930943806783542) (lf 15638077637) (lf 15638077637)) (node (lf 130307497435301) (lf 7305703368091958116372) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1155211) (lf 3441021) (lf 1155211) (lf 1155211)) (node (lf 26941055131661) (lf 100066027585590) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101206673) (lf 981890278728876096) (lf 15101206673) (lf 15101206673)) (node (lf 132507057856721) (lf 7674593220167616217120) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10403094675) (lf 125353654517800) (lf 10403094675) (lf 10403094675)) (node (lf 1080969475564880016) (lf 1116987273641295912) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1549304248486510676) (lf 127554489851942) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 893021) (lf 8781587019075087368230) (lf 893021) (lf 893021))) (node (node (lf 972865490509791368) (lf 117657073008698) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 175926223011888) (lf 1008900880973905964) (lf 175926223011888) (lf 175926223011888)) (node (lf 6376087631) (lf 6493929530858903093260) (lf 6376087631) (lf 6376087631)) (node (lf 3326241) (lf 1044957173300052048) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1204363) (lf 3211615) (lf 1204363) (lf 1204363)) (node (lf 12013887651) (lf 123154631278688) (lf 12013887651) (lf 12013887651)) (node (lf 6107553867) (lf 954868679756480570) (lf 6107553867) (lf 6107553867)) (node (lf 16040960203) (lf 104465953898518) (lf 16040960203) (lf 16040960203))) (node (node (lf 647185) (lf 94568470110252) (lf 647185) (lf 647185)) (node (lf 130304007577765) (lf 10469818426) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698569875) (lf 9150566961834990714964) (lf 14698569875) (lf 14698569875)) (node (lf 974947) (lf 999903581619077152) (lf 974947) (lf 974947))) (node (node (lf 10537312403) (lf 963864884028997643) (lf 10537312403) (lf 10537312403)) (node (lf 11946721428) (lf 136347495383080) (lf 11946721428) (lf 11946721428)) (node (lf 16711885013) (lf 828747002958528520) (lf 16711885013) (lf 16711885013)) (node (lf 17248821441) (lf 1071957878195994672) (lf 17248821441) (lf 17248821441))) (node (node (lf 981871590588432522) (lf 954868683179196480) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1153027619828400288) (lf 8412670155297269645356) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 53332690051161) (lf 8781370831999322030092) (lf 53332690051161) (lf 53332690051161)) (lf 3375405))) (node (node (node (lf 9463472261) (lf 3408231) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 131950455947366) (lf 1368103) (lf 1368103)) (node (lf 12249124504285802479684) (lf 117654589980730) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 893029) (lf 7674566195271317061658) (lf 893029) (lf 893029))) (node (node (lf 1695879) (lf 119857237549146) (lf 1695879) (lf 1695879)) (node (lf 11879702695) (lf 1080980469271363668) (lf 11879702695) (lf 11879702695)) (node (lf 1761367) (lf 8855446079352376918102) (lf 1761367) (lf 1761367)) (node (lf 958549) (lf 1044931881579446308) (lf 958549) (lf 958549))) (node (node (lf 10256632915856606773254) (lf 100064618299446) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651925158) (lf 981902372551442472) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245066955) (lf 7305703361494888349704) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211529) (lf 118760007991384) (lf 3211529) (lf 3211529))) (node (node (lf 6375612447) (lf 1080969471201902603) (lf 6375612447) (lf 6375612447)) (node (lf 1613893) (lf 1026915279886385196) (lf 1613893) (lf 1613893)) (node (lf 141302345490649) (lf 8781415867995595816972) (lf 141302345490649) (lf 141302345490649)) (lf 3522875))) (node (node (node (lf 1122439) (lf 3473779) (lf 1122439) (lf 1122439)) (node (lf 22542605918217) (lf 123155772080168) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448519) (lf 1117024657037197370) (lf 14027448519) (lf 14027448519)) (node (lf 16175194287) (lf 909828290133966874) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731940489) (lf 94567060045864) (lf 9731940489) (lf 9731940489)) (node (lf 35737416572945) (lf 1117015863360159840) (lf 35737416572945) (lf 35737416572945)) (node (lf 135804653068487) (lf 8855464099248444571744) (lf 135804653068487) (lf 135804653068487)) (node (lf 1693419988264583256) (lf 1044931881713664038) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12416458903) (lf 1026920779927552054) (lf 12416458903) (lf 12416458903)) (node (lf 1414163272302936090) (lf 1080989262411497512) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 15101305051) (lf 5903624713299868942348) (lf 15101305051) (lf 15101305051)) (node (lf 3326229) (lf 1071975470918910040) (lf 3326229) (lf 3326229))) (node (node (lf 53330676293649) (lf 1080980468130512980) (lf 53330676293649) (lf 53330676293649)) (node (lf 98531217821735768159698950) (lf 8043645207327418089526) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6913040483) (lf 8781559983183671934988) (lf 6913040483) (lf 6913040483)) (lf 3162443)))) (node (node (node (node (lf 286739) (lf 3490135) (lf 286739) (lf 286739)) (node (lf 1335331) (lf 1008926169741606923) (lf 1335331) (lf 1335331)) (node (lf 15637979273) (lf 8855419040162426601526) (lf 15637979273) (lf 15637979273)) (node (lf 1062977070777794724) (lf 7674755343157132083220) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 1155085) (lf 3359103) (lf 1155085) (lf 1155085)) (node (lf 33538393350157) (lf 981884784794615862) (lf 33538393350157) (lf 33538393350157)) (node (lf 5839167571) (lf 1008911876493148224) (lf 5839167571) (lf 5839167571)) (node (lf 141303419314353) (lf 7305703374689027883040) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12013723795) (lf 136348502523944) (lf 12013723795) (lf 12013723795)) (node (lf 3691405347) (lf 1008906378532012072) (lf 3691405347) (lf 3691405347)) (node (lf 136903762043093) (lf 15570763893) (lf 136903762043093) (lf 136903762043093)) (node (lf 2105581) (lf 1044931881982099498) (lf 2105581) (lf 2105581))) (node (node (lf 972878685320413320) (lf 123154631229498) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 106115691389105) (lf 1116987273641410604) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025195727) (lf 6125012663782550487052) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260711) (lf 1071984269562069086) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597587) (lf 3342687) (lf 1597587) (lf 1597587)) (node (lf 55528088969251) (lf 1117015861950873696) (lf 55528088969251) (lf 55528088969251)) (node (lf 14698504387) (lf 1026926274868150330) (lf 14698504387) (lf 14698504387)) (node (lf 16040878251) (lf 1071957876451164182) (lf 16040878251) (lf 16040878251))) (node (node (lf 647199) (lf 10470088762) (lf 647199) (lf 647199)) (node (lf 1062946280693907620) (lf 963875883843240000) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48933972254741) (lf 9150593983432754987092) (lf 48933972254741) (lf 48933972254741)) (node (lf 811059) (lf 1044953871543894048) (lf 811059) (lf 811059))) (node (node (lf 1286293) (lf 1008900880973791243) (lf 1286293) (lf 1286293)) (node (lf 1396180759362289686) (lf 1008911876090232872) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 2040025) (lf 1044923083607244808) (lf 2040025) (lf 2040025)) (node (lf 3227907) (lf 127556100948016) (lf 3227907) (lf 3227907))) (node (node (lf 86322065875085) (lf 963875882433953856) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033746499) (lf 8412679162496524402732) (lf 5033746499) (lf 5033746499)) (node (lf 53332690018337) (lf 828753600296828940) (lf 53332690018337) (lf 53332690018337)) (lf 3178801))) (node (node (node (lf 10000375941) (lf 3162479) (lf 10000375941) (lf 10000375941)) (node (lf 56628540153895) (lf 136347495743499) (lf 56628540153895) (lf 56628540153895)) (node (lf 1695823) (lf 119853613269050) (lf 1695823) (lf 1695823)) (node (lf 1941733) (lf 828755800259641370) (lf 1941733) (lf 1941733))) (node (node (lf 7600842271574581133446) (lf 125354795368459) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819226795) (lf 1026938373254447190) (lf 12819226795) (lf 12819226795)) (node (lf 47834326425623) (lf 1080981565830119510) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147479) (lf 127555698196516) (lf 8121147479) (lf 8121147479))) (node (node (lf 10671546515) (lf 864791188308672523) (lf 10671546515) (lf 10671546515)) (node (lf 12953526455) (lf 1080981565829988392) (lf 12953526455) (lf 12953526455)) (node (lf 999920078253867210) (lf 104465953783816) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326217) (lf 909834889216999492) (lf 3326217) (lf 3326217))) (node (node (lf 10805829787) (lf 963886877550231636) (lf 10805829787) (lf 10805829787)) (node (lf 15369543875) (lf 1116987273641771052) (lf 15369543875) (lf 15369543875)) (node (lf 141302345490593) (lf 104465953816588) (lf 141302345490593) (lf 141302345490593)) (lf 3440961))) (node (node (node (lf 1122313) (lf 3375481) (lf 1122313) (lf 1122313)) (node (lf 1333088032240467976) (lf 136349911810088) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14966972619) (lf 8412670166292385923136) (lf 14966972619) (lf 14966972619)) (node (lf 62129856716849) (lf 909831588668850202) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10805715081) (lf 9328607272) (lf 10805715081) (lf 10805715081)) (node (lf 91880723694654925561987088) (lf 131951865233510) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9076798002144061571270) (lf 9150666047623862812768) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303956299993) (lf 891813892429758502) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 14564139159) (lf 1080963975456096310) (lf 14564139159) (lf 14564139159)) (node (lf 4094124077) (lf 1117024657037197352) (lf 4094124077) (lf 4094124077)) (node (lf 15101304989) (lf 6493920523659648335884) (lf 15101304989) (lf 15101304989)) (node (lf 3277079) (lf 972886383914582086) (lf 3277079) (lf 3277079))) (node (node (lf 10625756967207516225552) (lf 981902375571374166) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 963883583311200390) (lf 8855301946572114755638) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15369789635) (lf 8781650055176219508748) (lf 15369789635) (lf 15369789635)) (lf 3391821)))) (node (node (node (node (lf 1106053) (lf 3342681) (lf 1106053) (lf 1106053)) (node (lf 3422904355) (lf 1080983764853276683) (lf 3422904355) (lf 3422904355)) (node (lf 15638143113) (lf 8855446061760190873654) (lf 15638143113) (lf 15638143113)) (node (lf 13208400238163494748198) (lf 828750302432985110) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 6346382602072256233604) (lf 3473791) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 90673421238059478307651596) (lf 1080963976596946998) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14430150867) (lf 9150611986836148224064) (lf 14430150867) (lf 14430150867)) (node (lf 9445818464107210014896) (lf 891813892027105312) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 7748434236364146507923) (lf 819749699509993516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388643) (lf 1116992771199516712) (lf 12282388643) (lf 12282388643)) (node (lf 15101272279) (lf 5460866824533992112136) (lf 15101272279) (lf 15101272279)) (node (lf 210014640652382) (lf 972881984525893674) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10404369013426501148682) (lf 6845579275) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 106115288670369) (lf 8265006130714777223212) (lf 106115288670369) (lf 106115288670369)) (node (lf 122610245099679) (lf 7305604284502109274124) (lf 122610245099679) (lf 122610245099679)) (lf 3457321))) (node (node (node (lf 1409359877) (lf 3514795) (lf 1409359877) (lf 1409359877)) (node (lf 11611185315) (lf 125351171489803) (lf 11611185315) (lf 11611185315)) (node (lf 5033730061) (lf 981901273039798330) (lf 5033730061) (lf 5033730061)) (node (lf 130857723248810) (lf 999903580947988502) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1302673) (lf 105563585773579) (lf 1302673) (lf 1302673)) (node (lf 1433647) (lf 105563586084928) (lf 1433647) (lf 1433647)) (node (lf 102762974726246480931749908) (lf 1080980466318491732) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023635) (lf 6494001601647080685604) (lf 2023635) (lf 2023635))) (node (node (lf 1745045) (lf 94564845453319) (lf 1745045) (lf 1745045)) (node (lf 101717107859607) (lf 1116998268757737512) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765570287955625000986) (lf 1044925282630533128) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3318163) (lf 8781541988576371720240) (lf 3318163) (lf 3318163))) (node (node (lf 720662262378037388) (lf 981890277923356683) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161584323) (lf 8412697176895033917484) (lf 14161584323) (lf 14161584323)) (node (lf 53332287299617) (lf 1044926382410612748) (lf 53332287299617) (lf 53332287299617)) (lf 3408183))) (node (node (node (lf 13221666949) (lf 3375473) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 1117024658312331376) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449747535) (lf 123152148201530) (lf 7449747535) (lf 7449747535)) (node (lf 15906676909) (lf 7969759136447480545306) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288473613) (lf 10470121574) (lf 3288473613) (lf 3288473613)) (node (lf 16040583343) (lf 1008926173768187994) (lf 16040583343) (lf 16040583343)) (node (lf 119311441748167) (lf 9150593986731289870426) (lf 119311441748167) (lf 119311441748167)) (node (lf 974903) (lf 127556100849700) (lf 974903) (lf 974903))) (node (node (lf 14429905047) (lf 963870381587218443) (lf 14429905047) (lf 14429905047)) (node (lf 136902151184567) (lf 119853613269032) (lf 136902151184567) (lf 136902151184567)) (node (lf 999919527894007962) (lf 999900281473581064) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211535) (lf 999907981276201030) (lf 3211535) (lf 3211535))) (node (node (lf 10671579287) (lf 1008922873824018516) (lf 10671579287) (lf 10671579287)) (node (lf 15369543813) (lf 981884780365168694) (lf 15369543813) (lf 15369543813)) (node (lf 141302345375905) (lf 891817189219811340) (lf 141302345375905) (lf 141302345375905)) (lf 3547567))) (node (node (node (lf 1188972292932182022) (lf 3473785) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 10994466657705893576714) (lf 954857689472204844) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 16040845519) (lf 8043744292016778559552) (lf 16040845519) (lf 16040845519)) (node (lf 132507192107241) (lf 7969903251635556663322) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14027071633) (lf 117656804573224) (lf 14027071633) (lf 14027071633)) (node (lf 132503030849709) (lf 864785690750451752) (lf 132503030849709) (lf 132503030849709)) (node (lf 9076798002144061472918) (lf 1117024657037197414) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956185273) (lf 999900283486847014) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12416360585) (lf 105562176487482) (lf 12416360585) (lf 12416360585)) (node (lf 864796144030826654) (lf 7896026213243641315372) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690034775) (lf 7305577262904345001996) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195163) (lf 999913479236993104) (lf 3195163) (lf 3195163))) (node (node (lf 15100813471) (lf 1008923973604081750) (lf 15100813471) (lf 15100813471)) (node (lf 13356277897) (lf 8412670160794827784246) (lf 13356277897) (lf 13356277897)) (node (lf 1876069) (lf 6272586620770541846548) (lf 1876069) (lf 1876069)) (lf 3178833))))) (node (node (node (node (node (lf 90117) (lf 3375445) (lf 90117) (lf 90117)) (node (lf 106113677893777) (lf 117657073139798) (lf 106113677893777) (lf 106113677893777)) (node (lf 14564253833) (lf 8412679167994082541622) (lf 14564253833) (lf 14564253833)) (node (lf 125909316706469) (lf 855775198597922836) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 221195) (lf 3375485) (lf 221195) (lf 221195)) (node (lf 783720904639398026) (lf 94568469807148) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 15101206735) (lf 9150548936441364922432) (lf 15101206735) (lf 15101206735)) (node (lf 141303419363537) (lf 855774099891585056) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1812111379) (lf 125351036780551) (lf 1812111379) (lf 1812111379)) (node (lf 1080969475564880044) (lf 1026915279751708712) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 66526963769431) (lf 999883787524096026) (lf 66526963769431) (lf 66526963769431)) (node (lf 1121531562716496056) (lf 936853187238428710) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14564139169) (lf 116557561364538) (lf 14564139169) (lf 14564139169)) (node (lf 105015575691422) (lf 9150404810258172526636) (lf 105015575691422) (lf 105015575691422)) (node (lf 6510338127) (lf 1044916486805815308) (lf 6510338127) (lf 6510338127)) (node (lf 3211553) (lf 8191291228506517274698) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1204359) (lf 3490139) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 1026943869671735392) (lf 11476983971) (lf 11476983971)) (node (lf 1044953874766020744) (lf 1080963973644075062) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 16712081641) (lf 855780696290361366) (lf 16712081641) (lf 16712081641))) (node (node (lf 139275) (lf 10470088744) (lf 139275) (lf 139275)) (node (lf 95119232770189) (lf 119857237147706) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134467) (lf 9150548947436481200212) (lf 14430134467) (lf 14430134467)) (node (lf 974965) (lf 909831589071503392) (lf 974965) (lf 974965))) (node (node (lf 151738241949700) (lf 954857688062918700) (lf 151738241949700) (lf 151738241949700)) (node (lf 12416491669) (lf 125351036928040) (lf 12416491669) (lf 12416491669)) (node (lf 15101272277) (lf 828744803935240200) (lf 15101272277) (lf 15101272277)) (node (lf 17249018049) (lf 972878686393663536) (lf 17249018049) (lf 17249018049))) (node (node (lf 8043492070650799079562) (lf 136348502523962) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1153027620231119024) (lf 7896161321232462676012) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1008928926440472734) (lf 8781343810401557757964) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3260715))) (node (node (node (lf 4630618117) (lf 3506533) (lf 4630618117) (lf 4630618117)) (node (lf 125905692565637) (lf 1117018060974129252) (lf 125905692565637) (lf 125905692565637)) (node (lf 7315529741) (lf 1117009263874179130) (lf 7315529741) (lf 7315529741)) (node (lf 7584194661) (lf 1071984264730230806) (lf 7584194661) (lf 7584194661))) (node (node (lf 1695883) (lf 117658213859339) (lf 1695883) (lf 1695883)) (node (lf 7449468971) (lf 1008922875233304660) (lf 7449468971) (lf 7449468971)) (node (lf 972894631594852500) (lf 9150566962934502342742) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 135255098540210) (lf 828759099465662500) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1237015) (lf 1116987274648551468) (lf 1237015) (lf 1237015)) (node (lf 135802505322647) (lf 116555078336552) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610379350171) (lf 855777396815904776) (lf 122610379350171) (lf 122610379350171)) (node (lf 3547567) (lf 108864403341382) (lf 3547567) (lf 3547567))) (node (node (lf 1302559) (lf 105562176798784) (lf 1302559) (lf 1302559)) (node (lf 14161633475) (lf 1008900881376870444) (lf 14161633475) (lf 14161633475)) (node (lf 123710025212113) (lf 7453250294686092181516) (lf 123710025212113) (lf 123710025212113)) (lf 3440955))) (node (node (node (lf 188423) (lf 3506545) (lf 188423) (lf 188423)) (node (lf 100067236438150) (lf 116558702215208) (lf 100067236438150) (lf 100067236438150)) (node (lf 7449731143) (lf 1117018059967332410) (lf 7449731143) (lf 7449731143)) (node (lf 7584210991) (lf 8191147086930162090010) (lf 7584210991) (lf 7584210991))) (node (node (lf 3288604689) (lf 136349911933048) (lf 3288604689) (lf 3288604689)) (node (lf 35737416605737) (lf 1026943870812586080) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311441649815) (lf 1117012562409209946) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577650871) (lf 7674638259462424887334) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416376981) (lf 1008906378532012043) (lf 12416376981) (lf 12416376981)) (node (lf 16711688377) (lf 1080987063388209192) (lf 16711688377) (lf 16711688377)) (node (lf 6510321749) (lf 1071961174046523400) (lf 6510321749) (lf 6510321749)) (node (lf 3178773) (lf 127557308973136) (lf 3178773) (lf 3178773))) (node (node (lf 14966841503) (lf 116555078336523) (lf 14966841503) (lf 14966841503)) (node (lf 12027736546106338197510) (lf 1116992771199549494) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9445746397715736690848) (lf 7453376395475658784780) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3260743)))) (node (node (node (node (lf 155659) (lf 3490133) (lf 155659) (lf 155659)) (node (lf 15101075617) (lf 1117010364392734806) (lf 15101075617) (lf 15101075617)) (node (lf 14027366537) (lf 8265123229802647207990) (lf 14027366537) (lf 14027366537)) (node (lf 1062977070778040516) (lf 7969786154746709934100) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 1269899) (lf 3473789) (lf 1269899) (lf 1269899)) (node (lf 24741897609229) (lf 864791194482769974) (lf 24741897609229) (lf 24741897609229)) (node (lf 16174948497) (lf 8855419045659984740416) (lf 16174948497) (lf 16174948497)) (node (lf 132507057856689) (lf 1044926383752790048) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12013707411) (lf 9328967720) (lf 12013707411) (lf 12013707411)) (node (lf 1080969475564863632) (lf 100059450884136) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1549304248956297302) (lf 101166881873968) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 892989) (lf 1044957170481479718) (lf 892989) (lf 892989))) (node (node (lf 972878685320429716) (lf 119852807700491) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 175926223011872) (lf 1026915279751823404) (lf 175926223011872) (lf 175926223011872)) (node (lf 6376087583) (lf 828744804203675660) (lf 6376087583) (lf 6376087583)) (node (lf 3195173) (lf 1071984268622544976) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335435) (lf 3244383) (lf 1335435) (lf 1335435)) (node (lf 15235113123) (lf 1080987064931844192) (lf 15235113123) (lf 15235113123)) (node (lf 12175256455500754599946) (lf 963875879145439290) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906660555) (lf 891813891356016662) (lf 15906660555) (lf 15906660555))) (node (node (lf 90119) (lf 100066028216374) (lf 90119) (lf 90119)) (node (lf 130304007577741) (lf 131951865233466) (lf 130304007577741) (lf 130304007577741)) (node (lf 8043744303020015894674) (lf 8412724220483030745172) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 974931) (lf 1071961175657136160) (lf 974931) (lf 974931))) (node (node (lf 117108525670547) (lf 981879282806915083) (lf 117108525670547) (lf 117108525670547)) (node (lf 12349374612) (lf 954868679756480552) (lf 12349374612) (lf 12349374612)) (node (lf 16711950553) (lf 7453178234893030866952) (lf 16711950553) (lf 16711950553)) (node (lf 1157561459784024256) (lf 909831590145245232) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 88521223397525) (lf 954868679756480523) (lf 88521223397525) (lf 88521223397525)) (node (lf 1597507) (lf 954857685848326188) (lf 1597507) (lf 1597507)) (node (lf 53332690051153) (lf 855774098549407756) (lf 53332690051153) (lf 53332690051153)) (lf 3391789))) (node (node (node (lf 10000343173) (lf 3424615) (lf 10000343173) (lf 10000343173)) (node (lf 30239321546787) (lf 131948912361483) (lf 30239321546787) (lf 30239321546787)) (node (lf 12249124504285802479628) (lf 1117010363385823290) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 7315693613) (lf 828753601236353050) (lf 7315693613) (lf 7315693613))) (node (node (lf 1433759) (lf 123155772080139) (lf 1433759) (lf 1433759)) (node (lf 12819243183) (lf 1117009266290393172) (lf 12819243183) (lf 12819243183)) (node (lf 52232775721031) (lf 9150593984532266614870) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023543) (lf 104465954013220) (lf 2023543) (lf 2023543))) (node (node (lf 10256777031044682629126) (lf 100059450884107) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076653869361651925142) (lf 1008923970718318632) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245066907) (lf 7969786148149640167432) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227913) (lf 122058542874718) (lf 3227913) (lf 3227913))) (node (node (lf 2080595991) (lf 1116998269764829248) (lf 2080595991) (lf 2080595991)) (node (lf 6778691653) (lf 8855464070661142249516) (lf 6778691653) (lf 6778691653)) (node (lf 123710025179297) (lf 828759097855049740) (lf 123710025179297) (lf 123710025179297)) (lf 3350935))) (node (node (node (lf 1237127) (lf 3506547) (lf 1237127) (lf 1237127)) (node (lf 26940786663433) (lf 125354795368488) (lf 26940786663433) (lf 26940786663433)) (node (lf 14966989007) (lf 7896161332227578953792) (lf 14966989007) (lf 14966989007)) (node (lf 131957436039342) (lf 936849887898239002) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 10805715085) (lf 100064886702120) (lf 10805715085) (lf 10805715085)) (node (lf 62126769446953) (lf 125354795384932) (lf 62126769446953) (lf 62126769446953)) (node (lf 122609976533143) (lf 9150612004428334268512) (lf 122609976533143) (lf 122609976533143)) (node (lf 206716307161204) (lf 8781442903887011250214) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14563942551) (lf 100064887095350) (lf 14563942551) (lf 14563942551)) (node (lf 11584825526706189451290) (lf 1117018059967332392) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 14832853205) (lf 6051198665889813790732) (lf 14832853205) (lf 14832853205)) (node (lf 3162391) (lf 127558248497246) (lf 3162391) (lf 3162391))) (node (node (lf 1297071879269629968) (lf 1117009264881107028) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 13893165251) (lf 8265006136212335362102) (lf 13893165251) (lf 13893165251)) (node (lf 6778806339) (lf 8781587004781436207116) (lf 6778806339) (lf 6778806339)) (lf 3195211)))) (node (node (node (node (lf 548883) (lf 3178841) (lf 548883) (lf 548883)) (node (lf 2617548835) (lf 1008926172627337306) (lf 2617548835) (lf 2617548835)) (node (lf 15638143185) (lf 9150566945342316298294) (lf 15638143185) (lf 15638143185)) (node (lf 61029808136231) (lf 828747003898052630) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 9887652990688889487364) (lf 3383707) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 90671650296583557193433100) (lf 1008906382558887990) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 6107603027) (lf 9150593972437638709312) (lf 6107603027) (lf 6107603027)) (node (lf 132506789224625) (lf 8191147090228696973344) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14161207443) (lf 136347495235595) (lf 14161207443) (lf 14161207443)) (node (lf 1499315) (lf 1026920777309929512) (lf 1499315) (lf 1499315)) (node (lf 14564384981) (lf 130854232694894) (lf 14564384981) (lf 14564384981)) (node (lf 2105565) (lf 104465954062378) (lf 2105565) (lf 2105565))) (node (node (lf 1269787) (lf 125353386082362) (lf 1269787) (lf 1269787)) (node (lf 106115691389089) (lf 7822284272944942678060) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025195679) (lf 6272586616372495335436) (lf 123710025195679) (lf 123710025195679)) (lf 3309863))) (node (node (node (lf 1597603) (lf 3408225) (lf 1597603) (lf 1597603)) (node (lf 55528357437477) (lf 1117015860944044043) (lf 55528357437477) (lf 55528357437477)) (node (lf 981897982089117834) (lf 105559961894970) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040681643) (lf 891817189890899990) (lf 16040681643) (lf 16040681643))) (node (node (lf 81605370723245044590002182) (lf 10469457931) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062946280693907596) (lf 981890282352754752) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 51132995510293) (lf 1026937270118940756) (lf 51132995510293) (lf 51132995510293)) (node (lf 679987) (lf 8781623044573571514400) (lf 679987) (lf 679987))) (node (node (lf 14295474325) (lf 1008900883859898412) (lf 14295474325) (lf 14295474325)) (node (lf 105015777091763) (lf 1026926274868150312) (lf 105015777091763) (lf 105015777091763)) (node (lf 1794139) (lf 828752500516749320) (lf 1794139) (lf 1794139)) (node (lf 3252619) (lf 1071961176730878000) (lf 3252619) (lf 3252619))) (node (node (lf 121506572230797) (lf 963875879145439243) (lf 121506572230797) (lf 121506572230797)) (node (lf 6644359235) (lf 963864885103083564) (lf 6644359235) (lf 6644359235)) (node (lf 53332689952801) (lf 7231871351402665394188) (lf 53332689952801) (lf 53332689952801)) (lf 3244337))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (node (lf 56628540203047) (lf 136348770959462) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436465227) (lf 1080983764853276730) (lf 5436465227) (lf 5436465227)) (node (lf 1941677) (lf 855777398023864346) (lf 1941677) (lf 1941677))) (node (node (lf 1187857) (lf 125354795688036) (lf 1187857) (lf 1187857)) (node (lf 16040452267) (lf 117658213990486) (lf 16040452267) (lf 16040452267)) (node (lf 52232641372183) (lf 1117010363385954390) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147447) (lf 882809991575666724) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429642899) (lf 954863185621057590) (lf 14429642899) (lf 14429642899)) (node (lf 1515703) (lf 1117010363385823272) (lf 1515703) (lf 1515703)) (node (lf 999920078253867162) (lf 891813890416492552) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195149) (lf 999906881764573252) (lf 3195149) (lf 3195149))) (node (node (lf 10805829783) (lf 963886874261880843) (lf 10805829783) (lf 10805829783)) (node (lf 125908377182403) (lf 9150666019036560490540) (lf 125908377182403) (lf 125908377182403)) (node (lf 123709890896033) (lf 909828289194442764) (lf 123709890896033) (lf 123709890896033)) (lf 3473729))) (node (node (node (lf 9740061023700435124228) (lf 3408249) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1333091880732508168) (lf 819749700650844204) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 16040714443) (lf 954868680964603968) (lf 16040714443) (lf 16040714443)) (node (lf 1657386792662171728) (lf 936853186433122330) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 11879456905) (lf 105562176487464) (lf 11879456905) (lf 11879456905)) (node (lf 91882494582086001678942224) (lf 136349911810150) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8191327264458147414166) (lf 1080989262411513956) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956299961) (lf 909828290939273254) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10805747849) (lf 1116992772206690358) (lf 10805747849) (lf 10805747849)) (node (lf 4362575917) (lf 819749694074175532) (lf 4362575917) (lf 4362575917)) (node (lf 14832803997) (lf 828743704692031500) (lf 14832803997) (lf 14832803997)) (node (lf 3293463) (lf 999907981678854214) (lf 3293463) (lf 3293463))) (node (node (lf 10805829789) (lf 981902372551442443) (lf 10805829789) (lf 10805829789)) (node (lf 14027382981) (lf 9150449851752004452406) (lf 14027382981) (lf 14027382981)) (node (lf 15369789603) (lf 1071984264059142156) (lf 15369789603) (lf 15369789603)) (lf 3440973)))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 1138821) (lf 1138821)) (node (lf 11208532131) (lf 1117012563415990362) (lf 11208532131) (lf 11208532131)) (node (lf 1044953874766020804) (lf 9150593966940080570422) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 13208400242012120989734) (lf 855771900197208086) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 702640716170477700) (lf 3506559) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 90673421238057828838834188) (lf 1116992773615976502) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698586323) (lf 1116998268758048832) (lf 14698586323) (lf 14698586323)) (node (lf 8892402629997261095088) (lf 999900283084193824) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1220629) (lf 94561892663307) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 105557411708968) (lf 12282388627) (lf 12282388627)) (node (lf 16711885015) (lf 5903588682303826657288) (lf 16711885015) (lf 16711885015)) (node (lf 25636552814) (lf 999903582290165802) (lf 25636552814) (lf 25636552814))) (node (node (lf 120407194837147) (lf 9328967738) (lf 120407194837147) (lf 120407194837147)) (node (lf 141300197695665) (lf 8412580083304722071596) (lf 141300197695665) (lf 141300197695665)) (node (lf 1008928926708973774) (lf 7453178237092054122508) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3522857))) (node (node (node (lf 2483101701) (lf 3375461) (lf 2483101701) (lf 2483101701)) (node (lf 125905692565667) (lf 125353654534244) (lf 125905692565667) (lf 125905692565667)) (node (lf 6241787973) (lf 1008922871206674490) (lf 6241787973) (lf 6241787973)) (node (lf 130857723052202) (lf 1071961174986047510) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1433745) (lf 116558702633044) (lf 1433745) (lf 1433745)) (node (lf 3288719403) (lf 1080969474155085888) (lf 3288719403) (lf 3288719403)) (node (lf 102762974726248130400518164) (lf 1117009263874326612) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023603) (lf 828753601907441700) (lf 2023603) (lf 2023603))) (node (node (lf 10537312389) (lf 94564845453323) (lf 10537312389) (lf 10537312389)) (node (lf 135802102669463) (lf 963886874261880872) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765570287955624935450) (lf 828753600028393480) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3350935) (lf 8191291214212866113584) (lf 3350935) (lf 3350935))) (node (node (lf 990879889489084564) (lf 1008911878707740736) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15235326147) (lf 981879283612598316) (lf 15235326147) (lf 15235326147)) (node (lf 12986944728738600517712) (lf 828755799320117260) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3424567))) (node (node (node (lf 13221798021) (lf 3408241) (lf 13221798021) (lf 13221798021)) (node (lf 100617059360931) (lf 94568469332008) (lf 100617059360931) (lf 100617059360931)) (node (lf 5302214727) (lf 1080987063388209210) (lf 5302214727) (lf 5302214727)) (node (lf 1957999) (lf 8191120065332397817882) (lf 1957999) (lf 1957999))) (node (node (lf 5435957261) (lf 131951865421936) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 1026940572277702746) (lf 1450033) (lf 1450033)) (node (lf 122610110881991) (lf 1026940568653824090) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986798647) (lf 828755801064947750) (lf 7986798647) (lf 7986798647))) (node (node (lf 118209782145171) (lf 981884783385329718) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711622839) (lf 1080983764853276712) (lf 16711622839) (lf 16711622839)) (node (lf 1810525) (lf 127555697967112) (lf 1810525) (lf 1810525)) (node (lf 3244303) (lf 127556637884486) (lf 3244303) (lf 3244303))) (node (node (lf 12819095707) (lf 1008922874092453972) (lf 12819095707) (lf 12819095707)) (node (lf 125908377182341) (lf 1008906378532044854) (lf 125908377182341) (lf 125908377182341)) (node (lf 9445746397716005191888) (lf 909831587729326092) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3195205))) (node (node (node (lf 1122437) (lf 3506553) (lf 1122437) (lf 1122437)) (node (lf 10994520702000933650442) (lf 963864888726962220) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1712209) (lf 8265105220901695832128) (lf 1712209) (lf 1712209)) (node (lf 132507192107185) (lf 7969930273233320935450) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14027202705) (lf 117657073008680) (lf 14027202705) (lf 14027202705)) (node (lf 106114751766673) (lf 954857684640038952) (lf 106114751766673) (lf 106114751766673)) (node (lf 9076798001593970114710) (lf 666609718516678668) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136904835801273) (lf 127555698212902) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14563844233) (lf 105557411708939) (lf 14563844233) (lf 14563844233)) (node (lf 105565935550638) (lf 8043600165833586163756) (lf 105565935550638) (lf 105565935550638)) (node (lf 53332690034767) (lf 7453151215494289850380) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244315) (lf 999917877283504216) (lf 3244315) (lf 3244315))) (node (node (lf 123708011454623) (lf 1026938371845161046) (lf 123708011454623) (lf 123708011454623)) (node (lf 14564335815) (lf 954863183406465078) (lf 14564335815) (lf 14564335815)) (node (lf 13134604257418382426180) (lf 7453178241490100633620) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3244369))))) (node (node (node (node (node (lf 155653) (lf 3391829) (lf 155653) (lf 155653)) (node (lf 123708011454621) (lf 1080981567373705302) (lf 123708011454621) (lf 123708011454621)) (node (lf 15637995657) (lf 963870382661222454) (lf 15637995657) (lf 15637995657)) (node (lf 130307766132901) (lf 7231871355800711905300) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 352267) (lf 3391869) (lf 352267) (lf 352267)) (node (lf 1417261) (lf 1080958479038808108) (lf 1417261) (lf 1417261)) (node (lf 16174948559) (lf 8265123235300205346880) (lf 16174948559) (lf 16174948559)) (node (lf 141303419363505) (lf 828753601639006240) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1812127763) (lf 125353386082344) (lf 1812127763) (lf 1812127763)) (node (lf 1080961229026328720) (lf 94564845453352) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 66526963769429) (lf 909815093511405600) (lf 66526963769429) (lf 66526963769429)) (node (lf 1153058409375531192) (lf 999903582021730342) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 14564139145) (lf 117656804573242) (lf 14564139145) (lf 14564139145)) (node (lf 1581121) (lf 954857684640153644) (lf 1581121) (lf 1581121)) (node (lf 6510338079) (lf 8781316788803793485836) (lf 6510338079) (lf 6510338079)) (node (lf 3244321) (lf 1044953874765119568) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335431) (lf 3539291) (lf 1335431) (lf 1335431)) (node (lf 12013854883) (lf 123154362843232) (lf 12013854883) (lf 12013854883)) (node (lf 1044953874766004360) (lf 1116992771199909942) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 136355549880548) (lf 7674638250666331865110) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 253969) (lf 10469310475) (lf 253969) (lf 253969)) (node (lf 130303739125901) (lf 123155772080186) (lf 130303739125901) (lf 130303739125901)) (node (lf 14430134419) (lf 8265123246295321624660) (lf 14430134419) (lf 14430134419)) (node (lf 958547) (lf 936853186835775520) (lf 958547) (lf 958547))) (node (node (lf 1220755) (lf 954857684640038923) (lf 1220755) (lf 1220755)) (node (lf 12349489316) (lf 6845579304) (lf 12349489316) (lf 12349489316)) (node (lf 16711885013) (lf 855766401699463176) (lf 16711885013) (lf 16711885013)) (node (lf 17248952545) (lf 999900284157935664) (lf 17248952545) (lf 17248952545))) (node (node (lf 981871590655615114) (lf 136347495383051) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1153027620231119008) (lf 8043735273822407524396) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1004422578034032798) (lf 6493974566855176880140) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3309867))) (node (node (node (lf 4630683653) (lf 3539301) (lf 4630683653) (lf 4630683653)) (node (lf 15369281669) (lf 1117018059967332363) (lf 15369281669) (lf 15369281669)) (node (lf 6241689613) (lf 1008923970718318650) (lf 6241689613) (lf 6241689613)) (node (lf 925805) (lf 6272613645666841002010) (lf 925805) (lf 925805))) (node (node (lf 1302663) (lf 117658214293590) (lf 1302663) (lf 1302663)) (node (lf 7449468967) (lf 1026937273742819412) (lf 7449468967) (lf 7449468967)) (node (lf 990909030104334484) (lf 8412724221582542372950) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 991349) (lf 855780697229885476) (lf 991349) (lf 991349))) (node (node (lf 30238650327059) (lf 1116987273641295883) (lf 30238650327059) (lf 30238650327059)) (node (lf 135801968320663) (lf 1080980466318344232) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510733439179) (lf 828759097586614280) (lf 121510733439179) (lf 121510733439179)) (node (lf 3383707) (lf 111063426596938) (lf 3383707) (lf 3383707))) (node (node (lf 2214846491) (lf 105559961894923) (lf 2214846491) (lf 2214846491)) (node (lf 15235375299) (lf 8855446056262632734764) (lf 15235375299) (lf 15235375299)) (node (lf 123710025212065) (lf 7969759128750899150860) (lf 123710025212065) (lf 123710025212065)) (lf 3473723))) (node (node (node (lf 319495) (lf 3359091) (lf 319495) (lf 319495)) (node (lf 819750800901554310) (lf 117658213859368) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449862223) (lf 131948912361530) (lf 7449862223) (lf 7449862223)) (node (lf 13503521126143398363182) (lf 104465953931290) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 5436088337) (lf 136349911810059) (lf 5436088337) (lf 5436088337)) (node (lf 62125695672361) (lf 123155772129376) (lf 62125695672361) (lf 62125695672361)) (node (lf 122609976631495) (lf 9150666044325327929434) (lf 122609976631495) (lf 122609976631495)) (node (lf 136356019486902) (lf 7969786164642314584102) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 14563860629) (lf 1008906381418037302) (lf 14563860629) (lf 14563860629)) (node (lf 1414163272303001642) (lf 1117015860944044072) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 794717) (lf 5534689831825006821388) (lf 794717) (lf 794717)) (node (lf 3195157) (lf 999917876880851032) (lf 3195157) (lf 3195157))) (node (node (lf 1318945) (lf 1080980467862077524) (lf 1318945) (lf 1318945)) (node (lf 12027736550504384708614) (lf 7822284278442500816950) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9445746396616225063072) (lf 8191246158425383026700) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3293511)))) (node (node (node (node (lf 286731) (lf 3359063) (lf 286731) (lf 286731)) (node (lf 123708011454609) (lf 1117010363385823243) (lf 123708011454609) (lf 123708011454609)) (node (lf 15638143173) (lf 8412697182392592056374) (lf 15638143173) (lf 15638143173)) (node (lf 1062977070778040484) (lf 104465953882132) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1400971) (lf 3506557) (lf 1400971) (lf 1400971)) (node (lf 33538124898317) (lf 954863187030343734) (lf 33538124898317) (lf 33538124898317)) (node (lf 1080987069898670224) (lf 9150566950839874437184) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507057660081) (lf 8781397864592202580000) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14161191059) (lf 131950455947304) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 954863182198259752) (lf 1466419) (lf 1466419)) (node (lf 123709622509781) (lf 104465416757296) (lf 123709622509781) (lf 123709622509781)) (node (lf 761917) (lf 8781650069469870669862) (lf 761917) (lf 761917))) (node (node (lf 972878684649324680) (lf 119856096297018) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 175926222913568) (lf 94564845568044) (lf 175926222913568) (lf 175926222913568)) (node (lf 105784551419033653416149022) (lf 855766401967898636) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162407) (lf 1044957173836922968) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597579) (lf 3277151) (lf 1597579) (lf 1597579)) (node (lf 8338730055520019054755) (lf 1080987063388209163) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13893198019) (lf 981890277923356730) (lf 13893198019) (lf 13893198019)) (node (lf 15906463915) (lf 999900282413105174) (lf 15906463915) (lf 15906463915))) (node (node (lf 253963) (lf 100066027552779) (lf 253963) (lf 253963)) (node (lf 130303739076749) (lf 136349911810106) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 1008922871609426004) (lf 1744981) (lf 1744981)) (node (lf 974899) (lf 1044949473497317408) (lf 974899) (lf 974899))) (node (node (lf 14295408787) (lf 981879286095626284) (lf 14295408787) (lf 14295408787)) (node (lf 1499191) (lf 963875879145439272) (lf 1499191) (lf 1499191)) (node (lf 1843417) (lf 828750301493461000) (lf 1843417) (lf 1843417)) (node (lf 3187075) (lf 972881984928546864) (lf 3187075) (lf 3187075))) (node (node (lf 88521223397517) (lf 954868683447631936) (lf 88521223397517) (lf 88521223397517)) (node (lf 4765294659) (lf 8855392013067104190508) (lf 4765294659) (lf 4765294659)) (node (lf 53332690051105) (lf 1044925282898968588) (lf 53332690051105) (lf 53332690051105)) (lf 3440941))) (node (node (node (lf 11074084997) (lf 3457383) (lf 11074084997) (lf 11074084997)) (node (lf 30239724216359) (lf 131950724382822) (lf 30239724216359) (lf 30239724216359)) (node (lf 12249124504285399777292) (lf 1008926169741606970) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 892973) (lf 7231871359099246788634) (lf 892973) (lf 892973))) (node (node (lf 1695903) (lf 123155772432480) (lf 1695903) (lf 1695903)) (node (lf 16040468655) (lf 981902376980660310) (lf 16040468655) (lf 16040468655)) (node (lf 52232775720983) (lf 1026938369630568534) (lf 52232775720983) (lf 52232775720983)) (node (lf 991351) (lf 882806693040783396) (lf 991351) (lf 991351))) (node (node (lf 10256777044239291965446) (lf 100064886734902) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076626847213796245654) (lf 1026938369496236072) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245001371) (lf 1044931879700398088) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260681) (lf 15570813112) (lf 3260681) (lf 3260681))) (node (node (lf 6375596059) (lf 1116998268757737483) (lf 6375596059) (lf 6375596059)) (node (lf 11953940565910645915652) (lf 9150611975841031946284) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 141302345490641) (lf 855780695619272716) (lf 141302345490641) (lf 141302345490641)) (lf 3375425))) (node (node (node (lf 1368199) (lf 3539315) (lf 1368199) (lf 1368199)) (node (lf 26940786647049) (lf 10469818408) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040730831) (lf 8043735284817523802176) (lf 16040730831) (lf 16040730831)) (node (lf 1974385) (lf 999900282681540634) (lf 1974385) (lf 1974385))) (node (node (lf 11879456909) (lf 9060171816) (lf 11879456909) (lf 11879456909)) (node (lf 62125695639569) (lf 1080989265364385892) (lf 62125695639569) (lf 62125695639569)) (node (lf 135804653068439) (lf 1080987063388258400) (lf 135804653068439) (lf 135804653068439)) (node (lf 1693419988264583256) (lf 104465954029606) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12416376969) (lf 1080963975187660854) (lf 12416376969) (lf 12416376969)) (node (lf 1414162721943142426) (lf 131948912361512) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832853149) (lf 6124985642184786214924) (lf 14832853149) (lf 14832853149)) (node (lf 3211543) (lf 1071978769453793374) (lf 3211543) (lf 3211543))) (node (node (lf 1297089471455674384) (lf 1117009263874179083) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 14430036163) (lf 8412580088802280210486) (lf 14430036163) (lf 14430036163)) (node (lf 6913024035) (lf 8781623033578455236620) (lf 6913024035) (lf 6913024035)) (lf 3244363)))) (node (node (node (node (lf 548899) (lf 3227993) (lf 548899) (lf 548899)) (node (lf 2885984291) (lf 1026940568519524363) (lf 2885984291) (lf 2885984291)) (node (lf 14564335753) (lf 8412724203990356328502) (lf 14564335753) (lf 14564335753)) (node (lf 13208400242012121219142) (lf 855768601662275606) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 95118293082253) (lf 3408255) (lf 95118293082253) (lf 95118293082253)) (node (lf 90673421238059478307651620) (lf 1026920781068402742) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107619411) (lf 1026926275002662976) (lf 6107619411) (lf 6107619411)) (node (lf 141303419117745) (lf 1044931881311010848) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12013756563) (lf 136348770959400) (lf 12013756563) (lf 12013756563)) (node (lf 1466531) (lf 100062403674152) (lf 1466531) (lf 1466531)) (node (lf 15101272279) (lf 111063426048074) (lf 15101272279) (lf 15101272279)) (node (lf 1941725) (lf 127555698245674) (lf 1941725) (lf 1941725))) (node (node (lf 50031738740763) (lf 125351036928011) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691323553) (lf 7896071249239915102252) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025162911) (lf 828747003226963980) (lf 123710025162911) (lf 123710025162911)) (lf 3326247))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528088969221) (lf 1117015862219309152) (lf 55528088969221) (lf 55528088969221)) (node (lf 5436432453) (lf 1116998268757737530) (lf 5436432453) (lf 5436432453)) (node (lf 15235375275) (lf 936853186164686870) (lf 15235375275) (lf 15235375275))) (node (node (lf 1187979) (lf 10470121530) (lf 1187979) (lf 1187979)) (node (lf 1062944631225090188) (lf 1008911880117026880) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102762974726248130400632900) (lf 8855464092651374805076) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13651122103079349665842) (lf 1044957170078826528) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1220741) (lf 1026915279751708683) (lf 1220741) (lf 1220741)) (node (lf 105015777091751) (lf 105559961894952) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909840411) (lf 855774098280972296) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260675) (lf 7674737344151785357360) (lf 3260675) (lf 3260675))) (node (node (lf 88521223348365) (lf 963875882702389312) (lf 88521223348365) (lf 88521223348365)) (node (lf 13356277955) (lf 9150548925446248644652) (lf 13356277955) (lf 13356277955)) (node (lf 53332555800609) (lf 7453232280287582666764) (lf 53332555800609) (lf 53332555800609)) (lf 3309873))) (node (node (node (lf 13221601413) (lf 3309935) (lf 13221601413) (lf 13221601413)) (node (lf 88858040197222780681601030) (lf 1117024658043895920) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436465223) (lf 1117012562409111610) (lf 5436465223) (lf 5436465223)) (node (lf 16175177957) (lf 7231889373497756303386) (lf 16175177957) (lf 16175177957))) (node (node (lf 1140957193) (lf 10470088806) (lf 1140957193) (lf 1140957193)) (node (lf 12819226791) (lf 1080981568782991446) (lf 12819226791) (lf 12819226791)) (node (lf 65426780905495) (lf 8412724223781565628506) (lf 65426780905495) (lf 65426780905495)) (node (lf 974951) (lf 936853187104210980) (lf 974951) (lf 974951))) (node (node (lf 12282224791) (lf 954863185889493046) (lf 12282224791) (lf 12282224791)) (node (lf 16711622839) (lf 1008926169741606952) (lf 16711622839) (lf 16711622839)) (node (lf 999920078253801626) (lf 936849886690279432) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244301) (lf 127556503666756) (lf 3244301) (lf 3244301))) (node (node (lf 12819112095) (lf 963886877818667092) (lf 12819112095) (lf 12819112095)) (node (lf 15369674949) (lf 864791188308705334) (lf 15369674949) (lf 15369674949)) (node (lf 123709622460577) (lf 127555697999884) (lf 123709622460577) (lf 123709622460577)) (lf 3506497))) (node (node (node (lf 1188959098322862084) (lf 3424633) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1333091880732491784) (lf 94568469446700) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14966972615) (lf 8855392024062220468288) (lf 14966972615) (lf 14966972615)) (node (lf 1657386792662171696) (lf 7453367395972985421850) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 14026940553) (lf 116557292929064) (lf 14026940553) (lf 14026940553)) (node (lf 91882494649641645491159056) (lf 1117024659453182064) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 9076798002144061571222) (lf 1117018059967348836) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775456473) (lf 936849888703545382) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12416458901) (lf 1116992771199516683) (lf 12416458901) (lf 12416458901)) (node (lf 106115691372719) (lf 7084369473998944649260) (lf 106115691372719) (lf 106115691372719)) (node (lf 1008927827197329564) (lf 855765302456254476) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3326231) (lf 936859785918808138) (lf 3326231) (lf 3326231))) (node (node (lf 123705863954589) (lf 1008923973335646294) (lf 123705863954589) (lf 123705863954589)) (node (lf 14564253893) (lf 8043735279319965663286) (lf 14564253893) (lf 14564253893)) (node (lf 1859779) (lf 6493929535256949604372) (lf 1859779) (lf 1859779)) (lf 3457357)))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 1117012562409111563) (lf 11476967587) (lf 11476967587)) (node (lf 972891882010476680) (lf 1026920777444524086) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 136905372803301) (lf 6494001593950499291158) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 774698310208405636) (lf 3539327) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 90673421238059478307602444) (lf 105563585773626) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14295916739) (lf 9150666030031676768320) (lf 14295916739) (lf 14295916739)) (node (lf 9445818464107209818288) (lf 127555698163744) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 151734014066692) (lf 94567328596012) (lf 151734014066692) (lf 151734014066692)) (node (lf 12416606373) (lf 116553870164008) (lf 12416606373) (lf 12416606373)) (node (lf 1777879) (lf 6272523563778688778248) (lf 1777879) (lf 1777879)) (node (lf 25636552798) (lf 104465954111536) (lf 25636552798) (lf 25636552798))) (node (node (lf 120407060603027) (lf 131950455947322) (lf 120407060603027) (lf 120407060603027)) (node (lf 141300197695649) (lf 864785693300752428) (lf 141300197695649) (lf 141300197695649)) (node (lf 8265145767599913156766) (lf 7674539165976971395084) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3162411))) (node (node (node (lf 4630585349) (lf 3391845) (lf 4630585349) (lf 4630585349)) (node (lf 15369281699) (lf 1080989263955099748) (lf 15369281699) (lf 15369281699)) (node (lf 7315529797) (lf 1026937269984591930) (lf 7315529797) (lf 7315529797)) (node (lf 129757540335786) (lf 1044943975268007958) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1695889) (lf 116558702215179) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 1116998271174115392) (lf 3288719399) (lf 3288719399)) (node (lf 121510330671253) (lf 9150666041026793046100) (lf 121510330671253) (lf 121510330671253)) (node (lf 1859795) (lf 7969741127546529169444) (lf 1859795) (lf 1859795))) (node (node (lf 117108525670533) (lf 1080958477629521964) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015642841239) (lf 981901273039798312) (lf 105015642841239) (lf 105015642841239)) (node (lf 12765561280206010400794) (lf 855775197792616456) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3449251) (lf 1044953872617635888) (lf 3449251) (lf 3449251))) (node (node (lf 990879889489084556) (lf 1008911876090232843) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13624729795) (lf 8855419034664868462636) (lf 13624729795) (lf 13624729795)) (node (lf 12986944728738600517664) (lf 855777397084340236) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3522871))) (node (node (node (lf 7231862348606289805445) (lf 3441009) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 819750800901554310) (lf 100066027552808) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6375989323) (lf 1117015860944044090) (lf 6375989323) (lf 6375989323)) (node (lf 7584211047) (lf 1044928582373425178) (lf 7584211047) (lf 7584211047))) (node (node (lf 2214731785) (lf 131951865233419) (lf 2214731785) (lf 2214731785)) (node (lf 35737416622121) (lf 119857237246042) (lf 35737416622121) (lf 35737416622121)) (node (lf 135804653084887) (lf 8855464095949909688410) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986667575) (lf 828759099599880230) (lf 7986667575) (lf 7986667575))) (node (node (lf 7896026205551422750854) (lf 981884780365135883) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1581241) (lf 1117012562409111592) (lf 1581241) (lf 1581241)) (node (lf 6510321755) (lf 936853185225162760) (lf 6510321755) (lf 6510321755)) (node (lf 3260687) (lf 999910180299456586) (lf 3260687) (lf 3260687))) (node (node (lf 14966579355) (lf 1026937272333533268) (lf 14966579355) (lf 14966579355)) (node (lf 1026937276495052932) (lf 1026920777309962294) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8302034753247350751392) (lf 936853185493598220) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3162439))) (node (node (node (lf 1187977) (lf 3539321) (lf 1187977) (lf 1187977)) (node (lf 11745468587) (lf 981879287236476972) (lf 11745468587) (lf 11745468587)) (node (lf 7584096337) (lf 8412679173491640680512) (lf 7584096337) (lf 7584096337)) (node (lf 141303419363561) (lf 8191291202118238208026) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7674638256168252833928) (lf 123154362794024) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132504104607917) (lf 963864884028997672) (lf 132504104607917) (lf 132504104607917)) (node (lf 1777753) (lf 909808496441638932) (lf 1777753) (lf 1777753)) (node (lf 1153058410315186392) (lf 1071957877524906022) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14564139157) (lf 105562444922938) (lf 14564139157) (lf 14564139157)) (node (lf 105565935550622) (lf 8264961094718503436332) (lf 105565935550622) (lf 105565935550622)) (node (lf 6510338139) (lf 7674512144379207122956) (lf 6510338139) (lf 6510338139)) (node (lf 3277083) (lf 8781623065464292442182) (lf 3277083) (lf 3277083))) (node (node (lf 10805813393) (lf 1026938369496236043) (lf 10805813393) (lf 10805813393)) (node (lf 15638077639) (lf 9150539923744552026166) (lf 15638077639) (lf 15638077639)) (node (lf 13134604257418382426148) (lf 7674539170375017906196) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3260753))))) (node (node (node (node (node (lf 286725) (lf 3424597) (lf 286725) (lf 286725)) (node (lf 12953329809) (lf 1080981565829988363) (lf 12953329809) (lf 12953329809)) (node (lf 14564335813) (lf 8855401025763917086774) (lf 14564335813) (lf 14564335813)) (node (lf 128108474179749) (lf 1044926382947483668) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 614411) (lf 3416479) (lf 614411) (lf 614411)) (node (lf 26941055131685) (lf 1116987276057837612) (lf 26941055131685) (lf 26941055131685)) (node (lf 16175079633) (lf 8412697187890150195264) (lf 16175079633) (lf 16175079633)) (node (lf 132507191877809) (lf 855775199403229216) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10134659219) (lf 125351036780555) (lf 10134659219) (lf 10134659219)) (node (lf 8855301943827497320592) (lf 1080958476085461032) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1549291054346977364) (lf 101166210785318) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 958525) (lf 127556100866086) (lf 958525) (lf 958525))) (node (node (lf 828750302433935496) (lf 117653516009483) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 35738221944865) (lf 981879282807029804) (lf 35738221944865) (lf 35738221944865)) (node (lf 6376087639) (lf 5903633720499123699724) (lf 6376087639) (lf 6376087639)) (node (lf 3277089) (lf 8781623070961850581072) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597575) (lf 3162463) (lf 1597575) (lf 1597575)) (node (lf 15235080355) (lf 123152148201483) (lf 15235080355) (lf 15235080355)) (node (lf 1663051) (lf 9150666024534118629430) (lf 1663051) (lf 1663051)) (node (lf 16040960227) (lf 8781442895090918227990) (lf 16040960227) (lf 16040960227))) (node (node (lf 385041) (lf 94568469331979) (lf 385041) (lf 385041)) (node (lf 97318390243469) (lf 125354795368506) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569923) (lf 8855419056655101018196) (lf 14698569923) (lf 14698569923)) (node (lf 958515) (lf 972881983854805024) (lf 958515) (lf 958515))) (node (node (lf 14295408787) (lf 954857688331354156) (lf 14295408787) (lf 14295408787)) (node (lf 12349489300) (lf 131948912001064) (lf 12349489300) (lf 12349489300)) (node (lf 1777877) (lf 6272586614173472079880) (lf 1777877) (lf 1777877)) (node (lf 17248952513) (lf 127555698294832) (lf 17248952513) (lf 17248952513))) (node (node (lf 981870491076804746) (lf 136348770959418) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1153027620231053472) (lf 8265096202707324796972) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1843297) (lf 855771899526119436) (lf 1843297) (lf 1843297)) (lf 3326251))) (node (node (node (lf 4630814725) (lf 3359079) (lf 4630814725) (lf 4630814725)) (node (lf 1026915284114751620) (lf 1117018061242564708) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7315431437) (lf 1026938369496236090) (lf 7315431437) (lf 7315431437)) (node (lf 7584194605) (lf 855771900465643546) (lf 7584194605) (lf 7584194605))) (node (node (lf 1433735) (lf 119857237147659) (lf 1433735) (lf 1433735)) (node (lf 11879702699) (lf 116558702362708) (lf 11879702699) (lf 11879702699)) (node (lf 990910679573102740) (lf 1008923971121053782) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 958565) (lf 7969786163542802956324) (lf 958565) (lf 958565))) (node (node (lf 47832447049751) (lf 1116987274916986924) (lf 47832447049751) (lf 47832447049751)) (node (lf 7010591510958326464662) (lf 1117009263874179112) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733373595) (lf 855780695350837256) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178761) (lf 114361961480272) (lf 3178761) (lf 3178761))) (node (node (lf 2214846487) (lf 1080969472745799744) (lf 2214846487) (lf 2214846487)) (node (lf 8338874188302428700867) (lf 9150593961442522431532) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025179345) (lf 1044928581433901068) (lf 123710025179345) (lf 123710025179345)) (lf 3506491))) (node (node (node (lf 581639) (lf 3424627) (lf 581639) (lf 581639)) (node (lf 26940786663461) (lf 119857237147688) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027448523) (lf 136347495743546) (lf 14027448523) (lf 14027448523)) (node (lf 16175194319) (lf 882806692369694746) (lf 16175194319) (lf 16175194319))) (node (node (lf 5436219409) (lf 136349911965816) (lf 5436219409) (lf 5436219409)) (node (lf 62126769446957) (lf 1080987066341130336) (lf 62126769446957) (lf 62126769446957)) (node (lf 122609976631447) (lf 1026943867188707424) (lf 122609976631447) (lf 122609976631447)) (node (lf 2039929) (lf 8191147093527231856678) (lf 2039929) (lf 2039929))) (node (node (lf 10805764233) (lf 1026920777309929483) (lf 10805764233) (lf 10805764233)) (node (lf 1414163272303001626) (lf 125351171489832) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 761941) (lf 5682263784414951669772) (lf 761941) (lf 761941)) (node (lf 3227925) (lf 127557845844056) (lf 3227925) (lf 3227925))) (node (node (lf 53330676293663) (lf 1080980466318344203) (lf 53330676293663) (lf 53330676293663)) (node (lf 12027736550504854511622) (lf 7896071254737473241142) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1859683) (lf 1044946173620207628) (lf 1859683) (lf 1859683)) (lf 3342663)))) (node (node (node (node (lf 548875) (lf 3424599) (lf 548875) (lf 548875)) (node (lf 8265006124671624773776) (lf 1117010364661170262) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14564237449) (lf 981884781170737206) (lf 14564237449) (lf 14564237449)) (node (lf 1062975421309026468) (lf 909831588266197012) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1663115) (lf 3539325) (lf 1663115) (lf 1663115)) (node (lf 26941055082509) (lf 963870386285101110) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 8412724209487914467392) (lf 1728595) (lf 1728595)) (node (lf 141303419314385) (lf 828759099197227040) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10403111059) (lf 131950724382760) (lf 10403111059) (lf 10403111059)) (node (lf 3959873587) (lf 981884780365135912) (lf 3959873587) (lf 3959873587)) (node (lf 14564384981) (lf 12752191605) (lf 14564384981) (lf 14564384981)) (node (lf 1711431637323710524) (lf 828759099868315690) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 972878685320429704) (lf 123154362794042) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1441187618913386528) (lf 1080958476085575724) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 123710025195735) (lf 5903651734897633214476) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211559) (lf 1071984269159415896) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 1117015860944044039) (lf 1351717) (lf 1351717)) (node (lf 14698537163) (lf 1008911876090232890) (lf 14698537163) (lf 14698537163)) (node (lf 16040878283) (lf 127555698081814) (lf 16040878283) (lf 16040878283))) (node (node (lf 385035) (lf 100066028249142) (lf 385035) (lf 385035)) (node (lf 792728653582860428) (lf 954868684588482624) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 46734814781461) (lf 8855446078252865290324) (lf 46734814781461) (lf 46734814781461)) (node (lf 811091) (lf 8781587015776552484896) (lf 811091) (lf 811091))) (node (node (lf 10537312389) (lf 1008900883591462956) (lf 10537312389) (lf 10537312389)) (node (lf 1396180759362289702) (lf 981890277923356712) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 16711950553) (lf 855771899257683976) (lf 16711950553) (lf 16711950553)) (node (lf 3195139) (lf 999903582692818992) (lf 3195139) (lf 3195139))) (node (node (lf 121506840682651) (lf 963875879145439239) (lf 121506840682651) (lf 121506840682651)) (node (lf 5033730115) (lf 9150539918246993887276) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018385) (lf 6272640659568023879692) (lf 53332690018385) (lf 53332690018385)) (lf 3457325))) (node (node (node (lf 13221568645) (lf 3539303) (lf 13221568645) (lf 13221568645)) (node (lf 56628003282983) (lf 136348502524006) (lf 56628003282983) (lf 56628003282983)) (node (lf 12249124504285802430476) (lf 1026940568519524410) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 1974509) (lf 6494019610548032061466) (lf 1974509) (lf 1974509))) (node (node (lf 1695919) (lf 125354795655268) (lf 1695919) (lf 1695919)) (node (lf 11745452199) (lf 1008923974744932438) (lf 11745452199) (lf 11745452199)) (node (lf 48934106488855) (lf 9150611998930776129622) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147495) (lf 999900283352629284) (lf 8121147495) (lf 8121147495))) (node (node (lf 84023517546408279781031942) (lf 864791193073483830) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651826838) (lf 117654589980712) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410684874907) (lf 8781442887394336833544) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293449) (lf 130854635896942) (lf 3293449) (lf 3293449))) (node (node (lf 6375596055) (lf 1116998270033264704) (lf 6375596055) (lf 6375596055)) (node (lf 14295802051) (lf 1080958476085936172) (lf 14295802051) (lf 14295802051)) (node (lf 123710025113761) (lf 1044931879968833548) (lf 123710025113761) (lf 123710025113761)) (lf 3408193))) (node (node (node (lf 1630343) (lf 3252619) (lf 1630343) (lf 1630343)) (node (lf 1333091880732508196) (lf 131951865233448) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 13893198023) (lf 8265096213702441074752) (lf 13893198023) (lf 13893198023)) (node (lf 62129856946225) (lf 127555698114586) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14026940557) (lf 3892641803) (lf 14026940557) (lf 14026940557)) (node (lf 62126769446929) (lf 1117018062383415396) (lf 62126769446929) (lf 62126769446929)) (node (lf 135804116066455) (lf 1117015860944093280) (lf 135804116066455) (lf 135804116066455)) (node (lf 206716307144792) (lf 882806693175001126) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 14563860617) (lf 1080963973643681803) (lf 14563860617) (lf 14563860617)) (node (lf 4362575931) (lf 136347495743528) (lf 4362575931) (lf 4362575931)) (node (lf 15101305045) (lf 6272559594774731063308) (lf 15101305045) (lf 15101305045)) (node (lf 3227927) (lf 130857454469230) (lf 3227927) (lf 3227927))) (node (node (lf 10625756967207516225552) (lf 1117009265149542484) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14430101703) (lf 864791190858891318) (lf 14430101703) (lf 14430101703)) (node (lf 1876195) (lf 1044957168736649228) (lf 1876195) (lf 1876195)) (lf 3375437)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277145) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 119853613269003) (lf 2886000675) (lf 2886000675)) (node (lf 15638077577) (lf 1008906378935009334) (lf 15638077577) (lf 15638077577)) (node (lf 13208400242012121219110) (lf 6493974572352735019030) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 95118293049477) (lf 3441023) (lf 95118293049477) (lf 95118293049477)) (node (lf 90673421184014633310388236) (lf 100066027946038) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5839151123) (lf 8855464081656258527296) (lf 5839151123) (lf 5839151123)) (node (lf 9445818464107210014928) (lf 104465953980448) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14161240211) (lf 819749693805658123) (lf 14161240211) (lf 14161240211)) (node (lf 1466515) (lf 1080963973643681832) (lf 1466515) (lf 1466515)) (node (lf 136904298930391) (lf 122058542325854) (lf 136904298930391) (lf 136904298930391)) (node (lf 17181802716) (lf 909831589742592042) (lf 17181802716) (lf 17181802716))) (node (node (lf 10404368998033136959498) (lf 125353654517818) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 141300197744801) (lf 8043645201829859950636) (lf 141300197744801) (lf 141300197744801)) (node (lf 122610245099727) (lf 855768600991186956) (lf 122610245099727) (lf 122610245099727)) (lf 3408169))) (node (node (node (lf 872488965) (lf 3490145) (lf 872488965) (lf 872488965)) (node (lf 10773096719422698307588) (lf 125353386098788) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5436432397) (lf 963886874261880890) (lf 5436432397) (lf 5436432397)) (node (lf 130857723248842) (lf 972881983183716374) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1187975) (lf 105563586355264) (lf 1187975) (lf 1187975)) (node (lf 1062946280693858444) (lf 1026926278626541632) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 102762974726248130400632852) (lf 9150611997831264501844) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023651) (lf 1071984265401319456) (lf 2023651) (lf 2023651))) (node (node (lf 14295408773) (lf 1026915282369413164) (lf 14295408773) (lf 14295408773)) (node (lf 105015777091735) (lf 1080969471201902632) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765570287955625001034) (lf 7969732104954111623176) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3285391) (lf 1044943977012838448) (lf 3285391) (lf 3285391))) (node (node (lf 121506840682637) (lf 981890280943468608) (lf 121506840682637) (lf 121506840682637)) (node (lf 13624713411) (lf 8265123224305089069100) (lf 13624713411) (lf 13624713411)) (node (lf 53332555735073) (lf 8191102043237306908684) (lf 53332555735073) (lf 53332555735073)) (lf 3359031))) (node (node (node (lf 11074183301) (lf 3342703) (lf 11074183301) (lf 11074183301)) (node (lf 88859811084653856798556166) (lf 1117024657037197323) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6376005711) (lf 1026943867054456890) (lf 6376005711) (lf 6376005711)) (node (lf 16175177901) (lf 7674611231267590848538) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214731789) (lf 10469818379) (lf 2214731789) (lf 2214731789)) (node (lf 16040452263) (lf 1117010365802020950) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215151126) (lf 1008926170144309338) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974935) (lf 972881984123240484) (lf 974935) (lf 974935))) (node (node (lf 14429708439) (lf 963870384875814966) (lf 14429708439) (lf 14429708439)) (node (lf 12953526455) (lf 1026940568519524392) (lf 12953526455) (lf 12953526455)) (node (lf 990912328639266970) (lf 972878683709308936) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162383) (lf 972886383511928902) (lf 3162383) (lf 3162383))) (node (node (lf 14966595743) (lf 981901273039798283) (lf 14966595743) (lf 14966595743)) (node (lf 14295801989) (lf 954863182198292534) (lf 14295801989) (lf 14295801989)) (node (lf 141302345441441) (lf 1071957875780075532) (lf 141302345441441) (lf 141302345441441)) (lf 3522881))) (node (node (node (lf 9740061023700435124228) (lf 3449251) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1400875) (lf 864785696924631084) (lf 1400875) (lf 1400875)) (node (lf 16040714439) (lf 9150539929242110165056) (lf 16040714439) (lf 16040714439)) (node (lf 1657386792527724592) (lf 7674728324857902694426) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 11879587985) (lf 116557561364520) (lf 11879587985) (lf 11879587985)) (node (lf 106114751783085) (lf 94561892663336) (lf 106114751783085) (lf 106114751783085)) (node (lf 9076770979996205891734) (lf 9150666049822886068324) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141303956185305) (lf 972878685722574886) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14563942549) (lf 1116992772475125814) (lf 14563942549) (lf 14563942549)) (node (lf 106115691372703) (lf 7822239236948668891180) (lf 106115691372703) (lf 106115691372703)) (node (lf 1826911) (lf 7231790286609372577804) (lf 1826911) (lf 1826911)) (node (lf 3162395) (lf 972891881472720976) (lf 3162395) (lf 3162395))) (node (node (lf 12953329823) (lf 1008923970718318603) (lf 12953329823) (lf 12953329823)) (node (lf 15637995717) (lf 8265096208204882935862) (lf 15637995717) (lf 15637995717)) (node (lf 1859747) (lf 855766402504769556) (lf 1859747) (lf 1859747)) (lf 3490125)))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 1335429) (lf 1335429)) (node (lf 12013838499) (lf 1026943869403299936) (lf 12013838499) (lf 12013838499)) (node (lf 1044949476048404616) (lf 8855464076158700388406) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16175145189) (lf 828753600967917590) (lf 16175145189) (lf 16175145189))) (node (node (lf 774704907479523466) (lf 9060024331) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 97318390292645) (lf 116558702215226) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916691) (lf 8412679184486756958292) (lf 14295916691) (lf 14295916691)) (node (lf 9445818464106941382832) (lf 1071957877122252832) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1243039678052057092) (lf 864785695515344940) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12416606357) (lf 119852807700520) (lf 12416606357) (lf 12416606357)) (node (lf 16711885015) (lf 855760904141242376) (lf 16711885015) (lf 16711885015)) (node (lf 17249018097) (lf 891813893100847152) (lf 17249018097) (lf 17249018097))) (node (node (lf 120407194820755) (lf 131948912001035) (lf 120407194820755) (lf 120407194820755)) (node (lf 141300197630113) (lf 8855301941074556616748) (lf 141300197630113) (lf 141300197630113)) (node (lf 1008928926708973726) (lf 8191048000041778364428) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3195179))) (node (node (node (lf 1409392645) (lf 3424613) (lf 1409392645) (lf 1409392645)) (node (lf 11611185285) (lf 1080989262411497483) (lf 11611185285) (lf 11611185285)) (node (lf 5436383245) (lf 116555078336570) (lf 5436383245) (lf 5436383245)) (node (lf 130857051963562) (lf 8781541974282720559126) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1302667) (lf 116558702665812) (lf 1302667) (lf 1302667)) (node (lf 7449485359) (lf 963886878959517780) (lf 7449485359) (lf 7449485359)) (node (lf 990910679573217476) (lf 8412697199984778100822) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1859763) (lf 1044926384021225508) (lf 1859763) (lf 1859763))) (node (node (lf 14295474325) (lf 1080958476085461003) (lf 14295474325) (lf 14295474325)) (node (lf 100617327796375) (lf 1008922871206674472) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765570287405265141786) (lf 7969741112153366380552) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3482023) (lf 1071984266475061296) (lf 3482023) (lf 3482023))) (node (node (lf 990878240020267148) (lf 1026926277217255488) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14161600707) (lf 9150566939844758159404) (lf 14161600707) (lf 14161600707)) (node (lf 12986944727638820388896) (lf 7231889365801174908940) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3359035))) (node (node (node (lf 1105927) (lf 3457393) (lf 1105927) (lf 1105927)) (node (lf 95668720124038) (lf 10469457960) (lf 95668720124038) (lf 95668720124038)) (node (lf 7449731147) (lf 125351171489850) (lf 7449731147) (lf 7449731147)) (node (lf 62129856897071) (lf 8781415875692177211418) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 3288473609) (lf 131951865454704) (lf 3288473609) (lf 3288473609)) (node (lf 62125695688745) (lf 1080983767806247002) (lf 62125695688745) (lf 62125695688745)) (node (lf 122610110881943) (lf 9150612001129799385178) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712130775) (lf 855780697364103206) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805764245) (lf 981884783653765174) (lf 10805764245) (lf 10805764245)) (node (lf 16711688377) (lf 1026943867054456872) (lf 16711688377) (lf 16711688377)) (node (lf 6241869909) (lf 999903580008464392) (lf 6241869909) (lf 6241869909)) (node (lf 3293455) (lf 972891881070067792) (lf 3293455) (lf 3293455))) (node (node (lf 12819095703) (lf 1026937269984591883) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 100062403706934) (lf 1630279) (lf 1630279)) (node (lf 9445746397716005191840) (lf 972881982512627724) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3211591))) (node (node (node (lf 1138699) (lf 3187075) (lf 1138699) (lf 1138699)) (node (lf 11611234467) (lf 1008900885000749100) (lf 11611234467) (lf 11611234467)) (node (lf 7583965201) (lf 963875880219361344) (lf 7583965201) (lf 7583965201)) (node (lf 132507192074449) (lf 1044949473094664218) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1204243) (lf 123151745089547) (lf 1204243) (lf 1204243)) (node (lf 132503030833297) (lf 981879282806915112) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332287348821) (lf 909809595953266710) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153058410315186360) (lf 882809991709884454) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12416458889) (lf 116557292929082) (lf 12416458889) (lf 12416458889)) (node (lf 105565935485086) (lf 8412535047308448284716) (lf 105565935485086) (lf 105565935485086)) (node (lf 53332690001999) (lf 7969660049559096819724) (lf 53332690001999) (lf 53332690001999)) (node (lf 3326235) (lf 1044957172628963398) (lf 3326235) (lf 3326235))) (node (node (lf 12953329821) (lf 117656804704342) (lf 12953329821) (lf 12953329821)) (node (lf 14027382921) (lf 8043744286519220420662) (lf 14027382921) (lf 14027382921)) (node (lf 107598678076771388835266596) (lf 855774099086278676) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3293521))))))
set_option maxRecDepth 524288 in
private def p33563 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x194c159477d8f461df287cc71307451dde43f8776a1ef020406c828f0082024a87ac08b03ba43ba879c1d301a11d7610d824681671d7405950f181f611a406850ef81f643b623580d0a1d71f743a350e98fb21f5c1c750e7a15a07c2872c3b108550df6362837ca0870b0482150e381f643823f5c7df11021faa870c08d058e0342835c2ff01a11f8603090e08eb702cc835814a8eaf02cc3ab875b10fe21bc3a387e121c301d400483e09f8f3f1c24050df80da0b2406850dda10e07c286dc5a70901436605e8308a1af1d2c3d050d588a601841d883e2a1a701841f150d180c2002403a47618ec202ca867c06102953f162d98fc4a19b1d2c3fd50cb8eae02ca822d04504ad43263498308a18f037403cc06100f141c60308269007601ca3d9c74b0f65414e81e80788023037413582bd00211e4e1a9834a8ee716cc240401180c21dcc417879304aa004400390528ee701843a7877320e143161428300a1871dbc3bd47a5905e1e923f3c7cb0fcd3f1605984811f8a1d5a860c03900c2037403a90bf8eca047285ec0ed0601418e10d9062a177018406a809300ea42e63a58754a06b01b481a50b785960dfa85ad09b216709bc3cc8878a1371b1484d50b186de0e22857c8950f83221c3e050ad8ede1e123d1c8530f45026604480ed054e0262855c20b0bc942a643a87d0a14f08bc194425d85920972852c6eb21471c3c439888711091e664308798a143057c1d247418e82202a81ac2c92069427e7f785bca13b0e441bd509b8d9a1baa84cc35d0649425e44a881d910e2072818c2eb07111efe84687bf112640c243ac87710e91d7e3af80b2a12b046c1934811902220e444d4805910e2012849c131064d1d161c487450f7d424636b85810e39423e0ed8382a11b0c3c1b348919126224481547658eca22043a4508b88da034281dc4790b411e7e05c80bf20751d6613c80b30eb21e7a3cec87f0f39422610b861304b1421e3c2874b90de1d2a842c063016641ac0a7508391261efa840c0cd07051d4e4408752a07f40fc1794fbb8d6a1c3c7dd8864a0ff1c7483ec70f1f76224283acfa9107541262fe86b5209220ea04cc05301311e3e0428065042e41d413c878d8f1e1cee440879e8e73019483a404b8092012c0df472d8fce02cc39d876080ef1e343c9872d0e721d1c3f28076a0d31d6c0594077a0d201da83dc3ad01660f8c3ad907990de1f8283bc793105e1f9283ac21704ad41ce1d884d307d141c60398005029141be047906d88ce034239bc73701651dbe437876ea0d71dbc437875a8e6f1cdc3ae47b58e721ed2834c00907c51dae43f876aa0cf018c01d80dd20cb01cc81ec0b3207a1d1a831c2d500da0cd412e477190a61df239bc7370ee20522827d04f0f1941860e58148a0bf0b541a6505d90fe1e323bcc8810ef11f7643f87dc8eb322043ac505b872a0dfa82cc78103d9415e07181eb016640f43c041a58116069282ac38305960ea23c8c77110a61e42829c14900e641463b5904f90fe1d1a826c783209722043b2504991262192823c7390f2541163c980b30e721d7a399c7550e661d9c08e41a9811606a2821c21704a906a608781a8a0830bc481fc0b30f6240f643f8756a077014404c5039817202ec1c1503780da0b5481ac21b04b9217e03682d50436097a39fc73f10bd3eae366871b1f561ba27d6c08b03511ef623a85a486fb1b347d6437b86fa032c1bd47438e861ef2819c225044e1b0a3a0c74110f540c63e6838aa05f05641a6502d82620622815c6cd0e391cf643a873d0fa20e22814c313064d409e0f1901706fd409637083550e01408e370872306b21c02808d0110b7940867ec80348e8b1d143e6501f843a014c123451189321444805501d8db21c7280dc499201940663e687b791261eda80bc0cf0b4540560f18380a0270d841935011900a221c419500f8932144c806c573201704cc260500986ba401e09c8326a00b1b7c28f90038e460d7c380486790ce1ad2403c877100d400602b82469fff208c41c87c69037224c40d4ffd81ee0c027fdc6230df93fe639e87bb06612036449880c9fef19e438b4ff585a20a0a7f9c7190ce6224444988589fe31ba42dd8fef90ea21dc41a4fed8c161c5425f4feb8db20cba27cc3bd09f13fa6390870480030024002800108aa133c1f0814b1fcf1f8c7f2c8530ee13f8e0eb85a09fc3030c06480349fbf190c7eec6c70c023f6e387883f10ee22227ecc21f04421b0a7ebc6df0b353f5623c80d09fa71adc35e84f49fa311ac7e7c1d70b393f363918704904f21fc4134fcb816e03141074fc98196083a7e3c7dd1f8b21fc3fc4fc3824a08e401a45d9859a19aa27cc08f08de10ca279c4f90d7213ca2e9c5d90ba61c5a2e6c5cd0b861c5a7e0c3f309e5167e04783b71f81166e2cf80cd0b353f0623384329f7f1c3c1c48885110e1f3a7dec245047a00d27ddc89311053ee611182829f6f1b1437585fd1f6b21cc41ec88710793ece38787af10c2222a7d8c55d0a713ebe08681170375120e241848901a13eb6375871b1f5721c47d4c89311213e9e390835b1f4b14bc38046ed8d8a1b4c3764fa395760dcc5424fa1893a127c01a4f9f8c8e0b9c33b4f9d861e3e6e1b783649f33088c16782649f2f125429b44498c8a15942244f9585ce191c14a4f9384a209ba374c6c50dd1) (ReplayFast.packedGroup 6 0x1134525864d0c3e24ec2f791e1848218328ccc083010e15948cc853b142e15ac1ea84c4a3bf1b8c1a551dd87aa131a8edc725090e17928ecc4990981475e2b389e2a3ab15dc81551d38262235a8e3d1c7133147462bb8552a39f21d437551cd8c8a292c8e5c7250e2d47262f78636a38f020c0428368a38b1ca410283a48a27144c27a4fed87aa3fb28e1ca170a7715f429d51998106021c247849b0a7a285a41ad1991069470640384b6a37f1b343748871237b3ea438e514f879211f41e58a4b229e28e28ddc2d106fd46e643986e8a36f1c9c38b51b5906620d44028875096e1aac37451b388fa191422551b18be617c401a506b85f241aa8c9c55f232542a6854838aa35f0dc44cc51ad827e0ca28d5c2e7053146a63d787c4a34f190438b51a38106021c2ad85690ade468a8d2c35d0751468e50b919313c546862b688d6a33f208c29e519d8bde1832851d0a30dd1466e043808108fa112a8ccc8750dd1465e3948716a32b0c3c1b65193892614f2847c2d1211d464603287e520f2411c834800d04ad463e04480eb01a1219630b884d10c944ce0f591330125463602a809aa317073c711518987c643ac039487f83ae03e4876414f80c6134c43f8fe7029d461e2b881c0a30b00f41f18de9a1d601d26f1cde90c26378a8c1c2cb072243228c0c597094215428bfc1d9021e06822f1c52d0bbb178c38985dca2fb024c89981eca2f704540d0507781be09ac160821720ed45e630383dd081a15ac260517782ba137c0c85175821207440d581a0a2e7091c18a8326a25b1944896517183c6168a880c5f7220145be04481bea2db15cc38b43c187820efc361510980a2442234ac1b70d2a45ae1cf87168d2b06dc38b85d30d2a0c248b4c0cf0919459e155809ca2cb012404e439b87361c5a8b1c4930a6d458605c837890df00dc437513b81da44ea827c21320e2413c12a515f86260c92864c0fb2191457623a83f0a2b700dc03a515988ae20e28abc06b03be03428aac7511002120280cd0190711454e1c88378a2a3193c305514f8c9e45362f7860aa2970b341805149859a1a0418251478832062a879c06b21e54516024809a8d1b1a543468716a277014c89d514380a2026a8a0c657056944fe31e86bf064d44f616581e321dd44ee153809c9fab078c7ea5139875a0f8289bc66701a144d6083815ca2671d4c3c151318ace1c3a897c47922253f5616c8fd4a25b17bc31e512b8c9e18f2894c5b900f2421c0f651278eee065a88cc14922320472892c1030239448e2dc81ec8f23052c3c88258802f052c7f28016a2431a3c3448716a23f02ec05c837ea23b420c441511b9fb2091a856c5b1099a07b4856814aa2331dac3b1511789a6053a82cc83920b14456258811ea2270b6433550c38296430c0cb5111876a0fc2887c1d506f1443610b905d04aa442e1968378a0ef0a2401b9076a21306d4075809aa20f11a41f851058ca60ac2881c7d70e1d43c624386a0a1cb0b641bf50d79fb617fa869c0eb0139433e0f590cb8f0a1d2c03a50c1870a0de2399c733012542ee3a580788d6b0cbc3a186b4a11303bc04e507784f2435c03950738e1e1f5c1c550679fca0eee3a6807487730eec1dc86c2a08b014c156809c9f87073441c4f9580e64144830489385b20e021a7c71f0e090d1e1a386bb069d223e83b83e2911b0194822407780ce01da445c1c720cd221e09a8fc28ee7115c3b94885810e4392440c067211121fe22e907290ef040c860486f810242ea433c06f21e121860e390ce8023071c008485788aa434a3c7c2c10f1d01ce030807280eb018403a45ff8d8e17fa12ac06504a909e60428278832f020c0cb43e580ce0f921f1c06707c5024e040809287c3019c1f043e980ce0fa21f3c06707cd0666041819884b3019412c425780ca095a0a7c063029d052e031814a829b018c0a6414980c60522224c47d089112ee36484ba89731b2425c44b78d9212da13dc08504f510ae043842a8dd71b1437546ef8d8a1bba25ac6c9096921561b98f948c031b1c30045fb8d8e17ea2fec6c70bf9214e43b8866909721dc425480f90ee203a3ddc8770f7520fe43b883e90a3221c44247f1910e1fc23d5c8870f551cc64378730902b21bc40a476790de1d9a41cc87f21951fa643f88508fb321fc3f447d78fb21f5a3e4c7d90f911e6e3ec879a906f20e441b48239072208a405c83910151fde41c87f6909b218442647f590c21fd2420c86110811cd64498734908f224c42347cb8f96215a418c7cb106120663e5881890031f2c400482f905e2152416c8531059205e42988168f0f214c3c3472f91021cba3edc8810fb51e2e440878a8e1f223c3874889911a1c3a442c8850e1d220e441870e90db222c387486b91121c3a35ac86d0d6921a643586b490cb21a435a473590ca1ad200bc735002d1cc639880168e5f1cbc00b504380ca410a830c10500c6418212ec06d04b914462b985109feb02347fa4ffb8e3e3fea219c08f0865028604480a0813b022404e426580da0992130c06d04c1097e036825e84c701b41314283811a0a0a7dcc08d1f710576035815c8137022404d409f8112027a0d1c08b0345068604581a0834f022c0d34f9980da3e62880c5f500691ebe43087aea1ff146c36f86fca1fb02ec3354fd18b9e3f421f8c06f07e143ee25085568f47)) (q (ReplayFast.packedGroup 6 0xb1c14f9235843a0a0a919c64317bd22464488870a46318047da86eaa45f0dcc1c5521f80d6487a805c5710a1a1264805522d886e10d46bb522b86e60b9c7df52298cea489e39f8878a44b37a41f05223a12e14e2910c4330c7d487e03784f2a43b03e40758d7c8f4f1f2c3d350b9a172024a88ac0452229486e04682d101a148662588506a42b12c490a8074a42f04040828d66a42b1d9408f5213822a3eb23adc0630eb5484602d8034a41f0aec10a828704f1482e33882f4a4070764087815c8617076c168837885570aac076809c86070c2c05d830291af1aec46b9012a3eb0b2c1c14a4b94960ea2808c4ff1e913fa67d487188deb0d8c39186e104160e941d482cb0706078c0ef86f514a314bc7f446f584160d8c37a8a50949744f42f248d791ae1b8436f86cb0d760d846328139064a08bc525901106de0dc45578a8b156229dc187849104821c1c55b501186f60d8454e8a8906e629d411c8a5f04c23c361288eec97bf17a42fe4ad5892213fc25b4a8f907629ee7d4909094cb197477e4a4b8e461aec1b08325045e04e463288d702361b8436f870d0e161b2c52583a507520b2c1c180cd03c6077c5ef901106e2299453d8ac3152629fc248830f04821c1c5714a7b86e247345468a790b020bf453190371592444c128865d1e1929961178a8f14f6090417e8a6515a22b5412885e90cba17f48f4c61723af211c41d51cd8e1a2b32808caa1153e2b345524bdf8a5e29447f44acd89222f7a525c1390d76319446b811b0dbe1c340f2820b22ea292c5508a9f154a124427f8581202212da525c6bb06c20c94117813918ca1b7c385837114962afc53c8ac30482424456288950bd220f42fe4a4b86e21aec1b08325045e319437086df0e161b2c35c8a4b118223145478a7b110e0c3c1208ad10bd21c1c2fe849310762b347d4871d0aee10c42ac4a4ba39a292c54951cd89220dc4117830f14961c1c53f824115c51c1e3858707209317a48244a4b8e1a473246bc6e10dbe1c3435d8a4b06de0dc41b08c6502720c945418ab915a62b1c39188d703ca082c57291cd89fe160484885bd11b320dc44d48d791aa23641d283a905960bf41548383019a444c46b4bdf89fe424425b8807112d292e5258139187d292e35d901314961b7c62484910dc22f7c386811b096e200c7d4901d0dbe312435c85770b0e16046288c590ad2154c39091750a56177a525ca4b18ce1aec5548c6586c2424a528c5e3082e063a525c4fd0d76292c61f85010a0a312462c86e315521b9c2b8813104020c9c194918723b60d746328c3306f62c941758373171a090415386251e61292e27e86b9201a2aa251cc7230e2d289e2b78716942f15bc8cb4a018ade12fa4f1c6e10c3a1c7c37f49998942154a49dc1090341235e14f88870bea18e2450c6bb2025112e46b89e3239a19045258a390d8e280451385710896294439091d71332285c450807f0ac2194c444893b06e6480a4f1d1cd0c822804513857123ae266450b8083010e02043fb88232326278c8f484bf0792158422651ed8ae247aa8e6ca01144e15c422591eb14a1292e5008a270ae2112c5288721239928068eb8999142e112c5288083010e157429d881f1042201c3fa920b13c6124c90791ed14721884500871f149617bc8fa860a9403112c528862121fe1bf450086b709fe182c1e484b4a3db266450b855d010e020c29d88210fea482c4f180810c9247b2907c6410c9e466c525520b810e020c4cc8a170aba14ec41087f523ae15cc09f920aa41b12fc35e860aa417021c04084c723ba0f2451c86490899475e225853114a126660988998a35f126c25f4999889629444cc91af144e158c4f18529238546be4cc844b14a246bc8eb49998ada112c52889991496271638f91d2933315b44e289990e2d271632089c52416466c513520b938a19042258a51010e02043288a39089a0f2c4f191af8a56470a4e2c6410fea194451c86530d8e46bc49d49998896294404180850e421c8c51389c50c8a466c3f79083133248261b78368a40f11e4335520588ce03bc2465203938a08141af85e50bbe0ea489e83a4a4031b242b3886ca3ff1c7c38b51fda3e612ea8fdc6550d4147e6436873f0ced467630e919ca3ef1afc30751f3901622228d7d1af10d947ae3908716a3c715742de51c38ad6126c26051a3810e020426184c10792156c226444b88964686439909a8897112c51c8649238646845138725103a468c8e9c64f0e2d46862b291c30c9e468436288510e2e1c9c8f151a1903a020c043855b2341470e40e8083010e474c2ad91a3144e46868d091c2a3a7292c40e87f123a6021c8f58a2723e6278c8f484c523eb0f2422451f3889628e432187f10ac6466a8f8c805107a17ec35784b4a3d7112c51c8a4b0c861fc48e98087010247ac4f191ef8ace47b61e5844ca3d720748f48521098147a60418087091e126c24c8a171402479e2c3853ea39b194438b51c789361312225d09b10e619443e0844b0e1a471a225d09b10e620742258a27234621d436291cd10d61c5c39491e3938a0dbc4cc519984820ca2225d09b10e620743f891d32332278c32891e30792112c3228a4b0bde453e30f860a8897158c04380810896466c525861f229d47961ae832aa3c7474c84d88730fe220748cc89e30ac6194404380810892) (ReplayFast.packedGroup 6 0x17a432988e70c761c0432d851b0a4a2194504849113d125de24792ab12ee4a1c3124977818200ac132848f25560d744bb8971121e260c5264977891e023c044808d12ee263489686530c7a242415982b50c76179c32182db045e196c33a89890bf9263694e848f131a1bac439883d011e0224046912d0ca618f451d82b50bce190c11785fc931b03040158265091e0d74047808d130644b44c6864312d126364a6808f01120234896865312d20acc15a82db045e19d49198989907e21724a6c08f011a196c4a64977818200ac132835d14a625dc48a898384a23bea4a6c6530c75251e9438908923b1c8c37f48c590761b6c12888470c2d0abe24792ab134226344a6835d128e046c09c8983250e265c321891d134e2314931899113122b5440488410e7e0abc117923313350abe044808d055e0b6c6e5c47d0ced2476943899713060224046891d045e194c15a494791e222d248ec6430da60f2c91848f18112022c948448f891e251c4d38fdf06ba253436986eb131a1b1448e92a110e621444d0891d018202d4044808d11e20c141728dcb051a3c3a939c3d5084126364c6927313213f7e1ae848f128e269c362894d123a4a847ef92a713224a8c4c6887310a202240468f15051a3752953c48f24e74a5445a498d8ac615744c1926f13193f7e1ae848f129a0304015826511e23f7c128899a9fbf24740478089003602340158edb1b623bcc144828b1dba3aec34982470c0e3bd475cc4351ddd251e247891d129a0d7400d802b0e464abc47386ff1336251c4cd808f011a44b44cb89a1123a030405a801b005623c4182824705ca08cc1288eb8928f18744cb824711e208cc1288eba918b0d743918fde891f0d744628729091e3e94473c0c30182023c04686b71265123e4629295091e239a462c48f118a251c044808b254e239a766c60d0d7e0c924a3c35d091e2314047808d225a24544f78947005a006c0158a4707ba091c1e582331d99284e1198600918b49cc509835d24c6231293bc51b24e149ce1ae8723018202fc1c19276942713241ae80c3018202fc939859d07063d2c2c0858714254abe060802b04c949ce1ae84c924e6232639188c8a4e7030c05f808f01161ae42d1855892cb1b0419348c98a621c0245fc51724e1123e4b288af091e259446488bea14b082c0c548c9a4de232493986d306e21b142b090a4a4db21cc37548cd84160ea245fc48f12ca233445f4fdf818202fc1c1895f84160e9246fcfa90e3522fe1ae926d117e49cc1b886c50ace21ac41f88891016023c046912d11a60f2c38b864f11be3f7c2fd822f0d5e0cac08d84b8919b123c4af8965119a15a42ad8715061e1b4c1b886c5011e023493988bf1192124c31e85e71f754a6e40584b4a4f3195438b495f891e0d744af801b0056249c09c8247065549ce047808d0c9644b4469495f92ca257c45f85630a0a1b4c1b886c525352596044808b24e5257e2d383710d8a02240459279115e4aa44b289550ac6222440581ff037a06e42b6811b12bd4a960f2818a926718f431f864f0cd524b632d871a924f023c046912c9233214443986ee891f0d7448c92a5124e22a4369929512664abc249848f0ada24b2957c5050ac6023c04486e910e621ec4028837255e12d40f285bf087e10d46e952a58112022c952857311514a9695288a8891f023c045848f0926155c4965281a5021c3a49bc08f011a24da8dad1b50b794abe044808b037a06e42b6811b252624b249bc649225a24da943c089011a196494352ad8a4212fa955c089011a0bf494652a98112022c953c573254b04fc0df52958112022c94a52a38da61baa950c08f011a192c8968996a53f15bc28691d8a53b1b4c367896aa53719348514dcd85160a1c6e6513f818602fc047808b227e168c2aa4dab9b560a2476252998d8a429294bc383074d4a562b8820503794a4e24984b692bf12dc249895ea4df023c045856b24dd4a460ff81b8a4df126c2ab4163a4de058c01480bf02ba4a441b088e6a523239c06180c1011e023428f92710e221c7c935528f90da1cfc339528d8cae0aca945c86d108217ea944c0c1016a0c22943c241056949be0b1926f028622bc942c6d3061e0cc493e86eaa50741f438d527f8da649fa7fccff9112d4a063e4908ca4ff0cc4374927d8e8621f293dc80b10f61bb293cc08f011a192c93c52758afa14e289fc08f011643ea0b1c16324ea44fa939c1ff24e549e68968968a4ef07fc1d252758112022c38a81bd02be06fa89fc08f011a04c489f496592aa14144b241638112022c0b48163037149ce09881b88e831d0425b526f916a04c445a8089011606e40b48089011606fc38a926f064d49c636f8700a4df023c04686bf0c7949b606180c1011e0234388872724d719ac31d5269818202d418252678e7e21b28e0d1c110d547ce8f984b4a4cb1b1485152638dbe147c3918700a4c30b3c92fc22304bd49761649256a4b7015404e5259845208ac36152578436097a3f5c45b07620fa43f5842aa4ab172c2d1525381f612321ccc0f707320c02928c45f0762184c1f4524f8c260f9a926c1050eb5492e043845d1071346e06c80e31a3508de1348213046d492609a832aa48f10d421f8ddaa48b03b4150809ca487076c0d052418daa1c6a91fc0f7247b0754068523b81ee48e60eb80d0a46f))) (q (q (ReplayFast.packedGroup 6 0x3843f04dab9b9a36aa4f4c08113d1482e073920aa5d303740f6414f839e053a92ac06525d108de01d8236a49f118c927523f859648fa8f3c1d724a9462e24a91e68a77157429d4f2fa3163cba8cdc645233543c639290f08ee703943b9488588b62212440c2c311014ab62b792aca647016c99152c183ba4b02981c1dd26054bee94f92faa5731c9c95c48e78ca6239a68dc0df1a35224e0f1889295ab158c56a519d8caa46728b3c0ef22cd472632891c8917f1c8445f49378c9a24da9a9c13112013ee61678fb880ef184c03b535188f20b4c068534f88fa16ea9a6c6530ca224d29a5c5210bb53ece102894685333ecc14c53498a1e12fa9a3c521093628029a2c7ab05314d0e28e84f2a68308cc3258bdea67f0b2413147978466192c1388bdf107a1e5a3abc7570006003c912533d8436098299dc5ef0ca2183299cc6c106994cde3a38074a3130eb41f25135a26a064204fc0ef013d01de8c4807684b3085c12c5335953e0dbc557533386de2ac2998c56f09814cbe07d80f70bb94cb60798308a6571b8c275834ca6530f2c65d50b9806e42e23dec4e50f794c9e4c48674a64b16e4240514581d24512991c29f0c0e4c8610e8246a63f126c2a9531d83ba24ea7f4c6cd1fd14c6e393869ca173035485c8072822f045c2a78faca11f0cdc84752c188e24b0298cc71f06c21bfa3b2c3dd095a01d43b28122a62f0c0432b8308a62b15c41a2c72525a10cfe047806b068a0cfc81986c3078a00d2989c1df07014c4632e871b112e1eec425930f865e1ac430b51e98bd248cc32e91e8a61b1adc35e90330592097a396c08300ce132c0e6872d22714c2e32485fa92d31b3c2f489690dd54c2698489d90a062742984c5050a0227d2983c6491f6d29063098a40a60b06b404d412182961db48258120a60715340d145c78b8e168a980c1c701c61d6a899c0d722654bfe25586c2a5fb487c4fa52fb80d601bc27980c9018a470c2d052f98aee4b4a97bc38b25eb1f44979c87521351f5641b87d4a5e301ac0c652ef839e4bb6269814aa5d715b47d652e9810a085c39752e78ece1dea972c06b03114b8e39f87d70cea1c2c1c446158cba1852970c06f00d61af435b84faa5bf197492052dd8d821aec27d52db8da21ba2959c0df04d60af441c875b0e8e001403948f9a56623e296cc4d313e94b5e10b888c8e730b0439c504f84d2413a96ac90d05ce23ca969c89121354b4632b8716a59f071c0f852cd818e02dc18452938abe4a4a7f4c6e91fd221c2965c7e320f23f94834800b0295353635e86b709ed35066a68d40a59317a42fd52c78ab64482962c6cd0e314b0e26485a2a58315342d0524d8396493295fc56b0e2d4af62b185bca31300540039188a57707940c34a138c96284a95cc2fd075125862988960a56b157483f52afa55e23d21acc6e106b224727c8c6590e2d25867c889609eb3124425a496192c20d847b249619eb211ec037806912c223f4211862308fa24324b0d2b906be1c8c38086bb24e24adc80492b5254e258427f92aea57301ac0348361031e06340988fcaa56f1b841aa8d4ea56b01b47c88ef8a30b0eb48c252b393620bac5024d4b84ce09a46a552b18f660bca7bfc0c9018a01bc03585a31efe1682957c9e104a2254a4b0c96104a22892950c961144a094447e4f5986c214c47c8806b00de13cc0368f651ec23d647168ef9099e4a8437092a793fe255c12888f8a5433d940378f5900d638b426784f3018e1c043818ffb0e4628144d890c911f20bac7924f9181920314037806b0b46168436f8f7f894213da6aac0691aa93c2e7858f7f0c263e4294ecf590c263db2948d01d24c70e24883c7d7113935361338d4ca1870a7c1804fdf8ada1c5a7ddc06d00d234ec76e826d1d753b0e13582691d853c3e32c824123ee0c926a7c06d00d60c4c1a64d499a9e184c6a447e18e9a1f8c3f04e8ba0a20532566c2bd111901de03b8256949b084c520c2c504ad28a674a826b1d1528261db843293d30afc06c9068934340cc132499b80c6073c3af4997878a1b0a34fc54d09f1096616082588d371a6c388869e932306c449d498d83960414861498382123eb24bbc62f0d8525c60c9836692d701b412f802b01a125a6439883d0bf5255637186c2929b10848838424928f15c42f0490186a640a247dc1d5243512be35784af0bfd23de2b18acc91d71fdc42148e78bde09f431c48c990da1fd422748698dc613c2096c317025a0ca2432c55d0afa14da427c3d107b200d2383c64b06e608cc171829c8deb148c8e142af80aa0282137c2af091e0d744bb886504de1c1c47386f48e0f022404686410c860ad412089088deb0d744bb87230e0209bc475890b0db60abc187848f128e242c36385e924ee14ac29288fb120223dc2b184911f7621a4383880b045e2b5408d832a84df0d7424782af12ee2194391826f12d61bd44b4884f0bd2190c91985fb045e0c9435d83cb0e0214944aa484f86ba123c157897710ca09bc37a89690c862534391883d10b60d7406080bf07060e8c16d86748deb4a1c247426f84de25dc060835d018602fc9318a0311921bd41c185a3145216047a5426f891e094436d808f01120234329863d05660ad431d85e705b608bc32d8617109e1e6c13748658e464aac047808d12e2243c526830f04a21b6c9438a410d8e) (ReplayFast.packedGroup 6 0xe2aa60c5ef0caa472431e821d296552fe1b7908c92ab0c4c4aa54bd86e24232a5dc19b0aa552e67de94a902520c9a7fcc6d91ff24072761c1c70eb5351632a94b3239134ce6a28d331d863aeaa5bc2e3052552d61a681130d854dd63719374a96718f43348282a963183435f85f10be60ca4a57c129006952a618a831700692466362891886330c64a5454ad80aa4222a55c1e1031d527625094789a8b52746a251e1a3c218e2a54c31b00693c1e7988d6104d63c1aa53c2d704bd4ace03292b2a94b3d1c2dc8e969987160466154a386de1c748578368a9430f4c099949f825a0ca418a8034a93b09b41338d3aa937160496954999ab63c9ca4bc26b1df5472e2b891ca83e707040df81f31f5940be371902ea92b04c4195535586de4d541b45493840217726a2cedd1d8635123abc0670ead52467a585351cc9523e0db8716a91b15b40cd8556a5d74bac0dc548b82221b0aa29c6cd28a552260eb85a2a71f07f49c7548783aa0dfaa3cc56d0aa147862f7865328f24782a42d1ff0ada10caa41c30f290309447f554798ca60904158868128f151fe08884f6a8fb2d941288ceea8f712a42a95479856a0ac404a9477859a0c22a3ac6450ace3efaa39c64525314e169c292c4a8e3194ca37c571232d51b600c802700d201bca35c3dd083951a600c802700d201bc1ee8420a8cf0b1c182546588ea108aa31d203031142e614790b8a8c305cc20e545f8daa334a8b0c0bb22c1517610091daa8b70f7420d54598a5a476aa2bc51523b5515610085e4a77b1b849de54538dae1b646045451a20e1c6aa27c0bd0b4941f683e92dea89b15842b38ca8a897159c65554498ae613029ecc37327b1511e2818c9ea1471b1485154458afa1b6480e889520fe20743528fb09023204426b4fb59f6a17f2a21c5030a0a2e8aa03c373280d476628791d88e6b1cd441d54418f561f3a93ac5630afa49d484b901ca87f1d043774f93908a1e6c7c948df91be2162a1ec0b3105a1632911c6d7092a161c911871ca87720fc919541385c62cfa917c6232825440e1b99103245d3fee36f851b1ff550e602b875ca86f146c3815435826614a4260429985ce0a623cbc2510f2d50ce1288616a86311c42ce542f990e0dcc5dc542d806612aaa15c3c107e150a69c48600a84f046c27e84b6a84b04c419453818abe124c194860f02364e02251c4a31f7943fe31090fea7fb033424653bf8c8e19749fe4833906622549df542385ce0b94597542186ba424aa0fc621282550761728674a837128c3615419a0961f7aa0bc3552051505609d824506514efe36b8581277d504e298836386c63f32a08c58126f9503e1758afea81b434c02a81bea8170bac582540985ce19d2a02c2e72809501e1719290a80b0b94598540390f2213430b53eb83264faa8a7c655229d500643886ea994b159c65250d38376434c0df4ca58aca15846525275892649d29ffc6d30d9e2fea9fec2e527dd4fee1728294a6231b6498853f982be3f029fbc2e307114db623885a29f1b158c9b64eb19f0a3ac42d98f8c9ef301a403780b70192123420f4ea9817a1672752cea51ef216e47544ea58b6216bc7524ea79d4e3ddc2d98f7aa2df022c8b753f583fa07040748188a7e71ba436986d117cd047e08f904d03d94fc62b981330a4e131a931d2630e354fbe914909aa7db19743394fe98b02140c7f453eb83ca06ea9f4c65b0d3132fe2be8cbea7cf15842b28cd8a7cb161c2be8cca998b161c66253e38aca2ba29f0c527098116d62da85a927bf0e2c883901c95c7159457153dd8aca2ad29edc56b0936016c02b84c4a7b30b8c7df53d799562e9c9a08b3ea637195c98d53d58e7a1baa9e9c65b05b61a7294dd29b10854efe38c93bf0b754f4632483cb23e54f3e41f87d0a79b0f2c8f853cb84663eda9e4c71f0c461c129e3c4870bc54f1631185310e091cd62488734897712ec42153c38b021c629e0c5e90d9e3eda9b2c58126c947ce36491f2889b113447585fea77f11ec32d8696a77b14ac7fd53bb8d9e1baa9dcc47b0cb61a72050c0530141265e1e18996a76f14042828cc4a763033c05e93b0a76b03ec18053b3890e1a5a9d8c30127494ebe30f860ca75b159c2b28ac2a757014c04d53a985b60ac29d3c0ef01353ed67da86ee8977202c25d53a588ce11cc34e53a38c9225a29d0cceb09fe333a567c501159d3f6e7ed85fca73f0b6434e539d8dae161c83f539b819a0e0241ac8350b7932fe2c08cbe940b28ac2c08a04a1471b44851539985a24e5e0ed837ea72b064c0de5393894600d29c8c6d90e354e3e0f980d0a71b3ffc8c9538b89724e264058842878b0f141db860aa70f4df49c2d2f3112d4e0e35e86b709e14e061e484b8a6ff013415b537d8daa197438c537ba46619d413386169e4b1b7c28d84f09e4303ec1844e8f9e423a3c2d98f24a6f314c420d5377892621929bac4a50d854dce2c38cc6a6e315f4969536f9f5240729b6c50509754dae89a818ea6d3316c9198c58a6cf0bec15b4fef9fde1bba9b2d09111b24af29b1d0a90dd94d860e880d0a6370bf498d535f8d9a4a629aec2c706114d6e12890b4a6b31b541289310a6af42349aad0af0e35428e28190a2a2f3016c8bc517d81ae45f28bbc1e122ed42b60e490aca25303848944dcd81c24c92396c4610e59185636a86148fc3)) (q (ReplayFast.packedGroup 6 0x56061ae818eaaff04140a5557b8bde1944abd557d820a065aabdd4e921dd496692c8282aaf311c42a68a0893eb11c450447b3838e27d2178c7b305e155de1368072aaeb133c28355738bce18f2089c11302b955c604280831b25439e0e390e7029155be04282bb050e4102ab6c65323d9448e39085e49d4f03948914ea59d4a3a9a572ca9314d20944572556b99ce32cc2828cf4aad311bc1de83f08ebb1d74ab3c31306a2015c1935565801e0054446556388820a72971c65d25be0bac44c92e31139558616690d90bb116ee23284590b753c0e3288f02aabf1c44158555d8cae0ac2aadc2d704c54ac606f92b100e5478e2bc91e28a2f1c8428b54378dbe50daaabd4a92aae00d2aacc56f090e1c949a55557824a0c9aa1fc4910a0250faa84c35306265424a6555558272149c26155538ada47faaa8c4710865553e36086bb09e9553609f91c2905316340cb877910512626339898926154e969d286670c6d552e4268898aa9310c42a855478cb64c6aaa2c4a509ed550e96f9075246555062969492aa7f0d44814553d848227f2a9dc35122bd0e9e17e8727074d544e02d94dca9970d4ca6553e18c263d6a836c1d1011603e483653cb83a2068282dc1d520b54d3e0d881a2a63f40cc13052f98072040c06e81972a2601d2974c1cf099a535296cc46122714b1e22a84cf227143b607a806903c643b2950c08d059e0342936c45b07620f82917c103038a065a115c283045618da913c5b103924ba290ac10f2605445e01c9214a1ff0e5c38b50cf839e445a749c0ef08ce026c01084329d233a4c74884d31c2d3c0e2f786389e0315ac98f4e3f8c32272c4b086df1c4f16044d849f18ac63d644f885be9a9301bc035934312ad25c61878970892f040424b84d69a7b3d3c3098f429463109c31b4a2b8aca4d3a512c57302664f8250fc5e9260d27d606e90ce93e30f2423d841c937718642c0857d13e1263e1ea914e906b158c2828834929b489c375492f80da01ac35f86b7069923f632e8e3e8c3323f430c8a31256e24bc515861914623fec4fa8961018e0314037806d00d60e049508f0109a63882497ca2b0c3248bc51847418e821ba230cca25125e26ec30c82db0d9e1bac43e87d707120dbc4c746199456253430f8a1f144a1b3c2f494db0c324c1c037806904ce09a46a446199456289449789bb129a187c50f86cf0dd621e442685e90c2e1864231887d0fae21c47d480c7018a01b40358069131e0dbc1c4838b05d2389c1bf871d1a7a38847818f3f89a64892713ca2b129a187c50f8a250d9e1bac43a86c50c924b1c43549d9861e0cba497ca2b129a187c50f8649125e1c9c32b8a250bd21b3c05b801912d23edc1e5822f13b21c5ca698573013524be5128a2b129a187c50f85e90d9e24bc32593ca929b2894367926d129a4be4037806b268525364028a2b129a287c2f78e26929b20f45128f3f144a17a40348027129a4c2c1e5852713b13cfe2f4883d07924c2a713c9f5229e0f241ea89d92612159c7ac4a2b94560324063866a9457389c5158f3f14622584512865d0e4601bc035953b143e188487f8e4325b23e02a9dca252a731b549bdc65d25be4bf62f48643112a225c44c883d10961cfc9bd4f3f94563cdc5124f3985ca191c9f74e27945626ec05b80c7061228947138a311e6f1b3c37588711e533ea496f4e2785d63cdc037806b12c215dc32e8f391e52389c26986fb25f93cde037806d1e7e3cdc3098ee8aa6f0bac858553589924c244f584ff146147a636a91e88fc311543f0520b857e482a28bc6df0a2d53ae2b694eaa86b15cca1a4fb38e523eca8cdc565233554162b49504a8f715b4a3d550d8cb254328d7c56b235d3e9e3708fa68ecb00e43b2473780c61cda34ac0ef0d294436160910ca597018c965488f8c26223c5205533838e5352a98c03d00e948963f08fe510c2004c0029224a49b020c926552f809a4082a96d4a918c923662dd88d90e3954ae3638850aa530bec17b80d0aa4f158443545178a2e1bf2a92c83d0c01548e1758fbea11703e48455331845e1802291c523266142a685486eaaa430b3491d551f8afa40729b3c09526cd4dd618c9374aa3b1ae435d8118aa3703a404e55198be20f4c30554798ada51e2a8bc6e309ed545635f86b70695544e3bc8748a8bf1b34a2f551183c60dfaa3cd4790aae46040ee80d0a9430f6ca50550fa37607540ed81bcaa1b17cc11d860c99874f946618cd8aa173bb41348d50a8371b8ca0d54b9848a52e2a84c21b205d541e33494e90d3954162c78998aa0704cc37a5501850e0e22a7fc3d3093a1312a7ec6ad0e3953ee13b94cca9f3159c2b28cb0a75f19549d754f7825e0172a7ac1310381537604794dca9e7159c58e50fba1f61554a78c46b0b4553be2b185bea9db15dc4cc54eb825206740df547b833a51eaa70c0cf29c153a616382cd0c71539e91b8638a9cb0b1c14154e38d9a1c6aa70c0bd0601537e0ed8faca9bb0edc01a54db8cb60df2a6cc35d2929535e59f825119595356080814aa9a70bf415b54d185b20e0a1e1c3c3086547862f791e08947128c4aa54b786e652da251d3750945533e1b993f69e47355c791826b1ded513e05c944ea99b196c31c545f8dae517aa65c159205e477ca64c2d504bd4db69b68556a98f06b40d88190a98b134c92654c386de) (q (ReplayFast.packedGroup 6 0xf483392eeac8b414403c5643858235c491b8d6e8e8b0dbc3a25633810658cab20c74700f158fe3198d7aac7b038c06f963b9ad243b468c52ed8386077c0ed81e31aca485c9768d80ac7335a4b1bc1d51ae958ce6b381db1ae958c6b189632ac6b1dd43f383e6ac67032c131563186a635cab17cd73066a35d2b16cd6503be35d2b15cd8103c635d2b14c3911ae9569641c80072b4948862a49220ac1f268468c50db88ee0fc2860c2bb044a35c2827c1df02b9222e26781491afe071c0c18d688f230b2492e82632c1e35aa113c4051b05011e02383ad01ca115403387fb100241e496391391aca13242658d8124c207846b78085042a0b0c398876101fe089c0ae400d801600343c844d985aa1ffc6b64227838e5832112c0f31a3203dc6b480fb1afa034c05d888b1ada0894827825e844b034c0798d1901f635f407b8d69111635b405d82271af2089412f422781ee35a40798d19038e021403080fb1afa034c05e80b9244a134cac284c91b021d1c3a8883910020b0c6ba8d85225e19b486d85a2844b034c0798d1901f635f407b8d69111635b411282270066071c05e83f109b213246bf95850b721d1c3a6876b0f0e05349678d75065a0e148b0504f88a6115422b8d7b1af23604af79568911702141608269209e222c196845708b235cc6ba8d811b0a224e1c8889285e30aec14390c105e1580626484d32c01581e0e781c91aca35a40b396071a313f1622b8fc4ac4f58446be55c183c618ccae085a4ac4b0cb4b11d1531ae558866b98d711b06460c6ba561f811e35ec6c184172c1635f2b0ec6811b05586e03480f301a15866196834120c23592b0bc0712c2905a60b48d7282e305c46b950e3857a0b046b890e31add171e23685c6ac2b0644b09c3371ae958461fe8d82ac1f09a46b983391ad948461dc9210ac1b35cc19c8d64ac1710449165609817602f4335525f85720aec15e8d6f24be35b2b03c0671ae2039c136803b00e61d1c3ee905d2c0e35b415e8213111e09546c2832d08f211cc6c08d7b249649b40e781cd099235949018d66ac0f35c4073826d007601cc3a787b50e8e1f741798d8508f211cc6c08d7b24da134c2658d652c0b05ac6bf42f39ae209b407382bf0ce2498417982871add580e1c88d72ac0305746b2488188c222046c055ff81c201caafec2d51ae91e9e16182790f4e1992afdc3351ae54b5e04292d6abf30cb46b7830b1acd57de04280871ade35ec233921aa1db05fc6b9509d882e360a847c26b1b0634643ff84171af91ffe162861308c6039c338888f1a3235cc0c2817f1afe35a499287ff105f20bc3324de99afe26860c28d72911f039c162826b00ed220622d84551af635f404790ec82db57dc0e181c50392359c6c08d752406139c276816d134235b20b6d20309d6423c6b78d7902da3464264888129a23612440c881249e00246f4488188c6184c10b888f07c609ac3f28d71208e2204196909d1ae957de0b48d68abeb05b46b955f38c260eb423183e8abe30a9ca564513812a0702270c4990a25136627084d90d8557be27284e9206557b606e81eaabd72e4c5cc8505174157a622b875aa3bf0c648ef54bb8ada52ea708d5e71c2210e46be55e7887e10d46bd532588aa4c92af2c05b07b943360708481219a01d2af1d26124ba0ad2af0c75b2596577e00983e09da33b4477d82691ab5577677a8e851df2387c7788d3b08ae3cfa698c1f90bb906960ee8543034928a65148d30abb7168489f80d0abb3193414d55d78c9e53a433486988a8315044fa55d5847a4ceaae9c57104025162ae8c7d7216127e62b8945893b7023c046912a93ab2754280850513f127564ea850313b5573e23e85beab9b124428084b6944f1c9451355cb924e24228eec56f0a4247728a0c089011a45023d1c089011a1e8aae4c08f011a022c89f85590e2a1af431e55c786c250daae2c5690e2d570e3218927148d48ae323922aa51b0224046928cab83168c2b485569267030c060808f011a24caadfc6bb064956f632b91feab77159455255b9856a03b404d5451a8a2530aadbc5db0e2a1a5a889c473222556d6955848eab6704040e7814a9f9f15347e755b18726224aad7c643246123ae324844f11d61802ad6c7dd102556ae875926cab5308142ef55a787be13c2ad2c74700e5568e2d3848cab4317a4945559f81c254c2854c6d321514c269848a0a9193192446454338db650caaced55b267e1a624f1c35513c5566e8e787c2ab33042498153a986de3e741c482772751565e04a82b6a3e30dbc7df49a185aa26828dcd1f12371565618a8324aa4319643065375a6ea00d293ec4792a413ba63698d419a8249f484d4ebf89420f0a6a0c25113b134e675f8d411a713afe75f826b04d23b2275fcebf04da3ba2ac9cafb05d62eb2ac8cb9d25be2e7aabbc06101be0aec05942f1aaee09b417852c58afa4b12408c4910dae42442c084ff1021047e08081c7023d546e024951aa417014c8444dcd861e0d9221ec00901c201cc3a888010e9e1ed422c867124160bcc6e6843d0876440aac7c109021a154aac6c57309894d2624c9348ab17197436a8ff2a1170234169908a9cbb02140418e5c80ef118c03b558981aa01ca3a2c7451f393c9e7688f2704ce3bea4a6c94d0ced561e19183a8aaef00ecabb5585807601d2ac1c0370125) (ReplayFast.packedGroup 6 0x224e2a68432829f008c014906701a658ec068846b1af9003600696131ad900360068a411ae900364498d7100e635e44d08d850c263f1c19c8d65039e134c18d80ff029e00348424a41912635c47e390672c4926864498d71067235940e780731af2134c18d80ff059a416c4d04893867235940e780731af2134c18d80ff2c7a224c6c289a191021d6a449d63d067235940e780731af2134c18d8613211e0fa2440c085010e58fc6b743e9a32255941f445c788c25312234c4690b8d06160c28d1888d311a46c283391aca072c04180731af20c6c07f80230052419c166905b1102034407d8d7d08aa35cca6287371b020cb44498d74910311a46c283391aca072c04180731af2018c18d845108e611e43b08d7b1b021f9c1d884d307c1171e2e38d75065a290487345c79ae22904b098d6d00e635e419c8d65004600a48338d750b8e114422a888101a2487468c80111ad1171e6b88d752c7a11a46c283391aca072c04180731af20c6c07f80230052419c84284c909a6133c6c08d7f08f23f542e391e7134203f2520d30d08d3584c6b683391aca072c0398d790636184c2318a41219e35c4af38d1908d235d2867cfc71483419cb158a412c7a35c4b118d74948301cc6bc84632c2635b419c8d650396020c031831b0ebe411c8678d71211e579c52095a51a31433e6b98d75219e58ae0398d7908c6584c6b68613067235940e58083063603fc1968737029f01cc6bc83391aca03fc011802920ce034cb1d80d11afa11ac2338d81029e35eab09c02f2c2335d416a8265abf60992965c0ff06361cda8a9d1531ae1439e833838288d30b2c1688d711ade58f413592d68777008c01492ca80e7589c19c8d6508f60eec6c080730396359c6c183f71aee1a7c70842558cda19c48978d84844f10d434f8d7a80e700c412a83f10672089c68c963b0992359407f814b1fca1d3403943bbac760ce46b281cf08ae5924018825507e2132419c8d65063603fc0a583bb0eb5095619c8d65063603fc228847508de11a46c08d7b1afa073c043963b0eb611a46be963b06723594031845108ea36040e7831b08de35ec04388390e8e13346bf83f5080635dca988d1880e7592c6c1400780e6001c12a43bb9fca000c1dd4339a1ce0ce4986cd8523070b646ba4339a1ce0ce47e38d708673460c6b6802f1ae60ce41305183a30609ac84796111a31460eb1e91831b0211949868d192bce58461138d78abcf1ffc84e8d7ca61b4c34032810f1ace020c18d9052a307460c22c84631afa52d6b088d78a3070194b1e930d21ce043c6b38083063600c43af90471aea033c1688d6f042e29048c18d78a61b439c06780bb021e359c18d8031004600a405281cd038a36046b48d751faa43b491f82d51b0a34646b88d6d04d6460c03b8d78a30713ac1f850e79aea419c1c183371ae5438e6b991831b05416e011802920ce034cb1d80d108da35f218dc31b057200bc132962f063735b415e8d7120ce00a415c831b1aea008c06882c11ade00bc7fa82fb23750c6e0118d6d21c635f41608d6f057a35c46ba82c51b0a029c15c80ff20ce11e46c0838320b60dfc196831b1ad20e141c886310b6652d41a190e71ac9438e1628d8520ce11b48715221ac2605b2868c5af08ae20c427c85331f8a163283dcd190b5e115cb1d8d8307ee35dca988fc50e8e209c2c6853309f13f160e781c91aca05a46b4472d80c2115cb1d964e89df1cb4af78d811b0a088c6b782c3010a1164b1d83f7080a35dc68c80612bce13e4250903309de35940e7964e8e5b55a419fcd7b067e360a1f1c1c91f890cfe1fb922c844b1164231845f1afa35e46bd808f10cd011e6bc82250c26360c6b6841924ba35fc6b580470cba1dca112c5b3039207942bb8d79075a1154b1d847b20ce0f8c3f19079105a1fec3b98d83083235fc2ee84cb0b1a198c299907b0e5a27dc6b381a909e50176047906708e201747e3961a80bb023c23890d11b0a35e46bb90671a3258ac3098d6d24ba0b2486f930d1ad60174930933f04be35bc0178033044a488419f8d64ac571154b1d9184a1a311c423d9067059a586c20f8681225e35d2867d06722a53f1e1658d748f23037403a43418f22073c0e48d751aca35a4b0182cb08c60d0407b963b061205ac3368d7f099616bc7e383e68683184c6b68341267d1e46b1d846300ce0b0c04280b310721d847f287470fce43443098d6d24ba4cfc6b5832d007601cc3c88d6509a6577c86750d1810a0b0c23180672c761d843f388390e8e434442b507bac76019c87684111ad235dc0e4907aa5db0b0c13c52cba27a35d290bd2cb07c1419e8338d7d242e115cb155217a0ce35f4b1d96371ad235d40ef81db03c6359490b8d8125da42b46bf52edac1e58cc6c1906725da35e4b188d6d2c9a36141fb8d772ca20b046b786331c2159469768d7907ee35dc8338d7d2c7658c46b680650386593e834874b2a6159368338d7d2c764bb46bc96311ada01940e182c520d21d2cb25d53107ee35dab1dc0e101ca58eab24c2271a3158e69168d7aac5b0fdc6c152edac5a4bb4269962aa5db419c6be96371ad2115407292251a3237a4b1c90671afa070c97696478ede1e147535067a0ce360a976d2ed1ae9419e83384171a31419e6c18d7503aa077c0ed81e31ad2359490b8d8101ba10241fe8d771af2))))) (q (q (q (ReplayFast.packedGroup 6 0xe6e1a08d7d1ae20c2c0378d8320ce4384991846f2c710d066b88d8307fa0c2e185839b1af2360c0238d1920ce35f41a08d7b0e7635bc04690df1ada0fa434886811b0a48b416287ff264609a46b5473b87d20d046bd8d791afa0e6c833873b1ada0b244b5473b8832011c68c90d50fbe1cec6c182170fca36146ba92ed059643121a0c34107d23f1c1844691a0ce4b3487043418736419c04790df1ada35e46b996291b061a046c28d7d0d161a4438b80471a320b143ff82691ad61fac6b783411b021154b1d84190a8246146bb47eb858e430a1cdcd790832360c067839b0e2a1fac1f487e521920c246c28d7d0cda219caf18d6c90cf0a1422880471a320b143ff82691ad60a7c6b7882f842e1e9a3ffc0471a3258ec03b47eb87d253821cdc0cf07360fa498b439b819e360c38b869106120e6c6b944199b060fa43f28d85087a35b430984191af11cb62d791552bfd106621e8d6d1b060fa43f28d85058a0ff41fb8d7d1aee106439647e58d0251da396d06700de38440478fc701a1106623a846f1b0235ec04383f71aee011c68c8fc50e590fa6b018d74877740cc12f4047808e360a02ec2bf20d1011e02384051af1011e0238d7124be57d46b284171afa43b46b4963b1bd2003e22a81c7099e0eec00795e0808f587c02e80471b09017620b8d7d20ce0fa4b058d7a808f10446bb84171afa43b46b48405008e582c6c0805d1af50fa623982cd2c350eee0e384cf242d001e6bc8d6d057a019cb1d8451001a419c3ff8d8508e611e46bd8d81010e0ec41dd875f107241a4823874720f2360c1f0960109960cb46bf8007083234621ddc1c9039e35a46b290ed07d234641dd926c8f2b0b6c6c284731af611e46c083b1010e019cb1d8451001a419c10d82231ad635bc15d960720d241e41f0960109a65832277c4ef04bd136623a84d907e257bcb0844d9876a0ef4b1c443dac5e4cfa19ad1771b010bc66ba80bb24ae35ac0699067066a3e641788d6e84ab09acb1e90ba844f35dc23d84fd00e210d46bd8425028b1d443a787b50e8e1dac13582bd2c7a419cab483f7099235dc8688d8109d635946ba825505ea0e140a2822722160532113c1cb044e359a0a2c03d0e8e41743a4826b057a58f40308cfb05a20b646b78d85010a410c22c8839087a051492a44698bde183a0c2c1851b0611b433f90fc830b11b483387951b0606142098d7e830b360c6b9830b1ae2136420b8d19057a01942348d692c7a11b483384fd081235dc01e91831aea4b940688185011607146b3418588da419c06895f7030a419226cc46d20ce13646b6826b213a3462234c46d20ce43b407c8d1908d209ac3cacd6d09b30b5c4b5446981f258f423684d90fca35bc3a3879d0f2a35b416b84688fcb43b43ecc0791a311e568338d7505b20e4c88644d9a1da346407c846d20ce0234169908b21e601bc6b28d79030635fc267807921d649b4b1f4469a0ce01b495092571ade483c6b543e989965812132c2c904c90c6e3ce865b20ce0b549308d6f063635e492b8d6b241e35c412f802b09de219c6be43398ca60ada18dc2d50f3a0c6c90792571ad50c6e3ec88850a6635c43b5800d20ce4cfc7d696191acd053e0e4924a80e735a468c814f00e65882185d0e31ae9053e0c29067029e0b348774185811e35ec6c1845b07fa35e2039d18320ce01b40398d6c829f35c46ba8d691a32053c6b69067230657ec1c1414fa306419c039c011065a0e0c6ba400d806201cc6bc84691ace0034228846108b60fa46c0400d801a0c6c6b4400d86720c2c0068d81029e43b468c818507771f9c3a88078830b01cc6bc83bb1b0a00346c0818508f211a46b3803124da0fa64498d7a86730eec6c296131ada00346c0802300520c6c6b490ed24fa34641358d7086370c2c1dd8d85110200346c0814f030a0ce46b2831b01fe3b0a1ddc00d1b020c2c0a7818508d2359c0398d790672359418d80ff004600a483383bb1ae243d46be83e91ad2071c9128d192c3611c46bd80870eb50fa618583bb1ae20614b098d6d063601cc6bc86131aea0e5407b8309249e19b441787e4877701cc6bc96131ada184c0068d810616053c0c283391aca0c6c0118029211e0fa40e38d6921da21fc68c888f1af90c2e0c296131ada01cc6bc830b230636143098d7505960b446b88d6f211e136439c8d7d0f2a1f9c92895f31af6167c6bb430ba61a11a46b3800d1b0215346bd8533030a584c6b680731af2184c3f54185801a36040c2963b2c7a35f41dd8d70830b01cc6bc83391aca133c6bf84c92c2635b40068d8108d2359c07f8023005206140e381471ad243b42e58fcf1a3229046c28d7b0c260ec4185887f1afa215c3f18fe5111635ca185c0cf23cd0616b098d6d00e635e46ba818505960b4416c8d711ade361404282170c26423c56641858992433c19c8d652c2635b482d8d73065a35d40398d79099e35fc031831b20ce41a43a590e70616454c13581848617584c6b684691ace0ce46b28063063600bc96b888d1ade084c7fa830b1ad648dc1428385208235c2873c25100f2583a82dc4c920b60ce46b2831b01fe1cdc867c00d1b0211a46b380230052419c0438d7b08e21534a2780d0a0b700346c084691ace419c067905b010e35ec842c54d0b49416e19c92cb1ac93f3e23c91e6948311c47e749a188e2) (ReplayFast.packedGroup 6 0x35d40068d6f218235ac10d8264801b35d40a48d6d00e605146b280471a32004400380d3001a419c11181691ace3e5401d8d6b053e3fd20b4d2431fea3eb42b68512829335cc0b480471a32001c06981491ad641c43a4878b001235d415e8d7107220c0c142823682d300241628d85057a58746b8414980120af4b2140738012011c68c80731ada0af416282c104d235c46c28d751ade360c6b58d7307221a0414f830280e705a46ba40118012001c07b925f1ae100260038009002201cc90e845708b236046c28d732b6235d2039c0470292001c07e800900e652d20a4c009000e02f405d9067044a36146c186810bb1004600480731af202c40a28d65000e034c05e80471a320cb40a48d6d0022114c6bd83bd1b060fdc1f88d7709923a2ca984011828a359400380471a3235f490e80fb1ad200446b8414980e635e4b1380731af2115c0a44073828a3594003804708aa118c2308d7d243a36140398d80801335d40048d6d02d357ec0a7c0070176098a0a4c4d91b0100266ba81451aca011c68c8149070a00243a6814f0f0e35a40e395ec801300240b4414f872635ca0a4cd75000e02ec833837e801335d40a28d65000e034c0238d1900c209ac1348d711b0635ac6b980fb01ee0e446be8d69038e052441c90690e8e41e4a98814f1aee0024002873704a2215c1fb8d78829305146b2800701ee35a40e38085010657e40a4414f800e034c02380751a31052600381451aca034c0238d19010a002c6b7814926463f946bb874d2a6105160b88159028a0c2c003814501ee35a40b8816d1af213ac6c081c901f635f422b84e31afe16e40238d19265e06540698061029e2d8460b844b049a20e20a7c007028a03dc6b480fb1afa05c40b68d7909c635fc2dc84eb265e36040ca84c901a6011c68c806120f635ec0a7824f04a62c420b6c1950fba001c0a280f71ad203ec6be81710992034c0238d19001a1154927926d1b0a35ec3198d6f05821d5c0e4816d066906560a2830b0e8e001c0a280fb1afa05c426480d3008e34640b482691b0635ac6b995311aee4c8c6b783f7058235e422a92210ead05a600380d3008e1f620a2c17102d235e42718d7f008e34646b882131ada09ac12a8785032a35f4b16922d1aee360c6bd8145068106560b881691af213ac6c084e31afe001c06980f91ad207242d881f11ae60e146ba833722c105a66b882131ada0af40238d1904d605c4264827b0e8e1f7482e8169032a095c00a83e482d3011c0b4800684f7011c68c8d7105e6084e6b88007008e34641788d7282e305c4006906702ba001c0238213243a5852113c5030a0a31aa109c227042635c2113c0471a320034833815d000e03dcb0b4213808e11ec00382db02d305a407e4007842658f40038d7904f6089c23a839b1b01089e0038d79063635f41139569222258e2179cd6d04d658f403c422784f60c6c6be80071af2011c68c821305e635b4135963d05ea35940e78d8109b635fc03c8d8307ee089a17ac4c9063635f40038d79008e138c2758d7f1b0241ec19f427b84f635bc0038d7900de419c17a921b1ae90bd60238d1900c2084cb1e82f31ada0af40038d7908de35ec13584751b02492c3d8831b1afa11dc6c2867105ea0e1413d8d6f20ce46ec6ba427b84f6084c1798d6d057a011c68c963d00c2021483480471a32084c17982551ad90d0601e95fe84f7001c6bc962704f636046ba80071af201bc22c84531b0a35ec0478fd48637001ca5a427b9aea001c6bc806f20ce115c232845d1afa36146bd82d920dd06563098184800f001c6be8195030b06146c24195808e346410982f31ada0af4135963d00ed001e1ef821305e635b415e80471a3209acb1e9067111e001c22a8d851b0606546b7808d05a603440358d6504f6227c18d427b87d235d20cac2f31ada011c68c821304d60af422a8d83111e36141ef8007042e35d416c834107d235948ab808b011e359c6bd83b104aa1e843f6827b032a10aa1f4c00d20ce072c0e781c71ace36046b4912f0cfa19e438b81af0a86068a1a0c2f31ada021422a80471a32084c15e826b2c7a0c6e030905285e757f40368213008e346483382f31afa41bc6bd834105e635f4109963d1b0606146c280471a3235d418d964087370fa46b942f385e6360a1a0c26d1ad635cc8318d7485e70d046bc821305b6011c68c906724ae35ac01d826d2bfe1d3c3da82f304be1e544b5434189de419c23b896a842735c4109830b887a35b2109c3411afa35c4185806f20ce1a44109845908a636146bd82cd011e0342109cd731ae2360c1098d8506ba1f92109cd710832084c6b782c1068235f4b1d80471a32018439c82171f8e0e6a39cc2131ade085c6b98d710832360c0588d7505960e443f283090602361433682850f4d1a461098d6f042e0b040238d191ae60d046be963b1ae20c2c20c8061019e114423a84771b0236141cd83e9a442073c6b2439b810a1d843af87cb0f4a1994976866d050a0c12109c0471a32084c6b982691ad635c4b1487ea84270d046be963b1ae20c2c037841920ce35cc34890e10736114423a846f08ee35ac6c08d7b1b0a084c0438a4d058a411c1f4888c8d2335cc1a08d7d2c7635c4185806f0832011c68c806120ce35bc04282c10e72411c7e3890b01a2114423a875f1b020fa6910899b1ac9)) (q (ReplayFast.packedGroup 6 0x40ce0e292f88f6b00f43da400f81ca003a0a6c1c7029940860729324a03f190cac55003810a55da7f9c64f2749130e29384c2974b1ca45d243d389120f4a277c35b09dd1fae03487ea9f9f115489c4fc78546407a039c0fb00e53f1606a915a9f2b00dcac44f7589964b6279fc65729a51d5e0d587569e2319448a64f09810255c20d4c1d903513bae077918c9dcf01a4a974ee38aba511276fc64f29653b263279484889b19242264ec386de0d9a760c64f2a0d3afe2b291b29d1b10d47a24e8b8b5e3d1a708c0eb231937a60759304868315341a04dc780ae40826d6c0d703d936160e5957e9b070a24ac14d8183b6486a6bfc6b9267124b6391892c9afb429c3004d7b8aca0f2c28291b89af304e48ec4d778aca19244284d758aca573a46cc58111b135ce32b916c86b318741ac4d6f83ca35ba6b8c58120fd35be84f92da9adb10948888422898704dc1eb84c28a8719142a14d6b8daa35a632e92fd26f9359e36491c09acb1b5c85891070e39292e39485711496471225fc3cf097d346691486ea99f707243ac4cd78ace4f325d2c5712b5119be3378388928f08044a34ba38cba2de62f494328c2f185c500431b8e4e0c6a5bbc64727f52b361a99557026a40a253dd479085e0344532c599297519e61728678949b1b7c75f86c2948318f431b82d30cd5237e46f8672947319741854759810a1d624cdd4a51e91185e2ed93f90bbd0eee32e92df2a96185a1a5c34b069a0b541dd498985960c1405c91f492830d548af492d86be1d8619286bb0e01186e37b87168c2b29ec40144a38bd210f21c9c31309450bb617683930c2a13fc496861b0c422ec230dc761125a401430d862125c62f22496c361125a17e427e866d24e21c8c181894122be505ca1c83e492830dec78e492d8c8613fc57e8361176617a432e867510b6217441e884b246650cc117915f16f11d864cd8b048c3726245ce461587260bb427e862117522bec5d585e90c861b5432e92fd0cea4f0c9be885d174615dc2be884b0dbe2e9430a84a12b4d0e4e17683930c361b3437588790e7e24b433b461b8726141430d8b930d9a0bb43858bab0cba1bac9c2887d0b6243a230dc64507261414176876116ee186c496c5af25a51d861c9896b2885186e369894c8727169c1c995eb17a24b8c5844393975e13fc5da82ed0cda25ac5c18bd107261974584862504a23c0c7cc8eeb058e0c1410380fb1d1a16e47844393975e13fc5da896b072511a6328846887270bb43368bd117062c24aad8251072619ac05e847908da0c1477385af1dc50e4e16c82cd1dbd0bb62d3892d0a0a13fc51c8bb5148257ac176896b17050bb649686450a0a28e427f8b0905be0bb45e886d9161225044a2866d0b4e197430d83931fe5186e32e82510db216142c185af0ec219cc3f3885d1096186ca1983b307c12906496850514720bac5844a3989fe13f451c8bb30c422ec457e82eb172a408c8018b790d7609448f4822f213128e68028a3928162e7251cc98905d6266e3108b0306c2550c117949514b52626802866d0c422e6c57c86d50cba4bf4ac8492d89fa19b457d9593172624b43108ba91756408c5bb86db200a2e8ca08865d25f924b65d78bab0d9e1bac43887b710f22134a218afb12d62ddc128892d0cb64c3a4b5d5092a7524b65d58afb065a0944496933d04c20c5484c492d86ba2992485c4ff26c9227e2f386a9125a18e2449c9190dde46fc43e85ad0fae530a447c50325b5223627f82129117440489548858ace41fa440c72723a51d0624886d10e8121fe22a92248d0b071c0f6467b8d0a19ec38b486790ce29dc1b78a7490cf0dcc1b88a9c90af1b248fe48158342069c0ee85508fff10fc21c8f748fdb187c99d47eb81e223ea054c507102620543ee878507c202c405481ec8fcb11842d884cb07c256b428347df8fbe1d241f080a900e91f6627c87d90839048e25881228fb3119c21947cb88ba16c42c647b5a44e421c3c847b19d4e413488a47a58206445a028c1bd00a206ea0dfc05700a606fa086c10d27251e563298a388f1746c4120827a8ebf01449d34757821207440d142f58e2a0bd48fb83288e9f12a42538fbc8e771c948e94739a9521b0a39bc64d0c922ee2381c64d177d1a462398a088d0f00bc00e82468cf3191c32e93272681150e23e86728a271bac17590b289df14c4370870289b319a489b44b5a9520ca221ec3cb261510aeab3953a883308fc09d832887d30d4c8af43e586260d4c81743d38412178a1cdc36f15450e4e5e9847d178d0a1e0478471247105260a48dcf1b5a0a1c6e343919982160466b434183ba50c219fc1dd1f590cde35c86c106950cd6a53863886370bf41d1430b8c8617a44c442f587a60f6c25e949e85e70c5c094919885e30f5426186bd229d09ee32c860e84cb196c7814257a6de21c212ac6530c6d094e8e787d0849f52f40c991d1237d08de19483c926610896280821389220f2c2b384b4832b007409490d2830b08fc0a0832882e31afc35b834882db0b6491e414f82124d3a02ec0e300b905260a48f1105163b220a4c28f05123b020a2c713038101ce1668687060d011e072915880230154a6e400d8cd611cc31e400981ba3cfa003c007065a05240a78d6c800f011c0088009000e00346b880fd057e0612006c1491ada00240a28d65000e) (q (ReplayFast.packedGroup 6 0x1ac27e851713621bd44e58d6b138619ac26584cd11f91bd645b84fd0a2e26c428089a91c861b5c037806b0dd621c47d490870b0e132c26689b71c7a1bd48d7817508121772843c8b71f034df44e14e43916e13f428b89b1019203142bb85a51ad6272c28089a91c4f04e437a4d6b916e13f428b89b10cda032406389c30cd6197436b806f00d635a47c084cf1c8535a631089bf1ad223ca28bd21f0aee251c4e585170c4223cc4e18d6b137d251e9c389c2916f032406289c7116e389c843857113961b348ec89470b4a474427e945ca3a347644d8908713961ba4439880523b64744aa689a8a3b714848e889a8928f271c71388b7090e1c944a351d18ae21c9493c8213137d389e45b89c70c32389c4e591db23be47444d851dfa9361862713c6191ff6389c4b051db8aca11ec36691db135214143748ff110e615dc2c089b1243e4b84209840722a2335c4df51db8d9a476c7f885770b0226c4287921ea3b7140c80789b0a3a314747fd89cb00de01a48e851d99ff6272c0378069090e14548e85087890e01a4311852b210d4746843841d0c3e0f244df93a31385473e30c91c58b022584a4d89caa3831b443698956a3670dc454350098a4e09be09c835d205245541379008a2ab01a49785009a0121b041ae91b322a946e63268918a2ab130caab83cf22a946ce18a90088dfb18841ea85250dfa1c44389920c9fdb15cc2634f638d6e1ae42928fec85e3149c1784b7d9dd22df2004cf6b1eb611847ad8e9d1ec638bc0048d5a8a331464698519181164d828c1c6c106513e2666f857d19d53ad675a85b91f1144ce97581c09f071164232845f1f053d562a68fac9b3702040438d9a8787152423883c29cdf58d40a54dd59cde3d5474e8dd5039644ca8bdd44f0bb944ce0219132a2ef118c1f3515b85c60bac5e951598d8e1b2465b4f738a4215bc26348c98ace0f2c4644f7180fa123270bd41b26e9171e04185c69b13362426984cd1ee136267b984cf1ef5361e6c48e1701b2361a6c4c0e301ae36223f2c4b10fc91e4e1898792879b12c402283cc9c57132c71551559f4255528a9c6c3226f12a489b514d840215c40dd5137894e00d2895c50516891cce06c803f0e65443628085051695442e1ae83a0a1fb2dc458482e7167143e622c8671090143d607b8395060d43ce2f281d70bb543be2f78a40a1db476c2439460a1d7159453450e9841203f279dc217058209e279acf3b09a63cd2723c6530bee09fc31c4e1bac8a052a70ace150396071c7234e159c2a071470d50e789520462871c08d26a13f0e0418fc2a1bf13346c24f2783b645ea57ec0d500ed1fae87c83a9040e05b2315c62b1d5a16bc758462b8b623ac216ac19f0b322662111c04f07b905267b793e11df5012e0c9804b02fe059c11182d105b20b543f5862b0416052435f86b721d105260c9804b04460b4416c87eb0c56082c78181730c72194c3278afd02912c362b38aca8293064ca82914505aa0b441658181238605fc86f814895fb3e9c1bd41498c4a3c9c0a48f6715fa2c242808afa8fd717d4218863e8c57064c025822301e207541078375072e0b448a282d91e060b5416580cf02e606048e1817f0c56190438a86530c9e12343f585a324e218947b390df1e4e05245868b0116122bec58186d91af5437e02691728fd7154c4cc86b90d821c04a15862500f6516a315c2d105b203040b3806921fe18e431d85450d7e17dc08c807b0069088e0c0816702e605fc07881d500d218ac1078397072a088c3f580d1011e44fcae487150b4618f431d8d4d225e10141ff86a0844710bc1c190df0aae156438a84790c7618dc35f86b70bea0464111834ca1bf10bc03486bd0952129c6bf822321c61c5431e422384463ee47f0865300924dfa315c1d504160dfa2c8c42f0b21012e0c990df00d203c42b690e321ce023c02586bf0d6e18ac0bf856d21fe075403480f101a20b540b390e9869a0dea025c19300d203c486f90e70ada438c047816d009618e2873c56d21c607542ab86bd0c7e0b640b6913f040a0dfa871c0c3085e15542ab8fd50d7a18fa86fc56d01e201a404687eb085e15542ab8fd50d7a18dc025c653009605cc86945918ad216442aa473382061cca86ac0eb275506e60dc81c10ada537a588c085057641a2586cb111632141458650d18e2a1c44a2a4dc1810a02046e046118cb2187c308950d109d12ee2b383cb097610f2867c6490c9a2f32864c645110508b613f822ca18b1b542be871ca0334064a4150c38f8220741b386b31f613ffe7ff853aa0cb419443950c18c922fb285dc505252515ee18786ed26c649fc439887d03920404a9987c10fae1dbc7ce908d07121e1404282bb131a038c980857b03d9429e2398432a0c7209441187c91136418a84fc37f05964e7a308c6110c15427635f86bd211f056c08c508b8c92318219bc6e3066d18468d882430c21419e8338784a10f01bc211507b89f20f0c27b433789ee0cdc16a8d7ea0bf030418c905ea0e3020c29a845d2879419e3b78d84a0bf1b8c82f91dea0cb201494946ad910641fc84186ad1d85418ea7e8ec2a0bb1594573505b8cba150a829c6bf0695413635d84f686670ccc1bd50478222413a821d31d2796177240ac8150aad04de2be91be824f049c09b80349b5b07146d650418c8e502266bc64919ad) (ReplayFast.packedGroup 6 0x90466b8a3c901f141428b82e705d623a41208cd712091cce44784468aff01ac03486ed09fa141441a8618828f017c0a38386892f1234a36438785de145c1b089bf14a9051e02f8447123e051c24b89f90c32158c28b82db00da01ac0348131122206241718a291a7213f44678943070e090424893d11485125e2238147123e079c06380c500da01ac034861f1222290c527813104a20624206838107963bfa0a3c91f00be0b6c22384ad03ce0bbc28b818302ea24441718943028e293c12888ab0c3e290c4a1865700da1a3c8908409291e06bc1e58db31c9a1ccc702414780de01b40348027003234e4210824107b9017e48f844703ce032406380c500da01ac034805f026215fc48888d509921b7446d818909fa14b430c85630702168c848881111b2160447b890b1abe225c0a380e51e0a00e4407824d092d236e0f282011216186246ac91f03ce111c2bf851700de01ac50593430aee2354948457f8a2e1b4c2bf81e50402186428286e910fa1f5c1c6457f8da6145c098806b00d2062427e852d0a3a1ba443e87d70712145c1b789850da613f437488711f52424430c449780ea1d1c3a4904b023a002c24b857f107123561b789a2919f14c428e8a0a888f01bc0358447119e278446d88c1268615dc9c388d493c32784467844703ce27c47e5806900d614043768873100a186456a811b0312158c7ac83c910f620dc46d92cd1ef2104c515806f00d615dc74885b31e6a38924f8c8cf0a022784223852d259a031c06283811e592786223851711460bac46d49cb814a01d24e3c06f00d6382c6fa84cf1c11270e50580c7016e01bc036806b12220c241288e1d1dc2133c77249bf85d62442467c91f11c522c68288d84888f145c45888d503ce0bbc1b089bf09fa14b428e861911c6228c3768873100a1b6c00c80b70136159c0368251119e230430f8f591b72111c85149bf85de0d8436d84ad00de01ac03488ab090e18647e58189023626fc21083c911c6141493d8f8c937f121c30c861f119f238c467895b8c9235ea455c06f00d2108c30f946c83cf079c455491f86c20bba0f3c1e7111f14b4034806b106b080481641e78a2e18644ad84c9106a13f4298852712e6254c44786d10ac6124448f887310e220144068f59008a26fc4b284d7092e079c88c49bf8b02186241ac83500d601a40c4811b123e254c034806b12f304e40c4491f92b6186417784ff15aa202c43d92db123d256e41a806b00d2255c28e8189026222aa41ac61905de07940c18175106a255c6a492fb0aee254c4b089730a0a3fbc95e483585de05d40c181e50c3220d448fc36112e520d60378069111e140c439887b100a20dc8f1895b238627c44a947418c9256821c5c06f00d61474a8b42ef8716145c1778741106a247c45d806b00d225b430c89d1111e21f43eb81e5298625fa48fc741018a02dc28e89b722aa04c41074835818a02dc03580690a4e45540c78133041d1d0641a82ef87160bbc4f586f58a4e04e48aa438b85de1d041c5852d22aa04c4471438b8a2e0bbc3a080c7018a01bc03580690c32247c9a98131030e06340f284fd0a3a268c1bc8a0b06de38a47a1838b09a61bd248fc2ef11c61d063a08619106b14b48aa806900d6063c41a81310a2e22c61b788b0906b079497b85168e8301ac03485630a0a20d40f289b7030e25e408d8740906b247c2d389c326a6353c365883500de3f2c74c806b1c32134c460491f8a0a145c48f89bf13864704374887d0fae530c4c249c38a0a158c037806b0a3a4d0c8aa8577023646d24dfc91f03ca25e44dbc06b00d214740c7497980d601a4460896d8262061a48fc5050ac601ac03492db092221cc40284b702364aec24885630a0a4b6c4398805096e3d64022811b10f620dc26485a7018a02dc035806912ca16fc48f959f0e92412c0c3820f087e047408081031b1606b47094965a38220d24a7c1c903d9247e037806b00d2348c2698d5291e708bc4f08923278209044ee47d5827e2594ac646f58faa4af2177d2b70a2e1bd431180c7018a0e0447980c90cd602dc18482ee91e701b44b68a491e1a2432177c06f00da01a478e8f4f1e86354477682eb05c20bbc03b46f5818e03141c08f4c8a2f270c4a789cb0d9e1bd44bc8625138e23cc06380b70612145c037806d00d234cc120891f0c8e0b9478f8edd0c2634624a7c979018e1bd405b830911e6270c4e38517256e18844a789bf04a23eec11791e892f31bd428b80c7016e01b403488f30612526245bc06d00d234ca37ac9c3116e23cc37a851712f2457c774894e916f22dc30f89bf0dea08bc4d449b18e4a121c34e49a98d9e287a45bc517116e01bc036814891fb4eec2f49402916f22dc47e894e92ab15bc9a549478ade176a47ec517125e01ac0368d7f0cb61bd44aa89b11f56193c28185010c32289c4d448b7865a031c06283810a2e01b478688f28deb272c38f85170c46294471f86fe8a2f22dc28b86f5239e14744d846f58c321bd48e289b08deb487c2bb8f7f128e38fa28bc8b70dea26c428a85168deb14b437a88b70cda0324063806f00d623f44e1865d0cd63df42698e4084db09b469f48fd8dea22dc47e89cb0d9a1ba44388fa91f0123f633680c9018e01bc035852b138619ac28b86d50cba26c47be8e4109a635a47c746f5916e19b406480c700de)))) (q (q (ReplayFast.packedGroup 6 0xb1457e409984821964766406f86ba1ca44af4009804e0d744228009114501b67ab8ef70c263da2035c6492a4d01a6360904c804710d429b400980121c4c38a888f0c32009c1ae86f500da13f428e80232a7e54ec497811b02ee561c0379237299a3eaa011c09900da147427e802706ba1bd44478619004625fc4a489850dda21cc4028ad5023616040354023818a01b428e8099111e186406485a300d21604011406992ae3ba44ff4023804e0d74036851d09fa1bd4422888f0c3201a40118d5880d701b404c84fd004e0d74004855b111e186403580691ade061a04cc06d0a3a009c1ae888f119e186406480c7018a168c2c083831e9501b6013835d108a238c447802706ba1bd403686190a0a009c1ae8845117501be4f588f7141501b6013835d00d201ac0c7802700da01a479183951e91002646c86f50011009613a8328803304fc8d686c12b190026447838b001223b40c180270192031c00c802500de1c9c1ce88f50132091c33582831e050266034806d004e0024037839d073e52641c5888f11da060c47a872704821892037c02706ba00240368069003200940378717013252643028653048d026606380b7120a0aa40bb8765060901be4478009016e009c064806d00d222dc768806f1f220bf41958177092d01be01380c7016e0c14345916a8013009c1ae80088047009c1c288e31176230436886ef092225944398871100a203456a84d700721eca004c183111e0e2c47688f5115623cc062888f0192168c30c806d00d2243413580092932104c7474009818a223c06480270b461c9c06380b7004602641828285048206843128027070a01bc0358069001238bc2038dd49157009c06380b7003200944558716921b01b474280dd00de01ac03495dd11f3104c77d48f58192031403680230b460c940d086c10aa626ec77c82691d9d22ae1d482a911560c120c1c1830716223c30c80270192031403485a306ba34b46ac85b311e9060e1c5888f11f223b406480c500d2008c0bb8183064e068436085a30aa626ec6ac4905804e031c05b801922d60e7c154830524f245ca47cc88f071623e4034802706ba355a47cd535261123d60f2802700d601a447a835d030d23d60f288f302fa355403484131ab523ce013806b00d256021c5c06f00d64d0c479802700da01ac1ab8d7f071523ce06280c7070623d4479802706ba45ac4db48f38aee223c30c802700da01a428e835d1efe3c8c36588f30dd61414438936f12a523ce479897291eb009c06380b70e22193c329830506ba0e8a479c0c7018a01b419683831dda094452748ed804e0d7442248e98ca618e246dc2e51299223e44788d986ba009a455d279048d223e296879a908b009c035806903fe25b241ac52f0f37009c03580690416063a3b2c65511561a24a34473d8ad21cea2bcc56b238d145e0c994be8a2711541f043878a6610ca177c533032d09d636084c484af0dcca808f9c83cf04fc7f641478ca61c5a013c2ef06a6009a02fc2e306e61b4c9ea402785de079c02f8147045e009c12b86c50da60c8c1208275070e0f54474888e870f145c47a89e5255e144a13ac0b7018e0c0428b86550c3e0bc487888f51246193430c837305c615947df4257804e017c12b891f0c3e23644f5425780be0bbc39e8027028e079c177852711b21884527883506464bea013c147045e017c17780c7016e009c00c8025048e0c8c1b08257122227ac5218527111e470c97d88e914160f243248579061229541c389c70c02211441e879b10b609d433b80e10ec915e65058a1b0192031c062806f00d6195c51386190b3a15e41c08d891c71095e00c8025028e091c14282ef0646017c0f388db04ae277432488f284af195c29391c325f6289c4dd86d304ae1baa46dc1e70da6051c1778323045e031c05b830911b6149c44792fb11d20f244768a3d0c9248c2476c3c90da6145c01380190c8a56bc4fd890525460bac43c894d138e1e6423f876504e923a69f88f731f95236e00c8025028e091c142805f13ba279432188f291b301bc034852724e523563699298911f01ac034852712f120d61778361070e270a39ec36113d5051e0a3805f1176149c0a380c5016e01ac03481390312083c8c18522828f017c177814706c204c419489eb0d8228920a3c14700be079c28b813106521b04512897f25460dbc39e480f8a4e16fe806857f8d8246b20a3c05f0a2e051c48f95d30c3204c419487ed0d8228944f5897f13ba19242b2844786de4d7a0a3c05f0a2e04c419486c1144a23d417589e480bf079c223805f028e15fc2df806f00d604c419486c10d76203c27e850109ee23e2407c6d30dd221cc66b887d0fae21cc3e08517106a4b544768905101e23a241ac87d0fae21cc3e0851705d60b8c4ce8a3d127a203e32c93a88b7f15fc0f381470da6111cae9861902620ca435f93af0b7e241451b8d41132516fe369895a8aff111c2bf95d3088e04c4177857f03ce051c36984ad018a02dc01180190c32158c28286e910f620dc40785bf013a44ca407c2ef0482079c22381470afe203c36986190a0a1ba443d883710e23ea42b18131095a01ac03485bf0312147484889fa901f1b4c4ad86188e671ba466b88728b7f07940c185bf08f622aa2bfc1e7028e145c02f84470afe21cc39986190a0a203c48682e3127a) (ReplayFast.packedGroup 6 0x4a1c7ab50e18ae208042968131038206ec90193f5031243448b24e919d222e62868d28704820bcc8cc86bf062a42ae41a827a8f1709041ea878a868b15a41a250a3910e0c92843c23d284941be1b7837315ed04ae09e812b11e541b61358f1ca0d70dcc53c48aba82a22aa82fd28720a30bcc308504f86de2a22826c37314e51e2e096878b04f61afc0c244978a0a125a70ec0e721f1360e06a8d8290ff037443f484f909e4aa470e47d5a5521f522cac643259114662ca85189ec718847b15047859643d26cdc0831b3540b63629158a01b0cf4823416983b605a27f8c4792b811cb6070872c9053073441449238942248a091c04502451f2e0e487ca808f07240234fef8e4a56da03bc2c500ed2b3e18994ca957f194c8f0478ba50e1e2a471c92711c5223e447813a8a072b3c2828503157d3f5654f837114f12a869998aa0970b2e145c9837118512e161b9836f1709213e954884e9f9b0ee402c83dc9ad34ab41eb83cf1ad1371e6e38a5e9f972a9c1b88a809f7b3ef45534fc995560dc45424fbd86de2ada7ddc5670aca2cfa70ec13f003256341228e1c9f43078c8fa4f79831e3de48274f93a8fe1b0a7c6c72921553e062b08a669eff159c5634a4b8ace292a7bec56715913de60c88107031d3d662b9813f12f20f5c1e78845047212fe25d84be997f04e419444bf8a4e130429384bf024d29ee65f8a7a9eaf18441208f1f1b7304941944b9b9b722e6a79acf3524c92b162b38ac49e6b1aac36986cf1e6a4ffa51bd3b7146d3cd69e88c1c9c5f1b3c7174391872215f49b94f1f8d7e0c5418b8f0d906a453a780c5652895348e6918ab69dff2a0c1b88aa89dc329841b98a5a9d9f2a0c1b98ab89d9b3c9c0ed893b064d3a461b88c2e8fab04fc3ea83271c9b0f5c1e788869c8715942b38bf682770c94195813b110d031e063832897ab031c443832696e72f541b9836f16e52f565ea837116e939062b38aae9c7f04d44434a938aca2a4a71ec567151938e62b38a62998b027c6624e2f8da21b4c602450d8b1e14326a7cd4f0561389607582b29c3b08f425d4e1791063ea480e85b120e5382e2b08ade9c13158456d4be197020dc45f04e0584024344a5691869beb15845fa4dd58ad220526e3c37114b536e61b78373171536ce0839514859349841644d8b80a6015c0e048b7916e07025cfc64d173d36262b28567195936062b38565195d35a625d8d689aff44ac5b14d7b847a09146b7c4bb2aa90b2612f82c9056135ae05d9168945344345144d69824e148a6adc64d17250cd693083349aaf0f549f84d558cce28220aac155068d354e61b85031875089e1138c7b0a0231ba567cacf1585353e9d582b29a9308f44884d418be6049a69fc0bd019a083a691c37315013316157951b08492e9624893d097372e6c1b88c3095fb00cc0108246959b082ca2c4a7b998a3352532c15f068d29562508a64949f126c2b588150212155a525c5611581292602a81c09487126c3614a3d890a122c0684a37a88e32aa514cb3b0a062cfa50fc3731711286e366855d0afa3fc24b0c48312c20342505c109034d281608d890093ff0b8c85845938ad217942ef8593090527ee296890c93f30ddc06846178c8e0b9c8f84605862624041a986050649143624c856f253e143430b49f18ad2465a4f5c64926bd2796218863692e325c44cc49e19f52420c80e857713a242324eec57d256927460c98f00919b1ca446649c7a5e61f0a4e1c2e72ba126fe1ae890d840a4a544868ba4937715c410081bb0352062a4dbc6c72515268e7c99340933b08cc9e0499386a625fa4c2c3c92b5d25fe09c902892f31314012849f093a08fc11c803492e702ec7e4496d803e0a0a4b2c0ed0611258610685e492bf08cc9a082e31f25002600490e292af00248c849538012454a4a4c009226d250e0048e168fd700243f5493d8012371a093c009024d18460048610925f002482f4923801229ea48fc0091b0124460048acc921b0024525488b8012222a25ac00909691d3e004874e8f1700243c5428780120a1a086c00902190bd600482f48e73002439c44d980121362482c00920dd0046004801091f7002490848f58012544a0b6c00902d923ce00491b091db0024aed48e3801255ea46cc0092a51233e004906c91830024a9648bb8012555a45bc009271d22ae00494b091470024a6e488f801252e21c9c0090725221e00494a8909f0024a5048458012527a18cc009063120d6004884e901b002447d47b3801243823cdc00924751d96004923e8deb002483546ed8012463a345c0091fa91866004913c8c0b002444344d780123ef2068c00901a1120e0048482806b002401a44bb80123e8224bc5670796256c35486ab25364c2a1cfc2770c710e768129427282d0e56017942c871711ec2bb8fb2861753a4183c0ed060d09d623e83cb061509be00491372a9200d2109c6c3034300248804183887a4e2410940c984ee0992063c009027652ba062c0f726b9009e39293b28013002406280270a6224b2062c02700120d7c0048531001220d44b08619004e3f3406385810189031e3108008818b009c004900513fe09bc4e89155023603144fd85e9097503161178027001213f481180c50c3225842bb921f11b23f342c089ff0c4618849538a0523d227ea062c02700120d7c27e879a816f)) (q (ReplayFast.packedGroup 6 0x6845214395974a2a1c171927284af0e545868256872b2f2c81686cd0dd621cc8fe885082fb152452041799aa60ca43728cbf02f204d40d084aa82f30ca437286251f9a04d40d086c3072a0f04192817d02f210826a9c3290dca04e46a944ab8d8612ac1ca89971dbd456e05c93fca1a7434c0f9805323bd43f68ad90fc9aa719442f78d5291e723cc4a947a3816a030418487a2a1e305cc2114f3b8caa187c8784ea981723aa23c6c78d1e7549ce8168fbf24a9456e8ad8c9d22b649ca949cb09168e2dc49498b38852b0dcc14a9441299d4ab60928135006918eeab4863aa54f191c950c2e5052d18ee86d863aa1a706fc869529f8ada06740ca5087862a421a1d4d2a9027e25e41eb83cf21c600d20dcd421026207fc1ae91e5062e0ea41d2913b0371440632b9100a3b319148ec528ba5162cca94dcbf91dd232ca3dfc36f0f7d4a563a08c66a5271b24915528b9662125c595527f8c9219145b4527d8c9233ca93dca8906e229ca939c2e51741256e6148c2f12b630c2932c64d17010be632b80bb05f20b446a7525f84ce0cba92acc771932324c641849109fe4f42928c56115c12e965148ba4a49f08cc7ed47eb86ba1faa925c261267a565291ed2c9247a20ea921d3a1196d1d061e58740a47f3934aaa4ee5830a0c9411c8ee4a47728f498d4735a05a326459c873518ed335e5d48cd70c9228da66bc6e910e62014ae6864d19ae2ec2717c23d1e1935d6322864d160d09b61368a7115ea48ec55e426da67645641818e2f0dd621e439f8d750a0609b239ac735174148ee1759231275a48ea39acbf31936320c61a830f0db617a439a9340945328a45b28b5309fe2d1a5d2cb6b16a62e945a34f0d91e63c326baca6f14d2296c6ba8a6084db11a4206841104d948f63db9482a4772b2c55686c923e148e61ea95549ee32ba456584ff15ad174e2e9841c9d8f1a1c763441b883610842338f70a46319343228bd2a45b0f2c658521b83e6486ca06521fa43e2af26a9cd530c1d48a65658ad715aa2ba2912d43b10d535b6a328d6c949f0b6452750d78d8e435a910c5a50069487e1b78aaca43b18e431d85f5086547663248ce89f2f00ecaff4d5387724bfa4a4c4d90c7116964a491d882ab513c2d2868b02a9293e9cb95110aa5222e01a84311115279669b808d0342279401a4127949e049a112ccd1044a32e2354c6a91fb5327e23c8a408a6f14dc7cb8493193d14066a985010a0a311290dc05523bd3cd63248f348efb071408281970efa3cea90bc5671875484616d93e8a41b192438751f3a18237343248c30a39f1b1cad051c7a38e2a1a4e1c1b12285095e4e18cf70d8e095a4e1c2570d8e473c6318bcd1932270c44e518f86de214438787cf0f924ea212bd199231e47748f9885110d61c3c3e78895107e1f2496f8bd3193a309c634825717bd47f61be91f79efe19747be51f3993633e49158bd0a3d30f2c9c5843ca3bb2f3467b922b1931463e8c78bd30c862f328ccd1dd2331189e2fb8626a3c752ac9b54fe186f63d02262d1c10989189e0d08627011a34da1e0c3c11fc250aa8efd1df03e547862c7826ea3bf027405c8faca3bb0dc41b98c34a3b7033c9cd519997220dbc5d048578c8a192467b44af90da215c8f98841095d189e0d086310c4e03048cc4ba98c922ea28ecc431078d0fae1de83eb14814746adc82b0975319345d451cf99ee4b7c67a51cd8a521304835c7130e012abe8358aaea38f0dcc55e507d8c8641f28e2c4bb1ad1470635e8933097546d63278d369fb71b1c7ed4edf8c9e3b7c31b4815806215ac2188814949f10c452749d593aa27bc51a84ff141d352e91b8d4aa3670a0c0064dd588623752736c1cf1cd9299653283a0a36324cc4a151998bea34dc7f0866aa32f0fb42105191a6da154a8c0c42f23012f2e32286490c9a2f2a8c7c6470c9633da8c1c13b047208fc5ea511d86e24474a5e517ba3662ab28b5d19904821afca9051698c9e1a82090c101024140ee0eb903a87b70bd41ed4383aa760e0a8b2c6c1093a049c19451599f32556c781508190be49741d14ee5910e4202763d3211a6d003600686389d7b0b4c1414d4b9a6e176400685f51fc134de31c863b011e068248ec35f2b7e2472136c26d1a9634dc1358ec684db3b941368ebc85173aec6d8828b1db5455621f8ef4a2a710e47795037887e36c27bccf79074940d681a90370745450601c8037000d44f606e81f09f1f016402d832a9f0b333c2c38cde9e7b3e3c79e86711f09420609383269ae3033c84046dd8dba35c26b3c491239a359a4c4c3a913120e92876c3cb14552b662b68f909403496c844917a8f7b15942b08ad8898f15bc2638a010e4a121caac90ed21e61ef289bc56114f944ce2b08aa2a25719349af472d88ae1cb282bc561152137d62b38df4a09f413c545504da09a2a2a7cfcbd717b6125c5ee45178a2e06ea6bac47d1f3d28ae41e88050bf61abc25c48fb8d721b0424f88fa8b7711f432285431aea28ac33b85bb057e072482b47338a021cca890c561156544662ad8d789d232e142828a1f9d220dbc50f510d84a2336a880d1410dea565c06850f982724772422c2010ae204c48c381bb2a36518a1edd4ff004a0f6c42250f581c201d22c9c241250e3c3c19283d107b2221a1e9c3d30b26513a47dc23911f5438e11c84b49eaf) (q (ReplayFast.packedGroup 6 0x21e44be8867109a4e8c5bc83c90cb6391c8b2955488431c2c1e58969157105064f585651146108445786d30dd621cc43e87c10fae156c1c494cf05d60504329871727522a943928aaa82831b9c4548140915f1b9c5499057115e426c43e8a8902821f5c1a290b105d62a62451c12711461b4c4f58e4122421bac43889e11539228e0938a8a912709dc7cd442193d638e42b08a5d14ce1b4c2108a5e910f1af42a948158c9a2f023afc47b0aee255237ec64d15011ab62b38a788c57046c51545b5893620522bdc01f21c50976328825c89eb3d8c37e442d86de1ab220fd16f116d106e36488c887c70734838438386de15ea1b2c36f11250ce607283e285f71c342da426f961609ba12ec0cf21dd08960849042826b15dc3154127997e536ca6c86e702fa28043af8225024e0bec723865323ca426412e8125026a1afc15a89e50c6e023427c88a3255a10b4312848d083605ec20f41279402391c329875f02fa1b9c12e8338804b15ac09389e507ae009212ed1e52132049409a89e519ad0896a6d8a010ca627c4a38875f02fa1b9c723888705f608948a18cd7065108965008e472a761b9c0be875f110e097417d82f705b6194c5d482b5011a09dc3af909b10e61f040be9099044a0c34385864306ca422a112c75f213621cc402953b0d9a05f4373835d00de082c84c852d070635c48ab81e30d821aec69884f506fa063c23d862507fe25347ad8efb0c260892443ce4728e2194c4f887292a760ce4158827d19ae0ca488488872285335e8a286bf062e18dc27c80111d26189420f48cd86ba23323afca0129b60bf439386570d3a536479f875f23c9286e96293b9143532fea9d8cbe91b3194c46c4cbfa9b205f45d8ca6b152a2a9c7748aea9753194c50b46a98d524a62500d53b14012e961728dca97430f2c30044c7a35e131a5bfcb7f1dd22e2a244c48900fa43a2585c08b011e1552500c48f0dce47940988140869708045009186818b03140a2415b82b60d2a566c09729ed29260978a489463196c51843d38bde194431e8d551e0504ae35e812b2b190c1635e905283e749a41e98304827b15cc00e813d03e529d62d194f108f21a72521c357119929060ac818a84b7096c00649718aca47e246cca5526ce15b48c0892311b209f4158488781724a5a3d3c20b278d178e10585e28e6b0edc8e442099d963bb41338f1c83f307e410484d88be7054c37245918c9a2bea1ecc191031a074c0ae422da2b208b213dc27f157d05f61ec817d250e031c179827b210e20d21ecc17d250e0f6413d86bf0be217cc9568328896b0d742c943d982fa196494383d907a212d48e8827f255905f60be8131124e0ca484383170b21143638b81c104021caa063c6bf0be217cc06343959dd22f3a0bec3e902f9095e39295c482fb249c3738141828205f41ca87350f4e143412b909b10e620f48048fd5110e125c1e08b88910f0f2c509450d8f4e426c439883d0d9a192494c888712e2415c71e8a930e5214324b8c6cd2532156c84d88730f8220f48468ee925a6064c2bb8999226e284c1e493491efd221e89995bb14ea1ca428693411efd1e9e84d88710d9a3f2c5209299179626243d3864d16fd1cd66e38735201238e21cac887072a156c433909b10e621f496987c10fae15dc88c8e3d1c82533c89b897114e929067048aa7158a278454a4395872a219c324909b10fa1f5c5e5898914821e9e84d88710f6e21cc3e0837d25a6119433686cd1dd20c3c6e6832f049619343d34a41a182533c5bf49898c9a2e2a443c8870ab635e471c488790ce1cd63669299096719245d24257a4f63ba477f417d82fa11a41e883d9110e42620bec17d04ae219c36686eb06fa21cc32d87c11e061fb413b8dcd1c7a4d7c17ac64524c9095e12b88670d9a1bac43e87d70fda05d49af8e4127ee29d212bc8671c722bdc585864d11a905f60a0813905ea35e20a0c1411482290c0be917b205a433c5868889101647941e0811b245105f6586917b219e40b4a29907f0aee05f412b93c703ca41cc39a44ab9c0634841348dfe87830d7410588cd00de09b47d093c684db1ca44c44141948605048f2811b14821b341e0826d0ab64eb45628acd095509b684d887304da4d7a1e0d09b10e620143848ba9078250fc357864d09720f2c5d8414182821afc5208a430d820c345d0837b10ce0c5c18a909b26be21cc438887d275a38e471e8e41158a292c41e87b70fae37547f58389299e4ab41338a790c0212cc6ff4ba18d9a2e825d2c64d16052e865e587090c82219c375837d25a621cc32d85770f8218e413b91f306ca4bdc0f293c70a023cd45534a4382821b0491f498984162622520c141062e0c542c8c83508d11526a858eca89571bac43c884d09564a647bf8e391c7a2e8c7be44aba4f6371c77f8ba31f9110864f09400828336e40a043c18dd650fc439864d107a10f45d84257961a45ec12b439590ce4d7a136cfd521da3f2a12bc26d24a905f6816837b0606477494990fd1d8a3efc1198ba082f33c0c8e48283019e28220bac64d0c8a2e3a0a0d09906521b940bc814102ea05f412b87350e7a09b658690cf10ce0e5212bc8670d9a046c39e93ad19ae4a620bec86704ad05d684c86e502f20ca40a085ef0d860c943f684692676102420686510bde05d413690430bc616440be41418282) (ReplayFast.packedGroup 6 0x256cacd836a9d131b34358930685a7330c16986b10c923ed2661d02d29f246645c5929518850b4e377887312b61f041b6413daba6193c65f89890c464c8402980570042007410e822f050648dc7fa90d3027a032c06782d30e26156c21985a10d3a3b7c1fe84130bce1afc9c1942126a63a2453d8cc3146e3dea744ce89219e46647ed4e9597be4ca43004cc3998632645e68b6b280e3082744c6cd260d12162428b0a931332fc990804d1cda1c4c02b801d21a64f6c0df8193246e0874392872700a605140f2871f1fea3ee4117827712b626245c549c7938e0da25c5d02d29f2433c8cc870f0f920da24c4c98906de4bda4c4cf072515256e74486cd12b626245c58f01171b4f046c449898c9226225c5ce9517164f045c64e95a05a440a744d02d186a53e48679103172132fe65f808d043a187c788883529824a7c2cf4cbf8c3e087491b8cbf0d353a1e3928e6c902b192440a4e6d843a0a0c91b86690c9e1a62720c643244938fe0d086369513124454448938d62224a44fc6c70aca2b1486b870f112a1ac43e488939126227a442c6c91109284e896825d24691116363864d107a1eac4288a13088a0a7271ec36f10d917361198b18855b482c15685cc8ccf21cc438881d1f52199a06cc0d91621096e930825b066938b63b587dd09a61184aef92ee9c4b00f403a959f01ba3a22701c0cb1c05384e70982eb05ca2e4a709cbad05c631d2701c0b90611375613e82b485530aa41814a77950a0bac53b429585c60a526e5c0cf21b136e61288a829b4f15cc4bc4d77932e10ca6b8c6c70d922d026b7c0f7061111b6236866a9ad33bc42308ef89aab570c52c4d21a052015c11e8d210725354e8dd90b7056535167568eb70ce23a526a0c3eb244134be120915e8f2740a43c9915e860b1adc18242c188e2168210bc21705821d62095c3d50256182a690c6bd0be2056a0c3d147030d056e371831902b600d266bce251a9d0eee36a83ba973f19145cf498f8ca251ba178c6550c3e263c17895191a8132fe31886331a8930ce323865d186513be31084ee993f191c619d2672839086e10d8334944f086c5134bfb8e4e42025e0d0a1068d2ea6329843112fa09ba099d50302652c2e32784d90d2d2b163638d768f271b8438f870102ca1e4a42fc53120451e4e189885f0f252ade2c086d720fd12be36384ae95571c7c31186fe9553517c38e4a9d8aca33ba54ac6c70ace1d02546c65d251d2a2e2b28567174d02de6978da71d0e3a8405b8eaa95131b1c8244a5f84fe09ba518c0970279289ea53925d0d39217e42f834c925f136491d4337925e0fb419b4a018ace31ba4c2d5431b110f5e36089428697190c93e41338a424fc4099900f07ae0d2a4becc9f0c6d255639381b88b4b169439381b9025923c639481b88b4b049c4aa822f025a1924366909b1f6e21cc2f3883d0c020f242d2426f8ada51ec13745a58ca608fc11c813106ba07fc0dc942111e2460c3898145062e0fac0dd82a70b4a537c88549558bf204b4093813106ba07fc0dc91730e26362a1d2d0550749236e46d8e6d1c25236e0e581cd1c5916ee43d883710f21cfc43987f1233616ea46cc22f11b12326325924e916f426471f91e48ccf4b145188864841b48dc34c412d841a199c0968025047e08e411786490d9a426c98388730bce20f430083c9116e1e8c6b748b793b635ba096c12d041a22be012822f0c92426c43e87d7115e22d643386a8915f15949ee90eb299e29fa333c12d041a1924012822f275a22da106d0090c920094117909b10e620f430083cb27822b1a096c20d115e009411f86670f4608e48e280250c9208bc366909b10e620f430083cb025a4cd4354412d804a08bc7208e391efa0bac09648af804a02841068667115e192411786cd213621cc41e860107923dcc1918867116922be3248025045e1b3484d8873107a18041e58aaf13d610ec4574667841a1c94327866725a2289c2ad8649004a08bc45bc6a90d9a1bac439883d0c020f2c99a46678c9e289c33348b586f6192435486eb10e620f46e884450c01199e10684c78c92009411793c11efe3b3c4f544b98a42131a106d009004a08bc324820d0cce1b4c3758873107a180445a86a9079621c47d493071faa194c25c48b58da61ca42ad843b0e2e194c80488af9efa38e446d86ac8ccf08343698649004a08bc3758873107a18041e593c10c9e289c56344b9919a0a7c44f420d89721924012822f041a1aa493d8ba90c9208bc84d8873107a18041e58a8c841b00941178a991c7a415c29091af0d9a26120b6d2ab26360c6c95c8667041a05b225cc025045e1b343278a270c924f043758bfb10e60f2ca92402582fa009425c88b5115e2b8c9af48b5824e05f40128fbc915f00940be88af158a389c70448af89724d7a454c11f0661228e601949b18291bf6320870b10e221f47d487d70e3648441c444b987d212e4320802502fa2a5437e86d30dd621cc43e87c10fae4ea455344b9824e05f40128ab6884341943774141879612e2096c649129a10ecad7402587d20504093904f08420dbc43388b521360df4438865b1f52391c451933522ca00946b48aa4804b04b44338e470ca60dbc45a951f004a0e6a451c70b079625a45544421824e0504530904f08423ba455c4421824e05048278a6108424cd461986d30dd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbcc063860f04f620d2132c2650e3504ae5798b6f045a326c1b7812b053a176c67c82eb07260b5c3c5947519750e4e1168c9b06de2dbc095829d0bb633e481887cd1f521f3c3e0883d19ea190c2fe865311250a760958b6f045a326c1b78cef053a33e439590310f9e20141c98ac519e90e4e529865904821e2c2c98ad9018e32ec67190d1063e4e0214ec12b14a6414467a86490256195c67a86c719de08b464d836f053a32ec2b1870f10d621443e4883f112a224c99485fe853b33d4677812b045a326c1b78a53027e369c1e4889e82572dbc1168c9b17a227fc3e787cd107a1f047d4829d0c9e224c0958cf50c9617f2095c64f239608b464d8b6f13fe1f5c1b78a5302562a7465d864d0d921c3a14ecbd1045a326c5b782e313fe1f3c3d587cd1f520dbc5298cf9060621543238277053a024436d85ef1e0644b432d911324c64e446d5945f0726309236dc22d19362dbc4ff87cf05c60dbc2228cf48d4315b496845dba62a2bca1cccd0d23e10dae2b891d2845b08b457942d78d921e2c65d422d87320dac32c82d714a6090417990d10b26031c18f860f045a20d2095c61f02550dae67a85db19f2190c579836b19c60e6432982d7184a51bc677951f112a20f480494d9045e3a522edc95515e50dae1b583990ca633d416b8c25095a27c467786d90ac6176c67c8af329b208bc11f86430ca64ca423e88df0cb6391c47589e5012253aa2edc3990ca61c9c7ef8af2884b1b644ee439987322bca1d1c73f073f191c5d2439991e22a746778bd118ce0b5c6128b6f0c9a0dc41cc8cf50d8e08cc36e886d19a621048078e9487331b646ab86510bde32ec36488832506420c32d839f1b990dae8048cba85af4d4c57942cd81ba41620fdcf4b1e86132c7a441f98e9e17740fc81fb0d020b341cc8423084a11dc1da85dd0e4a176c2b88e11265e1c544a38d311eae1eccaf282b483f707e4a6d87250bb615c42ad8715128e17740f2865b0d423cec311902d0f4e0d4c0fd8c21193233d463186db28a107ee90f8acb0e822bca0fcc74f0e4a176c2b48571128e177447e81f90f4e0c94193815f05ae07ec1a382d9290d07ee79d88e306f60c94193805721aa2bf41ee87d906d507e639285db11fa1d3c2b485710bba0c4c0fd837b03f200847c787d9083a11dc1f8954f02be0cac86a836b86d63d020fdc1fb29a20e8a0fcc31311fa556c35d8aab0d823cec3a794db0bba238c88d8d33122a07e247ec74f0e4a251c340932f0f4e108c212914b076a3e3c04c83dc8e9f17740b9874f009a05fc814832704161b0435d837b1e9a1a0430f911b11c74a340fc474f8bba05cc0bf832a85af0b5c92b472d8e963f121c3c387032d1b9635e86bf02311b3e36788fc8d071e0c3bc87850ede04146c28197099214cc2cd413d827a4eba33dc97d0aa119a638695628be7046c0f281430315151609c80a12399140e3908fa4878b191ca0e430182ca3c8a16ac3611fc1095e1b0897e8437147c520420f848205f20cfc71f0d310286360901280ef2ef41718b5a80c7023c32a8077078a018c2198f112676033c05e80cd08e60f4c585869b053e1c9c18040638caa01dc12b869b0c5e183410d80a100c619541e2807704ae1a6c31784730cd2083c04786550c1a454402d91fb0e3e1c4c3a7873909ae154c37282d509ba13a4476807d0845028632a807704ae1a6c317860d011e0f146a4406380ee095c34d8655078a18bc3068063011e3522031c07704ae1a6c32a83c523f61c7c317860d22a2153c05b86e50992083c96086330e26023c336850301fe51ecac7819f021e13640698241014201f428e8f070a8a19ec0318d5f1e0a378483b8f1a80c7018c2f9467b9c46351c7978e1a8be7347c6c681cf1c35018e0318df71a4a38d401f872c80c7018c0e7814b1c361dbc6ae8d4308ae03622a2cddf1e5a38dc7bb8f191ef6020415d81cf2bd1140e32a84d70c190b3e8a0807484af4cec91b82570a8e19ec78142578caa17bc30685ef04ad0a062818f7084af095c32a83c50cf615148a8805b011e0a0401787391e3e0b3c19dd2ad2a390b3e083832706760d842f94281811e135a12bc6550bde539a107c0770caa1c9434b84730c5e454412b8a0882a3195412b40779e220edc04780772baa244203bc08f08ce17bc99d8f1114120edc02d80770e9e1ce203bc5ef1e224cec03b823d07e61ae420384671412023c47a820f0aa61c4caeb8a3d02a213cca8e86e506460d3a107c19f021e28f427995d70e3e1b9205bc6c31fb2045447a40778d06238c2338f111412153499d85ef0786023c32a83f30816101c243848b147a53c426c8949059e575c14088e70e4e23d44c48cc5041e01dc276948a80ef03fc2648e151e0e01dc7998d631c76346c70d40779e0e02dc03b814b1fca1d348638d6080ef34947198e211b0e01da341cf110a82256c341927892b7032c99d85ef0caa18e4120923492af019c043845b20d11ffe08383b9127919f62b991c328923fb424f921a8a3319f47fb42ff85fe255a244c72523a6121c38a8e870c3e4c8402d804d0a5a107409e8afd090e1c94050808d246e122434e84d90a32436a1b5c7ff248e3772169cd590a6a34a209ec22f04ee32fc99089890c46574c09e856d27b606fc6c58881032607941698b9b12b6271c5c542d399861b341698e911d12) (ReplayFast.packedGroup 6 0x150401b8e850c523bb487f8a4e806f02cc69d803701263bdc00a80ef1dea16e43c8874d0f0e36b472581991dde10dc0f540b381de3bd40748db1016607be21f8eee816702cc1fc8ef0816703a46d8808101e23a140798edd01263bdc00a80ef1dea034c1478eef086e3bcc1db89f5134214cc72581c5016648bc0cb8e01020a1372059c45500ce16e43bf87710eee2004059878120420b840f745b7899e13760b08e1e851f03a40cc8db081270a3c6d880931dde066607791548127103c05a80bd002a02ec0498ef1051e03f4742879b1dba34ec6d880ef1dea10fc77781990e96103447e4199802a0a3c6d880ef1dea10dc779843f1dde0edc4d08e4b078602d405e80bb01263bc407e8e850f363b7422a806723ce137426f86c31c3e18bc0e589e91df903f66d88d3b01de3bd40f2872d080203f43bd878505b610fc7778199095336b421b8e4b03d755e4779419981de3bd40698d070b4e16dc7548533086e110c779854d1c9607140f591f10331100626484df10fe387a147c0150126011c10eceef0423103477d404781da3b740748d3b01de3bd477880d3007a01d43a387510e962004023866d0ce23bf48978eec808f03bc77a87dd1f9e13240758e8501da3b7422a806701a610d42408ef30b4e0d047258083038a01745888946802b03bc77a8ef9008e16bc77b801501b33bc4049c4011df5005605c80bb017a03bc77a8ef90b663a143768db101e234ec01b80f71dba16bc77b80931de611f421f80151dde3bf450482bf01b24ac4206949681b33bd421f8eef1dba0a1414782891d763b6c02d821d264209bc30394990d3629ba049c0ef1dea16cc74280b9017602f43768914808f3be43ec8ef111c636c40498e85008e1df47794047808e005607b8edd01e234ec0778ef508ae02f421f86331dde3b6c50480150e5a1e8200ac28905760edc0338279241e084400a8ebb11ea12a43aa80d9039a073c725810f1c3d1d5683c874b07c223f42699179051b057c70f40938102019c0778ef508ae034c0e4809320d21cb469d843f1dde03d62088efa8127011c0778ef5012634ec0798edd05763b6c319874e81270724023865b01de3bd422b80d3017a341c01b872d0eaa20ac21b8441088610fc7798eef141218cc2998edb0b1a1b5c941828d0125011e77e80f51dba03cc69d80f71d0a019c0778ef5008e198c3b9872d0ff524ee2998a08808f34ec742808101de3bd402388f38e8e3f1207ac08100ce03bc77a82bf0ce2387419c87fb1d0a1d2c07880f491c71f6477880671df203bc77a80ed01d63b7474288e31de6021c4798efd057e19c419c48f39de603bc77a8ef9086a3bbc779808701d63a140768edd00ce03bc77a893b1db60aec47983389277015407680e901de3bd449d894905464c843038efa929334ec6998f971d7524ee0778ef508ae034c3a888011275238e47180ef1dea03b476e8e1d1dfa115c069893b890223ce336960891c703ac74280e91a7603bc77a80d31292238a3ecc7d911e63bcc49d8db1129303b44a4493b9df21f644798ef3127634ec079894992923b7249dc8f31de6252476e80f71275252615f82bb128f17fc77e493b81de3bd47428fc50e9a1e1c21f8eef07ea489c77b4915886e36c247ed4971f2923ce0778ef5086a1eca3ecc0ef1dea3be422b87d91b6203a407680eb1dba237c69d8e8501de3bd406988e380c21fec3fc874b008e000c03a48df81de3bd406984811c3a19b4b048efc913f0fd477b47d981de3bd421f87b39dde1e9e1fb8efa8f2b0fdc777477d81de10dc77a474f886e3bca3a0c0e9206d1c3621a8ef282df05bc70f46dba6423b6a2ffc6331db503ee49d8e4a81f323e477b40f59f8a34ea077c0d301f603d40778db101f23a1469d80370f2217fc3a487531dba02ec6c180931db60a1491a460f8a9a06a22ffc7490ea63b7487b8eba8bb71b1c321888288770c0c1b08f1c84774f3c9a040c5818a10ec11d8fbb05c64eb438693531c86176c80c8d888877183c6c080c51f760b942ff86e70e1210ec093887310f208bc3d5873f0cd219da307c55b110117fea7c93ad0e4606e21c9c2e50466268a062c0c51516156c3ca94f907261c24107953b1e0208bc5c643938b4a083c78040c58726031221dd09b29f10316652853304760314a7c870d1c861b4c375887310e21f043db85db250a3e74a5f89d90efa42a2062c0c515150e4e9a993ac818b32941c980c48477159450040c59f7636040628e4326b23622062c43b1e02156c9d6913f06261b841218f910cb217fc0ce823b11e6025c23482b5056e016406242438c42543211dc23b048623ca2ffc6e10bf608ec0df85ef12a517ee310933a8877360421d8941045e26122edc565242d10ee7218d811f7636241f2c6d926f50f4e32982b7220a025c52f43939516156cade42d78a62409214ed2f513fd08b62b9813f12f104ae30f83d31e21031e633822d1936294c5b7812b045e2bcc14e8bd1046633d442780c719764ebc3648cf90ace48aa14ec12b045e2dbc1168c9b06de0a7467a86c70c920b5c3e78895216240c416d8cf92aba195c2ed926119de2a74848918f19a60f9461242d7853a33d432486c716de08b464d836f107a1f044288a9d0bb633e417590310fa61f3439f8fa90cee194c449843b0bf50a76579812b045e08b4529827b8cb2)) (q (ReplayFast.packedGroup 6 0x16340b9882b1a761d2cacf417781e23be40858ef71dea057c70f90df1fca1d34acf814d82e634ea078c14d1d0a05cc085814d1d0a057c70f8ef51a76567c3a3876b03fa392c6c284c901e105361e4810b029a387c0f08161083a11d427585a2829b3bd40a680f682d336c40a7c005228505360e38ef502163bdc753843f1b6206c43418e4a822301c40c7410b81b2084408540799a761d2c7e280791b62526489d8ed08217059470f81771d0a3bd40bd8d3b08aa03940028d071dde00f4acf83ad230a1d1c3a4876b087e36c408589c31c95042e43f84d109aa0184041810520c21cbc18885ed0d6903f607285b31c5a1e0434240f7800a10fc079d1431b6103c621a8ef308e25224a5585a281df058469d40938fc2024c7f28e851b0a1d5c72540ed82be3a12059cfc50e9a1e1c07684cb099e3be470f815f1d0a16e46d68e4b086e02ca076c7e100823f9440b8ef30a0e16e42d78e851df22684725815f1b0a387a074c3ff1a7502e68848db0816b56b42844047899e0106ad58fc4806f05cc7424015870a34ec070801521fe3bb200ac055000a411475d925b05560a9476e8d332ade3b6a008c16b1c3d001601b8db101d234ec03080ed1dba001477c80411d0a07240778ef50b66004422b801501a602e405a8edb008e0a8c69990c70e8e1d343a887871002484c0f887731c960b847e140b580c207242d98457010a0aec8018b1106721e1c3a581f105d6431a023c0150176011a01bc0ef1dea10fc777801101de3bd405e8437006d011e1148282808302e405d80bd0dda36c400880ef1dea10fc21b8eef006f282477940118a6600446d880371d0a03dc0788edc806f00446d880ef1dea001477c8457002a034c2d981c91dda010470f843f1dde00dc0028ef909a6133444f8ef0802303bc77a80051df2115c00a80d301d63a142d980111dda01060e4900d099200de2c688310f1207b2008c0ef1dea001477c80eb1d0a16cc0748d3b01a6387c34287850f021d2c7168e25029a1e547784005802a03bc0698005029e3a1405a80111dde00dc69d8e250e8e1d343bb87870082011c725404180223bbc0778041002a3bd408a93030e1901060088eef01de3bd43a080411c9600447778015000a053c74280b501de034c69d8e250e8e1d343bb8787008f07b42d38ea91dda14cc8068197020a387a020c0111dde0054002814f1d0a02d435d86c101de3bd406980bb006e34ec0308e25087e1d2c6d880ed008e025476e92590d3e3b6c7798453162100de0cc8011802234ec01b840f1ded00de0088d3b01d236c40778ef5006e01041db874e806f03bc77a814f1d0a005400280b50b72004469d80e91b6203cc76e803722f902d60e38eed201a387a020c0e91b62005435d86c1016a010401f8ebb1c02042c7734011829e01c40888011031d024e267887e8023053c74281111c3e071c0388061002a03bc77a80d307ea3bc422a80fd01da3b74049874b16223b6c1148169010e020c7798e4b022a00420b4c01500e2053c74283f51de203f40768edd00c2044470f81c701de3bd422a80d301261d2c5888edb0452001436080b91dda017477e8ff1022a26440b4409380e200540778ef501a601d44a480390125044600a800501720444189815c829f02d405e80bb0f363b7405c86ed1b6203c60788d3b10de00de00a86bb0d8202ec1428289029d00160778ef5099200dc77781eb1a76567c3a387dd0ed63f3c77884db09d63bdc70f80051dd907f63ab854d0e1907ae01b8199851e3bba0a7d2591db5053669d8fc5218e36c40769498809f115401dc7a71de100de264801501de3bd477680371dee136c26f8ef11c3e103c69d803b0fc23a147f28d851c9607f479340379dda00dc27e80150d761b0405a804f029a13dc1da8319207105360a68014806f3bb400a8d3b006e387c0a6c33d207100de0778ef5029e3a140e39647000b053c74281c7099203bc77a80d3029a2184196800506f60e1401b414f8992005405e80b901761bb46d88fc50e8e1dac0a78e1f1b0a392c7938203272d053e00a833d040e4582059c9a11de5024e1908e008077136c2008ef0806f16e486e8790802b03bc77a8015029e00ec01b8eec8077116422a84531dfa3bc477984e509d225da01bc0371b62024c77b80b31a7603ac74280ef1dea16e40768edd002a00ec866866d0ce244bc77e403b829e13240cc8eef006e36c40758e85016634ec00a80ef1dea02d400280390076380475d81eb1de221fc70f84ed09ce1ffa0f5c14f0992066477780371b6203ac74280ed016634ec00a80d309d60fdc70f9499038e386a0a7c1991dde024c77b80b31a7600dc6d880eb1d0a03bc77a85b901da3b74030801501a602e405a81eb1de211541488efd057e19c470e800f219a1fe470f8003007200ec41c91351c023aec77681c5020e0d0c72583b9127a152c0a7429181de00dc6d8809301d6005477680bd0172513c8b885690bca1ca487241eb8f6606660498ef7016634ec01b8db101d63a140778ef50b7203b476e8015008e38943a687510f0e200421a8ef3077a237c058913d070a3bb48b0932b22b900de05a80bd002a02ec01b8e850f363b740598d3b0aee03bc77a8d070882110c0cc8efd08b20afc3388fc50e8e1fa433286d520fe0a444374199802a03bc77a84371de610fc77789f50786) (ReplayFast.packedGroup 6 0xec2d387a71de2003c77a8eeb1b62016477980b31a763f14020874d0996133c3c38ef91c3e173c0f08e851b5a03ea059c00f08163bd202cc10b001e3bd42058d3b076e023c01b8eeb1b621e9c77880591dee3f143a3874d0ed61e1c40b80b3095a0f74204933b09ae041c0848e1f1c96133c6c240b382163bdc01b803b0b4e55d42838e1f0996041c0af8ef92606052a007c7a71de2042c77b8037000a115400787fb0ff21d2c8a18db11f8a34ec0b081731c3e3a1426781c70025003e3d38ef1016606640858ef708f6016401b803b0b4e003c69d8177034636c47798fc507ba1d342118787102e181c012850b0996133c77c8e1f1342057c0a5ce4b1b5a3a12007c7a71de2042c77b845508f600ec2d3816102e6387c7c68e850bca133c00781c701ca408439282b900261e0496782e10295066601b80050331068e0bb891482d33f140b440b3806e00140598199876e3bcc8c68914816712b477880f51a76042c77b8177016636c20bbc005006e450a085c52d0075010e07b80378076169c01b8db1036a06c47428e4b038a010c777810b1dea03940f687850e96567c69d817702f63bda0bbc03b006e36c40218eef02163bd40da8e850362392c0e285a701ca07b43c2874b2b3e34ec83c817703323bc42db8fce833313e4386417780863bbc0858ef5006e36c40da8e850362392c0e2803b0b4e03940f687850e96567c69d87830ef214ccabe84dc8217010c77780371b6206d474281b11c96071401d85a701e234ec01e80ed81ba432c0f64043806e36c40da8e850362392c0e2803b00860fcc07680f3881634ea076c5a701ba07b43c287870e9603b4ac28eba81db52b4af882a3055a3b7476d8d692005010e01b8db1036a3a140d88e4b038a020c01d85a71dea03940f687850f121d2c40080431de2019c22a905901da34ec863958509020b7c75d913b1db903b677a80431de2115401b8db1036a3a1401d85a701ca05ec0798ef68087010c045c3f91a75010e01b8db1036a3a140d88e4b038a00ec2d38ef501ca07b43c2874b00e2431cac28ebb22760fdca4c40378076169c0218eef006e34ec0768e8501163bd407ec0d51f8a03f43a68ef90f0e253a045c10b1c9603b474280371a76010c777808b02cb101c77b408b811600147e287490e9a1d4c3c392271df23bb4235891f0c32053e76d8d831db9042e0768091007615c49ca40ed806e010c777803b035607d41028e4b051a072c07685cf0baa3be477b90df0eda1de4abe85330a6a167c77940ed9a76035403080811dea3bec076807308aa0fdc77840ed91e634ea039c1cb0ed620e483082b9065a0de47764037806e03b477a803b00863bbc039817b1dee169c1fc8ef108aa03ce26e80ef838e1a1426780130f0103b602180e988163bba039c0d704023a12021c04301aa035c01b8d3a808700ec0218ef700e6387c0bd85a71a7610fc77a85d51d0a1a14396878480e7042c021c0431c3e01cc07780b99c9600ec2d38fc50e9a1e1c6d680ec80e7010c70f810703b206ac74284391de6058469d87b51eaa3be2021c4fd0086133c2668ef11df200ec0a1843f1dea0ffc2e7818e808700ec27e890d00e61f8c021843f1de23bd421c8ef309f214cc05c898d1c9502e634f81ab1df23a143da80e880e700ec2d38fe50f0e36143428e4b03563a12021c3ad0086169c9638f7507c249b477a8ef90162118c77985cf1dfa3a148be828500e63b7414485fe807704c40029143007602e469d80f1882e3bea05ccdb1010200ec078846701723bbc00280611f8a03543a3874b0fba3bec20983fd1dee3bc47ba8ef9091a1a24349868f0cfe3b7477e82bf08c641a489c81c3099229d2078c0f101e6042e0b28ef681e73bec05c8eef1de603cc21c8db081e73bcc01d83fd1de2116c05c8eef000a03c40b08d3b007a01840438089029e06d40d88e851c9603743c887b5038a1d1c77c883908d6078415c80d081e33bcc01d80051c3e3bec20983fd082e3bdc7788d3b099e03c402080f281e302e4777803d087236c40da81b11d0a392c4588790817300ec049c4091df5013e23592c280773bd40858ef7009e16e4742815f1c3e3bd40858ef7009e16e4742803b1df203c477781eb1de2133c0bb84111a76024c3f08fe51b0a392c2a68ef3008202e20bbc10b1dee07ac77a804f0b7243c4742404f81e23bbc77a817702be387c027803b1df205dc0858ef7033213242678ef108ea52220ccc17703d63bc40cc81cb034507ae07887b2834745d4725419982163bdc77a800100261d1c0cc90f51a7506660b9817781e23bbc07a817682974cb476e40138fba1dac1f08013029505de77a8e8500763be40788eef1a7604c40a78db101fb3f143a68787095100ee0788eef02163bdc77a80fd1c3e058469d80e102ee3a140e49227225200ec3c284cb0e963bc47e2958507ee36c475d913b293105de07e828c8077489c3c387e1007503f677a810b1dee03c477780fd02ee34ea07ecef501e23bbc1fc8ef101fa00da0bbc03b01c2073c0008e2d266d03c60858ef71dea03c477c81771d0a066470f81610f6a34ea0ccc1c901ca115c2d784cd0332163429981a31c96041485641a3821207ac0d181db1dd907ae0d890368333039441887890d0905de77a80f11df2115c0858ef70b5e057c70f84cd02ee073c72587570a66))) (q (q (ReplayFast.packedGroup 6 0x85413c87a10e961cc4acf83ad031e3bd202ec09f1dde022c01f8db1000a026c02e8e85036e02a202ec00f1c023bdc0458e4b020644543b381c50f623bd402e81e1021502a632983c308e2023c00780050376051c14381d70ba209f4776868b072e18e469b921d232242741bd409f807e05dc6d8408b81163bd477b809f1df211c42a68a091dde003c70080a91c3e040488a87630fba4b1c0b440a9813e183c77c409f81163bd401f8db11dee109c0078e010b5e024c04f81ad1d0a072405480e503da1e143c087890ede20049748e1f03b2043c3b981a7011e001405880d0813f00fc6d8808b1dea4514049cd3b01c200da045c0930a9e00fc6d8808b1df23bdc04f94bb03a245147758e851a761ed4777409f8126151c00791c3000a00fc6d8808b1df2119c77b8e01120a03548a2809f1dd64eac69d80371dde009406f84b115963b7432991eb2b7a494a06ac093007e36c40458ef91dee023c0d6947b1d0a02a40588d3b01ba00da058c0492a3600d40a68e46815316c40078e0107560edc1de8eef1de212c426580a8812700fc6d8808b1df2119c77b800f1c023a4c50484f9086606b47778ef107561f94742408b8a9a07744d080311f5900fe77b800f1c02024401f808b1d0a035c0d1804b1df2024c725854d0b3e3bbc25880b11c3e047c2d392c0816348548c392c08127022c74281a31df2003c700804b1dee040c0e2810b03c201743b3911501d23bbc3c1859f0ef20bba045cef7011e003c700808b1a7603547e280931c961e940a5804b02223bba049c08b1a763bdc0588ef11f8a1d3440b87490fb61d1c3ee80931df2003c700854d0096167c7e88eef099212c41d69139231214241e684630d9d02c604580931df234ec1de80da811702c41ff80b107f2022a058c0b11dde102c02540b19dee059c70f8ef1001e3804258803f0202133c0779139016204820d1c0931dee035c0e485b1009607b420587851dde41e47ba83ff1de1024e69d80d5006f3bdc0078e011a7600e40498ef50b5e01d43a3874d0fba205c0d18eef09623dd42838ef1099200da0d3c7dd1de611bc2398ef11dfa132c32e91768347024c69d8ef71dea003c700803900ea1d1c3ee85af08ae43343d38ef10996144c1f383b30775024e0078e011a7600e403a87470fba024c77b8eef1eea063e778816f87fa3bea0a7d5ab00e903f68928e4a80973bec0258edd01fa34ec045814f00b6181c437828505121b6a025c0fd03460a1469d808b001e38040c781031c96012c77a84371de60edc4d08ef902de3a148238eec829f3bec0a784110115053e025814f034721bc69d418f801e380401f80fd1a7642fc7e2414f850a0244002818f28ce0a2a07ec0f5011707bc77a404b9dea07bc77a874f0096068c77b866d1dea003c700803f01fa3be42d78457219a022a07ec04b03463bdc77a814f1d0a16e407e808a829f012c1da808b01b7023c7e284f9134214cc0a58e4a8097068c77b866d1dea036c0078e01007e024477884371de6023c1db814f1d0a069c2a089a1078627d472584c10a66012c69d814b059d012e1db804b0446187c03141a79dea3bc422a8ef70cda3be42d790cd090234ec3fc8e2d02ce387a0a7c4371de6036c2dc90210ffa1e1c0f68dad0392053a0d1cef5087e08720ccc00f1c02132427195b31c3d063e69d8ebb1dba34cc85c4177800a463404783b72306496a0b7c5b301f9053e72589a11df1052e0078e0102061d1c3a487770ea6065c00281cd1df23bb4238880d0eca053a074c00f1c02040c77b814b222a03a469d405d800a241402e8edd05963bb202ec00f1c02040c0e2877b032e14cc0028905029a3bf402e816989f23bc202ec1c50106019c231805c829b0b64776414b801e38040e28ea71dea03743d28eef0b3e14cc81941118a66167a085c1e5001e13f40c540fb801e38040818461099620a4299859f1dde03de7ba80efa832445205cc4cb09a605bc77b40378f4e00da059c1e103ae387c3428e848087060469d403b8e1a3bd201bceef1dea10d4ab48ef2801f00dc0078e1f02c202e469d4037800a00dc01d91431b621d343c3800f1c3e169c0af8e851b5a45fc725400f824a050c05980f71a76010c778800f1dde00dc1ff80ee81ef042c08840b3801e3bbc01b803b01663be42e780ef81ee3bd2059c0b31c96042c77b90df1fca1d340a680b9806e05a2059d1750166042c0a180431de200ec2ee83ff031d02ce0a180431de2003c777810b006e4c0c77980b3031e0ffc02c40b3801e3bbc01d85cf00b310d477a403d807a1e42021c00f1dde00dc00291431b62454c0028037228636c40218ef507be042c77b803b0b4e02cc70f84cf00b235a42e78e850172566472540b9a0ce36b2059c10b1dee003c777803702c234ec7e287470fba3dd477c92150171016601b810b1dee003c777803b0b4e133c89c87e31fca20b46c28e4b02124c0c77c81cf0b1a14cc0d34043801e010c777400f82163bdc01b803b0b4e0014007918d0ad236c43d38ef100b23bcc2cf85410d223bd477c85dd1ad23bf406d84cb0eae057c72588db1c3e171c08280131cde1fe432f848080b300dc002918d1b6200ec0858ef70b4e116c02c8d3b02c2387c0b98e8501ae03ba02cc037000a003c8c68db102163bdc01d804109963be40d185c31de9003e0858ef7006e) (ReplayFast.packedGroup 6 0xfe42078031005200bc0a993432a8a25f44d086bb08e2282495690e6801f0d7400740119e22103c1fc8031005200bc0a9807d2686551419d81dd134213648e4400f806200a401788ba800b1b2483f400180021ecc00080111de610d40b78ef4800300ec742800102ce34ec0078e010072001400980111de63bc41d8803b1d0a01043ef8db1209606b407e400580260004778803b1d0a0044779800f1c02001477a81671a7600e4070814e800b004c01d8e85000200447798ef1001e380400281671a7605ac77b80411b6249b477587e31dde205c258850927560092009c03b1d0a00040e98ef1099200fc77b84cb1df2011c009803b1d0a005402140479de200fc77b84cb1df2005401d8e850b9e3bd401d8e850087004477984351dde10dc7088db0807f00ec742816b0001005601d8e85000205ac00a84c9001e010c00e803f07b1010e264803b1d0a00040e9803f02ba00bc014803117a900fe0079028802b00ec74281670001004ea788ef48003003c7008e1f020200447798ef108b600ec74280011dea005477784391b62004c69d80531df2075c2e7804f008a44e43f187e71fca1d444e594d48027003c700810100223bcc22d803b1d0a01246f481811c963bdc0e584cf222a004c3b140159c3e000477a8ef1002a36c407980111de6101c0238ef6802b387c0008ef500223bcc778845b00763a140078e011dd606b472581cb002a3b742058d3b0072037c0b284cf00ea004c3a340159dd601548b386948003003c700810100223bcc77883b100ce00ec7428087000a10dc21a8db11dde0154708925b1bd206dc72581cb002a03840738d3b1dba060415082a71dee3b6c75d84cf0002085400b40158396003c70081011de200ec74280111de600543b6876f0ef2255c0cb82b90a6a3be40eb86ed08f23bf415f82c31dba0a8476d40158396003c700810100223bcc778845b00ce00ec742808729aa4bbc2678ef91dee075c0c08d3b007201d400a80730e8d00ee01f8ef500223bcc75c804b1de200fc01d8ef50b6607240078e0107f2010c69d404b807e00ec77a81c900223bcc1d880591dde012c77b84cb0a261f8c3c38ea680b30044779803f00b1012e01f803b1dea16cc07281c9081e103403c878503d900fe01d81c900223bcc0078e0100963bbc022805d007e10541fd8d3b1de2037403a874b12ad00fe0088ef300963bbc01d800f1c023bdc0458e4b011214cc0d4803e81130044779808700963bbc01d845d0392017477b803d1a76003c70084b10b62024c40980890a0d024e0088ef3010e012c777803b08ba072402e803d1a76209c04487ca8117040c29a911525ce48ba044c3ff082a3bc42658ef680bb017401d816f1de2132c07c405d814e017469d800f1c02012c777804500223bcc01d845d00ea1d1c3a687dd102e44e477883fb1dee16c490c405d80223bcc0258eef075e00ec0078e0107fe105477887e51ded012e0b2803b0392003c70085b101e6010e01c80ec80770044779803b08b6114c7788ef500860fcc77740439df20044779803b08be3bf40078e01008634ec2288005087210a46d890330112392c0ee814d01a1010e0088ef30076116c778845307fe3bd201fc00f254900ee01d8eec807b018406e903d007900ee01b81e5001e064407880371dee3be40088ef3001e38040028ef5009616e46d880890d163bf401d8d3b007210d43c890cd1dde1d1c33880550f3a3b7404e924522760a1476d8ebb042a4bb201dcef500223bcc07a8eb8806f084447c8eef007600460088db10086012a008c0111d0a010c77a80e5006e11c402e403780863bd40088e85007e3bbc01b800f1c02022c04984c909b6137c7788e1f08aa44e47f395328127022c0088e85006e003c70080931de213e434f85330806392c8198d3a8127022c01b80931a76546c04d85c90b82051a04dc0931a7645140458011001e0d040dd856d0b3a078c776409381160044742800f1c02024c2d3834110ee392a049c0431dea00fc777959f0e9a1e1c22a80670116004474280e5011e001405980d10572024c8428e4a8127020c0e282cc8117004474280431dea039402ecef9039216cc0f6803f1dde00dc3c2874b2b3e34ec02e84031de1017601f8eef0f0a1d2cacf8d3b20f23be405c8fce808723e401b4011806e23e401b8ef501b200dc0088455006e010c045803f1dde017469d959f0e8e1dac3a580e100c200149778ef90b960d041438e4b0572020c0e590688117003c7008101002101760c08036808700fc777803700ba1d1cacf804280bb132401f8eef006e1f743b58fcf1de2136c0cc8ef880a74bbc26987750fce44e201fc211006f00dc01f805307f23bba029c03f077a11bc0458e4b00a63be40e6800f1c02040c77b91150ec61ddc1c3403f80a63be477b8ef1001e38040458e4b020600fc6d880f702ee3bba01bc0531df2022c725803f1b623bdc0028d3b006e024c06f80dd1dea3b74742846702de44ec778805d036e03ec34695a280bb132c0078e011dd6009477784b1016a3dd2029c471001e38040458e4b020600fc6d88ef7000a027c7778053013a546c0108d3b222a1e942198763014a14cc8934053801e380404f8eef008a11c40458e4b0206020c01f8db1000a0a1402e80210092014c2198d3b1d7614cc03090331d0a0a1c15c827d1db6)) (q (ReplayFast.packedGroup 6 0x3d920f4c72306be1c0435d8327023623da0f1c7290416233403782cb03e5076640c876881bb0dc406e41d385d60b8c5e241d186de41ca0e6d4051601072e954822c80f31c7c30e8078838b192441e8567079618ac6be41b780e21e5a0d5c239056d069e11d94ce834709044a0419998ea190c32985a7018a1b9c9af872b266a3f7c9b88c6c832f536c84d8873158a4cd472392d3135a15dc2c0857d18d631b42b6918114aa09bc37a823f07a506460198ec88243203c3ea81e7027e0c7411b40238ac212542c3901f26fa225441e881d00461652085c183166e065c58b819116e204845b1853106c2042c5a88199168a1f545374199921623dc2f98810830706445b8812116c640145b68b5103322da42f49009168a13fc0c141998322507c5b8419183222d44090949b16c506465378191166e04848078d7f03322c5c2d28b690dde21c47d481a716b612840d141a78242547c5b141a382fa090437788730f822c1c2b6824f164d06660c88b37201e2d140908d7f121e0c4c371953f0856046c094842116b61284109419183222c5c0cbd35314dd0646090832d032213f46bf901b093204b491c8b6883231b9c09083850e562d8c8df857d16b629bc7ef864106ca2c9a0c7d35321c1010e36c804283030d6c10d41798ca637520a0c567028105de2b983a8829f0dcc0a7416f83f23fba0b5c55f22c505a6015857a82ab11e40aa41658e5225820aec7130fd505469a98844829f191c8d5414d848a38ba0a5c5f507d504d62b391e8824329bc9a9852d0ae20484100890f292a04c484981bb1b16062c4dd8317062a47849014121a6a615c4090820106c22dc48d081310376064c58b8b370f8252fc59341218a5a26fc537411194a214bc7d391230bbe105c8f1410b9ff60d84a1b8b6d117e2d8c0548b690dbe0cb406b8b450216407444a810f907a128a085cffb0dbe035c5a280a90aee15f45ad84a11e4a0fdc5b4838507960b52081c3610ec103f623e897081f70d543c9407980f24cea07cd47d183503deae6803681eb1bac43988790f561cfc42a80c9208103c6067843281df0dbc38787c9085a3b0c904858904321d6206ec6471111036e32785ef027a3f7c09540b9a99e0dcc9a287ce8033006461780db18ba037462b85a52a76426c1178873107a4da400c8c2f01b6317406e8c570b4a426c43988711f522014a9f811b0d9a1c9c440864f12d6156c62295cd006e1c7495f80b881bb03bc62c80db18ba2c845ed817d047a0064617825104c20d7400040db803230bc62c835f1642217c5ed80d5a496015200cc0ef01e2315c00c8c5d18b22c8406a8ffb188a188c2f480dd006e060c27e80da803303c462b80ef025a316432493a327820f241e5822f003200da078c0f1041e09042fd8c5c81e303c459083851712287c171864d26be317427a803701e71b247df40f1818a355cadd40efa6a62a92076c361292903a63db883a81bb037406a8b2081bb14a431180db86c20d3a06cc5951e5220ea06bc3610a89035662d8bdb07ca316205cc587189902d632e93ee81673af40bc40b185d647c2054c6212b8d029ea748964814b2de48eb92c8813f15942dd409b8d924a0a013c0271e75024e326886a804f187c04985ef0caa182c01381510d21024e2f786550c7a472434092372675022ea708ff2811341b46a840798c9e08347814011a67608f40088835232e135a002c6d70b020012039c1e929de039c1c740678926199a02ac2510001010629295e4807f426c43e87d70e1619bc1be4037807e01041aa885f18de1e4c6578037174e010401f83551a5e32ac59f80c500a90176321952b0f9e40c2020cbf729ae010401f805986be012e92580008093188448e4041995a012c6558037174e0104024404b806e2e9c120804b195e467401f404b80962fda02ac2eb0c861b1c8f88c3a809732b4a6b9310808300fc5fb933d29ae0d84000403f808232ac658803f0b4a19245fb8c6f018a012c46a4041996200dc1078ba6807f32c40208c6f006e2e9c01f804b009f03144f5404195860c4ca10403f841e32aa01bc0c5007e32bc3238c3b06e2016401b804f10be31ba01bc055007e32bc32380c5006e21ac5fb86c50d8e32c465591590c42535c6844037809e31bc5fb828510ea20fc9518cb106be32b4a6b924b27ae188401b403f818a2cfc02e8cab0c9608cc01f8cb100aa1aa201fc04f18de0d7c55586e1007e01045fb405d809e31bc393865500ba18741ac8bf729ae567401b405d99621b34062864d253201561b88c3a809f03140278cab0d8e19349ec8b3e809f504c0278bf718760dcc36c926301921d12027cc3b06e603140278caf0c8e015402cd35f196101560278caf05ce0e1414280c506aa0c0c6858616809f013c59f8373018a278c6558cad00a717a4464404f99620a7459f404998de031461d836f009232bc79485da80932cfc0248cb107d22fdc7748c3a80970dbc61d4049928231bc5fb86570d8e0314324918f1875011e6568caf0cba011c1be8cb0808f011c117953b06be2fdc92594d70001011eaa18cac80870dcc17192628083193459f94d70c463424062803727b231ba01bc36306be00da01fc71f0c46193cace403b888a21ca014c5710049005699d89271a410046008933a802704d475a8eb08023249c78883d109ae3c4430186090022) (q (ReplayFast.packedGroup 6 0x1b8437986f12406062a011c187047604541518abf036206cc04b92c1008215940418023142a488c4fe4041835213e436f92dd09f635dc0668116804702fc38f844b045e008c8e084c509820edc02040238aca021c04085e9089a0f2c4f389d30046275a0c3c23b022a0a8c55f92c10e3e1c4404b8285014602ac05680af010626f48ec8a210d8e061c508856101de00620c3c9bd01060214a3d854f04de34dc00c8fd90cb61b2c9aa411584761c7c0d8807f010602142fd8115137a476451080190d8e0dbc90487c50f921fd438780c5033214948d1411580fe08ec960871f240a06b40d88097022a1c7c9028711029610c41db81a926f21be40c34115822a557c0f7826f1b9610ca0f7c1ef1c8e10bc2ec4115835a06cc04b827f04fa18d401a93971f5e045436186f11d4908ee0d98146827755b409d42379b6e37c43098de4827704c48f6852b1c0a04c48f68571027608040e0400b8146002c04080851a3a371488b8dbe827714ac051800b01060214a8d813b035a08dc3168df91cb2395488b8d26827714ac2b8912300fe4224905802106c204ea11bc0a30016020c0438e791a5637ec88b8e74845b56fc37f42298896020c04080851b26366c7dc86331b22368c3098d9907fa3682111c9170db2528a06ec97b1296501c477405580aa037410ec52b008d037606e88e48437009c52240dd81ba244c4a28055131e291432585710e520204042823323a6295c17282970f5a402441f8ba113d90376a3880558436021c04180dd00aa086450e900913da464c411889b103e201c80e89752a7e25ac08d8ad51419086e06e8055043215f450e405594660d7c42f924b11fe112c02a896281bb037410cc531008d0376472856d1466021c04085651102295c75f87f30fee1eec10c8a451aae27b4364821b128a03744d2421b9226164c1a8844b134a520c4ba42199466021c04088e50ada220452b8ebf0fee218c3f9880708fa1594489807f073e251480489ed0796223447588d9141908563268645179d0816955808e8333127c24d849d017e28c401a41978b4a065c0cc8215044e08649f988711f52424410a8219040a00da10ac215025908662d28197033204b40fa8b95136a3d6463d849718d506660968199042b0844103812c84234aa47ac420d86de3e744ec90310f1d081636887328333065c06289eb06de1b3437588711f52084401b9091186d065e0cb8199041a0812108c4970031083632493a307964eec43887b7278208bc062812d0bf24d7c1b78f9f06de50941869481163908160cc8197018a19241028649092e111c61f4199a01e04b20cbc12d201e16940fa820d006e2e4c0cc85a503ea08345c98197006d083632485a5079625a424b8c90841715b41e98d8b04dd08169af836f003107d6102900903e9081610281f5050a081e09f85270cf9081614288ae83fb0d942d4902a83eb07d42d2953b2a7e08bc08d81fd018a192c366909b26be3edc43983710d5e201428084b726a62a7a0fec2850bf207f40fa8203862654ec1a8875d205d07f62d281f583ea1b34062864b253107d632585f906e607d49e08233251507d6648849718e500ee0fe8025045e07d41018a69156a0dcc171803b2135080e012822f0c92159445a41fd83ea04b43248a7f0d9a159424b929913262aba0faca810c9a2b8c691935e83e30dd44fc41a58cba09d2047c08d011e0304061926a82c7195c17e8cd7257101f624c807d2aa902fe01981ee80fb1264261900f13260f3c32990091af215bc2b584bd03de01f40b180bf2aa2069469f8fe2834b143c0c483f91a9a25f20b1c15302c600d205fc50f00fa35e42b58653079e3f4c9a1805b09f20fbc13e866b0c6d01f66bc856b0ade264c03e80bf0186276c2d086b702c6138203ec3cf1af215ac0f784bd0e26194c24c84c30a1e00d40a981a503123934205841107f201f408c869709e6077426c41a5879e12642618d790ad607bc01a8153097a15bc38990090ca6403c2878d3f12e628240d2863720764d0c7e084e107ee45a417f951c834b3f4c0d286e483df194c2fb827f00b507b66108ceb084a337a02dc639214e18f2026c05b009a10720f4cf99267e0ac20a0c43d0d5e0502023c35f008d060e2528f92808f1c8c382862303de060c496822f03e21c8c02395430e0a1884811924b24e207a402a8b4c83d3060c496822f03e21c8c02395430e0a1884811924b03da40240f488f700aa2d020f4c05516bd060e496822f03e21c8c02395430cba1c1431092712046300c0f78c152822226439f8542808f24b4023900903061c8c38281ef0c4233a20c1c1830e461c1431081e91969011e80481f10bd208bc391870111ae07d40f885e9030607b40f78047092204d20fac5a703e703143248fda830707c439192712046301c9258055030507c639181f10e021aec0f98c65158d07ce39187010d76401a0f8c1f10e4649c4382862319a218846668643125a08bc5a781ed0e021adc2b383cb1456180442d88430fee07bc663839f0a8611245d9865b084e09520f8c1ed0e461c14248892d0c46188411781f319e649f40f841f383e61c8c382862103da23dc0f78ce683e707b4496822f0922190c0f841efa04601bc4668fa103dd07c61e59429028107be10587230e0a49c481185dd082e3de20f6c7230e021aec84a41eb89fe) (ReplayFast.packedGroup 6 0x1c5c37b86f901dd022e009802f273202046f040798e3e188c34b40238026001c31980d10102001c7dc8def01020ff411b844a8027001c01780230026022c03c80070082066c0c3865d089501e62258117008235ac92c86df0cba01e2045c62d000e18cc38f808b0c461a62045c46703225392009c635000e004c38f8ec1050600cc0458ec88027004c011862d000e00bc181800700824e6404080ad015e16cc07586711b4a373c0d7861a81d7010428f8078815f020405685af1bbd02b60408ddc802718d431680070c6600bc0d981b1035a0344056871700820c2c05780eb01de1be400940efaa36531a075c51f0dee351403c40af8c5a18d431980ad061616cc2d880af00f214c479e86f91ebd02be2d885b30a3e06041bd8f76804718d431680070c6600bc01180ef036606b406880ad0e2e0c2c07580af030e066c8dd8eaa81df00bc07780230c66020408f8deb0b5e147c6f6411f805e0204011862d0c66047c0978da8823f18cc04085b11bda02040ac40ef8102008c31980ef023e36a42d88ded02b337cc37d8dd6823f18b401180ef023e04be0d788cf23fe35aa08fc633010237ac2d785b31bda36a40d787170dee37ca077c007004618d43168633036606b406880ad0e2e0c2c03c80af01d716cc2d88f870dee3e2a057ceaf1a8a16bc37b8eb280f31604503402f805e18cc017800701060204042862d0c6a02bc6cf8d031d0201e40688e7d015a0c2c7318671030e27244cf856d1332528c36b8a0681a318d490280eb21121c7caeb896c815f00bc3168007015e034416393b481a30344077819f240903be04180811b4103ae311920481a3001c3119205045102be01786350c5a001c041808101a236746808079015a02bc1858e611cfe03bc72480eb036a523c92d8dfd0dee3fb473b8e7b09620bb417389aa81df020c2d88e7b0df639aa056c71f0d3a3b0485e4079800e010438f80790159034601786350c5a001c06880ef008201e451086c7015903be04180810b6611f4057869d1d8242f47fe8d8e815f061c2c0856d015d0346389871f008211f40c38581015f2664503404181060204042811e805f001c0418081010a3c2472d802f01de395c05780d1008239642d7811f937a00644988a2d241246a40a740af800e1c7c05740efa40a119c327921d0c7215b444340d1810a020c72f8f09000e02bc90283031cae393c338893f13920b8c08540af8c9e554c9d8921c815b020c0408085137a287c00c89311442482432587c50f921ebc387814f0ab6474c516402f8106021472d8f09005e1c7c9028e570cb6020c04280230b5e3964020c6f71cb900be32d8f0901060214314948f1c8a008c2d885311cb1008e0418085137a00649aa800b8daa112a003c00b0046001c6cd8081010e02146e18ddb223e247a005c023000e020404380cf1b364e5c6ed40078016001c011802f019e0334237837f015e06a4020402f8016001c011802f0dbe1b841bd9569015e06a405640af8046020c0408d96805f002c003802309f210cc6bb8031005e06a4a6f8041808202b60408de11bb2363426989f70afa27ca017c023010602046cb83331b29002e00380231fae002c06681dd03c2366c2cd851b20f5002e00380230582366c7d6802f0b42020404380cf08f211d4005844a812b0204042835b1b75002e6f1825f1b69001e2b680230106020404280071b26543c6cb40078046021c04080850336001c6e191bb1bb5001e96080ad09421b7c0ce80950ada56f4011807f0102527421880d1124602bc0bc827d11ce3b9c49e95e5000e147c00540d1817a02ec01186530ada56f420f812f04de06ac2ec8e46815b008c0cd86531aa602b42a78081010e376a056c07f004615b4ade80ad0042194c09780af01a223a431b827d085e107a068c6530102021422580d1056a0acc31d8dc11b9249743098dae81a315b40a38087010218d46f386f91ba502be3298087010202140578dc30c6219ea057c653085e18cc2ec82b2815b194c0ce8627015600d40d5827f29d20032055c653033a189c0198ba8812b126ca1a40238046195caa9871f1ae6031404a811f100602ac4dc898b13ae0dbc36488830c92285455f82a3233902ae38f8083010e14ec2be8823113602ac4d5901d09260e744a840ab8106021c29d8823113620943e4857d010a482480e80fb129502560418087010a26f45088019006e4e349044023850a028c05580ad015e020c04380850046025406889bd142200643228561241203bc3e386a5233d03460438081023e1fbc75f4095830e28b2011c023031615b40cc81ef1392025404b807f010602144cf92090f9222748488a071332165c28d8a550aee034480e896f06b6056419b41ef8106021423e8e571ce60a8c15082d12a220f4a0ccd20522b643ea0c5ca2d137a020c042801924121f2444e8115a5be112a011c23b0e221c7c011811503360674004c095012e189c31b863d04fe00241374115804608ec38f81ad03620a1404380810352045408f87ef1d7e061e0418087010a27244cf8a191ffe482208fc083010a420c08f89b92412262a08fc81b0106021c29d41158146000c05580ad015e020c04389bd145a284400c86450ac203bc3648d0519fe047c67e4023822a08ec960871f0e2206b40d88097004651ec2a7826f085e189c10f8fd9149a))))) (q (q (q (ReplayFast.packedGroup 6 0x8c041808500a9022e3d5802300060204042817d045e004c48d94b711dd004e3e080130045002e00180230d8a022c0518567015a002c0be893506e61934428400b81061eac11780950f82008c042800a815b020c3e0802300060214107805481471eac00189df02fa08bc04a820f124902560118081010a0dccaec408b8fe2028c3e0802301060214904898080ff0f240e54055a4122652011c0230083426c00140238046000c041808110e620f4020805500fe1c9c04a80ad0b4a0d44a9d953f17f6193c7ef808b1782058c1518ecd1b2902b6393864f1fbe2342051c087010219248f7409590e620743e0883d0006049c0018083010e220405189951316169429d842b06a254fc04a8018814722042ad822f0106021c042836906da1c2c35886b30bfa14f450a4095810602142b88487141605b49908e5080ff000c51f85a50c92028a02ac873012a01544cf80030856083ca9d953f047a01fa02ac00310e602543d58081010a10ac107953b2a7e08bc11e807f00aa24fa03fc07f0e4e3c3430f81091cda397204ac003041e20743e087ab0106021c04a899f0e4e195401380190a76262c7ef88b2812b000c0be822f015a025448b40ad8102021402ac3712bb10106011805510e6000c2d287c10082259c4ca8095810602148ca40418006083c00185a500824d3404a892b010e020c439881d232624943f8919b142e24c204ac8730fe20252020c0030b4a21cc3f887ab010e020432380ad045e010448388a5131e3afc47f40ad824e000a02ac02310e620f402a8643014754ec1178bdf0895022e2fc80830102021421583512a7654fc9908dbb1ca226440d8879e80ab21cc40e87f10f56000c03f8083010e01541a8820f2a7608bc045934d1a4224a48c5892b012b27c48cd893081170204042864700820a6c1b888ee80ab1eac04080852a76241c11792a72a7e046ca9d831306a210ac03f8935269a08e402a953d128604342fa815a80ab20744028083010e462c50a89f114422b5480489de8083020404292a08047008c4e48003213621c47d481148047008c392836b1171008e00180231382065c9a988b8804722e4001807f0bde05f4107823d048a04f4786929f0255002e904891a800f1c8429781028007015400188b90046229c0408085114a0b8c00387090171001e00180551172008c4538041117a1b2400588dd114a0b8c1b9800701020214a678fbf0f9e192c3d588d1052608bc8ce4041808214a40034041800e000c02088dd0e3e015445c88a50046229c1718373204a112c45690191165010600180551172229401188a705c6020404286470171008e02080230006231c04180872326462c45e807d1185010641287c90081008e02a8003004622e203cc6c72419008e0118007000622cc020836f0f921f0444e87cf2122230c45290311ff62372011c653000e0154011808b1379008e32980070046022c00c40238046020c04292090f821f3c1b78653000e01e4045c7212b8901e681888fe8047194c0038003004601e41a288ca80f3571451640418006015404180851166482445c402f89fe20ca011c71f0e4228b2003c8e50007001c3d4908300aa000c4e68083010a48244d240078006008c4a2800700aa27340408085029e295c0138a450e0e244a011c003134a015400189cd000e008c841836f005e283403e89ed0d92159c44190c90c92086c52b402f80aa000c4e680230f8e208c0178a1d21060dbc03f8083010a1b5ca51857728f601044f686c90ace220c864864914ae184452240418006001c01187c7104600bca818a1c805f000c0418087232627b403e918b1419008e02a89cd0027020c042920880170dcc04080850015001e001800726a625d2003c0550006273451980851226001c4a282e30e8a2692003c00300aa27340038a1d0ada1b644898083010202144d2836f0e8a1efca5182eb0b0216cc52b8a0d20be35e4522841b13d9000e02a813b0005002e3238298800f020c043853b212e547a001c00306aa000c0098083010e02046e980231cd1000e00980070106021c040808506f600bc001891b1ce23c5c6ed81b3138a267c1738f2b058e0c1a001c007002600bc1bd8083010e020404292090f9239c478b8ddb1a2a22740d981b1035a383c751800300161c72001c083010a48243e4889d0f8e208c04385770006258c29d909112ba52744ac40038aee020c04292090f9222743e388230f8a1ebc3e187bb010e1b649c8865b000624c429d9091125652744944003861e0dbc0518003010202140a78041018a16b425688a880831c3c320864b23fe08ac12e8a3e805f020c043892112f626f44a88371211a1f1c3e48823113a14ec80e9091137215dca4e89b28027001c04180130aee0104017892112f625441b8908d215e4072017c041005e004c2bb80070106021c040808500f2037490494a30f8a1f1c35586d90f5e208c29f862d029e2574aa9896e80f3020c042822312350106017801325821b8403f80830102505c0948355062625046ca899709ae3f1a017c0132582020c042802f06f6394a017c083010a0d6c72840238362505a009c02f004606c4009941706c20dec0428f128047004c04080851b7a02541bd4013805e4e6400386331f7218b4009802300f2010404581ad015a112c78595690a363a92056c62d0366) (ReplayFast.packedGroup 6 0x3410c8be91746322203bc00d0e4201dc2b7814680ef00342958721204a011c0bd86c7009201dc07980a30c86548c0978a95191103ce6708a95194d028e363810b20fa2d62043c729029d00360068ae080f31b1c32480791f7e26dc7ee87430d62497a02cc0870145013e027878b009e164c1b08059009e00347ab8ce480b31914560804f0b2601dc00680490d92214442d80f30c422d74063865d0cea0bac02c40f384824cea027c00d15c213d40bd8077043203cc277804e81e713d403b804901e62e5c59780290d9230cc64440f389ea01dc04384f5009219140798ac080ef159c560404f86062ef40858c8b00ee013c9ec837b1a1905ee006809915c100fe5ab8c4f177227fc643400d801a1b34012822f007e05ec0d591371c163e0417286eb129a21cc3d5866882f700fc012822f03561ef4013817b1c1106ae01f804926bd00fe0068049007e067e38486cd28e6013e3268bbc807f00340cf8736801b0034324804926be156c027873b00924d7c0278025047e08e4329808f238a292a006c20f009206b41078c4f0356426c43e87d710e23ea4027800d190e530c815803f03ca15dc9e38cdc8357083c0d541ad9c124d7a027c20f009e06ae0968c0d189e068e5ab8ee919b5013e1078adb0092264c027419f841e009c3de804926be193453e405986ba3232024c39b00921c2c5598adb00b22b84096953b045e05ee9e08adc80b3299c42f80591522094456e4049873605ec107824115660124570417b94fa0dc4551400d86a254fc2158641040a00340d08107060900363208205033e0dd41bb800d0e4e46dc17e8a3d1fe6057498d400d8c82067ca9d823929920814215831312860d441ba824110be54fc006927f0c4a48dca4c8993148605ec1408f66833f0814a9d823906a254fc215831b033e096c1a38a65020e0bdc6a5419f9b6606820ccc35106360be41bb837d147a551a0c8c191065a04b45754191865a04b436986eb10e21edc5359483154d062e36386c916d6008c5a34187946e490a0c2c0cd017a12120c0cf59040d05e6058801882df1b1c32593d882db0b9c93140c9878a03245bb41658ae2051a0b1c22f07a5056e0de89830381053e8798164825704f409540fdaa1a09048b5860d0be24ab2057c37b00c6530204cc3610159024e0a78ccd01fa083c0638b4f04821964049824305920d8478780af01d602642088d3282b31e3412c414f8c92053c668809318fe1b1c0ad80fb02b2031c624887110ea0dbc97b8fa910d62aa40f2855b03fa15dc6638725090e17820adcc0501fa053c6688657012631fc363815b198e065c0638ad32aa63124660836f0849056e07e931515a5056684d80fb018d053e5a7809318fe0bac0a790b11891053e5a7809318fe0bac32180fd0d8e1f443e987cd10ea1cfc7d4909b0cee031c329814f016231220a7c55b23d6331c06285ab04ae407460240fd9766024c63f8b4f299e1f3c5d9809318fe0b8c07e8ccd04660dcc22240fd81fa063c56940fd976603f406386cd04a62d3c0498c7f13fe312207ecbb315a6024c63f8373169e0b8c9a98c0501fa19549489553072103f65d98093169e33441818361012631fc1718d0b0c8e331c1b980fc8127086450180c70126331c394814f199a169484d88711f520d44a9d953f21022f041bb83751552120c2bb8fb315a5053e0498cc7131e2b4a049d009029e333406385a70d8a32840628505041e2ecc377887518920dc4049414f818e053c24b8ca0829f169c09dc993032d00a6639802918ea197409d8c71025e053c63b81a3172600a463a8b2b078a3ca442c414fa13621e439f802918ea053c5c983c51655053e0a7813b805231d436a865d24824bf4595412f98e600a463a8be526b22caa014c13b18ee04bc01480c5170a356c9af412f827631dc0ac822f025d0566014803702b21604635857d18da15dc09d8c77135a00941e9856d14aa460437a415982764b4c63b412f825e053e1078c70827731cc59580fb027504be639812f02b217a438585fd10761edc0a74159805231cc2f481f2829f2f946149483165504be09780fb18ed04be4d48c728053053c63b812f0e4a05641178029028d05660a78c77213621cc41e802718e231cc2f486490bf9053e6398b2b1f4e04ee0418be4825f2cac013812f18ee2e4c6388c731ff6188c9de852b090e2f940b781b71ad904be6388b930c9631cc4ce8b2a823f1b144284017805201ec0128a491599000e0018016807b000c01e41178006416208ac0032879043600192b28213000c3ad4103800640fa077d33d03d103ae18192892ac203ac39a8f0e81d703ac8518239117503ae11f924881bb476c8b840d78a5a078a068c0d70272228200ec57d0b0e3002007c01d001d02e60a68245001d02be38f861d045902b638f93c4814701dc645409587962cf2045c2510101021ea11940f172d02160c284ba810709441b0804a81030b9485992a280c354fc81c405599ce2d7c1288c1480831b649ab4023924e04e41ea8d7b07b5004e36491308017019403082728007000c43980408007002c3e080030046083c02a8013010204e411787c100aa207441e8083010e01f432489870c02462c1e4857913150206001808106521b041898523032d0206001813f0049008e04587c100aa1eac01180810026246c38388ee80ab)) (q (ReplayFast.packedGroup 6 0x7b436e907f032615b4a768cce81b3557c13e910080834d4c6108c6301b233ac1c28a4701062f34807902d018a0394005856d0942295402f85770aa6064c84687bf00821f240f2865b0e1e215c72391810dea082a02fd01d00be4f7a072cceb201e32dc5b5830f01b213242be951f24ea4a447fc889505ba0ba440e924d085205aa06cc36f18c50326805902c814704fc0f385bf289223ec33e4099a1622dac17589ff19ee0d145e6409599ee1f347d492df018d017e0f288950f82017a041cc9916d6533c3e68fa90f9e1f043eb8c9906e6169c32685650026214465b86a30d4e1c74761857713a23e2202fd3530262145c610405d9ea63d4429a8e6680b336e4539404f81262d3454a8b3a8093320c5968003172a012463e864d1562355c0148567031e089c48c83711855012602c91a08007426c43980031902083c63e805d1659000e41e820f18fa2cb4321804f045e08c411a80250092000a02ec05f00ba320a02fc64900b22e5432b883d0d8e1c7c04992c909460f2401480fb039612e495f8be7154231ec212800a80bb192402c8b950cae013c117802523964d4c0cb4059907a4d04049404fa782024a024c9b5009204fc0e5822f1c9a0ca2001cc2b100a20f44d78029156210f40a085eb02360ca41898be701da320c94292d3039e040400140498c020f240e583cb0051010e2ae8fb127d616f201fc35703e22992017c6bd07ad008639382fd0cae286c7ef800a801b010ca7d82948017002c017851b008e00847fd8c8b0092321c01f8c8508fa00342888029079628e4644403f807e002a024c00b015200be005802f007f0084295804719121c848128b2f01062fa2017c0210016166c0178c79190a160406883610a6207ac014402f8432002a010c0490042002c1b0804b007e00bc8868c0c805f002c1b0800d070a01241bd802f01d900fe1c28049001600341bd836101da00845ab802f813203ac12080591e390086006935300422f640069353004200bc5878b7b034e303a017c00d26a60034005805d00422fd4587836f0d8e37d432480b110a2304438f8657007e3fec3118c0b005e2ffa010c385065a002c1bd8021009e016421d404f80160034027805d2ada0312027c00b01a2017c02792e30c921b1c0588c5080bf013c01086d9194e0f2c03c836f18a5017609f852502ee127ca24404f809e2d24324800b0d8e003458f836f0dba55b45aa404f8042042c324800d050a1b64807809501b22c7c363836f10a2220c3dc87cf2106083201fc71f02c900860058623001a002c01086bb18c9008698c800b80ba00fc02f8285001a002c02780212135017e051805f007e01741078c4e81470174024805f007e03cc0d18c0c80bf00fc005800d009e2ee201fc00b00ba0124327800d2396065a010c87d0fae008401f400b80ba01240058b0f0da60084597805f0146083c0be8aff045e03d2005c05d00be028c024802100162fa4951887310f21eac39f820f02fa2e5c11780c906e230b2005c05f05d60174024909b10fa1f5c8588bd900be0bac02e909b10fa1f5c43c8799001621c47d486cd272240741c4838d0cc2198c38581c9129a16cc072405f81460124010805d1916042c60880f300be2ef2051c049004201740518c8b0216304436986eb10e621c443e87c11f521edc3eb9391203a533c2328c531dd23e7441789d88147012401080f100b204540518b56822b0084078942300ba012436686eb10e621e4438887d0f8221347d487b70fae04545f48b2f174604aa08ac2eb161e4b7c1068b1e81e3017402480f10d9a190c375887d0fae02d409590b1163e01740cb86cd0dd621e43cc800b10fa1f5c85886431a32198c4388fa9129a11ec22c85a717b2407423f838d0aee07940e485dd022a14843998c388257008464440e581ca045a078c049004201746438b57181a4a8c43e87d7014650bc1c440a3981a0174951887d0fae21c43db88730f821b4c0108c87050a313c774820c8043008402e80490b49008602e80a301e600840788b1f170e3ce432e8c5081e3003405180f301b6008462940db8e4e036a010c0a300ba05f400680f3213621e439f8873131e249c0788033006200847868d57018a04ac1b88bb7177a416c5dd412b8d8a067c42840f18bde194402d813d246a03c450940f3841e0172051c00d11e20034051895519b9028e66a805d0d9a1bac43c873f0c8a11f49f68cda80bb017406340778c2a223202ec00d16ba315402e8cdf0c92028c1178bdf10761edca41807681472d7402e8cdf0c921b1c00680a3107621043db948318260c4ca9d91ad191a513471e40a380ba337c00684a3101e32a202ec00d00ba09045ae905f109e3394654944d0c8a1b2462a80b1191a54ec06393591825017662a800d0146263c6468bbf00ba33941b880c70cba1b540b640a380ba33945df8c5506e21c0c66c93e7014621b439f839f16b9028e00686c91aae32a203bd35318250176006804f8bde04aa024d353001b003410c8049001a013c5338adb156629f402e8a9101f62b7c33c8adc80bb299c0248a7d009e2b6c4af8adc8093013c56d800d009205ec03b87bd0146217c4a08257045e03cc363814f00ba390464440a380ee1ef40bd86c700922b7c321814f2a46028a0a7c6430d8e2d545ac847d1519028e0bd807715be1ef402485db108e) (q (ReplayFast.packedGroup 6 0x2445358b23168201fc28286cd0dd221f43eb887b106e21c47d48017120602ac33680af123219342598021166640ac85880730b06161438d82bf020502be03f86cd0dd221c47d4801706de0dc45998021160502ae00b807f0d9a1ba443c873f021649fc23e93ed16cd024603f85a7018a083c0558b1d15ee14148dc80ab163a083c57b80910e160dcc58d807f0a0a1bbc43c873f015e042c23e93ed164902be10780da81570244107807f01561c2c1b7837115f62be428280af01b6042a057c6ef10f21cfc03f847d27da0352055c17d041e01fc2d380c501564d7c49b8591029a141494f8137001502ae107807f0b4e03146ba935e8123083c03f85a7018a298c6e38a5b0a0a46e2031c61f047a53040318ff504c901fe00b809100fe2d7c58981912ba6042c79b8b6680ff01fc0558027021602bc79b80d4815f1b34013810b0a5a05f41178647213603d443c8b350e7e4e1c9f6857708f6524c53040ab82fa024403f823d048a083c00b95cb0d8a2cc4580806b2456042c04bc61f015d01fe048800f012e05f41078245047a249c786810b014e2c043239009018a01fc9af40a7801e3c341ae826c812f0d7400b8b5f13f629aa048c01726a629ac048953f023654ec804909b10e62014107823d159e025c5a580c501ed025e01380d6812302449a9801714d502469a9820f1dc2024487c80271aea38e49af4091a6a629a2042c24502f901fe1b8801880d7156c25f80c4802f005c03580910d7a1b0424e849b00fe00943298239010a016a03fc07f045e025a03fd09b00d6005c439883d0c9201fc3004097812215fc035409180d60244512812c811b194c15880a70569021604680848123264c035c0ed025a005c0cb8091012e03b42d2812f06de1b1484d887310e221f443a87c11f521f5c035838900160b6c09680170ca61b34449902b260e15dc0b1409781da04b400b8197262a169404b812f17ae31040758b1c812f03b40968017032e024684d813102ca08040a28097012215c40dd85670796192498a8653011e21cc3f881c5089e0c5418b847b01560cfcaa040eda13621cc41e880501da28140a040eda6a60094324909b10e620f41178bdf158d007e84d887d0fae42c49e9837c802f005c00f85a50bf254ec21586872642193ca6d8d3680e3193c39e805a803f01c400f80170b4a426c439883d065a17e4373953b08560d44117875d264248cc00081590c4a3c52038c01f002e16949a98a8480571544005401f83ea005c2d2909b10e23ea42fc953b085601bc123837706ea00ac24191d50bc5005e038801703ea169c00f4017802e03b484d8ac510e503b603880ed003e2e62076c071002e426c43e87d70712007c064cbc503a60732038c5f9019201c42d3803a81934d4cae98196803f01c400f935300e1007e2fc86e701da15c400b852d040204cc0988151060607040dd951b032606240d480c9003e362c84d862504c20ca44398d39061a1f0408f836729e503b62fc864123962f2a038c0ed0c921b1400b909b10ea21cc41e84c7004a08bc038860081db07d453f40718792549c9a3800a802f01c400b909b062621cc9a981c5155d005e038870b16e62e1400b83cb20de25a459a407182761b34290870b0dd621cc41e812110cd005e2fc832d0da616940cb812d002e15c439d86eb10e621f441e87d700e2081c5e5860107962e147098389025d01c6196812d026217e437386d3065a16940cb812d0ae21cec3758873107a21c43db80170ca61e8c0768239047e3ea443c87990a5a08048a6850d1f8e02ac0d4818900e209c412880f10c72196ca7140f18bf2179c1a585fc81570674055803481db0cb41bd9425061a3b2c76c8331063e050c29682011bfe062476b8e830202105c20881c71daa1ec476940178da60cb42d2812d032e15c439d86eb10e21edc07685710e761e8c329832d045e509435f830d0da61bac43887b706f60cbc198824904ce050c00b8f1d0a92372c70194e92c35005e2b8873b0f46509418b831506f60c7c2968201229a062400b80350156484c19f8e032a82105c79840ed865a08bca12830d06f60c0c197824904d2099c1048d47063e546c0bf918681d7190c36982eb129a4a8c4388fa9065a04b407581968147148405140eb88f640ac2bb954081670f442f789270ca208f426b929f0166016a057c0af267503965af949b169903561078b048193163c8c390890bb9026628285bc812b04b45d840839682012c1288cb28083031494c4009808232645b5800906ba25ac02f8c2080130024667800b008232648048cb70abe2bbc0dc81ff02621c4c0dd81932445017e19680d5018d01060208aef16d600240058c6306de574c67b90310fae017c80580c9196e157c42b870e80bf2dac631804115de574c67b82eb0012333c7c28d6480832bbc004800b070a33ac7c48041199e166c9a986d7092a42446108895112e1f0440e8865084e318c1bd836f00be37341878d170e2a09dcab98852806700cc0b4400995de002464c856d18c6020c020805e810700246318c992ba6025404c405f999e0dbc67593530b02017c610400991e20024675808318c500260dc81ff001215b4a7a400986ba1c440728a47230600c42538431291a0022072c7270d41020e5e680830aca2f34867935301ca402481640e598421b642d38371223a) (ReplayFast.packedGroup 6 0x6c32980250e2600342828563005e002c093823f047209bc2bb8099270a079432d89e5025206740dd402f8dde21ec41b8873103a2014012801f0e26003485d857d0926046c0214025a13600340108017004a00bc00d800d002e23c498a8c951e6e325a012c87d0fae006c0068041262a0094010801719e654dc62f40258036003498a88711f52008400b803125be3ba40128c1e8063008400b8c610c8a00c2020c00d0042005c017cce700323ba49a98c14803f005c006801b0ca60084362916d02ca3f7c06280bf008201640318ce71446006464786cd00ce3ba41b78873182a21449698313003e1bf42bb8a7b08320ff4209802f10d1018e0318067801a006c0b2865322da005c37393bb2ad61bba031c00d0036194c7ef800b0afa224202cc01b001a01643298fdf26e2002a02cc041001a006c0b2865322da031401080170d8a33a400c8c8f23b202c2020c1b9001900fe3298fdf0ada460452a803b8dea0362018c2eb0169006e01f8031004a008400b803b00822f7400d8c1f06e221f43eb89ff17da22042ad912a808300ec01f8031001a005c373804119e6317c32791cb06e2339ca4d8093201e55ac06291b8808300fc018800d0042005c9dd8ee910fa1f5ca678073186100ee01d803f80620094010801716fe2f2201dc0250d9a0084375887d0fae21c47d480170062003432382e5129a11ec9df8a3b18be30741b8901d13fe00ec2bb8c951f66010201dc6cd0dd621c47d4901d0062003400b80a3201e278453d4031801a355c02c803b001a00c406d898f213621e439f817d045e00940318bad007e2eaa031c02106e22f5c620808b187d016601d8059001a00c44c783710032036c0be8a13124e4dc4016c02d0015016601d800d0062036c012802100b22f841ca8b8e80b30034018898f213621e439f8385007e2f0c49c8505013d00fe32e8063004a00842a18b7c80770034018898f018a003401880db004a008401d805926bd00ee10a935e8063003401d8571004a025c0be85ef0ca2249c3738085047a02cc38b91b30176032c04e803f111e00c46a0814b21a6056c2eb81730ba500fe191850c80771b9c012800d012e426c439872b0ca23f7c0058d57018a4dc401280210d8a287c4288059042900b6218929f09ad00969a9800c8037005c9dd8c1c801b00b4006801b0ca217bc1078025047a096c01d803f10ce426c43e87d70042019c0168927010a009411e803b238a083c00d802101224d7a033cb9f02ea27fc53b90b0807f0d44a9f872923660dd45e0403b801a006c01686510bde096c4938025047a083c01d953f236602ec06794e9007d00ee01d8025005a08f40428927213621cc362806700d62142033c01b005a083c01d8067213621e439f80211d9e19749df80b50a8603245cc4067a0ba3e8c9af403b803600b410786450c9a2a12016c01b002e01fc79b8aea80370034327801b005a08140cc402d801a0d4c00d802d090e00943278725144e08e400683130156019c49991b120520d14243864f0a5a049401d89b1053e34da01dc15503f100b6012801b001a0c4c055820f0c9e426c439881d002e2b8c016800b06a6264ca848901024a15d453d859b0a6e3dac46984270a3238fa016c00d06a6006c0068313005a16d49378ee4805b006c0069029004a08e418980ab041e193c01080170dce00ec01680310bea506c253843111160cd40c3827d053e02041a39027272e1562040c161060100ee0069029004a08e418980ab041e005c01d8305020e234c01a403b801a24cc302401b8036020401d8025014e0032040c01b0c9e0094006842b236e156c04080a7924e025611e805b12210206012800d213621cc00b86c51f963b1c428865b2a1220547f480d480b700c40a68afc8037193c012800d004e2bf439e848900b61af435b85f72236006c488406782e20c140ef909e80c7150c00c405985ea3ba40ba400d8d9a02540be820f001a01649dd88711f52018c0428081047a17bc4938035106a19446a090090016029c01093bb0172019c57393bf14fd02e656493bf14f10206007800c80b3003404a817d124e02e404a820f042a0164006817d045e08f404289270d9a008454b8af101020b944a6847d014e2b9202cc095041e2a0a006c095041e1b3402c8ecf01ae00349ea8b9c801b037c04a820f00b205f411786cd01ca2ae42f786510042085400640e597de03d461140df812a083c04b40d780b20254107802115060b8c55c4059812a05f411791590bde249c01093bb10f221f43cc87d700b2035c128827101be03949df94cf1575039604a820f00b2249c0be91590042035c12885ef277608bc43c879904e229dc06fc17d01be0004191820f229e053430f82af01fe381c8a090bf059d035e02c8021012a083c366904d01ae009c54992990c9a29ca06bc0d7277e0b8c5f840d797020bac5ba4059804202540be822f041e42d49ad80d7004201649df8a9881af0254107802102fa08bc9ad904d216a1b340138a932532193402c40d5802e2b42057c017114502ae20c823f0049024635691f71e723df203fc01715d901ce0dc942103fe536438986c10d76362c88d402180e600841078d571b8e01fc2d38d5721d6083c9af893705e235d2039c02100fe169c00b8073201200ec03e80e480e7005c4848180804301fc2d38017018a)))) (q (q (ReplayFast.packedGroup 6 0x14403c8655004e249c30f80c51e3e22ac0a68195020e064c0a786c924ea4a0400c4079811a025c0098009021e40b4004808d00a21b6409580130ace21443dc809f079601e204fc0d52906031a028c0510d9240b407880da80a3023404b812b0026027c004810f0ace0142087c0a3005205bc39d80c4813f04ac01380c500a301449a9808280a3023442887cf013e004c4ff816480270234018801f007e1b241b980130ace1f2405d809700b207440f2805126a600ba028c37310a222549c8911d1b9a196c0c98277032a01448da408d811a04bc08a89370c9a02cc06dc5ef01b64ebc087814d0186041a087c5ef027a4ebca60914f1e0611cc49d410782a2065207ec6e302c20c4c11f821302520544847408d831e023201dc16101fa05b40b5803a81fb05a4015800b02f605dc01d408d8c8a19043858143025a065c0878107028e0dec03586d90bde042c12080fd011a11a420882771b9a1d143e187bb032227620a3c1470259065e25a812c8323099c1358d34831f19240c5cf57001106262c38092829f3b8c01b414784820fa209fc35d000504ee39383a480fb008c068850f203601f409d9009026504ee068850f2036040c00480c70bd201f408a89b709320f24aaa411f8aba15f41b7811f21861aac0a7410f8c8a02fa083c6450109030e04b81690e26192400489270bde030c0978241157e0bcc08340c3a0be187c3f68f11018624eca60409782d215c42b9810f012e051c0c4813f02761b24351801f01461c7488389fe831300a406486c9084a05969a980ae828f025c087857301021b2409d413f812e043c2b9813f02761b243518017003e1c7488390308277156c09d907e822f00dc09d8884812f043c2b881690ae6156c2be80c9006e1b2408b870f0fae029c9ec90310132025c09fd05f0269045e324864d0c8a002404c905f012d043e0958117021e04d60298008821f01fc087411782560dbc07680530012043e120827a820f09fc85540f78afa162c2c480f70192074485882dd05d2045a029c0c7021e031c2ad8137026a192402983cb239d014e05d80530ade006a029c1370ab6062402986490d8e1b544ee907f013201f40834135826e059400d8a95018d043e2ad81690ae215cc087801901021b542be84a3237a20ea087c649021e032409f836f239d043e36a86490d8e2774862836f112a043c014409fa6a601ea037c4b52012002403780870e52027c077c163028d027e06385e90316027c0639539002d027e2498134810f23c405d406f825a031c00485e900de042c0c78087087a402400f4087907620f47d4885b26fa19cc1c580ba80df0024063806f010e08cc32e809e80df18940968009018e01bc36a80ef032219e403d4191818e17a4394943310922134425883d113221741c9843d0ce61c643af80a281df17a404f806b118a4d02037c06f06a20dd47b7846d225e178a043c0c7001204b45ef883b0f6e189432d865d01de021c03594830109021ea9d806f08561d741a8824726423b1c1ba8377029217dc31f8715090611bcab48515010d063e32e810a8317046ca9f852d119a01bc1ae91f503be4292006c00d02ca13020c4c5330ae9061e29985a0830b14cc7d6400b8aa6002a0c0c555001505fe2ab800a82fb1564005417b885e002a0bbc19b001505d6218800a82e31534005416d8b2e002a0b5c599001505a62b6800a82cb15ac00541638ad2002a0b0c4a10015030e061818482bb158c6b3415b85f6385a002c56300090566a608a1282771b54063411fa0c614e2081c13b023e389c08141558c92002205ec2fd0e4e02f40aa827d02b2056c0ea91a482b702f40aa827d02b207dc1d34159a55624ba0aac2fd017a1c9c32b81b91a9d02f644092ab05fa1c9c32b848b0d3a02f40ae4151833a002a0a7c8950e39017e18786d906de2144441907f23e207443dc90830b161624071832f042e3e72001c00300bd002600180088297000c0c540f9800603e2063c003018d050e0018d548283000c2e6413f800648b209dc00324a104de001921e8267000c8e3412f800648c2096c00310ad04ae0019198824f000c8bd4121800643f208fc0031619045600190ce820f000c9f2410380064f8a07fc00311c103de0018a2e81eb000c51a40f38006283a078c00313dd03be0018a5881db000c4e740eb80061422072c0031945037e0018c0881b3000c62540d78006332a06ac003186903260018c92817f000c64e40bb800629c205cc00315d102d60018af48167000c54340af80062fca055c00317f9029e0018b648147000c5d7409f80062f4a04cc003178d025e0018cf08123000c60d408b80062e42042c00318d1020e0018be28103000c621407f8006269a03dc003170501ae0018c2680cf000c55e406380062ab202cc0031651010e0018bb48083000c5a9403f80062c22018c003167100be0018b18804b000c56b402180062a6a00fc003168d006e0018aca802f000c65e400d8936002a001c01b041e003400d86530042005c373801f0e2600942d39353026203bc8b780310e560deca4d80410a0a00bc8df8fab001615dc32d8e4704de08fc03d803f0956000c6238383015d0106006801b003e1c4c098916f1eb24d4c0108017253630f2018c00d0036007c389813122de3d649a9801706ba00c40418bf88063007c84d887b106e) (ReplayFast.packedGroup 6 0x480cab48e29020204748258f430eda4bba009c00302623834264851f1e9212c409181d901d5004600180cf0196030400381870022003c7a5804b000a1b7c93b851f0e26005402580cb001e033c00381871e96003400889731d2e000c00380050a3e3d242d88ae4800b001412881888023000c00890050dbe032c0678007030e030493b851f0e260dec7a58013002b04c4a4a8c6501421afc18b84f1030a06fc1f687388027000c28f8f4924ee1c7c003900512e63a5c2d88a5d18322fac9718c168023032c0678007030e00747a5800f86f6003610c80028013217c00140078006294400384170822003c28186bb18ca3d047a39145087e3742003c003001e00340568009000e140c99e86b70022000404482a92ac2539a008c003015a294431080110026140c35d8c6501a222fc6b8801b24fe0052009c0030a0622fcab486b90a5e034400480070e42058c088801315fa1a1c1ec805722ea002c2e7946a8027000c39080ee8023000c52886210a061aec63286b90a5e034400488bf0e42004400c8111234e007c009817f0056480c2e782250319004e00d8012803f235c001401b8abe298a009cd71002500660018011015a29443108503117e49fc00181630ab603446b8801591ae004e9ce804e8023000c007800d015a00240038503267a1aec29788bf0e4200047a280891c060aa49b58717064e45d42e2949102c5003e006800906f5003610e800280133e9c0014007800e000a002c5870afa2d2a001c00300460014008800f000b055400680090d8e0014001807d0026040c09b939d0049004e10880028023081c001400d800604e4293800c801f02cc0028067022a040c00486c727b202ea002d0090007001400780030cda004c1a880c70cba0044364814b1a263444051960922920b9468540118006031c32e86d5001e00540938011011a4a0a009c0c70006197400980030022003c36a801926b201ec05583710d92327a00cc0130022003c046803f003e0dc404d40178196405a00ac005001e0d7403994d903fe04c40dc8245028a027489d80610741004e0408003000a003c031805900fe022c0098015131e056400c8427005a4ddc1d18820802b003c03980048027536400240118206001447880c4801f001400784b50011003e00780050022021c0534011801e007c1e5800308fa28e4063400f801e0014a9d8241001208bc0019543018d003e00280030cda031c037800f001204fc0018091034a02aa007c4b50009000e00b808d0026006c00780110656046c001801f014e28a40ae80408007001405e953b091e0c9478f8009061a003ca29808d018e000c05580df00f605045444011802e004c00d8005017a0044247805b002a08f412288ba802b005c009801b001e031400280bd011a40b400a803f014e010455b837100b1005600b80130036001400880bd002a000c03d4015800a1c9c00890350002002400780c701f2000c9a08a8f01bd0046007801126a60a02008c00f000a54fc08d80c5017a005401b8099014e035c00884910012008425b4015801e031400280bd011a005405180e5002240b455b83710101008640488412682031a00ac0052a7e046c117800f018a02f4046815d0086004400480d906e20f2c2574011800a02f4007953f0236025404680f101ea27540ae80f2801f0014007851d0042187c00880152b690086002851d017a080c247802123ca426445b83ed00d2055c0af813a8043001405e8073024e0024062808d045e031c2f48fda8037005c00280bd0782001400b80bd004e54ec57e842b264254fc800822100e1005e05a801326a6042c001806a80270d74002c005002e004c05a4017802e004c081808d0d92019c05d80b100c5005e00d8013a6a600140098083010a005c02c4013800a004c05f80af0062005e9ac80c680270014046801300d602ac01786c90ace02c2009c013018a0014098914d032652fc3e087cf0ace005ca9b801e80270dec00280c3011a004c098808d00424344816402186de4a049f59072802704841818398800b004c03180050026016403f80811eae002432b808d2ba6006401083cb26a6020c03b80d902c204c4019803b006a054c0a88118807702340028f570026020400483cb26a6020c02c830d018e4b240749480806b106401a80c7014a196c0ba8e3e8043574c00c8f5700120f2c06392c920ea4312009c02126a6004c0028f57205a00240468103026e21443e7889500ce530c0f2939d004a00ec05c90c5018d00ee0299456804300147ab8013007640b404682850042040c03380ff00bd00ee00280131eae40b400495d300760144014403b818a023404b836f20e621443e7803b014e03dc08b403b83ca04c40dd8193023d004e0028f57205a023400980c5007600a40e8836f00360794441809721064d4c0988517015500ee002803b1eae04d201dc005031602341e5803b06de480442092c9018d00ee1e580050cae1c5c009808d01da032402880c725922a5442181371016223402480fd0075014601883cb011a02bc91e80c680271c940b192d0800b01440338005205a014409981030026023442887cf00f202ca002c05100360144009808d01aa009c08181330d9221443dc809f0c3e02bc064800506a6005402440d582661b24059810310a21f3c03cc9ff00c5014604680970256)) (q (ReplayFast.packedGroup 5 0x145b0809301a214c48088b42800b000c00582630002001c00284c9200a49dca1b8ffb0e26004480a8013240e3d3c69e82c507de0fdc1fe84eb030e23b47a08f471c52034c22c924d1cca05c47464013819a070c0ee81e103ae380c3358e651c523a5c78e8f4f1a7a041407182bd07fa042422c8f468023000c002900506f6000c00280110a3650dc054807d0016098c00080071e9234f47a583f707fa3d047a385af006e0f2c02a401180063fec28d90050dbe1324005826300020194ab0866b08da03348ed83ef08e63d1c7a48f451e963c749c184f10b5e039c15e818302c20f8c0c28e64800b000c0058013002e011c9e480050cd6476c23c847703f500160018017008e004c00582630002001c0089569000a037423a85a329123d3c7a2911103863a5c162845f1e8200f47a684051aa100160018013002e0044ab480470016001490193131cca3d147a5853502fa060435c906a800b004c00b8011002a00147a48e29099a3d2a002c0030016098c00082c52ad2011c00391db07020fc488881c303b607541df817d00ba00147b58f5d1d36101422f803d05a50016002801c802b38c47b684cd1ed1004600180470016098c00080071a7a4c4c06e80108027000c00a85310006002c0038047279219ac009846d23b611e400f40158006002c0038019002e011c9e4801b2626004c00a8f4b1e9216bc7a683fd1e8d006600180190a62006e001800b04c600040038047279203740098d3d08ea3d34a4483fd133500660018007002a55a400b93c90026006400d8f651ed616e41fe8f60803716c42d98f6707fa3d7a00cc003008e002c00c8f4f221e3a7a00cc0032792011c00582630002006420283fd1f06006c00fcf4b1d163d2200dc003008e002c8b083810612070c0ea8e8f1c320434696401980163d348878e9c802f14c400140158006002c1318001000e052494e8623002634f429880030002011c03685b10702075474c86131d3d002e001800b04320dea008c00100da4a742668e2a8017000c0068007001625cc74b8011015a14c47a480150dbe058498f8001002e35ac4cd4017800e2b9200ac0110196001c00b8f4b0b62004c26684cb1c523d0c90181132ad205f2009c093180233249ac8b4a8017000c00880c1000e04c4a4a8c6502d21b0435d86bf062e002c7a58017286e147c009840508223b9c03483c702ce4b040dd40138006001c00b92770e3e147c26481311c1a52540608d51031a00e42758f43002635ac7a34013800611ec22a80e1009a01d4460874707561f741f0400b8006319435f86bb0d8200440b494950aee00ac00580b71e8204c470680450026) (q (ReplayFast.packedGroup 3 0x34a4a8a6d04124cb42a44007815a000a000c003015a000c0028015012600440058001001a03442988f49002613fc78e802905d632e2000c003000a0054008800b04c600040328007182e092c1268219000e33b464882eb1e3a3c84ab08e031b960c246b78303053e3d1c7a785a301a63a5c1428f1308b233ec7a540158006004400582630002343c002800700fa40140548ffb018a005402a8c9119da190c0bc401580063fec28d9437200a004c0448417080a266c0b3817300d2404a009cf211ade266a008c0031a1e00140038b1516c2004480280a90a363fec59a8b671e92042c321815b06de2c92008c003000e) (ReplayFast.packedGroup 1 0xc1b080030002002407d83130dc20b5c4a08711282e023c02b81250342096c1a6834903be43940008009237634da000c00f000a002c1318001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33563 : (runProg 6 (evenMask 217) (s33563,get4 s33563 0) p33563).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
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
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h31 h38 h52 h63 h64 h76 h84 h90 h93 h94 h100 h102 h115 h117 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33563 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3696,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u76 Z797 76),(R Z4603 u115 115),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u100 Z1852 100),Z5474,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R Z2586 u52 52),(R Z7097 u28 28),(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3868,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1062 117),(R Z4931 u14 14),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2055 u36 36),Z5622,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2911,Z7396,Z2911,Z2911⟩⟩,⟨⟨(R u1 Z389 1),(R Z4164 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1229 u84 84),(R Z5066 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2245,Z6273,Z2245,Z2245⟩,⟨(R Z3120 u122 122),(R Z7598 u31 31),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4383 u93 93),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1604 u127 127),Z5219,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u63 Z2407 63),Z6898,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3469,(R Z7832 u52 52),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3738,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z847 65),Z4651,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1868 100),Z5497,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u100 Z2706 100),(R Z7218 u31 31),(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R Z298 u102 102),(R Z3955 u115 115),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1105,(R (R Z4970 u14 14) u93 93),Z1105,Z1105⟩,⟨(R u121 Z2121 121),(R Z5756 u115 115),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2930,(R Z7454 u31 31),Z2930,Z2930⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4203,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R u90 Z1322 90),(R (R Z5108 u84 84) u93 93),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u100 Z2279 100),(R Z6739 u31 31),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u126 Z3302 126),(R Z7692 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4412 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1653 u94 94),Z5245,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2451 u127 127),(R Z6930 u52 52),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3780,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 Z908 90),Z4684,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u38 Z1939 38),(R Z5548 u93 93),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2772,Z7289,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z325 71),(R Z4086 u14 14),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),(R Z5013 u14 14),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2185 u122 122),(R Z5791 u115 115),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u121 Z2963 121),(R Z7510 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u90 Z486 90),Z4245,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1384,(R Z5151 u84 84),Z1384,Z1384⟩,⟨Z2323,(R Z6816 u52 52),Z2323,Z2323⟩,⟨Z3337,(R (R Z7733 u28 28) u31 31),Z3337,Z3337⟩⟩,⟨⟨(R Z704 u94 94),Z4447,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1701 65),Z5292,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2481,Z6975,Z2481,Z2481⟩,Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3830,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z967 u84 84) u115 115),(R (R Z4908 u14 14) u84 84),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R u7 Z1995 7),(R Z5574 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 Z2833 63),Z7348,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4113 u14 14),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1191,(R Z5034 u14 14),Z1191,Z1191⟩,⟨Z2223,(R Z5829 u115 115),Z2223,Z2223⟩,⟨(R u121 Z3048 121),Z7581,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z574 76),Z4342,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R (R Z5173 u84 84) u115 115),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u62 (R u38 Z2356 38) 62),(R (R Z6854 u31 31) u52 52),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3390,(R Z7760 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z749 71),(R Z4570 u115 115),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1787 u36 36),(R Z5428 u93 93),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2504,(R Z7006 u31 31),Z2504,Z2504⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3712,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u76 Z802 76),Z4612,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u100 Z1856 100),Z5479,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2605,Z7121,Z2605,Z2605⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3876,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,(R (R Z4952 u14 14) u93 93),Z1079,Z1079⟩,⟨(R u100 Z2074 100),(R Z5627 u115 115),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2916,Z7418,Z2916,Z2916⟩⟩,⟨⟨(R u65 Z418 65),(R Z4168 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1233 u84 84),(R Z5071 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z6441 u52 52),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u62 Z3191 62),Z7626,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4388 u93 93),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z5228 u93 93),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R u63 Z2415 63),Z6906,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3475,(R Z7846 u52 52),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3752,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z854 65),(R Z4656 u115 115),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u38 Z1873 38),(R Z5511 u93 93),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u117 Z2748 117),(R (R Z7248 u28 28) u31 31),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4056 u14 14),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1115,(R (R (R Z4974 u14 14) u93 93) u115 115),Z1115,Z1115⟩,⟨(R u121 Z2128 121),Z5766,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2939 57),(R Z7458 u31 31),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u90 Z472 90),Z4219,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R Z5113 u84 84) u93 93),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u76 Z2284 76),(R Z6769 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3306 126),(R Z7696 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z651 u93 93),Z4430,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1658 u94 94),Z5271,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2455,Z6945,Z2455,Z2455⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3786,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z917,(R Z4698 u115 115),Z917,Z917⟩,⟨(R u38 Z1945 38),(R (R Z5554 u93 93) u115 115),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z7302,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4092 u14 14),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),(R Z5018 u14 14),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2189,Z5799,Z2189,Z2189⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7520 u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4314 u93 93),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1389,(R Z5157 u84 84),Z1389,Z1389⟩,⟨Z2332,Z6832,Z2332,Z2332⟩,⟨Z3352,(R (R Z7737 u28 28) u31 31),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z714 7),Z4459,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1712,(R Z5298 u115 115),Z1712,Z1712⟩,⟨Z2486,Z6981,Z2486,Z2486⟩,Z3596⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3839,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z973,(R (R Z4914 u14 14) u84 84),Z973,Z973⟩,⟨(R u71 Z2010 71),(R Z5584 u93 93),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u117 Z2855 117),(R Z7356 u28 28),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4122 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1199,(R Z5040 u14 14),Z1199,Z1199⟩,⟨Z2232,Z5840,Z2232,Z2232⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7586 u52 52),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z578 76),Z4348,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5180 u84 84),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u126 Z2377 126),Z6886,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3420,(R Z7765 u28 28),Z3420,Z3420⟩⟩,⟨⟨Z778,Z4580,Z778,Z778⟩,⟨Z1791,Z5435,Z1791,Z1791⟩,⟨(R u57 Z2509 57),Z7026,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3722,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z811,Z4623,Z811,Z811⟩,⟨(R u100 Z1860 100),Z5485,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2612 u122 122),Z7158,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨Z247,Z3880,Z247,Z247⟩,⟨Z1090,(R Z4958 u14 14),Z1090,Z1090⟩,⟨(R u57 Z2086 57),(R Z5633 u115 115),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2922,Z7437,Z2922,Z2922⟩⟩,⟨⟨(R u65 Z427 65),(R Z4182 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1250 57),(R Z5095 u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2271,(R (R Z6561 u28 28) u52 52),Z2271,Z2271⟩,⟨(R u126 Z3201 126),(R Z7641 u52 52),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z598 76),(R Z4396 u93 93),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1637,(R Z5233 u93 93),Z1637,Z1637⟩,⟨Z2429,Z6919,Z2429,Z2429⟩,⟨Z3503,(R Z7852 u52 52),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3757,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z868,Z4666,Z868,Z868⟩,⟨(R u117 Z1914 117),(R Z5515 u93 93),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2758 117),(R Z7256 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4066 u14 14) u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1124 u94 94),(R Z4982 u14 14),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2151,Z5772,Z2151,Z2151⟩,⟨(R u57 Z2946 57),(R Z7484 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4227,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5120 u84 84),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u100 (R u76 Z2288 76) 100),(R Z6791 u52 52),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨Z3321,(R (R Z7703 u31 31) u52 52),Z3321,Z3321⟩⟩,⟨⟨Z683,Z4434,Z683,Z683⟩,⟨(R u1 Z1672 1),Z5279,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2461,(R Z6961 u28 28),Z2461,Z2461⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3818,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z926,(R Z4703 u115 115),Z926,Z926⟩,⟨Z1977,(R (R Z5561 u93 93) u115 115),Z1977,Z1977⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7333 u28 28),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4099 u14 14),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1169 71),(R Z5023 u14 14),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2204,(R Z5808 u115 115),Z2204,Z2204⟩,⟨(R u57 Z3021 57),(R (R Z7529 u28 28) u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z520 76),Z4319,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u90 Z1421 90),(R Z5162 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2342 u125 125),(R (R Z6839 u28 28) u31 31),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3359,(R Z7742 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z733 71),Z4554,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1741 100),(R Z5305 u115 115),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2490,(R (R Z6992 u28 28) u31 31),Z2490,Z2490⟩,Z3616⟩⟩,⟨⟨⟨Z141,Z3858,Z141,Z141⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z4919 u14 14) u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u71 Z2018 71),Z5611,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2888,(R Z7364 u31 31),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4136 u84 84) u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1203,(R (R Z5048 u14 14) u115 115),Z1203,Z1203⟩,⟨Z2236,Z5850,Z2236,Z2236⟩,⟨Z3103,(R Z7590 u28 28),Z3103,Z3103⟩⟩,⟨⟨(R u76 Z582 76),Z4360,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u62 Z1509 62),(R Z5190 u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2390 126),Z6890,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3427,(R Z7778 u31 31),Z3427,Z3427⟩⟩,⟨⟨(R Z783 u12 12),Z4590,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1817 u115 115),Z5440,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u121 Z2541 121),Z7035,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3732,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z828 1),Z4639,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1864 100),Z5491,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R Z2637 u52 52),(R Z7192 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z294,Z3884,Z294,Z294⟩,⟨Z1100,(R Z4963 u14 14),Z1100,Z1100⟩,⟨(R u121 Z2112 121),Z5641,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2926,(R Z7446 u28 28),Z2926,Z2926⟩⟩,⟨⟨Z436,Z4196,Z436,Z436⟩,⟨(R u121 Z1276 121),(R Z5100 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2275 76),Z6713,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7656 u31 31),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z623 u14 14),(R (R Z4403 u93 93) u115 115),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1649,Z5240,Z1649,Z1649⟩,⟨Z2440,Z6925,Z2440,Z2440⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u90 Z895 90),(R Z4675 u115 115),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u38 Z1931 38),(R Z5543 u93 93),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7262 u31 31),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4071 u14 14),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1129,(R (R Z4986 u14 14) u115 115),Z1129,Z1129⟩,⟨Z2161,(R Z5780 u115 115),Z2161,Z2161⟩,⟨(R u121 Z2956 121),Z7490,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z4233 u115 115),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1375,(R Z5125 u84 84),Z1375,Z1375⟩,⟨(R Z2318 u61 61),(R Z6804 u52 52),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3326,Z7717,Z3326,Z3326⟩⟩,⟨⟨(R Z699 u94 94),Z4439,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1694 65),Z5286,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2472,(R Z6969 u52 52),Z2472,Z2472⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3826,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z943,Z4724,Z943,Z943⟩,⟨(R u7 Z1987 7),(R (R Z5567 u93 93) u115 115),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2816 126),Z7339,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4104 u14 14) u115 115),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),(R Z5029 u14 14),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2217,Z5821,Z2217,Z2217⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7537 u31 31) u52 52),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u76 Z529 76),Z4335,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1427,(R (R Z5167 u84 84) u115 115),Z1427,Z1427⟩,⟨(R Z2347 u125 125),(R Z6845 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3384,(R Z7751 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z742 71),Z4562,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1754 100),(R Z5423 u93 93),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2500,(R Z7002 u31 31),Z2500,Z2500⟩,Z3620⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3862,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R Z1046 u53 53),(R Z4927 u14 14),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u71 Z2023 71),Z5617,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2905,Z7384,Z2905,Z2905⟩⟩,⟨⟨(R u71 Z369 71),(R Z4154 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1212,(R Z5060 u84 84),Z1212,Z1212⟩,⟨Z2240,(R Z5866 u115 115),Z2240,Z2240⟩,⟨Z3115,(R Z7594 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u76 Z586 76),(R Z4370 u93 93),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1600 u93 93),Z5213,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2402,Z6894,Z2402,Z2402⟩,⟨Z3443,(R Z7788 u31 31),Z3443,Z3443⟩⟩,⟨⟨(R u76 Z791 76),Z4596,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u100 Z1848 100),Z5467,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2560,Z7056,Z2560,Z2560⟩,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3707,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z798,(R Z4604 u115 115),Z798,Z798⟩,⟨(R u100 Z1853 100),Z5475,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2596,(R Z7098 u31 31),Z2596,Z2596⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3873,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1070 u93 93),(R (R Z4932 u14 14) u115 115),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u100 Z2061 100),Z5623,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2912,(R Z7402 u31 31),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z392 1),(R Z4165 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1230 u84 84),(R Z5067 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2248,Z6281,Z2248,Z2248⟩,⟨(R Z3121 u122 122),(R Z7600 u31 31),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4384 u93 93),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5220,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u63 Z2409 63),(R Z6899 u52 52),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3470,Z7834,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3739,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z849 65),Z4652,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1869 100),(R Z5500 u115 115),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u100 Z2709 100),(R Z7239 u31 31),(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4050 u14 14) u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1108,(R (R Z4971 u14 14) u93 93),Z1108,Z1108⟩,⟨(R u121 Z2123 121),Z5759,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2933 57),(R Z7455 u31 31),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R (R (R Z466 u12 12) u14 14) u26 26),Z4214,(R (R (R Z466 u12 12) u14 14) u26 26),(R (R (R Z466 u12 12) u14 14) u26 26)⟩,⟨(R u90 Z1328 90),(R (R Z5109 u84 84) u93 93),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u76 Z2281 76),(R Z6754 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 Z3303 126),(R Z7693 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z647,(R Z4414 u93 93),Z647,Z647⟩,⟨(R Z1654 u94 94),Z5268,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2452 u127 127),Z6931,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3782,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z909,Z4686,Z909,Z909⟩,⟨(R u38 Z1940 38),(R Z5549 u93 93),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u62 Z2783 62),(R Z7292 u52 52),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4087 u14 14),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1145 7),(R Z5014 u14 14),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2186 u122 122),Z5794,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7512 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z493,Z4246,Z493,Z493⟩,⟨Z1386,(R (R Z5152 u84 84) u115 115),Z1386,Z1386⟩,⟨Z2325,(R Z6820 u31 31),Z2325,Z2325⟩,⟨Z3339,(R (R Z7734 u28 28) u31 31),Z3339,Z3339⟩⟩,⟨⟨Z705,(R Z4450 u115 115),Z705,Z705⟩,⟨(R u65 Z1703 65),(R Z5293 u115 115),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2482,Z6976,Z2482,Z2482⟩,Z3593⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3831,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z968 u84 84) u115 115),(R (R Z4911 u14 14) u84 84),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨(R u7 Z1996 7),(R Z5575 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 Z2834 63),Z7350,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4114 u14 14),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1193,(R Z5036 u14 14),Z1193,Z1193⟩,⟨Z2224,(R Z5830 u115 115),Z2224,Z2224⟩,⟨(R u121 Z3060 121),Z7583,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z575 76),Z4343,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u76 Z1439 76),(R Z5175 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 Z2360 62),(R Z6855 u31 31),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3412,(R (R Z7761 u28 28) u52 52),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z751 71),(R Z4571 u115 115),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1788 u36 36),(R Z5429 u93 93),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2505,Z7016,Z2505,Z2505⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3713,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z803 76),Z4614,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u100 Z1857 100),Z5481,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R Z2607 u122 122),Z7124,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3877,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,(R Z4953 u14 14),Z1082,Z1082⟩,⟨(R u100 Z2075 100),Z5629,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2917,(R Z7421 u52 52),Z2917,Z2917⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4172 u84 84) u115 115),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1234 u84 84),(R (R Z5088 u84 84) u93 93),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z6493 u28 28),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u62 Z3192 62),(R Z7630 u52 52),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4391 u93 93),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),(R Z5229 u93 93),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R u63 Z2417 63),(R Z6907 u28 28),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3489,(R Z7848 u52 52),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3753,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z856 65),Z4662,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1897 u53 53),(R Z5512 u93 93),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2751 117),(R Z7250 u28 28),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u7 Z307 7),(R Z4062 u14 14),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨Z1118,(R (R Z4976 u14 14) u93 93),Z1118,Z1118⟩,⟨Z2131,Z5768,Z2131,Z2131⟩,⟨(R u57 Z2940 57),(R Z7460 u31 31),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z473,Z4223,Z473,Z473⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5117 u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u100 Z2285 100),Z6773,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R Z3315 u127 127),(R Z7699 u31 31),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z679,Z4431,Z679,Z679⟩,⟨Z1659,(R Z5272 u115 115),Z1659,Z1659⟩,⟨Z2456,(R Z6950 u31 31),Z2456,Z2456⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3787,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z919,(R Z4699 u115 115),Z919,Z919⟩,⟨(R u38 Z1948 38),(R Z5557 u93 93),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u62 Z2790 62),(R Z7322 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4095 u14 14),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),(R Z5019 u14 14),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2194,Z5800,Z2194,Z2194⟩,⟨Z3018,(R (R Z7522 u28 28) u31 31),Z3018,Z3018⟩⟩,⟨⟨(R Z515 u12 12),(R Z4315 u93 93),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1390,(R Z5158 u84 84),Z1390,Z1390⟩,⟨Z2334,Z6835,Z2334,Z2334⟩,⟨Z3353,(R (R Z7738 u28 28) u31 31),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z716 7),Z4462,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u38 Z1729 38),Z5300,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2487,(R Z6982 u28 28),Z2487,Z2487⟩,Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3840,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z976,(R (R Z4915 u14 14) u84 84),Z976,Z976⟩,⟨(R u71 Z2012 71),Z5608,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2876 u115 115) u127 127),(R Z7357 u28 28),(R (R Z2876 u115 115) u127 127),(R (R Z2876 u115 115) u127 127)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4132 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1200,(R (R Z5042 u14 14) u115 115),Z1200,Z1200⟩,⟨Z2233,Z5841,Z2233,Z2233⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7587,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4352 u115 115),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1472 u61 61),(R Z5181 u84 84),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u126 Z2380 126),Z6887,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3422,(R (R Z7766 u28 28) u52 52),Z3422,Z3422⟩⟩,⟨⟨(R (R Z779 u12 12) u14 14),Z4582,(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨(R u100 Z1792 100),Z5436,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u57 Z2515 57),Z7030,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3725,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z814 1),Z4624,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1861 100),Z5486,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2632,(R Z7178 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R Z268 u14 14),Z3881,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1097,(R Z4959 u14 14),Z1097,Z1097⟩,⟨(R u57 Z2089 57),Z5636,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2923,Z7441,Z2923,Z2923⟩⟩,⟨⟨(R u65 Z428 65),(R Z4183 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5096 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u76 Z2272 76),(R Z6565 u28 28),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u126 Z3202 126),(R (R Z7643 u28 28) u31 31),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z599,(R Z4398 u93 93),Z599,Z599⟩,⟨Z1638,Z5237,Z1638,Z1638⟩,⟨Z2431,Z6920,Z2431,Z2431⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3759,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z877,Z4667,Z877,Z877⟩,⟨(R Z1919 u102 102),(R (R Z5516 u93 93) u115 115),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u117 Z2761 117),(R Z7258 u31 31),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4067 u14 14) u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1126 u94 94),(R Z4983 u14 14),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2154,(R Z5774 u115 115),Z2154,Z2154⟩,⟨(R u57 Z2947 57),Z7485,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z479 76),Z4228,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1368,(R Z5121 u84 84),Z1368,Z1368⟩,⟨Z2295,(R Z6796 u28 28),Z2295,Z2295⟩,⟨Z3322,(R Z7704 u31 31),Z3322,Z3322⟩⟩,⟨⟨Z687,Z4435,Z687,Z687⟩,⟨(R u1 Z1675 1),(R Z5280 u115 115),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2463,Z6963,Z2463,Z2463⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z935,(R Z4704 u115 115),Z935,Z935⟩,⟨(R u7 Z1981 7),(R Z5563 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7334 u31 31),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z334,(R Z4100 u14 14),Z334,Z334⟩,⟨(R u71 Z1171 71),(R (R Z5024 u14 14) u115 115),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2207,(R Z5809 u115 115),Z2207,Z2207⟩,⟨(R u57 Z3022 57),(R Z7531 u31 31),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z523 76),Z4330,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5163 u84 84),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R Z2344 u125 125),(R Z6841 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3373,(R Z7745 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z736 71),Z4555,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1746,Z5310,Z1746,Z1746⟩,⟨Z2495,(R Z6995 u28 28),Z2495,Z2495⟩,Z3617⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3859,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z4922 u14 14),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u71 Z2019 71),(R Z5612 u115 115),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z7365 u31 31),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4138 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1205,(R (R Z5049 u14 14) u115 115),Z1205,Z1205⟩,⟨Z2237,(R Z5854 u115 115),Z2237,Z2237⟩,⟨Z3104,(R Z7591 u28 28),Z3104,Z3104⟩⟩,⟨⟨(R u76 Z583 76),Z4362,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u62 Z1515 62),(R Z5208 u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2393 126),(R Z6891 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3428,(R Z7779 u31 31),Z3428,Z3428⟩⟩,⟨⟨(R u76 Z785 76),Z4591,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u100 Z1845 100),Z5441,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u121 Z2542 121),(R Z7036 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z840 65),Z4642,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1865 100),Z5492,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R Z2638 u52 52),(R Z7193 u31 31),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R Z295 u102 102),Z3885,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1101,(R Z4964 u14 14),Z1101,Z1101⟩,⟨(R u121 Z2115 121),(R Z5645 u115 115),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2927,(R Z7450 u28 28),Z2927,Z2927⟩⟩,⟨⟨Z440,(R Z4199 u93 93),Z440,Z440⟩,⟨(R u121 Z1277 121),(R (R Z5102 u84 84) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u100 Z2276 100),Z6716,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z7657 u31 31),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z629,(R (R Z4404 u93 93) u115 115),Z629,Z629⟩,⟨Z1650,Z5241,Z1650,Z1650⟩,⟨(R Z2448 u127 127),Z6926,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3515⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3775,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z897,(R Z4676 u115 115),Z897,Z897⟩,⟨(R u38 Z1935 38),(R Z5544 u93 93),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7264 u31 31),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4082 u14 14),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),(R Z4988 u14 14),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2162,(R Z5781 u115 115),Z2162,Z2162⟩,⟨(R u121 Z2957 121),(R Z7491 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4235 u115 115),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1377,(R Z5148 u84 84),Z1377,Z1377⟩,⟨(R Z2319 u61 61),(R Z6808 u28 28),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3328,Z7724,Z3328,Z3328⟩⟩,⟨⟨(R Z701 u94 94),Z4442,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1695 65),(R Z5287 u115 115),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2475 u64 64),(R Z6972 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3827,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z954,(R (R Z4904 u14 14) u84 84),Z954,Z954⟩,⟨(R u7 Z1990 7),(R Z5569 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2825,Z7340,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z338 7),(R Z4110 u14 14),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1182,(R Z5030 u14 14),Z1182,Z1182⟩,⟨Z2220,(R Z5823 u115 115),Z2220,Z2220⟩,⟨(R u57 Z3033 57),(R Z7568 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z535,Z4338,Z535,Z535⟩,⟨(R u76 Z1430 76),(R Z5169 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2348,(R (R Z6846 u28 28) u52 52),Z2348,Z2348⟩,⟨Z3385,(R (R Z7752 u28 28) u52 52),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z745 71),Z4564,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1758,(R Z5424 u93 93),Z1758,Z1758⟩,⟨Z2501,(R Z7003 u31 31),Z2501,Z2501⟩,Z3633⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3863,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R Z1049 u53 53),(R Z4928 u14 14),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2030,Z5618,Z2030,Z2030⟩,⟨Z2908,Z7388,Z2908,Z2908⟩⟩,⟨⟨(R u71 Z370 71),(R Z4156 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1222,(R Z5063 u84 84),Z1222,Z1222⟩,⟨Z2241,Z6029,Z2241,Z2241⟩,⟨Z3117,(R (R Z7595 u28 28) u52 52),Z3117,Z3117⟩⟩,⟨⟨(R u76 Z587 76),(R Z4371 u93 93),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5214,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2403,Z6895,Z2403,Z2403⟩,⟨Z3445,(R Z7791 u31 31),Z3445,Z3445⟩⟩,⟨⟨Z794,Z4598,Z794,Z794⟩,⟨(R u100 Z1849 100),(R Z5468 u115 115),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R Z2581 u52 52),Z7062,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3708,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z800,Z4610,Z800,Z800⟩,⟨(R u100 Z1854 100),(R Z5476 u115 115),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2599,Z7099,Z2599,Z2599⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3874,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,(R Z4934 u14 14),Z1076,Z1076⟩,⟨(R u100 Z2062 100),Z5625,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2913,(R Z7413 u28 28),Z2913,Z2913⟩⟩,⟨⟨(R u1 Z398 1),(R Z4166 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1231 u84 84),(R (R Z5068 u84 84) u115 115),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2254,Z6325,Z2254,Z2254⟩,⟨(R Z3123 u122 122),(R Z7602 u31 31),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4386 u93 93),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1606,(R Z5225 u93 93),Z1606,Z1606⟩,⟨(R u63 Z2411 63),Z6900,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3471,(R Z7844 u52 52),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3741,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z851 65),(R Z4654 u115 115),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1870 100),(R Z5501 u115 115),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R (R Z2714 u84 84) u115 115),Z7243,(R (R Z2714 u84 84) u115 115),(R (R Z2714 u84 84) u115 115)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4051 u14 14) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1112,(R (R Z4972 u14 14) u93 93),Z1112,Z1112⟩,⟨(R u121 Z2125 121),Z5761,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2936 57),(R Z7456 u31 31),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4215,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R Z5110 u84 84) u93 93) u115 115),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u100 Z2282 100),(R Z6755 u31 31),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u126 Z3304 126),(R Z7694 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4415 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1655 u94 94),Z5269,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2453 u127 127),Z6935,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3783,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z910 90),Z4687,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u38 Z1942 38),(R Z5552 u93 93),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u62 (R u38 Z2786 38) 62),Z7295,(R u62 (R u38 Z2786 38) 62),(R u62 (R u38 Z2786 38) 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4088 u14 14),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),(R Z5015 u14 14),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2187 u122 122),Z5796,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7513 u31 31),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z505,Z4247,Z505,Z505⟩,⟨Z1387,(R Z5154 u84 84),Z1387,Z1387⟩,⟨Z2326,(R Z6829 u28 28),Z2326,Z2326⟩,⟨Z3341,(R (R Z7735 u28 28) u31 31),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z707 7),(R Z4451 u115 115),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1704 65),Z5295,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2484,Z6978,Z2484,Z2484⟩,Z3594⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3833,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z969 u115 115),(R (R Z4912 u14 14) u84 84),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u7 Z1997 7),(R (R Z5578 u93 93) u115 115),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2848 u53 53),(R (R Z7353 u28 28) u31 31),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4115 u14 14),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1195,(R (R Z5037 u14 14) u115 115),Z1195,Z1195⟩,⟨Z2226,Z5835,Z2226,Z2226⟩,⟨(R (R Z3069 u115 115) u127 127),Z7584,(R (R Z3069 u115 115) u127 127),(R (R Z3069 u115 115) u127 127)⟩⟩,⟨⟨(R u76 Z576 76),Z4344,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5176 u84 84),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u62 (R u38 Z2362 38) 62),Z6884,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3413,(R Z7763 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z758,Z4578,Z758,Z758⟩,⟨(R Z1789 u36 36),Z5433,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2506,Z7019,Z2506,Z2506⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3716,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z804,Z4615,Z804,Z804⟩,⟨(R u100 Z1858 100),Z5482,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R Z2608 u122 122),(R (R Z7128 u28 28) u31 31),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3878,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1084,(R Z4956 u14 14),Z1084,Z1084⟩,⟨(R Z2080 u102 102),Z5630,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2920,Z7422,Z2920,Z2920⟩⟩,⟨⟨(R u65 Z422 65),(R Z4178 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,(R Z5092 u84 84),Z1235,Z1235⟩,⟨Z2269,(R Z6497 u31 31),Z2269,Z2269⟩,⟨(R u62 Z3193 62),Z7631,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4392 u93 93),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R Z5230 u93 93) u115 115),(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨Z2423,(R Z6908 u31 31),Z2423,Z2423⟩,⟨Z3498,(R Z7849 u52 52),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3754,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z859,Z4663,Z859,Z859⟩,⟨(R u117 Z1909 117),(R Z5513 u93 93),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2755 117),(R Z7254 u28 28),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4063 u14 14),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1121,(R (R Z4977 u14 14) u93 93),Z1121,Z1121⟩,⟨Z2136,(R Z5769 u115 115),Z2136,Z2136⟩,⟨(R u57 Z2941 57),(R Z7481 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u90 Z476 90),Z4224,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1341,(R Z5118 u84 84),Z1341,Z1341⟩,⟨(R u100 (R u76 Z2286 76) 100),(R Z6783 u28 28),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨Z3318,(R Z7701 u31 31),Z3318,Z3318⟩⟩,⟨⟨Z680,Z4432,Z680,Z680⟩,⟨(R u1 Z1663 1),Z5274,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2458,(R Z6957 u52 52),Z2458,Z2458⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3789,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z922,(R Z4700 u115 115),Z922,Z922⟩,⟨(R u38 Z1949 38),(R Z5559 u93 93),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z7324,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4096 u14 14),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),(R Z5021 u14 14),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2196,(R Z5802 u115 115),Z2196,Z2196⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7523 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4316 u93 93),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1391,(R Z5159 u84 84),Z1391,Z1391⟩,⟨Z2336,(R Z6837 u52 52),Z2336,Z2336⟩,⟨Z3355,(R (R (R Z7739 u28 28) u31 31) u52 52),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z720 7),Z4463,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1736 u36 36),Z5301,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2488,(R Z6983 u31 31),Z2488,Z2488⟩,Z3614⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3841,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z982,(R (R (R Z4916 u14 14) u84 84) u115 115),Z982,Z982⟩,⟨(R u71 Z2013 71),Z5609,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2878,(R Z7359 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4134 u84 84) u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1201,(R Z5044 u14 14),Z1201,Z1201⟩,⟨Z2234,(R Z5844 u115 115),Z2234,Z2234⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7588 u28 28) u31 31),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z580 76),Z4358,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R Z5184 u84 84) u115 115),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u126 Z2384 126),Z6888,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3424,(R Z7767 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R (R Z780 u12 12) u14 14),Z4583,(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨(R u100 Z1793 100),Z5437,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u57 Z2522 57),Z7033,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3727,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z817 1),Z4627,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1862 100),Z5488,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R Z2634 u52 52),(R Z7179 u31 31),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z287,Z3882,Z287,Z287⟩,⟨Z1098,(R Z4960 u14 14),Z1098,Z1098⟩,⟨(R u57 Z2095 57),(R Z5638 u115 115),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2924,(R Z7442 u52 52),Z2924,Z2924⟩⟩,⟨⟨(R u65 Z430 65),(R Z4184 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5097 u84 84) u115 115),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u100 Z2273 100),(R Z6577 u31 31),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u126 Z3207 126),(R (R Z7650 u28 28) u52 52),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z615,(R Z4399 u93 93),Z615,Z615⟩,⟨Z1640,Z5238,Z1640,Z1640⟩,⟨Z2434,(R Z6922 u28 28),Z2434,Z2434⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z880,Z4668,Z880,Z880⟩,⟨(R u38 Z1925 38),(R Z5519 u93 93),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u117 Z2764 117),(R Z7260 u31 31),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4068 u14 14) u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1127 u94 94),(R Z4984 u14 14),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2157,Z5776,Z2157,Z2157⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7486 u52 52),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4231,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1372,(R (R Z5122 u84 84) u115 115),Z1372,Z1372⟩,⟨Z2310,(R Z6797 u31 31),Z2310,Z2310⟩,⟨Z3323,Z7713,Z3323,Z3323⟩⟩,⟨⟨Z689,Z4436,Z689,Z689⟩,⟨(R u65 Z1689 65),Z5283,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2467,Z6965,Z2467,Z2467⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3824,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z938,Z4722,Z938,Z938⟩,⟨(R u7 Z1984 7),(R Z5564 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2809 126),Z7335,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4102 u14 14) u115 115),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),(R Z5026 u14 14),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2209,Z5817,Z2209,Z2209⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7534 u31 31),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u76 Z525 76),Z4332,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u90 Z1424 90),(R Z5165 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2345 u125 125),(R Z6843 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3375,(R (R Z7746 u28 28) u52 52),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z739 71),Z4556,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1752 100),(R Z5418 u93 93),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2498,(R (R Z6999 u28 28) u52 52),Z2498,Z2498⟩,Z3618⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3860,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z4923 u14 14) u93 93),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u71 Z2021 71),Z5614,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2900 u52 52) u64 64),Z7371,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4150 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1207,(R Z5054 u14 14),Z1207,Z1207⟩,⟨Z2238,(R Z5855 u115 115),Z2238,Z2238⟩,⟨Z3105,(R Z7592 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R u76 Z584 76),Z4363,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1584,Z5209,Z1584,Z1584⟩,⟨(R Z2396 u102 102),(R Z6892 u31 31),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3430,(R Z7782 u31 31),Z3430,Z3430⟩⟩,⟨⟨Z788,Z4594,Z788,Z788⟩,⟨(R u100 Z1846 100),Z5465,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7042,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),Z4643,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1866 100),(R Z5494 u115 115),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2703,Z7216,Z2703,Z2703⟩⟩,⟨⟨(R Z296 u102 102),Z3886,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1102,(R (R Z4966 u14 14) u93 93),Z1102,Z1102⟩,⟨(R u121 Z2117 121),Z5650,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2928,(R (R Z7451 u28 28) u52 52),Z2928,Z2928⟩⟩,⟨⟨(R (R (R Z461 u12 12) u14 14) u26 26),(R Z4200 u93 93),(R (R (R Z461 u12 12) u14 14) u26 26),(R (R (R Z461 u12 12) u14 14) u26 26)⟩,⟨(R u90 Z1316 90),(R (R Z5105 u84 84) u93 93),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u100 (R u76 Z2277 76) 100),Z6719,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R Z7688 u28 28) u31 31),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z632,(R Z4410 u93 93),Z632,Z632⟩,⟨Z1651,(R Z5242 u115 115),Z1651,Z1651⟩,⟨Z2449,Z6927,Z2449,Z2449⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3776,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 Z899 90),Z4682,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u38 Z1936 38),(R Z5545 u93 93),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7276 u52 52),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4083 u14 14),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),(R Z4989 u14 14),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2180,Z5786,Z2180,Z2180⟩,⟨(R u121 Z2961 121),Z7497,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z484,Z4242,Z484,Z484⟩,⟨Z1379,(R Z5149 u84 84),Z1379,Z1379⟩,⟨(R Z2320 u61 61),(R Z6809 u31 31),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3333,(R Z7728 u52 52),Z3333,Z3333⟩⟩,⟨⟨(R Z702 u94 94),Z4443,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1698 65),Z5289,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2477 u64 64),(R Z6973 u31 31),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3579⟩⟩,⟨⟨⟨Z87,Z3828,Z87,Z87⟩,⟨(R Z964 u84 84),(R (R Z4906 u14 14) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1992 7),(R Z5570 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 Z2830 63),(R Z7341 u52 52),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4111 u14 14),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1187,(R (R Z5031 u14 14) u115 115),Z1187,Z1187⟩,⟨Z2221,Z5825,Z2221,Z2221⟩,⟨(R u57 Z3034 57),(R Z7578 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z545,Z4339,Z545,Z545⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5170 u84 84),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u62 Z2351 62),(R Z6851 u31 31),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3386,(R Z7756 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z746 71),Z4566,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1763 u102 102),(R Z5425 u93 93),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2502,(R Z7004 u31 31),Z2502,Z2502⟩,Z3642⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3864,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u117 Z1053 117),(R Z4929 u14 14),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u38 Z2044 38),Z5619,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2909,Z7389,Z2909,Z2909⟩⟩,⟨⟨Z386,(R Z4162 u84 84),Z386,Z386⟩,⟨Z1223,(R Z5064 u84 84),Z1223,Z1223⟩,⟨Z2242,Z6145,Z2242,Z2242⟩,⟨(R Z3118 u122 122),(R Z7596 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4372 u93 93),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5215,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u63 Z2404 63),Z6896,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3446,Z7829,Z3446,Z3446⟩⟩,⟨⟨(R u76 Z795 76),Z4599,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u100 Z1850 100),Z5471,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R Z2582 u52 52),Z7063,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3710,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u76 Z801 76),Z4611,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u100 Z1855 100),Z5478,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2602,(R Z7105 u52 52),Z2602,Z2602⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3875,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,(R Z4935 u14 14),Z1077,Z1077⟩,⟨(R u100 Z2073 100),Z5626,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2914,(R Z7414 u31 31),Z2914,Z2914⟩⟩,⟨⟨(R u65 Z415 65),(R Z4167 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1232,(R Z5070 u84 84),Z1232,Z1232⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z6409 u28 28),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u62 Z3190 62),(R (R Z7603 u31 31) u52 52),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4387 u93 93),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1620,(R Z5227 u93 93),Z1620,Z1620⟩,⟨(R u63 Z2413 63),Z6902,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3472,Z7845,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3750,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z853 65),(R Z4655 u115 115),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1871,Z5506,Z1871,Z1871⟩,⟨(R u117 Z2746 117),Z7247,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4055 u14 14),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1114,(R (R Z4973 u14 14) u93 93),Z1114,Z1114⟩,⟨(R u121 Z2126 121),Z5765,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2937 57),(R Z7457 u31 31),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u76 Z470 76),Z4216,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5112 u84 84) u93 93),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6767,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨(R u126 Z3305 126),(R (R Z7695 u28 28) u52 52),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z650 u93 93),(R Z4416 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1656 u94 94),Z5270,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2454,(R Z6937 u31 31),Z2454,Z2454⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3784,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z913 u84 84),Z4688,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u38 Z1943 38),(R Z5553 u93 93),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u62 Z2787 62),(R Z7298 u31 31),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4091 u14 14),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),(R (R Z5016 u14 14) u115 115),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2188 u122 122),(R Z5797 u115 115),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7518,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z512,Z4248,Z512,Z512⟩,⟨Z1388,(R Z5155 u84 84),Z1388,Z1388⟩,⟨Z2330,(R Z6830 u31 31),Z2330,Z2330⟩,⟨Z3351,(R (R Z7736 u28 28) u31 31),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z710 7),Z4458,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1706,Z5296,Z1706,Z1706⟩,⟨Z2485,(R Z6980 u52 52),Z2485,Z2485⟩,Z3595⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3837,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z971,(R (R Z4913 u14 14) u84 84),Z971,Z971⟩,⟨(R u71 Z2007 71),(R (R Z5579 u93 93) u115 115),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u117 Z2854 117),(R Z7354 u28 28),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4116 u14 14),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1197,(R Z5039 u14 14),Z1197,Z1197⟩,⟨Z2228,(R Z5838 u115 115),Z2228,Z2228⟩,⟨Z3071,Z7585,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z577 76),Z4347,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R Z5178 u84 84) u115 115),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6885,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3415,(R (R Z7764 u28 28) u52 52),Z3415,Z3415⟩⟩,⟨⟨Z768,Z4579,Z768,Z768⟩,⟨(R Z1790 u36 36),Z5434,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2507,(R Z7025 u52 52),Z2507,Z2507⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3719,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z808,Z4616,Z808,Z808⟩,⟨(R u100 Z1859 100),(R Z5483 u115 115),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2611 u122 122),(R Z7139 u31 31),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3879,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,(R Z4957 u14 14),Z1088,Z1088⟩,⟨Z2083,Z5632,Z2083,Z2083⟩,⟨Z2921,(R Z7434 u28 28),Z2921,Z2921⟩⟩,⟨⟨(R u65 Z424 65),(R Z4180 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1248 57),(R Z5094 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u100 Z2270 100),(R (R Z6533 u28 28) u31 31),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7633 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u76 Z597 76),(R Z4394 u93 93),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5232 u93 93),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2428,Z6917,Z2428,Z2428⟩,⟨Z3500,(R Z7851 u52 52),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z864,Z4665,Z864,Z864⟩,⟨(R u117 Z1911 117),(R Z5514 u93 93),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2757 117),(R (R Z7255 u28 28) u52 52),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4064 u14 14),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1123 u94 94),(R Z4981 u14 14),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2145,Z5771,Z2145,Z2145⟩,⟨(R u57 Z2945 57),Z7482,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z477 76),Z4226,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5119 u84 84),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u76 Z2287 76),(R Z6784 u31 31),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3319,(R Z7702 u31 31),Z3319,Z3319⟩⟩,⟨⟨Z682,Z4433,Z682,Z682⟩,⟨(R u1 Z1666 1),Z5275,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2459,Z6959,Z2459,Z2459⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3792,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z924,(R Z4702 u115 115),Z924,Z924⟩,⟨(R u38 Z1950 38),(R Z5560 u93 93),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7332,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4098 u14 14),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),(R Z5022 u14 14),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2198,Z5805,Z2198,Z2198⟩,⟨(R u57 Z3020 57),(R Z7528 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z519,Z4318,Z519,Z519⟩,⟨Z1392,(R (R Z5160 u84 84) u115 115),Z1392,Z1392⟩,⟨Z2339,Z6838,Z2339,Z2339⟩,⟨Z3357,(R (R Z7740 u28 28) u31 31),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z723 7),Z4464,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1740 100),(R Z5304 u115 115),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2489,(R Z6990 u52 52),Z2489,Z2489⟩,Z3615⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3854,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z4918 u14 14) u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u71 Z2016 71),Z5610,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2882,(R (R Z7360 u28 28) u52 52),Z2882,Z2882⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4135 u84 84) u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1202,(R Z5045 u14 14),Z1202,Z1202⟩,⟨Z2235,(R Z5845 u115 115),Z2235,Z2235⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7589 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z581 76),Z4359,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u62 Z1504 62),(R (R Z5185 u84 84) u115 115),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2386 126),Z6889,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3425,(R (R Z7768 u28 28) u52 52),Z3425,Z3425⟩⟩,⟨⟨(R Z782 u14 14),Z4584,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u100 Z1796 100),(R Z5438 u115 115),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7034 u52 52),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3729,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),(R Z4631 u115 115),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1863 100),(R Z5489 u115 115),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R Z2635 u52 52),Z7191,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z290,Z3883,Z290,Z290⟩,⟨Z1099,(R (R Z4961 u14 14) u115 115),Z1099,Z1099⟩,⟨(R u57 Z2099 57),Z5640,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2925,(R (R Z7444 u28 28) u31 31),Z2925,Z2925⟩⟩,⟨⟨(R u65 Z431 65),Z4195,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5099 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2274,(R Z6589 u31 31),Z2274,Z2274⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7654 u31 31),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4400 u93 93),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1642,Z5239,Z1642,Z1642⟩,⟨Z2438,(R Z6923 u31 31),Z2438,Z2438⟩,Z3509⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z885 u26 26),(R Z4674 u115 115),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u38 Z1928 38),(R Z5542 u93 93),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7261 u31 31),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4070 u14 14),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1128 u94 94),(R Z4985 u14 14),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2159,Z5777,Z2159,Z2159⟩,⟨(R u121 Z2955 121),(R Z7488 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z481 76),Z4232,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1373,(R Z5124 u84 84),Z1373,Z1373⟩,⟨(R Z2316 u61 61),Z6802,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3324,(R Z7716 u52 52),Z3324,Z3324⟩⟩,⟨⟨Z693,Z4438,Z693,Z693⟩,⟨(R u65 Z1692 65),Z5285,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2469,Z6968,Z2469,Z2469⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3825,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z940,Z4723,Z940,Z940⟩,⟨(R u7 Z1986 7),(R Z5566 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2813 126),Z7338,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4103 u14 14) u115 115),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),(R Z5027 u14 14),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2212,(R Z5818 u115 115),Z2212,Z2212⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7535 u31 31),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u76 Z526 76),Z4334,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u76 Z1426 76),(R Z5166 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2346 u125 125),(R Z6844 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3382,(R Z7750 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z740 71),Z4559,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1753 100),(R Z5421 u93 93),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2499,(R Z7000 u28 28),Z2499,Z2499⟩,Z3619⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3861,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1023,(R Z4924 u14 14),Z1023,Z1023⟩,⟨(R u71 Z2022 71),Z5615,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2904 u52 52) u64 64),Z7372,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4152 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1210,(R (R Z5059 u84 84) u93 93),Z1210,Z1210⟩,⟨Z2239,Z5860,Z2239,Z2239⟩,⟨Z3114,(R Z7593 u28 28),Z3114,Z3114⟩⟩,⟨⟨(R u76 Z585 76),Z4364,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1585,Z5212,Z1585,Z1585⟩,⟨Z2401,Z6893,Z2401,Z2401⟩,⟨Z3441,(R Z7787 u31 31),Z3441,Z3441⟩⟩,⟨⟨(R u76 Z790 76),Z4595,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u100 Z1847 100),Z5466,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7044 u31 31),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z845 65),Z4650,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1867 100),Z5496,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u100 Z2704 100),(R Z7217 u28 28),(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R Z297 u102 102),(R Z3903 u84 84),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1103,(R (R Z4969 u14 14) u93 93),Z1103,Z1103⟩,⟨(R u121 Z2119 121),Z5755,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2929,(R Z7452 u28 28),Z2929,Z2929⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),Z4202,(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨(R u90 Z1317 90),(R (R Z5107 u84 84) u93 93),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u76 Z2278 76),(R Z6722 u31 31),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u126 Z3301 126),(R Z7690 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z638,(R Z4411 u93 93),Z638,Z638⟩,⟨Z1652,Z5244,Z1652,Z1652⟩,⟨(R Z2450 u127 127),Z6929,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3778,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u90 Z907 90),Z4683,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u38 Z1937 38),(R (R Z5546 u93 93) u115 115),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7277,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4084 u14 14),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1139 7),(R Z5012 u14 14),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2183 u122 122),Z5790,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z2962 121),(R Z7499 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u90 Z485 90),Z4243,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1381,(R Z5150 u84 84),Z1381,Z1381⟩,⟨(R Z2321 u61 61),Z6814,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3335,(R Z7732 u52 52),Z3335,Z3335⟩⟩,⟨⟨(R Z703 u94 94),Z4446,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1700 65),Z5290,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2480 u64 64),Z6974,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3589⟩⟩,⟨⟨⟨Z88,Z3829,Z88,Z88⟩,⟨(R (R Z966 u84 84) u115 115),(R (R (R Z4907 u14 14) u84 84) u93 93),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨(R u7 Z1993 7),(R (R Z5572 u93 93) u115 115),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2832,Z7342,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z340 7),(R Z4112 u14 14),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1189,(R Z5033 u14 14),Z1189,Z1189⟩,⟨Z2222,Z5826,Z2222,Z2222⟩,⟨(R u121 Z3047 121),(R Z7579 u31 31),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z573 76),Z4340,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u90 Z1433 90),(R Z5172 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u62 Z2354 62),(R Z6853 u31 31),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3388,(R Z7759 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z748 71),Z4567,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1765,(R (R Z5426 u93 93) u115 115),Z1765,Z1765⟩,⟨Z2503,(R Z7005 u31 31),Z2503,Z2503⟩,Z3644⟩⟩,⟨⟨⟨Z194,Z3866,Z194,Z194⟩,⟨(R u117 Z1056 117),(R Z4930 u14 14),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u38 Z2046 38),(R Z5620 u115 115),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2910,(R Z7390 u52 52),Z2910,Z2910⟩⟩,⟨⟨Z387,(R Z4163 u84 84),Z387,Z387⟩,⟨Z1224,(R Z5065 u84 84),Z1224,Z1224⟩,⟨Z2243,Z6209,Z2243,Z2243⟩,⟨(R Z3119 u122 122),(R Z7597 u31 31),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4382 u93 93),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5216,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2406,Z6897,Z2406,Z2406⟩,⟨Z3449,(R Z7830 u52 52),Z3449,Z3449⟩⟩,⟨⟨(R u76 Z796 76),(R Z4602 u115 115),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u100 Z1851 100),Z5473,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2585,(R Z7086 u31 31),Z2585,Z2585⟩,Z3694⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33563 ok33563)
