import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s28142 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116987274916986924) (lf 90117) (lf 90117)) (node (lf 10805813393) (lf 9150639019429028773972) (lf 10805813393) (lf 10805813393)) (node (lf 119310502109321) (lf 7453151215494289850380) (lf 119310502109321) (lf 119310502109321)) (lf 974951)) (node (node (lf 900799099506311300) (lf 85765396955164) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 15771984035) (lf 1103473178237517846) (lf 15771984035) (lf 15771984035)) (node (lf 1531274456545771588) (lf 693636811356061718) (lf 1531274456545771588) (lf 1531274456545771588)) (lf 3277079)) (node (node (lf 792721505079361672) (lf 900825483422728232) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12953460881) (lf 134702926594110) (lf 12953460881) (lf 12953460881)) (node (lf 14967062686) (lf 747687703466000420) (lf 14967062686) (lf 14967062686)) (lf 3244363)) (node (node (lf 120407194837147) (lf 1035933474257109044) (lf 120407194837147) (lf 120407194837147)) (node (lf 1597507) (lf 828750301493461000) (lf 1597507) (lf 1597507)) (node (lf 7047274537) (lf 999917876343980080) (lf 7047274537) (lf 7047274537)) (lf 3441021))) (node (node (node (lf 1204359) (lf 136348770959412) (lf 1204359) (lf 1204359)) (node (lf 1017906985415508131) (lf 1103472077786349576) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 14698504387) (lf 747674509326467084) (lf 14698504387) (lf 14698504387)) (lf 1121531563521802424)) (node (node (lf 10537279629) (lf 8633850931400998748188) (lf 10537279629) (lf 10537279629)) (node (lf 103915728511147) (lf 1103473178908606496) (lf 103915728511147) (lf 103915728511147)) (node (lf 12618104422856248672326) (lf 118757322784790) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3277089)) (node (node (lf 46732801187861) (lf 1053958868151468072) (lf 46732801187861) (lf 46732801187861)) (node (lf 104465954029718) (lf 134704671539270) (lf 104465954029718) (lf 104465954029718)) (node (lf 15772475619) (lf 1044936279626416164) (lf 15772475619) (lf 15772475619)) (lf 3359067)) (node (node (lf 10478164982626875817996) (lf 136347495612468) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 5704851525) (lf 7231871349203642138632) (lf 5704851525) (lf 5704851525)) (node (lf 13355938164155175485482) (lf 972886384317087812) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 85770966990876))) (node (node (node (lf 2483134469) (lf 1053952271081603079) (lf 2483134469) (lf 2483134469)) (node (lf 10846892702916925472774) (lf 1103466580496564236) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5436465223) (lf 7305631310497920057364) (lf 5436465223) (lf 5436465223)) (lf 3195139)) (node (node (lf 81605370723245044590002182) (lf 8486403079600620503068) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228259887) (lf 1103489671851704356) (lf 4228259887) (lf 4228259887)) (node (lf 122610245066955) (lf 7453376403172240179226) (lf 122610245066955) (lf 122610245066955)) (lf 3391789)) (node (node (lf 10671546515) (lf 1053936877918650412) (lf 10671546515) (lf 10671546515)) (node (lf 12752076954) (lf 5682227753418909384712) (lf 12752076954) (lf 12752076954)) (node (lf 61029942616135) (lf 891813892429758502) (lf 61029942616135) (lf 61029942616135)) (lf 3457381)) (node (node (lf 1302559) (lf 8634031095177303195712) (lf 1302559) (lf 1302559)) (node (lf 56630687948871) (lf 1044936277747367944) (lf 56630687948871) (lf 56630687948871)) (lf 16040943823) (lf 1116978478823964700))) (node (node (node (lf 188423) (lf 128651921014870) (lf 188423) (lf 188423)) (node (lf 57727649128485) (lf 1103472078591655956) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436465225) (lf 101165002522644) (lf 5436465225) (lf 5436465225)) (lf 3244301)) (node (node (lf 1140957193) (lf 9150620974244193681436) (lf 1140957193) (lf 1140957193)) (node (lf 16040452263) (lf 1103478677137915946) (lf 16040452263) (lf 16040452263)) (node (lf 1810651) (lf 792721500716531744) (lf 1810651) (lf 1810651)) (lf 3350935)) (node (node (lf 12416458889) (lf 8486457131592242069548) (lf 12416458889) (lf 12416458889)) (node (lf 1564831) (lf 6124994647185017716744) (lf 1564831) (lf 1564831)) (node (lf 131407143526599) (lf 999917875672891430) (lf 131407143526599) (lf 131407143526599)) (lf 3482023)) (node (node (lf 12819095707) (lf 981894675970048072) (lf 12819095707) (lf 12819095707)) (node (lf 57729259987013) (lf 1071931485487497224) (lf 57729259987013) (lf 57729259987013)) (lf 811059) (lf 128652189450280)))) (node (node (node (node (lf 155659) (lf 109960491499572) (lf 155659) (lf 155659)) (node (lf 1335331) (lf 1053968763756265558) (lf 1335331) (lf 1335331)) (node (lf 972888033719779464) (lf 8559955859918876213260) (lf 972888033719779464) (lf 972888033719779464)) (lf 2040055)) (node (node (lf 352267) (lf 85767678656540) (lf 352267) (lf 352267)) (node (lf 26941055131661) (lf 1103489670912180246) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307530437) (lf 7305649325995941199894) (lf 119311307530437) (lf 119311307530437)) (lf 3195163)) (node (node (lf 1812127763) (lf 1035933474257109032) (lf 1812127763) (lf 1812127763)) (node (lf 29140480991253) (lf 16443179088) (lf 29140480991253) (lf 29140480991253)) (node (lf 6376005665) (lf 828759099465662500) (lf 6376005665) (lf 6376005665)) (lf 3211601)) (node (node (lf 10671579283) (lf 981894675969933364) (lf 10671579283) (lf 10671579283)) (node (lf 13356277955) (lf 7453205256490795139080) (lf 13356277955) (lf 13356277955)) (node (lf 66527500509225) (lf 999906881764573252) (lf 66527500509225) (lf 66527500509225)) (lf 3359103))) (node (node (node (lf 1335435) (lf 105562445103168) (lf 1335435) (lf 1335435)) (node (lf 3020234789) (lf 134702523547656) (lf 3020234789) (lf 3020234789)) (node (lf 8634058124478159274122) (lf 891789697402585100) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2007261)) (node (node (lf 11610988677) (lf 981870486713958428) (lf 11610988677) (lf 11610988677)) (node (lf 103915460059277) (lf 1103489671583268896) (lf 103915460059277) (lf 103915460059277)) (node (lf 14564368585) (lf 7305649328194964455450) (lf 14564368585) (lf 14564368585)) (lf 3260711)) (node (node (lf 10537312403) (lf 128649974693928) (lf 10537312403) (lf 10537312403)) (node (lf 135252682260630) (lf 134703731048522) (lf 135252682260630) (lf 135252682260630)) (node (lf 15772442787) (lf 891802891542118436) (lf 15772442787) (lf 15772442787)) (lf 3490139)) (node (node (lf 121506840682651) (lf 1053968763756265524) (lf 121506840682651) (lf 121506840682651)) (node (lf 14295802051) (lf 8560036922513145774088) (lf 14295802051) (lf 14295802051)) (node (lf 130857656139946) (lf 999917877686157380) (lf 130857656139946) (lf 130857656139946)) (lf 85770967089180))) (node (node (node (lf 4630814725) (lf 116557292945492) (lf 4630814725) (lf 4630814725)) (node (lf 10847144907794593103878) (lf 1103475376589717516) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6375989323) (lf 8781370836397368541204) (lf 6375989323) (lf 6375989323)) (lf 3318163)) (node (node (lf 1433745) (lf 8043735265026314502172) (lf 1433745) (lf 1433745)) (node (lf 7449468971) (lf 134704671260708) (lf 7449468971) (lf 7449468971)) (node (lf 999920078253867210) (lf 7231862355198526914592) (lf 999920078253867210) (lf 999920078253867210)) (lf 3522861)) (node (node (lf 14563860629) (lf 864785692227010604) (lf 14563860629) (lf 14563860629)) (node (lf 12953559213) (lf 7010393326728413020168) (lf 12953559213) (lf 12953559213)) (node (lf 61029808136231) (lf 999900283486847014) (lf 61029808136231) (lf 61029808136231)) (lf 3457383)) (node (node (lf 6375612447) (lf 1053947873035206720) (lf 6375612447) (lf 6375612447)) (node (lf 98531217821735768226848774) (lf 972885280778911752) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 131407411994831) (lf 105557411561483))) (node (node (node (lf 1237127) (lf 1035947767908483083) (lf 1237127) (lf 1237127)) (node (lf 10920940892388331913224) (lf 134702523645972) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 5839167571) (lf 7453376399873705295892) (lf 5839167571) (lf 5839167571)) (lf 3211535)) (node (node (lf 2214731785) (lf 954857684640038952) (lf 2214731785) (lf 2214731785)) (node (lf 35737416605737) (lf 1103492970789290026) (lf 35737416605737) (lf 35737416605737)) (node (lf 1810589) (lf 7305793446681575456800) (lf 1810589) (lf 1810589)) (lf 3506497)) (node (node (lf 828750302433935496) (lf 1035922479141011500) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 175926223028256) (lf 675614716265152520) (lf 175926223028256) (lf 175926223028256)) (node (lf 135805726941351) (lf 999900283755282474) (lf 135805726941351) (lf 135805726941351)) (lf 3375481)) (node (node (lf 14966841503) (lf 8486484168583169130568) (lf 14966841503) (lf 14966841503)) (node (lf 57729259986953) (lf 8560289124092278980616) (lf 57729259986953) (lf 57729259986953)) (lf 2007267) (lf 94561490010123)))) (node (node (node (node (lf 548883) (lf 5771788299) (lf 548883) (lf 548883)) (node (lf 3422871587) (lf 9150621008329054142554) (lf 3422871587) (lf 3422871587)) (node (lf 1663051) (lf 7305604284502109274124) (lf 1663051) (lf 1663051)) (lf 206716307161192)) (node (node (lf 1400971) (lf 1116978477548240924) (lf 1400971) (lf 1400971)) (node (lf 59926672416781) (lf 1103509462121775126) (lf 59926672416781) (lf 59926672416781)) (node (lf 119311307415701) (lf 8191102048734865047574) (lf 119311307415701) (lf 119311307415701)) (lf 3375389)) (node (node (lf 14161191059) (lf 109956934729768) (lf 14161191059) (lf 14161191059)) (node (lf 169328347742228) (lf 134706147819630) (lf 169328347742228) (lf 169328347742228)) (node (lf 1585318752055590944) (lf 8191147092427720228900) (lf 1585318752055590944) (lf 1585318752055590944)) (lf 3391829)) (node (node (lf 1286173) (lf 116554004594740) (lf 1286173) (lf 1286173)) (node (lf 13624729795) (lf 8560009900915381501960) (lf 13624729795) (lf 13624729795)) (node (lf 16712016073) (lf 999907981276201030) (lf 16712016073) (lf 16712016073)) (lf 3473791))) (node (node (node (lf 1597603) (lf 1053947874981527616) (lf 1597603) (lf 1597603)) (node (lf 94569074278532) (lf 1103492968507588616) (lf 94569074278532) (lf 94569074278532)) (node (lf 14832672909) (lf 999917873928060940) (lf 14832672909) (lf 14832672909)) (lf 7449862207)) (node (node (lf 253969) (lf 7379562406379015110684) (lf 253969) (lf 253969)) (node (lf 103915460010125) (lf 1103503965234642976) (lf 103915460010125) (lf 103915460010125)) (node (lf 1794139) (lf 7305658335394219212826) (lf 1794139) (lf 1794139)) (lf 3457321)) (node (node (lf 14295408773) (lf 1117012562409111592) (lf 14295408773) (lf 14295408773)) (node (lf 16711688377) (lf 134705744511056) (lf 16711688377) (lf 16711688377)) (node (lf 7046996005) (lf 1044925280483409956) (lf 7046996005) (lf 7046996005)) (lf 3408225)) (node (node (lf 88521223348365) (lf 900825484362317888) (lf 88521223348365) (lf 88521223348365)) (node (lf 954873085387358340) (lf 792708306576998408) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 893035) (lf 1044953874094161990) (lf 893035) (lf 893035)) (lf 85770967367708))) (node (node (node (lf 10000375941) (lf 1053958868151468043) (lf 10000375941) (lf 10000375941)) (node (lf 1035923583015338118) (lf 1103490769752735756) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449862223) (lf 828753600833699860) (lf 7449862223) (lf 7449862223)) (lf 3178761)) (node (node (lf 1302663) (lf 981870486714236956) (lf 1302663) (lf 1302663)) (node (lf 11879702699) (lf 1103475378334548006) (lf 11879702699) (lf 11879702699)) (node (lf 1810525) (lf 8191093047033168429088) (lf 1810525) (lf 1810525)) (lf 3309873)) (node (node (lf 12416376969) (lf 7822320301741961707564) (lf 12416376969) (lf 12416376969)) (node (lf 4362592303) (lf 5903624711100845686792) (lf 4362592303) (lf 4362592303)) (node (lf 128108608643271) (lf 882796791798988838) (lf 128108608643271) (lf 128108608643271)) (lf 3441003)) (node (node (lf 4228112407) (lf 9150566950839874437184) (lf 4228112407) (lf 4228112407)) (node (lf 127007486173379) (lf 891787498379329544) (lf 127007486173379) (lf 127007486173379)) (lf 15973810352) (lf 109960491499560))) (node (node (node (lf 40134925950981) (lf 1117012562409111563) (lf 40134925950981) (lf 40134925950981)) (node (lf 90068884478223274941366282) (lf 1103492969312894996) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698586323) (lf 909808493958610964) (lf 14698586323) (lf 14698586323)) (lf 3326223)) (node (node (lf 5436088337) (lf 1116987273641295912) (lf 5436088337) (lf 5436088337)) (node (lf 11215908654132681342992) (lf 1103509463463952426) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6376054863) (lf 891800692518862880) (lf 6376054863) (lf 6376054863)) (lf 3162439)) (node (node (lf 972878685320429704) (lf 8634058105779951190060) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 106115691389105) (lf 6272586614173472079880) (lf 106115691389105) (lf 106115691389105)) (node (lf 9076870068535266394278) (lf 1044936280431722544) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473785)) (node (node (lf 2214846493) (lf 9150639012831959007304) (lf 2214846493) (lf 2214846493)) (node (lf 57729796874249) (lf 6051198665889813790732) (lf 57729796874249) (lf 57729796874249)) (lf 1859795) (lf 954857684640038923)))) (node (node (node (node (lf 1138821) (lf 128651921014836) (lf 1138821) (lf 1138821)) (node (lf 15235063971) (lf 1103463281693196296) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385788735498) (lf 6272631652368769122316) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 136905775456441)) (node (node (lf 9887580933094851559428) (lf 7822194192156302082076) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 90673421184014633310388236) (lf 134702523695130) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 9003002017000365523092) (lf 882787995705966614) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3490077)) (node (node (lf 945840594210685075) (lf 1117002666804314152) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 12416508055) (lf 134703328395332) (lf 12416508055) (lf 12416508055)) (node (lf 843875) (lf 909828290805055524) (lf 843875) (lf 843875)) (lf 3359063)) (node (node (lf 18143888187405) (lf 1117009263874179124) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235375299) (lf 738665111048454152) (lf 15235375299) (lf 15235375299)) (node (lf 61030076604459) (lf 122058139484240) (lf 61030076604459) (lf 61030076604459)) (lf 9060024331))) (node (node (node (lf 1409359877) (lf 954873077803057163) (lf 1409359877) (lf 1409359877)) (node (lf 11544076420) (lf 1103509461182251016) (lf 11544076420) (lf 11544076420)) (node (lf 120959836651660) (lf 7453178241490100633620) (lf 120959836651660) (lf 120959836651660)) (lf 210014103650366)) (node (node (lf 385031) (lf 8633941003393546321948) (lf 385031) (lf 385031)) (node (lf 846773498580074636) (lf 1103475378200330276) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12765570287955624935450) (lf 7305703371390492999706) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3244331)) (node (node (lf 1252017190627065862) (lf 900814488306352172) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12819194011) (lf 134706148081774) (lf 12819194011) (lf 12819194011)) (node (lf 1603338648525766692) (lf 792724799251415078) (lf 1603338648525766692) (lf 1603338648525766692)) (lf 3539297)) (node (node (lf 8117414157133615939732) (lf 9150485886046581620800) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 47834058006599) (lf 891813890416492552) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449960551) (lf 127557845188688) (lf 7449960551) (lf 7449960551)) (lf 1053928083772227612))) (node (node (node (lf 13221666949) (lf 1117009265149542484) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663433) (lf 1103503963892465676) (lf 26940786663433) (lf 26940786663433)) (node (lf 14966972615) (lf 7453250299084138692628) (lf 14966972615) (lf 14966972615)) (lf 3293449)) (node (node (lf 1695903) (lf 8486484144393913319452) (lf 1695903) (lf 1695903)) (node (lf 11745452199) (lf 134701315129382) (lf 11745452199) (lf 11745452199)) (node (lf 761941) (lf 747685504442744864) (lf 761941) (lf 761941)) (lf 3473717)) (node (node (lf 14563942549) (lf 8633977040986658373676) (lf 14563942549) (lf 14563942549)) (node (lf 12953575599) (lf 666607517010395144) (lf 12953575599) (lf 12953575599)) (node (lf 131407277777063) (lf 909818389563260966) (lf 131407277777063) (lf 131407277777063)) (lf 3244399)) (node (node (lf 10805829783) (lf 8043735289215570313288) (lf 10805829783) (lf 10805829783)) (node (lf 1035941177416278150) (lf 909801896888844296) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 974947) (lf 119855827861544))) (node (node (node (lf 79791760605864921497911300) (lf 1117019160754192486) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 129204227498147) (lf 1103509461987557396) (lf 129204227498147) (lf 129204227498147)) (node (lf 14698569875) (lf 999917874464931860) (lf 14698569875) (lf 14698569875)) (lf 3277077)) (node (node (lf 11879456909) (lf 119852807651368) (lf 11879456909) (lf 11879456909)) (node (lf 12953460911) (lf 1103492971191943216) (lf 12953460911) (lf 12953460911)) (node (lf 778271) (lf 999887084515360800) (lf 778271) (lf 778271)) (lf 3293511)) (node (node (lf 85232590831888008332066826) (lf 900825483422728244) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115288670369) (lf 6051252706886319079432) (lf 106115288670369) (lf 106115288670369)) (node (lf 9076870067985174806694) (lf 972886382974910512) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3219847)) (node (node (lf 4362346513) (lf 1117009263874195540) (lf 4362346513) (lf 4362346513)) (node (lf 128107668906183) (lf 828743704692031500) (lf 128107668906183) (lf 128107668906183)) (lf 2023543) (lf 1035922479140667403))))) (node (node (node (node (node (lf 155653) (lf 105562176487476) (lf 155653) (lf 155653)) (node (lf 12953329821) (lf 1035947767908483158) (lf 12953329821) (lf 12953329821)) (node (lf 128106595131529) (lf 666609716033650700) (lf 128106595131529) (lf 128106595131529)) (lf 974935)) (node (node (lf 1138699) (lf 864776894657396764) (lf 1138699) (lf 1138699)) (node (lf 8633859947400709554314) (lf 1103475377260806166) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1531274456545771540) (lf 7305631311597431685142) (lf 1531274456545771540) (lf 1531274456545771540)) (lf 3293463)) (node (node (lf 1204243) (lf 954868679756480552) (lf 1204243) (lf 1204243)) (node (lf 864788446912544912) (lf 134703329247300) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610177917086) (lf 8560036937906308562980) (lf 122610177917086) (lf 122610177917086)) (lf 3293515)) (node (node (lf 10537361555) (lf 1053947873035026484) (lf 10537361555) (lf 10537361555)) (node (lf 4765294659) (lf 7010483398720960593928) (lf 4765294659) (lf 4765294659)) (node (lf 8121032777) (lf 891817192172601406) (lf 8121032777) (lf 8121032777)) (lf 3473789))) (node (node (node (lf 1335431) (lf 954868683179196480) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 1103473177297993736) (lf 1351717) (lf 1351717)) (node (lf 15772246211) (lf 8191120057635816423436) (lf 15772246211) (lf 15772246211)) (lf 1121530463204868280)) (node (node (lf 11611021453) (lf 9150359765465805717532) (lf 11611021453) (lf 11611021453)) (node (lf 97318390292621) (lf 1103475377931894816) (lf 97318390292621) (lf 97318390292621)) (node (lf 12618104422856248672278) (lf 999917874599149590) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3162407)) (node (node (lf 46732801122309) (lf 1117009263874179112) (lf 46732801122309) (lf 46732801122309)) (node (lf 135252682408102) (lf 1103503967784779846) (lf 135252682408102) (lf 135252682408102)) (node (lf 15504007363) (lf 7305766427282834440228) (lf 15504007363) (lf 15504007363)) (lf 3391835)) (node (node (lf 10478164980977407000588) (lf 1035947767908483124) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 5704818693) (lf 747672310303211528) (lf 5704818693) (lf 5704818693)) (node (lf 131407411765419) (lf 8191246189211708604484) (lf 131407411765419) (lf 131407411765419)) (lf 774704900767711239))) (node (node (node (lf 4630618117) (lf 1053952273028038728) (lf 4630618117) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 1103469879031496716) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6376005711) (lf 720657309608706068) (lf 6376005711) (lf 6376005711)) (lf 3227907)) (node (node (lf 1187979) (lf 8633977032190565351452) (lf 1187979) (lf 1187979)) (node (lf 7449485359) (lf 1103490771363348516) (lf 7449485359) (lf 7449485359)) (node (lf 122610245066907) (lf 891797393983979546) (lf 122610245066907) (lf 122610245066907)) (lf 3440941)) (node (node (lf 1237139) (lf 1116987273641361452) (lf 1237139) (lf 1237139)) (node (lf 1581245) (lf 5903588682303826657288) (lf 1581245) (lf 1581245)) (node (lf 61029942616103) (lf 909828290939273254) (lf 61029942616103) (lf 61029942616103)) (lf 3506533)) (node (node (lf 2214846491) (lf 9150539929242110165056) (lf 2214846491) (lf 2214846491)) (node (lf 98530627489893313900199942) (lf 855758701360300040) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16040943791) (lf 94560953106443))) (node (node (node (lf 319495) (lf 136348502523990) (lf 319495) (lf 319495)) (node (lf 57727112224777) (lf 1103473178103300116) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436416017) (lf 7305793440084505690132) (lf 5436416017) (lf 5436416017)) (lf 3293453)) (node (node (lf 2214731789) (lf 9150638988642703196188) (lf 2214731789) (lf 2214731789)) (node (lf 16040583343) (lf 134702523826218) (lf 16040583343) (lf 16040583343)) (node (lf 14832853149) (lf 891813892027105312) (lf 14832853149) (lf 14832853149)) (lf 3375425)) (node (node (lf 14563942537) (lf 8634031084182186917932) (lf 14563942537) (lf 14563942537)) (node (lf 1581121) (lf 828744803935240200) (lf 1581121) (lf 1581121)) (node (lf 131407143526567) (lf 7305703380186586021930) (lf 131407143526567) (lf 131407143526567)) (lf 3359091)) (node (node (lf 14966579355) (lf 1035937872303800392) (lf 14966579355) (lf 14966579355)) (node (lf 40136939708425) (lf 999917873659625480) (lf 40136939708425) (lf 40136939708425)) (lf 679987) (lf 136348502523944)))) (node (node (node (node (lf 286731) (lf 116557292929076) (lf 286731) (lf 286731)) (node (lf 2617548835) (lf 1117019159478976598) (lf 2617548835) (lf 2617548835)) (node (lf 1044945627757707400) (lf 8781316788803793485836) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 2023655)) (node (node (lf 614411) (lf 981870486713860124) (lf 614411) (lf 614411)) (node (lf 24741897609229) (lf 1103490770423824406) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307530389) (lf 738672807629848598) (lf 119311307530389) (lf 119311307530389)) (lf 3244315)) (node (node (lf 5570224147) (lf 1053947873035026472) (lf 5570224147) (lf 5570224147)) (node (lf 169328347856932) (lf 16443441336) (lf 169328347856932) (lf 169328347856932)) (node (lf 6241787937) (lf 7305703376888051138596) (lf 6241787937) (lf 6241787937)) (lf 3244369)) (node (node (lf 14698143899) (lf 1035937872303685684) (lf 14698143899) (lf 14698143899)) (node (lf 13624713411) (lf 720650712538939400) (lf 13624713411) (lf 13624713411)) (node (lf 13282196222757367775272) (lf 909835988728627270) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3383707))) (node (node (node (lf 1597579) (lf 981890280943468608) (lf 1597579) (lf 1597579)) (node (lf 3557105701) (lf 1103486371437723656) (lf 3557105701) (lf 3557105701)) (node (lf 14832722117) (lf 972886380558991372) (lf 14832722117) (lf 14832722117)) (lf 2007229)) (node (node (lf 11611119757) (lf 1035913683047710748) (lf 11611119757) (lf 11611119757)) (node (lf 103915728511141) (lf 1103490771094913056) (lf 103915728511141) (lf 103915728511141)) (node (lf 16711885013) (lf 7453223280784909303834) (lf 16711885013) (lf 16711885013)) (lf 3309863)) (node (node (lf 14295408787) (lf 136347495612456) (lf 14295408787) (lf 14295408787)) (node (lf 1581241) (lf 134704671572042) (lf 1581241) (lf 1581241)) (node (lf 1053968771877191842) (lf 972886382169604132) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3539291)) (node (node (lf 86322065875085) (lf 1117019159478976564) (lf 86322065875085) (lf 86322065875085)) (node (lf 14295834821) (lf 765686708812726280) (lf 14295834821) (lf 14295834821)) (node (lf 130857655943338) (lf 8781650085962545086532) (lf 130857655943338) (lf 130857655943338)) (lf 85765396856843))) (node (node (node (lf 9463472261) (lf 981901273039798283) (lf 9463472261) (lf 9463472261)) (node (lf 11745419427) (lf 134702523580428) (lf 11745419427) (lf 11745419427)) (node (lf 7449731147) (lf 7305649324896429572116) (lf 7449731147) (lf 7449731147)) (lf 3350935)) (node (node (lf 1695889) (lf 8486457122796149047324) (lf 1695889) (lf 1695889)) (node (lf 4228243495) (lf 1103503965503078436) (lf 4228243495) (lf 4228243495)) (node (lf 999920078253867162) (lf 7305649331493499338784) (lf 999920078253867162) (lf 999920078253867162)) (lf 3178801)) (node (node (lf 10805764233) (lf 8043645201829859950636) (lf 10805764233) (lf 10805764233)) (node (lf 12953559197) (lf 7231754255613330292744) (lf 12953559197) (lf 12953559197)) (node (lf 108203214782563847118798918) (lf 1044936279760633894) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211625)) (node (node (lf 2080595991) (lf 1116998268757917760) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768159698950) (lf 8191237149027105013768) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1076488969238724782) (lf 109955994943495))) (node (node (node (lf 1368199) (lf 1053962168632688730) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 1103486372243030036) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 891794095449096212) (lf 6107603027) (lf 6107603027)) (lf 3244303)) (node (node (lf 3288473609) (lf 94563771711528) (lf 3288473609) (lf 3288473609)) (node (lf 35737416605713) (lf 134701583564842) (lf 35737416605713) (lf 35737416605713)) (node (lf 1826911) (lf 882793493264105504) (lf 1826911) (lf 1826911)) (lf 3522881)) (node (node (lf 972865490509791368) (lf 1053936877918928940) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1441187619047604256) (lf 972859992011096072) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 131407143297191) (lf 891806190077001770) (lf 131407143297191) (lf 131407143297191)) (lf 3408249)) (node (node (lf 8191210140627843104918) (lf 8634058121173113978952) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729796874309) (lf 5534689831825006821388) (lf 57729796874309) (lf 57729796874309)) (lf 2007251) (lf 864785695515344940)))) (node (node (node (node (lf 548899) (lf 119855827861556) (lf 548899) (lf 548899)) (node (lf 6644097059) (lf 9150639022727563657306) (lf 6644097059) (lf 6644097059)) (node (lf 12175256455500754599946) (lf 8191048000041778364428) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 25233924214)) (node (node (lf 1663115) (lf 774704901304713244) (lf 1663115) (lf 1663115)) (node (lf 59926403915789) (lf 1103512760656707606) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510330671253) (lf 792716003158392854) (lf 121510330671253) (lf 121510330671253)) (lf 3391773)) (node (node (lf 10403111059) (lf 981894675969933352) (lf 10403111059) (lf 10403111059)) (node (lf 12819308711) (lf 134702925742142) (lf 12819308711) (lf 12819308711)) (node (lf 193520355377184) (lf 8560081973902582349860) (lf 193520355377184) (lf 193520355377184)) (lf 3424597)) (node (node (lf 18143888236565) (lf 981901273039798324) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161600707) (lf 6125057697579801018376) (lf 14161600707) (lf 14161600707)) (node (lf 136355080093896) (lf 1071965575314260038) (lf 136355080093896) (lf 136355080093896)) (lf 3506559))) (node (node (node (lf 7158066364012550996100) (lf 1053947873035026443) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11544076450) (lf 134699301863432) (lf 11544076450) (lf 11544076450)) (node (lf 14765605060) (lf 7305586274501646270484) (lf 14765605060) (lf 14765605060)) (lf 210014640652382)) (node (node (lf 647185) (lf 7822284264148849655836) (lf 647185) (lf 647185)) (node (lf 846773498580123812) (lf 1103509462792863776) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 52232909840411) (lf 6494019610548032061466) (lf 52232909840411) (lf 52232909840411)) (lf 3522857)) (node (node (lf 117108525670533) (lf 1117019159478976552) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819341483) (lf 134706147213392) (lf 12819341483) (lf 12819341483)) (node (lf 7315431461) (lf 999917875538673700) (lf 7315431461) (lf 7315431461)) (lf 3440993)) (node (node (lf 103914654638221) (lf 8043681241621995257920) (lf 103914654638221) (lf 103914654638221)) (node (lf 1630279) (lf 972874285662470152) (lf 1630279) (lf 1630279)) (node (lf 7315742765) (lf 8560289158177139441734) (lf 7315742765) (lf 7315742765)) (lf 981870486713761803))) (node (node (node (lf 11074117765) (lf 1117009263874179079) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663461) (lf 1103492968776024076) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893198023) (lf 7305658332095684329492) (lf 13893198023) (lf 13893198023)) (lf 3211529)) (node (node (lf 1433735) (lf 1035913683047989276) (lf 1433735) (lf 1433735)) (node (lf 11879702695) (lf 1103478676869480486) (lf 11879702695) (lf 11879702695)) (node (lf 761947) (lf 8560027928508030550048) (lf 761947) (lf 761947)) (lf 3326257)) (node (node (lf 14563860617) (lf 900814489246040108) (lf 14563860617) (lf 14563860617)) (node (lf 4362592287) (lf 828743704423596040) (lf 4362592287) (lf 4362592287)) (node (lf 128108608643239) (lf 891803991053746214) (lf 128108608643239) (lf 128108608643239)) (lf 3457387)) (node (node (lf 6375596055) (lf 9150620994035402981440) (lf 6375596055) (lf 6375596055)) (node (lf 927851487757353094) (lf 972886380290555912) (lf 927851487757353094) (lf 927851487757353094)) (lf 1949872) (lf 116557292929064))) (node (node (node (lf 40134926016521) (lf 1053968763756265483) (lf 40134926016521) (lf 40134926016521)) (node (lf 10994736874783047434250) (lf 134700107169812) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14295916739) (lf 118757188567060) (lf 14295916739) (lf 14295916739)) (lf 3178773)) (node (node (lf 5436219409) (lf 105557411659816) (lf 5436219409) (lf 5436219409)) (node (lf 11215908654132681310224) (lf 1103512761998884906) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 778327) (lf 972886381901168672) (lf 778327) (lf 778327)) (lf 3211591)) (node (node (lf 972878685320413320) (lf 9150566939844758159404) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 106115691323553) (lf 7231817306008113594376) (lf 106115691323553) (lf 106115691323553)) (node (lf 8781695141208057757862) (lf 7305766433879904206896) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3506553)) (node (node (lf 4362346527) (lf 981901273039814740) (lf 4362346527) (lf 4362346527)) (node (lf 119310502125765) (lf 6124985642184786214924) (lf 119310502125765) (lf 119310502125765)) (lf 135256306630866) (lf 94563771711499)))) (node (node (node (node (lf 1204357) (lf 128652189450292) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 1103464381204840456) (lf 11476983971) (lf 11476983971)) (node (lf 13893198019) (lf 828752500785184780) (lf 13893198019) (lf 13893198019)) (lf 136904835801273)) (node (node (lf 9887652990688889487364) (lf 774704903586414620) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11068532857727317475340) (lf 1103490770692259866) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 9003002018649834291348) (lf 891795194960723990) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3522845)) (node (node (lf 1220629) (lf 116554004594728) (lf 1220629) (lf 1220629)) (node (lf 16577405095) (lf 134704671522884) (lf 16577405095) (lf 16577405095)) (node (lf 876643) (lf 101166076264484) (lf 876643) (lf 876643)) (lf 3408215)) (node (node (lf 51129505521685) (lf 119852807929908) (lf 51129505521685) (lf 51129505521685)) (node (lf 1613893) (lf 8560027915313891016712) (lf 1613893) (lf 1613893)) (node (lf 13355938164705535475786) (lf 122060287705182) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 105562176487435))) (node (node (node (lf 2483101701) (lf 109960223178824) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 1103512759717183496) (lf 1368103) (lf 1368103)) (node (lf 14765555852) (lf 693635711844433940) (lf 14765555852) (lf 14765555852)) (lf 1720439936224313406)) (node (node (lf 385055) (lf 9150449837458353291292) (lf 385055) (lf 385055)) (node (lf 1433647) (lf 1103478676735262756) (lf 1433647) (lf 1433647)) (node (lf 12765561280206010400794) (lf 891813891624452122) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3309867)) (node (node (lf 10256777031044682629126) (lf 954857684640104492) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12752224426) (lf 1103509466953613406) (lf 12752224426) (lf 12752224426)) (node (lf 1603340847549022244) (lf 8560081975002093977638) (lf 1603340847549022244) (lf 1603340847549022244)) (lf 3375461)) (node (node (lf 8117414157133615939724) (lf 954868679890862144) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 56630151028807) (lf 101164197216264) (lf 56630151028807) (lf 56630151028807)) (node (lf 7449960527) (lf 1044957173837004894) (lf 7449960527) (lf 7449960527)) (lf 1053928081825431563))) (node (node (node (lf 13221798021) (lf 119855827861590) (lf 13221798021) (lf 13221798021)) (node (lf 57727649128487) (lf 1103509461450686476) (lf 57727649128487) (lf 57727649128487)) (node (lf 16040714439) (lf 7305703368091958116372) (lf 16040714439) (lf 16040714439)) (lf 3326217)) (node (node (lf 1695919) (lf 8634058096983858167836) (lf 1695919) (lf 1695919)) (node (lf 12819226795) (lf 134704671277094) (lf 12819226795) (lf 12819226795)) (node (lf 761885) (lf 8191102054232423186464) (lf 761885) (lf 761885)) (lf 3506485)) (node (node (lf 12416360585) (lf 9150485875051465343020) (lf 12416360585) (lf 12416360585)) (node (lf 12953575583) (lf 972858892499451912) (lf 12953575583) (lf 12953575583)) (node (lf 135805324288199) (lf 118758396526630) (lf 135805324288199) (lf 135805324288199)) (lf 3285391)) (node (node (lf 12819112095) (lf 8486457146985404858440) (lf 12819112095) (lf 12819112095)) (node (lf 1035941177349128326) (lf 118756383260680) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 974931) (lf 126452897726504))) (node (node (node (lf 9740205152082650513412) (lf 1117021359509012586) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 15772000427) (lf 1103512760522489876) (lf 15772000427) (lf 15772000427)) (node (lf 981901281160872082) (lf 8560289130689348747284) (lf 981901281160872082) (lf 981901281160872082)) (lf 3162391)) (node (node (lf 10805715081) (lf 126450682724392) (lf 10805715081) (lf 10805715081)) (node (lf 106114751766673) (lf 134701986218032) (lf 106114751766673) (lf 106114751766673)) (node (lf 6376087639) (lf 999917875270238240) (lf 6376087639) (lf 6376087639)) (lf 3342663)) (node (node (lf 10404368998033136959498) (lf 954868679756480564) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 869299194305118384) (lf 6125039683181291503624) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1908841) (lf 8191246178216592326704) (lf 1908841) (lf 1908841)) (lf 3375485)) (node (node (lf 10625612834976808796176) (lf 8634058127770183745620) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 119310502125705) (lf 7010429357724455305228) (lf 119310502125705) (lf 119310502125705)) (lf 991351) (lf 1053936877918584839))))) (node (node (node (node (node (lf 286725) (lf 105557411659787) (lf 286725) (lf 286725)) (node (lf 106113677893777) (lf 1053962166686400598) (lf 106113677893777) (lf 106113677893777)) (node (lf 128107668906121) (lf 972858892767887372) (lf 128107668906121) (lf 128107668906121)) (lf 7986798679)) (node (node (lf 106507) (lf 900805692213231644) (lf 106507) (lf 106507)) (node (lf 1417261) (lf 134702523662358) (lf 1417261) (lf 1417261)) (node (lf 12544200348022960848916) (lf 720658409120333846) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3326231)) (node (node (lf 1543675923) (lf 105558888153128) (lf 1543675923) (lf 1543675923)) (node (lf 3557187619) (lf 134703463465030) (lf 3557187619) (lf 3557187619)) (node (lf 14966964382) (lf 7305676355290286866468) (lf 14966964382) (lf 14966964382)) (lf 3342667)) (node (node (lf 120407060603027) (lf 1116998268757737524) (lf 120407060603027) (lf 120407060603027)) (node (lf 5033730115) (lf 7231844327605877866504) (lf 5033730115) (lf 5033730115)) (node (lf 8121032745) (lf 891820490707484740) (lf 8121032745) (lf 8121032745)) (lf 3506557))) (node (node (node (lf 1597575) (lf 954868679756480523) (lf 1597575) (lf 1597575)) (node (lf 3557072931) (lf 1103475376321282056) (lf 3557072931) (lf 3557072931)) (node (lf 15772377291) (lf 891813890684928012) (lf 15772377291) (lf 15772377291)) (lf 893021)) (node (node (lf 95118293049477) (lf 900805692213329948) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915460059301) (lf 134702523744288) (lf 103915460059301) (lf 103915460059301)) (node (lf 12618104419007622332438) (lf 6272613645666841002010) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3211559)) (node (node (lf 10182836931262867980292) (lf 119852807929896) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135252682408086) (lf 1103509465343000646) (lf 135252682408086) (lf 135252682408086)) (node (lf 15504007331) (lf 882795692287361060) (lf 15504007331) (lf 15504007331)) (lf 3440987)) (node (node (lf 10478164982626875768844) (lf 1053962166686400564) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 11953868501719538221060) (lf 972868788104249352) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 129207851638955) (lf 118760409792580) (lf 129207851638955) (lf 129207851638955)) (lf 774704906874748956))) (node (node (node (lf 2483200005) (lf 1117002666804314119) (lf 2483200005) (lf 2483200005)) (node (lf 10847144904496058220550) (lf 1103472078054785036) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7449747535) (lf 8191075026037589147668) (lf 7449747535) (lf 7449747535)) (lf 3260675)) (node (node (lf 1187975) (lf 9150485866255372320796) (lf 1187975) (lf 1187975)) (node (lf 3154468903) (lf 1103492970386636836) (lf 3154468903) (lf 3154468903)) (node (lf 122610245001371) (lf 8191246166121964421146) (lf 122610245001371) (lf 122610245001371)) (lf 3457325)) (node (node (lf 1302679) (lf 7379562415175108132908) (lf 1302679) (lf 1302679)) (node (lf 1548461) (lf 6272523563778688778248) (lf 1548461) (lf 1548461)) (node (lf 57731273252903) (lf 101166210482214) (lf 57731273252903) (lf 57731273252903)) (lf 3539301)) (node (node (lf 2214846487) (lf 981890277923536960) (lf 2214846487) (lf 2214846487)) (node (lf 98531217785703672605851654) (lf 7305793433487435923464) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040911055) (lf 9060122664))) (node (node (node (lf 581639) (lf 136347495612427) (lf 581639) (lf 581639)) (node (lf 57727649128457) (lf 1103475377126588436) (lf 57727649128457) (lf 57727649128457)) (node (lf 1513254010252492816) (lf 882786896194338836) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3326221)) (node (node (lf 3288473613) (lf 864785690750451752) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 1103489672254357546) (lf 1450033) (lf 1450033)) (node (lf 1810645) (lf 101165807829024) (lf 1810645) (lf 1810645)) (lf 3408193)) (node (node (lf 14564139169) (lf 9150539918246993887276) (lf 14564139169) (lf 14564139169)) (node (lf 35738356162593) (lf 7231799291609604079624) (lf 35738356162593) (lf 35738356162593)) (node (lf 127008828350631) (lf 891813892698193962) (lf 127008828350631) (lf 127008828350631)) (lf 3391859)) (node (node (lf 12819095703) (lf 1053952271081717832) (lf 12819095703) (lf 12819095703)) (node (lf 57729796874311) (lf 1044953869933412360) (lf 57729796874311) (lf 57729796874311)) (lf 1666396739890462770) (lf 136347495235595)))) (node (node (node (node (lf 548875) (lf 116553870114827) (lf 548875) (lf 548875)) (node (lf 2885984291) (lf 1117021358502264918) (lf 2885984291) (lf 2885984291)) (node (lf 1044953874296258696) (lf 675616915288408076) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 2039929)) (node (node (lf 1155211) (lf 1035913683047612444) (lf 1155211) (lf 1155211)) (node (lf 26941055082509) (lf 134700241387542) (lf 26941055082509) (lf 26941055082509)) (node (lf 117112149942421) (lf 828753600967917590) (lf 117112149942421) (lf 117112149942421)) (lf 3277083)) (node (node (lf 10134659219) (lf 1116998268757737512) (lf 10134659219) (lf 10134659219)) (node (lf 169328347856916) (lf 134705074077790) (lf 169328347856916) (lf 169328347856916)) (node (lf 193520355475536) (lf 792723699739787300) (lf 193520355475536) (lf 193520355475536)) (lf 3342673)) (node (node (lf 14698111123) (lf 1053952271081603124) (lf 14698111123) (lf 14698111123)) (node (lf 14161584323) (lf 972865489569316872) (lf 14161584323) (lf 14161584323)) (node (lf 16712016103) (lf 108863999836230) (lf 16712016103) (lf 16712016103)) (lf 3408255))) (node (node (node (lf 1335443) (lf 981890277923356683) (lf 1335443) (lf 1335443)) (node (lf 3557138469) (lf 1103489669972656136) (lf 3557138469) (lf 3557138469)) (node (lf 13624713357) (lf 8191246158425383026700) (lf 13624713357) (lf 13624713357)) (lf 1810621)) (node (node (lf 6346382602072256233604) (lf 1053928081825628188) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390243469) (lf 134700912476192) (lf 97318390243469) (lf 97318390243469)) (node (lf 16711885001) (lf 6272640667264605274138) (lf 16711885001) (lf 16711885001)) (lf 3326247)) (node (node (lf 117108525670547) (lf 1035947767908483112) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711688377) (lf 16443441232) (lf 16711688377) (lf 16711688377)) (node (lf 7315726405) (lf 8191246171619522560036) (lf 7315726405) (lf 7315726405)) (lf 3318163)) (node (node (lf 121506572230805) (lf 1117021358502264884) (lf 121506572230805) (lf 121506572230805)) (node (lf 13490495621) (lf 828759097586614280) (lf 13490495621) (lf 13490495621)) (node (lf 129207784521898) (lf 118760544010310) (lf 129207784521898) (lf 129207784521898)) (lf 864776894657298443))) (node (node (node (lf 11074084997) (lf 1035944469373550603) (lf 11074084997) (lf 11074084997)) (node (lf 15503515811) (lf 1103486371706159116) (lf 15503515811) (lf 15503515811)) (node (lf 6375989319) (lf 738671708118220820) (lf 6375989319) (lf 6375989319)) (lf 3449251)) (node (node (lf 1302667) (lf 8634031075386093895708) (lf 1302667) (lf 1302667)) (node (lf 7449468967) (lf 1103509463061299236) (lf 7449468967) (lf 7449468967)) (node (lf 999920078253801626) (lf 738678305187987488) (lf 999920078253801626) (lf 999920078253801626)) (lf 3211569)) (node (node (lf 12416458903) (lf 8633941012189639344172) (lf 12416458903) (lf 12416458903)) (node (lf 12684992669) (lf 630578719991365640) (lf 12684992669) (lf 12684992669)) (node (lf 108203214782563847118798886) (lf 1071957877524906022) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359083)) (node (node (lf 4228112411) (lf 8486484164185122619456) (lf 4228112411) (lf 4228112411)) (node (lf 127007083520195) (lf 8560172030501967134728) (lf 127007083520195) (lf 127007083520195)) (lf 16040927409) (lf 109960223064104))) (node (node (node (lf 1630343) (lf 1053962166686400523) (lf 1630343) (lf 1630343)) (node (lf 58827026571307) (lf 1103489670777962516) (lf 58827026571307) (lf 58827026571307)) (node (lf 6107619411) (lf 972886381095862292) (lf 6107619411) (lf 6107619411)) (lf 3260687)) (node (node (lf 5435957257) (lf 981879282806915112) (lf 5435957257) (lf 5435957257)) (node (lf 91880723694654925561987088) (lf 134704671309866) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6376087639) (lf 972885282389524512) (lf 6376087639) (lf 6376087639)) (lf 3547567)) (node (node (lf 972878685320429716) (lf 1116987273641639980) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 175926222913568) (lf 8191029983444245594120) (lf 175926222913568) (lf 175926222913568)) (node (lf 135805189808295) (lf 891813893100847152) (lf 135805189808295) (lf 135805189808295)) (lf 3424633)) (node (node (lf 1318945) (lf 9150566955237920948296) (lf 1318945) (lf 1318945)) (node (lf 44535120437257) (lf 5682263784414951669772) (lf 44535120437257) (lf 44535120437257)) (lf 2023651) (lf 864785690750451723)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119852807651339) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 9150639029324633423974) (lf 11208532131) (lf 11208532131)) (node (lf 12175328513094792527882) (lf 7305631306099873546252) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 25233924200)) (node (node (lf 1155085) (lf 7084324429206577840156) (lf 1155085) (lf 1155085)) (node (lf 11068262641749675245580) (lf 1103472078994309146) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 9003002018649834406084) (lf 891813891356016662) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3440925)) (node (node (lf 14161207443) (lf 1035937872303685672) (lf 14161207443) (lf 14161207443)) (node (lf 12819308695) (lf 134704671473726) (lf 12819308695) (lf 12819308695)) (node (lf 193520221159456) (lf 882806693040783396) (lf 193520221159456) (lf 193520221159456)) (lf 3490133)) (node (node (lf 18143888236557) (lf 1035944469373550644) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235342531) (lf 6493992579054663139336) (lf 15235342531) (lf 15235342531)) (node (lf 1925227) (lf 111063023091786) (lf 1925227) (lf 1925227)) (lf 3539327))) (node (node (node (lf 1089541) (lf 1116998269764829248) (lf 1089541) (lf 1089541)) (node (lf 94569074278532) (lf 134704671031304) (lf 94569074278532) (lf 94569074278532)) (node (lf 13557596300) (lf 675621313334919188) (lf 13557596300) (lf 13557596300)) (lf 210014640652350)) (node (node (lf 253963) (lf 864776896133988380) (lf 253963) (lf 253963)) (node (lf 846773498580123788) (lf 1103512761327796256) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12765570287955625001034) (lf 828755800259641370) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3162411)) (node (node (lf 954848892909928580) (lf 1117021358502264872) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819341467) (lf 134705074339934) (lf 12819341467) (lf 12819341467)) (node (lf 1603340847951921220) (lf 828755801064947750) (lf 1603340847951921220) (lf 1603340847951921220)) (lf 3490145)) (node (node (lf 6936696433977169445004) (lf 8486403099391829803072) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 47833655337027) (lf 8560081958509419560968) (lf 47833655337027) (lf 47833655337027)) (node (lf 892973) (lf 999917878088810570) (lf 892973) (lf 892973)) (lf 1035913685262712860))) (node (node (node (lf 13221601413) (lf 1117009264881107028) (lf 13221601413) (lf 13221601413)) (node (lf 22542605918217) (lf 134699570298892) (lf 22542605918217) (lf 22542605918217)) (node (lf 14966972619) (lf 747678907372978196) (lf 14966972619) (lf 14966972619)) (lf 3227913)) (node (node (lf 1695879) (lf 1053928081825906716) (lf 1695879) (lf 1695879)) (node (lf 12819243183) (lf 134702523793446) (lf 12819243183) (lf 12819243183)) (node (lf 6241869909) (lf 828753601639006240) (lf 6241869909) (lf 6241869909)) (lf 3391797)) (node (node (lf 14564139159) (lf 8043681230626878980140) (lf 14564139159) (lf 14564139159)) (node (lf 1432179870104141854) (lf 7231790284410349322248) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 135805726957799) (lf 972886382303821862) (lf 135805726957799) (lf 135805726957799)) (lf 3539307)) (node (node (lf 6375858207) (lf 9150639008433912496192) (lf 6375858207) (lf 6375858207)) (node (lf 8486430125394151096454) (lf 8191246156226359771144) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15973810352) (lf 116553870016523))) (node (node (node (lf 9740061023700435124228) (lf 1117019160485757030) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11745468587) (lf 134704671129620) (lf 11745468587) (lf 11745468587)) (node (lf 14295916691) (lf 1044916484390387732) (lf 14295916691) (lf 14295916691)) (lf 3195157)) (node (node (lf 9731940489) (lf 109955995041832) (lf 9731940489) (lf 9731940489)) (node (lf 106114751783085) (lf 1103489672657010736) (lf 106114751783085) (lf 106114751783085)) (node (lf 6376054815) (lf 8191246169420499304480) (lf 6376054815) (lf 6376054815)) (lf 3227975)) (node (node (lf 1269787) (lf 9150620983040286703660) (lf 1269787) (lf 1269787)) (node (lf 106115557171377) (lf 693629114774667272) (lf 106115557171377) (lf 106115557171377)) (node (lf 9076843046387410583718) (lf 882802289357127728) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3539321)) (node (node (lf 2214830097) (lf 1035944469373567060) (lf 2214830097) (lf 2214830097)) (node (lf 128106595147973) (lf 6272559594774731063308) (lf 128106595147973) (lf 128106595147973)) (lf 2040053) (lf 981879285827190828)))) (node (node (node (node (lf 1335429) (lf 136348502523956) (lf 1335429) (lf 1335429)) (node (lf 15235080355) (lf 1103466580228128776) (lf 15235080355) (lf 15235080355)) (node (lf 14698537163) (lf 738667310071709708) (lf 14698537163) (lf 14698537163)) (lf 1121531563521933528)) (node (node (lf 9731940485) (lf 8043555121041219354652) (lf 9731940485) (lf 9731940485)) (node (lf 11068532859376786243596) (lf 134704671178778) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 47834326425623) (lf 972886381230080022) (lf 47834326425623) (lf 47834326425623)) (lf 3178785)) (node (node (lf 46732801122323) (lf 981901273039798312) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819161239) (lf 1103509465208782916) (lf 12819161239) (lf 12819161239)) (node (lf 811043) (lf 118759605174308) (lf 811043) (lf 811043)) (lf 3424599)) (node (node (lf 51129505521677) (lf 126450683002932) (lf 51129505521677) (lf 51129505521677)) (node (lf 4899512387) (lf 6494001586253917896712) (lf 4899512387) (lf 4899512387)) (node (lf 13355938164705535475754) (lf 891817185193279550) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 9060401163))) (node (node (node (lf 4630585349) (lf 109960491614280) (lf 4630585349) (lf 4630585349)) (node (lf 56627600613411) (lf 1103463281961631756) (lf 56627600613411) (lf 56627600613411)) (node (lf 1695823) (lf 6051252713483388846100) (lf 1695823) (lf 1695823)) (lf 3162371)) (node (node (lf 647199) (lf 900805693153017884) (lf 647199) (lf 647199)) (node (lf 3288719403) (lf 134702523777060) (lf 3288719403) (lf 3288719403)) (node (lf 12765570287405265141786) (lf 101165405175834) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3326251)) (node (node (lf 1252047977422446598) (lf 94563771777068) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 12752224410) (lf 5460866824533992112136) (lf 12752224410) (lf 12752224410)) (node (lf 1603340847951675428) (lf 855785095410728998) (lf 1603340847951675428) (lf 1603340847951675428)) (lf 3391845)) (node (node (lf 8117414155484147122316) (lf 8043735284817523802176) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 56630687899719) (lf 118759604944904) (lf 56630687899719) (lf 56630687899719)) (lf 13503516619794991923246) (lf 1116978478555529244))) (node (node (node (lf 1105927) (lf 126452897726550) (lf 1105927) (lf 1105927)) (node (lf 57727112241161) (lf 1103512759985618956) (lf 57727112241161) (lf 57727112241161)) (node (lf 16040845519) (lf 792714903646765076) (lf 16040845519) (lf 16040845519)) (lf 3178765)) (node (node (lf 7600842271574581133446) (lf 9150566931048665137180) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040452267) (lf 1103503965637296166) (lf 16040452267) (lf 16040452267)) (node (lf 6241820701) (lf 7305676353091263610912) (lf 6241820701) (lf 6241820701)) (lf 3522869)) (node (node (lf 14563844233) (lf 954857684774584364) (lf 14563844233) (lf 14563844233)) (node (lf 12953575583) (lf 8191020976244990836744) (lf 12953575583) (lf 12953575583)) (node (lf 135805324288167) (lf 999890383050244134) (lf 135805324288167) (lf 135805324288167)) (lf 3309935)) (node (node (lf 14966595743) (lf 8634031099575349706824) (lf 14966595743) (lf 14966595743)) (node (lf 1646665) (lf 999873890375827464) (lf 1646665) (lf 1646665)) (lf 974899) (lf 126450682626059))) (node (node (node (lf 9740205152083120300038) (lf 1117021358502264843) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11745452195) (lf 1103469879702585366) (lf 11745452195) (lf 11745452195)) (node (lf 1744981) (lf 6272586621870053474326) (lf 1744981) (lf 1744981)) (lf 3211543)) (node (node (lf 11879456905) (lf 128649974415400) (lf 11879456905) (lf 11879456905)) (node (lf 12953460909) (lf 134704671359024) (lf 12953460909) (lf 12953460909)) (node (lf 14967062734) (lf 6494001601647080685604) (lf 14967062734) (lf 14967062734)) (lf 3162443)) (node (node (lf 87421711769747) (lf 105558888153140) (lf 87421711769747) (lf 87421711769747)) (node (lf 869299194305118368) (lf 6272613635771236352008) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 8121032807) (lf 909823887121399856) (lf 8121032807) (lf 8121032807)) (lf 3391869)) (node (node (lf 10805829789) (lf 9150566961834990714964) (lf 10805829789) (lf 10805829789)) (node (lf 128106595147913) (lf 7231790286609372577804) (lf 128106595147913) (lf 128106595147913)) (lf 8121147495) (lf 1116987274648551468))))) (node (node (node (node (node (lf 548869) (lf 109960223064116) (lf 548869) (lf 548869)) (node (lf 864779649745649808) (lf 1117012562409111638) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1044953874296258756) (lf 8191020978444014092300) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 16712130791)) (node (node (lf 221195) (lf 954848888546983964) (lf 221195) (lf 221195)) (node (lf 26941055131685) (lf 1103486372377247766) (lf 26941055131685) (lf 26941055131685)) (node (lf 1531274456545656852) (lf 8191075027137100775446) (lf 1531274456545656852) (lf 1531274456545656852)) (lf 3162395)) (node (node (lf 1812111379) (lf 981890277923356712) (lf 1812111379) (lf 1812111379)) (node (lf 3557187603) (lf 134703731900490) (lf 3557187603) (lf 3557187603)) (node (lf 122610177917086) (lf 7453250307880231714852) (lf 122610177917086) (lf 122610177917086)) (lf 3178833)) (node (node (lf 14698127515) (lf 109956934729780) (lf 14698127515) (lf 14698127515)) (node (lf 5033746499) (lf 7305631303900850290696) (lf 5033746499) (lf 5033746499)) (node (lf 7047028777) (lf 107764488208452) (lf 7047028777) (lf 7047028777)) (lf 3539325))) (node (node (node (lf 1204363) (lf 105562176667712) (lf 1204363) (lf 1204363)) (node (lf 29140078370853) (lf 1103478674856214536) (lf 29140078370853) (lf 29140078370853)) (node (lf 129207314768067) (lf 101164465651724) (lf 129207314768067) (lf 129207314768067)) (lf 25502253148)) (node (node (lf 10537246853) (lf 954848888547082268) (lf 10537246853) (lf 10537246853)) (node (lf 95119232770189) (lf 1103486373048336416) (lf 95119232770189) (lf 95119232770189)) (node (lf 136903762026697) (lf 7305631313796454940698) (lf 136903762026697) (lf 136903762026697)) (lf 3227943)) (node (node (lf 10182981046450943836164) (lf 126450683002920) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135252279607446) (lf 1103512763877933126) (lf 135252279607446) (lf 135252279607446)) (node (lf 15772442819) (lf 8191237164420267802660) (lf 15772442819) (lf 15772442819)) (lf 3473755)) (node (node (lf 88521223397517) (lf 1117012562409111604) (lf 88521223397517) (lf 88521223397517)) (node (lf 13490495683) (lf 8191102041038283653128) (lf 13490495683) (lf 13490495683)) (node (lf 130857656139978) (lf 1044942872669454404) (lf 130857656139978) (lf 130857656139978)) (lf 774704900767711243))) (node (node (node (lf 4630683653) (lf 1117002667811340360) (lf 4630683653) (lf 4630683653)) (node (lf 10847144907794660253702) (lf 1103473177566429196) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5302214727) (lf 8560009907512451268628) (lf 5302214727) (lf 5302214727)) (lf 3285391)) (node (node (lf 1302673) (lf 954848888681562140) (lf 1302673) (lf 1302673)) (node (lf 4228243499) (lf 134701180911652) (lf 4228243499) (lf 4228243499)) (node (lf 120410684874907) (lf 999917874867585050) (lf 120410684874907) (lf 120410684874907)) (lf 3506477)) (node (node (lf 12416376981) (lf 7822284272944942678060) (lf 12416376981) (lf 12416376981)) (node (lf 1548445) (lf 828739306377019400) (lf 1548445) (lf 1548445)) (node (lf 56631493189671) (lf 118759605190694) (lf 56631493189671) (lf 56631493189671)) (lf 3359079)) (node (node (lf 4228128799) (lf 1035933474257289280) (lf 4228128799) (lf 4228128799)) (node (lf 98531217821732469624815622) (lf 882780299124572168) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16040911023) (lf 3489988619))) (node (node (node (lf 1122439) (lf 1035947770123173978) (lf 1122439) (lf 1122439)) (node (lf 10920940892388331929636) (lf 1103478675661520916) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1728595) (lf 8191237155624174780436) (lf 1728595) (lf 1728595)) (lf 3162383)) (node (node (lf 5435957261) (lf 900814488306286632) (lf 5435957261) (lf 5435957261)) (node (lf 35737416622121) (lf 1103490771766001706) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832803997) (lf 7305766425083811184672) (lf 14832803997) (lf 14832803997)) (lf 3440961)) (node (node (lf 14564139145) (lf 981879282807259180) (lf 14564139145) (lf 14564139145)) (node (lf 175926223028272) (lf 7305586267904576503816) (lf 175926223028272) (lf 175926223028272)) (node (lf 135805726941383) (lf 101166478917674) (lf 135805726941383) (lf 135805726941383)) (lf 3252619)) (node (node (lf 14966579351) (lf 1117002666804428872) (lf 14966579351) (lf 14966579351)) (node (lf 44535120453641) (lf 1071975467697684488) (lf 44535120453641) (lf 44535120453641)) (lf 2023669) (lf 94567060111404)))) (node (node (node (node (lf 286739) (lf 9060401204) (lf 286739) (lf 286739)) (node (lf 2886000675) (lf 8634112174264247173210) (lf 2886000675) (lf 2886000675)) (node (lf 1044953874296242312) (lf 6272586616372495335436) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 206716307161192)) (node (node (lf 1269899) (lf 1053928081825529884) (lf 1269899) (lf 1269899)) (node (lf 59926672416805) (lf 134704671146006) (lf 59926672416805) (lf 59926672416805)) (node (lf 121510599237829) (lf 747680006884605974) (lf 121510599237829) (lf 121510599237829)) (lf 3326235)) (node (node (lf 10403094675) (lf 954873077803057192) (lf 10403094675) (lf 10403094675)) (node (lf 1387137825643986964) (lf 134705745166440) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 193520355475488) (lf 972874287541518372) (lf 193520355475488) (lf 193520355475488)) (lf 3375445)) (node (node (lf 8043492070650799079562) (lf 1117002666804314164) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235326147) (lf 8191075019440519381000) (lf 15235326147) (lf 15235326147)) (node (lf 15638257865) (lf 118760544862278) (lf 15638257865) (lf 15638257865)) (lf 3441023))) (node (node (node (lf 1597587) (lf 1035933476472012864) (lf 1597587) (lf 1597587)) (node (lf 3557072901) (lf 1103490769484300296) (lf 3557072901) (lf 3557072901)) (node (lf 14832722061) (lf 999876089399083020) (lf 14832722061) (lf 14832722061)) (lf 16376365244)) (node (node (lf 139275) (lf 1116978477548339228) (lf 139275) (lf 139275)) (node (lf 103915728511117) (lf 134704671227936) (lf 103915728511117) (lf 103915728511117)) (node (lf 136354006204616) (lf 828753601236353050) (lf 136354006204616) (lf 136354006204616)) (lf 3408169)) (node (node (lf 14295474325) (lf 1053962166686400552) (lf 14295474325) (lf 14295474325)) (node (lf 2039993) (lf 134705073340496) (lf 2039993) (lf 2039993)) (node (lf 7315726373) (lf 118758262308900) (lf 7315726373) (lf 7315726373)) (lf 3375457)) (node (node (lf 103914386186381) (lf 7822320312737077985344) (lf 103914386186381) (lf 103914386186381)) (node (lf 14295801989) (lf 7231916385199915925512) (lf 14295801989) (lf 14295801989)) (node (lf 1071985919098699946) (lf 999917877820375110) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 954848891969896476))) (node (node (node (lf 13221568645) (lf 1053958870097805396) (lf 13221568645) (lf 13221568645)) (node (lf 15503581351) (lf 1103489670241091596) (lf 15503581351) (lf 15503581351)) (node (lf 7449731143) (lf 8191093040436098662420) (lf 7449731143) (lf 7449731143)) (lf 3383707)) (node (node (lf 1695883) (lf 9150539909450900865052) (lf 1695883) (lf 1695883)) (node (lf 7449600047) (lf 1103512761596231716) (lf 7449600047) (lf 7449600047)) (node (lf 990912328639266970) (lf 972867690203217952) (lf 990912328639266970) (lf 990912328639266970)) (lf 3244337)) (node (node (lf 14563942551) (lf 9150449846254446313516) (lf 14563942551) (lf 14563942551)) (node (lf 1564735) (lf 972854494452875272) (lf 1564735) (lf 1564735)) (node (lf 131407277777123) (lf 8191210143922015158310) (lf 131407277777123) (lf 131407277777123)) (lf 3391851)) (node (node (lf 6375596059) (lf 8634058116775067467840) (lf 6375596059) (lf 6375596059)) (node (lf 127007486189767) (lf 8781532959386884407304) (lf 127007486189767) (lf 127007486189767)) (lf 1949928) (lf 109955994943499))) (node (node (node (lf 1122313) (lf 1117012563415990362) (lf 1122313) (lf 1122313)) (node (lf 10994466657705893576714) (lf 1103490770289606676) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5839151123) (lf 8191246162823429537812) (lf 5839151123) (lf 5839151123)) (lf 3293455)) (node (node (lf 3288604689) (lf 1053936877918584872) (lf 3288604689) (lf 3288604689)) (node (lf 11215841098488869093392) (lf 1103503965905731626) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 778331) (lf 8191237162221244547104) (lf 778331) (lf 778331)) (lf 3195205)) (node (node (lf 972878684649324680) (lf 8486484153190006341676) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 106115691421881) (lf 5903651732698609958920) (lf 106115691421881) (lf 106115691421881)) (node (lf 9076870068535266394310) (lf 101166881570864) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3449251)) (node (node (lf 35736342749213) (lf 9150620998433449492552) (lf 35736342749213) (lf 35736342749213)) (node (lf 57729259970569) (lf 5903624713299868942348) (lf 57729259970569) (lf 57729259970569)) (lf 2023635) (lf 900814488306286599)))) (node (node (node (node (lf 1106053) (lf 126450682724363) (lf 1106053) (lf 1106053)) (node (lf 11476967587) (lf 1103458883646619656) (lf 11476967587) (lf 11476967587)) (node (lf 12175328519692063694858) (lf 720652911562194956) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 136905775456473)) (node (node (lf 80999653353768227677749252) (lf 7379472334386467536924) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068532859376786292772) (lf 1103473178505953306) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 9003002018649834406036) (lf 101165136740374) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3473693)) (node (node (lf 14161240211) (lf 1053952271081603112) (lf 14161240211) (lf 14161240211)) (node (lf 16577454265) (lf 1103490773510832196) (lf 16577454265) (lf 16577454265)) (node (lf 1859683) (lf 891813892295540772) (lf 1859683) (lf 1859683)) (lf 3539285)) (node (node (lf 15944730714125) (lf 1053958868151468084) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161633475) (lf 828752500516749320) (lf 14161633475) (lf 14161633475)) (node (lf 59930564976683) (lf 14497022032) (lf 59930564976683) (lf 59930564976683)) (lf 85770966892555))) (node (node (node (lf 872488965) (lf 1116998268757737483) (lf 872488965) (lf 872488965)) (node (lf 11074289796) (lf 1103503963624030216) (lf 11074289796) (lf 11074289796)) (node (lf 14765605004) (lf 7305604288900155785236) (lf 14765605004) (lf 14765605004)) (lf 210014640521278)) (node (node (lf 385035) (lf 8043645193033766928412) (lf 385035) (lf 385035)) (node (lf 846771849111306380) (lf 1103473179177041956) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12765570287955625000986) (lf 7453250302382673575962) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3195179)) (node (node (lf 1237015) (lf 864785690750517292) (lf 1237015) (lf 1237015)) (node (lf 12684976283) (lf 134705745428584) (lf 12684976283) (lf 12684976283)) (node (lf 1603340847951921188) (lf 828759099599880230) (lf 1603340847951921188) (lf 1603340847951921188)) (lf 3514795)) (node (node (lf 8117288054694580748428) (lf 8633977051981774651456) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 56629748359235) (lf 882806691161735176) (lf 56629748359235) (lf 56629748359235)) (node (lf 1957999) (lf 122060286967888) (lf 1957999) (lf 1957999)) (lf 1035913683047514123))) (node (node (node (lf 11074183301) (lf 1117009263874179083) (lf 11074183301) (lf 11074183301)) (node (lf 57727112241189) (lf 134704671064076) (lf 57727112241189) (lf 57727112241189)) (node (lf 16040714443) (lf 8191102047635353419796) (lf 16040714443) (lf 16040714443)) (lf 3260681)) (node (node (lf 1433759) (lf 1116978477548617756) (lf 1433759) (lf 1433759)) (node (lf 16040468655) (lf 1103490771497566246) (lf 16040468655) (lf 16040468655)) (node (lf 6241869853) (lf 7305658338692754096160) (lf 6241869853) (lf 6241869853)) (lf 3424565)) (node (node (lf 12416458901) (lf 8486403088396713525292) (lf 12416458901) (lf 12416458901)) (node (lf 1581247) (lf 7305577260705321746440) (lf 1581247) (lf 1581247)) (node (lf 131407277777095) (lf 8191246172719034187814) (lf 131407277777095) (lf 131407277777095)) (lf 3162479)) (node (node (lf 10805829787) (lf 954873077937373256) (lf 10805829787) (lf 10805829787)) (node (lf 1035937878814244998) (lf 8560181037701221892104) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1900720) (lf 9060401192))) (node (node (node (lf 9740205138888510980100) (lf 1117019159478976523) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11611234467) (lf 1103503964429336596) (lf 11611234467) (lf 11611234467)) (node (lf 14698569923) (lf 1071938082557263892) (lf 14698569923) (lf 14698569923)) (lf 3227925)) (node (node (lf 10805715085) (lf 5771788328) (lf 10805715085) (lf 10805715085)) (node (lf 11879702701) (lf 1103490772168654896) (lf 11879702701) (lf 11879702701)) (node (lf 778319) (lf 909815091028377632) (lf 778319) (lf 778319)) (lf 3260743)) (node (node (lf 10404098780955983101962) (lf 9150638997438796218412) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115557171361) (lf 972862191034384392) (lf 106115557171361) (lf 106115557171361)) (node (lf 9076870068535266164902) (lf 891809488611885104) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3187075)) (node (node (lf 4362346525) (lf 1053958868151484500) (lf 4362346525) (lf 4362346525)) (node (lf 110514274869385) (lf 6493920523659648335884) (lf 110514274869385) (lf 110514274869385)) (lf 2007253) (lf 981879282806915083)))) (node (node (node (node (lf 1597573) (lf 136347495333899) (lf 1597573) (lf 1597573)) (node (lf 15235113123) (lf 1103469878763061256) (lf 15235113123) (lf 15235113123)) (node (lf 15772278987) (lf 828753600296828940) (lf 15772278987) (lf 15772278987)) (lf 1121531563521933496)) (node (node (lf 95118293082253) (lf 8486276978811053899804) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292645) (lf 1103472079396962336) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232641372183) (lf 8191246163922941165590) (lf 52232641372183) (lf 52232641372183)) (lf 3244321)) (node (node (lf 29139004465157) (lf 1035944469373550632) (lf 29139004465157) (lf 29139004465157)) (node (lf 16577257623) (lf 134703462613062) (lf 16577257623) (lf 16577257623)) (node (lf 7181492323) (lf 999900283352629284) (lf 7181492323) (lf 7181492323)) (lf 3490135)) (node (node (lf 10478164982626875818004) (lf 128649974693940) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 5704818755) (lf 828753600028393480) (lf 5704818755) (lf 5704818755)) (node (lf 13355929156955920744490) (lf 972886383914434622) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 136348502523915))) (node (node (node (lf 1409392645) (lf 1035937872303685643) (lf 1409392645) (lf 1409392645)) (node (lf 56628003282983) (lf 1103464381473275916) (lf 56628003282983) (lf 56628003282983)) (node (lf 5436465227) (lf 7010483405318030360596) (lf 5436465227) (lf 5436465227)) (lf 3187075)) (node (node (lf 647215) (lf 8043681221830785957916) (lf 647215) (lf 647215)) (node (lf 3288719399) (lf 1103486373316771876) (lf 3288719399) (lf 3288719399)) (node (lf 122610379350171) (lf 7305793443383040573466) (lf 122610379350171) (lf 122610379350171)) (lf 3375405)) (node (node (lf 10256777031044682629126) (lf 981879282806980652) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12617859226) (lf 5534653800828964536328) (lf 12617859226) (lf 12617859226)) (node (lf 1892455) (lf 882806693175001126) (lf 1892455) (lf 1892455)) (lf 3424613)) (node (node (lf 8117414157133615890572) (lf 8486457142587358347328) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 56630687883331) (lf 999900281473581064) (lf 56630687883331) (lf 56630687883331)) (lf 16040943847) (lf 1116978477548142603))) (node (node (node (lf 73735) (lf 126450683002891) (lf 73735) (lf 73735)) (node (lf 26940786647049) (lf 1103469879568367636) (lf 26940786647049) (lf 26940786647049)) (node (lf 1071978770998051014) (lf 891813891221798932) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 3195149)) (node (node (lf 1187857) (lf 8634112140179386712092) (lf 1187857) (lf 1187857)) (node (lf 12819226791) (lf 1103512761730449446) (lf 12819226791) (lf 12819226791)) (node (lf 14832853205) (lf 7305703374689027883040) (lf 14832853205) (lf 14832853205)) (lf 3309887)) (node (node (lf 14564139157) (lf 8043735273822407524396) (lf 14564139157) (lf 14564139157)) (node (lf 1564847) (lf 5903633718300100444168) (lf 1564847) (lf 1564847)) (node (lf 128108608413863) (lf 1044926379995037734) (lf 128108608413863) (lf 128108608413863)) (lf 3342703)) (node (node (lf 10671579287) (lf 9150539933640156676168) (lf 10671579287) (lf 10671579287)) (node (lf 44535120453701) (lf 1044909887320621064) (lf 44535120453701) (lf 44535120453701)) (lf 811091) (lf 126453166161960))) (node (node (node (lf 13490069641) (lf 774704900767809564) (lf 13490069641) (lf 13490069641)) (node (lf 15772016811) (lf 1103472078725873686) (lf 15772016811) (lf 15772016811)) (node (lf 46734814781461) (lf 7305604289999667413014) (lf 46734814781461) (lf 46734814781461)) (lf 3227927)) (node (node (lf 11879587985) (lf 136347495333928) (lf 11879587985) (lf 11879587985)) (node (lf 11879686289) (lf 1103503966308384816) (lf 11879686289) (lf 11879686289)) (node (lf 122610177917086) (lf 828753601907441700) (lf 122610177917086) (lf 122610177917086)) (lf 3195211)) (node (node (lf 10671595675) (lf 981890277923356724) (lf 10671595675) (lf 10671595675)) (node (lf 869299194305052832) (lf 6493974564656153624584) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7047274569) (lf 118759067615280) (lf 7047274569) (lf 7047274569)) (lf 3416479)) (node (node (lf 12953329823) (lf 9150621005030519259220) (lf 12953329823) (lf 12953329823)) (node (lf 128107668906181) (lf 7305577262904345001996) (lf 128107668906181) (lf 128107668906181)) (lf 8121147479) (lf 1116987273641295883))))))
set_option maxRecDepth 524288 in
private def p28142 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8c279bc087020e064c0bb4f358a4e00ca362c7610d893a2e0758e8a836f0d2415941b5836e18b40da42ed858203bc1b282ec9da307340318ed087b701b41ed4f3383ba141236fc72d0dbd1c1637087048d0f1ddc3434f31820a04e2797c22b1ba13cb60ec80dc9e57085411b4f29842a08d2793c2dd0b953c96033804d010119b622c8578818319b40604f2382a20ca2790c3fd01013c7e744809a8cf31d6c33c464780be030402f86469e3b0a141774f1b8abe173a501c4f314053c6673f86508c93017c04586491dfd3c5e34486f29e2b13cc5024e6d858a39b237fc7790dfd3c4e04882d101b9199e02f80c10cce1ddc3288079000a3bca788c2ff01b93c3e02f8077000e0f0a214c09308513c3604a84369e1701ac16980dc9e1307340438f089df7017c77d4f09821204fa77ecefd08513c1e01b809a9e0b0ca40a683229e07195435c4eff887e017c1c38efe9e03017c77fc3e7078939460608e510ccd19ae33580c09dfb009406e466b8cd6195403c4efb800e01da338c67101813be602f813a8de339443784ef78caa1c2a77ac66701813bce11c82428ecb1dfc3b285e49de3017c12a803b00e93bbe17e837e9ddb19543674eeb9cd601f273bc0e904b20afc355c05f1d261cb43558241001e001473b4e9380be19643418e929dd30a141814e7d802a030473e86408d771cb435d4ee785ae172a772c233046e3b8e10b82b48df71b8437d4e899d120302770c053054e3b7e10b82308cd319a40604edd85ae173a76dcebf06d93b6607c83029d4b3a940fd4ed785fa0ad276ac05f01c2025c03b8ed38caa1982768c10902713b3e269846d09da12da766c0ab056d09be044826e9d9717142e74ec985d20db2763c05f01d207140fd81390cfe1a7a762c70d0dc21992761c6bb0e5a198a760c0f9055a0c0a750c08d01f20ab47504ebf8eda1b9a308c6111d7b189c3b5877f0ef91ac63b086b08d1b030434680769d77386c2874eb98bf6184275bc2e30ba51c8e3bf87229d6b13ec4cf4eb3942613ec5064eb18af63abe2db85d08edb1dbc3b6466f8cde0302756c71f0e6e1e4a388c77f0e213aae30184f30c6d1e263c587891ca939a622e85028c9703d432540cd818e03347344ea985ca174a35bc0c11cfa1ada35ac7770d693a9e107854904911a9e3b386a69d4b1a7c32ac7670ca93a2e03182591d4904fe03080c11d1604fa366c6b70d9a0bba752c03900e9197e3bc865e8d971b2c1774dd38bca189c6e987628c9f193c31b4ea38c9e3952750c05301593a660448063041e3a6413886a51d3f1de435b4e9d80c63a62744c6670eee1972351c0e5051a0bba325c08d009602b2324c6fb0182192c338463f8d461aac31f86490ca21be47444e9b8cd60302744ce8900f11bd63b386f49d33083c1214e97870e127c1e54e9582123a32749c075000604e2748c65f0d9b1de43664e8f9d160302746c647018119fe3b3867e9d1719fc3b3866a8c8f191c33646d18c921b42744c007078919ee3bb867a9d0f018401d80e91d0b01d4735c0c10d1b39ac32846818eb61a32323c6470d0204e2739ce730d453a0e0e581389d031ddc35146898ef21a2273fc7770de139f63bc86689cf7031c1814e798d021d6c3544e77827201d473ac67b1ce71ddc32846758ef219d26f9c0931be539c632486aa9cdf1e343a7c77f0e9d08e635580c10c9219ba119c233003a08e2736c20f04811b2e06086cb1cd71ddc3334e6980a202b2733c57b0ba139962fd86351cc7371c3074e6180da0e241eb4e5f8c6a193e3c4864f0ef71dec3134e5d8af6173a72dc5f70756139424a421d843a17ca711c34b09d2388a72cc5f70c5d395e1cd843a9cab17ec31b46d58efe1b52326c76d0c9a1b9c1b34e5385ca0d9a728c63f1c9f1c1c2324e4d8c0a0ef42504e398bea0cbc31045118c4e144471c877c9c9718242fa832d0c4118762fa861c9c931c4c2414e47868e375a722c4ad1c55390e1a38e418bea375a71fc5910b9d38f6271862e9c771c4471cc77f0e6137e60fb83688daf189c6fc86d69c6f13843174e358d2a1c4e3b787128e431c843c586909c671c3c718c78b0e4138be390878b0ed118762c6861c9c5b03fc1814e2b8bea164430e4e2989421c3c38cc78b0e31389e3b786d69c4b0c0417c80dc9c47081405081ba9bb317a46ec4e2185b20a0a70fc4e1084a10ca70ec50d1c371db43b787329c3311a42404e17842e0cfa70ac33d067e024410b82db0505384e0498453072210a2708cbdb07ca2f4a707c345067d383606380cb09fd382e22c81e709fd38261a4862e87a701b41e94e078dee38163ad86809c070f54700c5510ab617ca6ffc0cf01aa00ca6fec53d1bf7189c39f8df98ede1e026fbc2190be537d6036845307a537ce22a84289be3173c2eb82d71bdf117406e4111822211ea6f6c1dd09fd37ae27785109bd3031406882068c4717d43114de781ae081a6f2c06701fa0202280c0670806020227ec50101b213f26f1c62706ce1df43bf86e49bc317ac6efc4e91bbb0d343174ddb8bd637661a58dd789d218ba6eac6270e42374e3c5877a9ba3184429b8dcf8ed61cf63bf873c9b9b0a5c31386c50ec21e0a6e5c4d3096d372631a8dc78ed237163c587888c2b045c0c745898b12185223ac47308ea00ca6e1c6131b8317741854dbf89a613b46dec46d0969) (ReplayFast.packedGroup 6 0x178429d4ddd8bea37723eec08501121f726dac83f1b6a2134810901f868a3f1c80f50219b6a213480e87f8a03f21cc7a38876a03b16d4044808509b21d8c36287dca0371c543c0501990e621dc80bc5f5202b0d1c3174fc7810e022c80a8fa71f8d40567e387250e2613442358ff9874212026dac4e514a621a404580850936217c27d84fd1b6a10b46184ff589de3f86269850e94a7137c238849690e73ff43a78a5310e63f762d88fba94a71c8c043808b202a189452984e11fc1294e80a85b50ff20d143918fdd011602147fc88691fea405c426862f14e2294c40b80ab02421eda80bd0150b6a1fe472cc3451cb13fe6043808b1f4e3fe280ac7230eae134c26d84d910d21edc4268425097a404e0c38f9c897b021c045846708e212f4434501188e21262807c0ab08754036043808520173eb40d150099fa61fe2803c4e1015640160c381bca00713cc28750018ec63ffe3a9859e8d7f1d3435f4ffd8ed63f627eecfdd1ffa13644264ffd825e3f747fdc4db0f6d12f625e84fb10bd3fe672c884c9fef09ec7074ff58b6210944394fef869e0cf27eecfef1fba21327f9c4e1084a13227f4c4e31fd13fc634c87809fdf046c0438085025e1edc0d186951fdb1db47ec4feb873612527f4c18709953f9e2fd86130ed237147f2c6331fc716dc2e74fe190d23f7e27784b89fbb046c7ee848308d2217a7eec5fb0e2a1dcc3094fdb88d639243924fd98bf6184a7ebc76b0c2504ce09984989f6b136c7da4e579cae12027eac47109913c4617b8f109fa70d143174fa789aa3e9a7e8cebf06d13f3e09784969f9b04840d14fcb8d920a6a7e4c7530ec53f1e27088689f8b09ec2d44fc382be06e27e0c27b06753efe17e85d29f7b085c1414fbb811602247d447dd853608a43ee4fb98eda1d4275ecebd0c253ede7d586949f6b021c0428fb383ee06827d8cecf1f5f3eac3924fad8242205a7d5c76d0c253ea628d859e9f4f11ac25d4fa580c61be437a8e711f473a6c00582429f43023407b80dc9f3f18b42194f9d89c2133a7cdc38907e60f4a7ccc057046d3e5e1c383e91f2b0f1478ccf1900f13e4e01f806101c63e443bb867b0cb93e460cc80969f1f00f4075826507de01e27c6c5210b4d3e2e01e83e3078a3e2678c80768987130c30a4f878a8216f2280c0fd009e14027c2c1d10271010e073804301353e0e026840501013cd601d80788acf14a479a4561896213fa1cac5610ace17ca1c9c395072617ca7c0ce73048539e67688e7904813dfe1b982069efb082c7788f7b9ce609027bcc3f507a93dde03481e501b93dd61ba862e9ed700dc1f68f6a9ee700dc0ca80989ee30d1c19f4f6f89a619127b6c2d706053cb60348f2c9ed739dc03b46638d76198c3ae4f69821205da7b3c2af0c5d3d961ad80dc9bdf07a46f74f6387060f0a7b0c5c101b93d7e1c783b09bdf0b8c6f74f5d88b20f627adc6770cc13d6633a81269eaf198404c4f55806e01d27a9c031046d3d461fa83d29e9f155c1ed4f4d9cf209227a5ce0500290ac6158862e9e930e241e94f478bea18ba7a2c49f02753d0e0f484fe9e830e241ed4f3f804608c279ec6d105e53cee29f83da9e6313943174f218caa01e278fc38307893c2637586269e0f116c06e4f0187120fd41d841b3836602b277cc12708fa12ba77ac38907613bce31386eb06d10e3e1c7838d0be53b560e787369d4f01d474cce751d053a5e22284648d9b0af4143820d0d9a09c2743c7810e6a143273bc6530cbe0262354ce6d0d5238147414e03810a3c7a3c5c0631de51e1e0368e028c93111c324463f80ca18fa3c2c1c51d0d1e0e1658f088eff0194753477d88923a5a3bcc0851da91dde0e28f308edf01b47904767838a3be23b0c1c51ced1d7e2208f008ebb0214783475b858a3a6203cc05f00f101d602f807480f7017c03d407780be01da03ec05f00f905de04381768483018c120409b810a026a138c08904e105e6043817882f7021c0bd43c780ca0f1a1e2c0650789025e0428096882b022c20a43c380ca0f0a1e5c06507950f2603283c8848b018c122424980c60922121c0630485091e03182468277018409d413d80c204f209cc0610271104e0458412882f022c20b4099810a0262139c08904e5106604584188e3b1dbc38e473f8ede1cfa3abc77f0ef91b063bf86c08d271dfc34946438ece190a33bc7670ced1cde3bb8ef48c7b1ddc31e46fd8eee1d5a376c7770df91bae37686ea8dbb1bb436e46c98dda1b22359c6ed0d651a6e376869a8e6b1cdc39a47298e6e1ca238fc7370e3d1c5639b87148d331cdc34c47538ec21d4a3a4c7610e911d063b087408bcb1e2c2f2474d8f161d323a3c78b0e8d1b86370875e8e1b1b84386472d8e5a1d72350c75b0d4119063bc86408ddf1de437746278f0e189a3c0c7850c4d1df63be86268ec71e0c31346458f02189a2f2c7630bc9005632280148c87190c00a46418c82005231ec63d00293a96074805f1d4939b60318e6c9d0704240308e829e6f070c79b4e2181223882128c06b04a10a0e0488282892f17dc24b43d580da0f52056c08d0159126e2fb849a892b17dc24a44998bee1262040c0670101187e2fa861e8c4317d43104615811e18520c7c08f031d0f5e03683d687b301b41ec461d8c0e18726fac3911be937960268de49d4b3a9403a4f39850a)) (q (ReplayFast.packedGroup 6 0xf9c3e680d501a2019c3f58bc9176e2f2c5a284ff08e2137c0af8498968b019c1ef83e717920f742574b41870e104a3f5c3dd0f9a1fac2578b408fd71fac5a0d0e717c51fae24783df07ce17dc23084630c5e0d1c3f54b3f8daa0c2a3f5c7cd0af6123c87985f70c5e1fac3de8eb90ed61cf43d08b57068a1e923f5c0d1018a081c24887cd068a031400b80ad01a201a4033805d00421fac5a08335066e063c5be8b3f168a2d0c5a4810501120b1c0e28e8c96fb01ac034806700ba021401f8199171e2dec5af8b7d1706131408282c7041e074473e8b888fd7136c0338b51167a07dc41a87eb100641f475c50f38bee42925a0cb411686065c5b74b418332064c5a04f5b81323d6c09350f18f3a04fa877cbe917711f3603487cd21c2186c30b806b064d43b6388873121b313642874f95802600147ca4bd5a1ce2f52846c025002e0ec26dbc34721b12d5e2da908c96ab01b45aa83e707da318a5aac06d00ce2d5c1ef8b549a73134c3274be987ce0fb46c24bd580da019c5f48db307e22f525f4c3e707ca2fa25f1c06d00ce2f8c1f38dae8f9b439c6db806d00d6019c00b802317c635846d783e70f9a095411b8d328f9b01b40338d390f9943ae8738bd49f170e0c7c54d398b221032680c06b00ce2e8c680825f1a7136de8738db6a1c71b641854eed9dda0bba6dbd0e31b6d43a60338be2a1cf0354872c0d10a09438e87080d101aa141430d8d98a1c30cbc86fc6090c3d43761a284d10c5d2ed61298bb4a1b70d3405582b890e70d3443950d989c6061c0dc50d7853e0c0a684c25904aa342286ac06d00ce2ee412c8d6ca1a7005c868c023046d433e38c872ea19b18ac8344f0f8cae1bdc1f38f0e8b4b168c2d2856e8c7f18fc12150cb8be20882864c283218f0d1419e50c584160b341214f219e421c2a861c45b07a943062af9052a17f1724290856ea17b032c06485ca9eff03fc7bf4703882a16f43968702a17712cc0bd50b98112021c5d5833916e942de03081d30cdd42d61cc85f2a1670b1412450b185a60a8c10d82828dc303d404046bd84e21af437085bca0e741cc2de4fd19fa23ae2857c411099942b63b187530b3542ae3a9872690ef0d0c43b50a980d6094401480dca14f1dac39e8534a14b0d0c31750a38bfa183a253c4a71cb542861d0909f8a3614d2836c5db0bba41b284ec1db205d1fe626c87f8a137109421c509989a613bc25a50978e761d342cd5095869a02ac15a50938b6a08a4174829ca1231d143598266a11f1914713830a9f033e0403c48218e32128a3e0c82102421f02846c2290a79422e303861e9cfb0e1c73e50898b22187a843d0310a1d42167a58776a1071c54240508189d210da83fc7571ff941f6149876aa0f71d5c3b58eb88033023400c8091005241a283cc5851ba141de046809105691b663a086d89daf0d2476b5075823606f2839c72d0cdd12f625e8626a0e3146c29b506f88d6120a836c483061a1c5e36e8716a0d711c4267454f8a9e17ca834c237056d419e3a9859c9f2f111c7cb5065856e418e00c8029046d3f267e4859c9daf02340488ed6a0c313bc25b505f806e01dc769875c8407080c1be4e499c92191280dd01b09010b6616c821b04a1417673a8138a0b70b4c82942938daa1d5c1498310a0b3087c2f950579b7e13b439187310a1d415604482bd0cdd414e10a8250a0a3018c105863c9ef30e247bc504f81fe0de4181504d8a920f22224c08b08921cda825c2651a95412616581d51d35411e07580ed1a1941163008634a08703fc0ed80dca08303fc81fc1dd01b940f622d83d89b870da437286e70daa1db46e14dfd8afe37f23c4c7890ed140ee6e7860ea073146c29d5037a05e0374047833e9f133e241e1503581ee300a78cc44107ce3c641e446cd8b321b32819c20f012e3b0c1374f6983963da277bcef708c940c639a8780a05f024416d80dca05b04140848beca05719043294f039e0609ba814c289041e09ba813c05b046d409602d8032a0470834145826ea03f148c80ec60b0be5406617d8349201b028c15a500b889e15041e2500981b6032c128801d01011b0e22986c29d1f0714747813c9f8f16747d6c34f04d60cea43bc357067521ce27480ab037d21a628c8536909b11a4241483f8e8e1cea3fcc4690ff1205e39a87928ff33aac24187130f1d1ede2c2860e8927124c3db8fc70ff11ede34c8087010a205c3db8fc70346046c394808b20123f7c4268a5310d11fe634c8085102e1edc04381a310e621dc2558fad1099124e3fc884d107e124c805887310ee188c439832f10ed402e439859110ed40267e38817201a1eda41fcfc7102e1edc0438085107e402a42fc34f1d5520fe7e386950d361c4c38e873910be13cc2348e19107e14327fdc6930e611fe67fd84e50ff13fee3c08fc79ff6205e27490188ff316d440b87f8907f21cc43b860309420f7c256883e9b6b11c472d47dd88e21252361c39107a9124e6da811b107e021c0458085092613447e3884d09ce137c3db88691fbe1cac25ec69b0345124e43988770bea4024249901d109a125425e87270d8a1f72249cdb510e621dc2fa86c30ff2407c42684931fa5408639f8750a03f1b0c3fc901f107d205e43988770bea3f4a361cdb50736046c36188168fbb16d43ee46c38b6a0214044822d05361b0c713873f061e) (ReplayFast.packedGroup 6 0x19c5c28b8b07be2e1a5b2c06d00ce2d945e28bd107d62f5a5b2c3e1179a0f7c5ef47d79b1e1f5a5acc3df17452d2e5a683df16952d565d783df17612d46034806716ca0f7c5b443e187ca0f823ebc06716aa2d622bbcb5107da15dc3eb806d1b1a057c6354b53851a026a5a8c06d032a15dc6c287d702be318a2bbc3e7032a01b423087d7032a0f8c1f3815f18c906565a987d702be2d446dc857700d2065424f8c34832b2d442bb8db9089a2d4c1ee8d550fae01ac0348ea507d231d461a8c5503a606546018431085a31c41dd8c5d0116017463943bb81a603147ba8f67060506561ee8d55006e03841dd8c5d032a3dd40358c5501a6031402e83030b9a0a1463b82cd1c0506560348c3501a2008427484e102ca063c621819518750eee070803700d6315402e80170046096415f83bb1c063ce46264ea580ce2d625a8c7d716a636e403383e70aee14240b28b509b732d4c3eb857700da36e4635850902ca310274ec48f0c5d36e65a98d8f82be1f5a697c0d100420d1c0c7419581d2065262fc6dd06212d4e3eb806d00ce34bc2488b5318be0f9c6304d2f87ba42325adc5ff0c25065608481948faf15dc0368d6516b6055c3eb8d8f1b591f5e0ab806b00d2008c6dc83e71ab632847cc849f1a5e09543eb4d8f8a1233ca639c0eb04b20afc39b813f0ca2000c03a4c6d8ca201d25adc06d16b631b41f38c7296b7019c5ad4d6580da35946c783e71b2d36c66d18db09b772c7c1f68b169b73019c5c6850917b536c603680671c222f926d1c3e707d236e26d0c20f0f15367e6aa8b1a9b170b1474e4d8384aa3df26bdc7891d7135960338bbc87770afc105828d1c06026c1dd86610d4e090a6aac025002e17dc1d84d2d830e0cf267cc4d520dd33ae67283e719c531ee67483e719d531be67c83e719e931a65db83df1775316e12a8d1a98a70f9c6d24c3397a630b66d083ed1b5919e62ee830c8bcb01b40358d54842736b41f88db0832b06546964211842608442f2457780ce15dc33c90e716b9309637b86f51c0a3a6c004813a87c30f845e34bb58a3616c429b46798aee19e25d4cbb517511f9e3de81f7106919e6038806717b6019c038815f177515de2bb87e702be19e23f3c7e70af615dc0388023185a3ae43b987750e6a1bac289850d09b63e640358c251865312e09787a8986703a403580691942356c69781c500763a946198367186f0b2c3554c3380d6356c0348761194130b62bb80710f9a01ac0118f990fc6309669782551ab51f9e2bb867900e21f9c0af806d1b591f9e33c857702be0fa406a90e51b7515de3f3857707d2439c63d4b578daa0c422bbc0d501a201b42828c6e8ae715dc2f685728fcf01c40368c6b0cf201c43f390d318991f9e0358c5500d230d42bd87cd04aa1f9c62e87990fc63ae42e6877318ee1cd422782cd0f0a144a3f3cc7300d631540348c3502ca1d84621467980e2318433c815900e2365a33cc06900ce05c41ee87cd095e1244036807108c336341b7c3e31b0d01c61ee87cd00da019c3f5807117722fa46c7836f18be1244257436f80e201b43f580671772363c5f48069192a118423183dd0f9a034408d8039020a0dbc32886530cb219ec32f86750da23e146c18679184a1f9c0b48f7f03223be23f3c06900da3254033811b00d63504062805d002e35b486a82bf05de0a14056842d1b16022c39b81cb02d2069c65d467980ce01b45dc803901a202643ae81910332065c6718cbb06723dfc6b282891ad90dbe033806d177201ac6a08ef121a6345a038c7eb00da01a41b7807118662d5c64f407187ba1f3423187eb16920dbc3f384af02ca118406a80d100da19e45aa8c6f1882123c27f84b1185a01c40088003021230dc2628c6908261c0438286550cca316c04c8bfe80e301b462081c500d6314c00b80231a5a2ffc6bd8ef118b6312c038823510e61e826bdc1c520b9316e035806d18a6005c01180751de209646258c5b1aaf0ab411a4d2d806e0264662c6610cfe04e2616c5f700da06446168bff032a30dc2628436985b031400b8fd3015919e61ee87cd08c61fac5a4836f0fce12bc23e816507da03440368021007204145ab8cf51b460714244848f194e30b433c81910326331421684c9031d19e6035806d1aae00e406981270cee19e434f865703f63bc474583631a5a3b046bd4ca783323d6a5abcb4907ba1f343f5836f0fce12bc2fb816507da0fc406a80d109fe137c31784df018a005c1a38b5718230d140564b5780da10dc262842516ae2f8e5f18ca7032e30525f1c199032630425abc7bd0f723ae428d85b1214d1f9e1f683dd01aa03440368025002e2f8c6d084ff14a60ec21b7c15716920fb41f887eb08c2118c1ee87cd00da01ac034805d004a005c0af8da1193a3554679850b21d61f9c3ce8b571b3e0ec41b7812f104e07dc3d850eb81aa03440af8be309fe1fac03684e1164218ba3f3c06d00d6057c6aa8069193a046c3f3871b0ed63ae440e907d061a1b6c36e87150c4e386442a812f0f7a07dc2da883506921ff283ec5e30bba12823f3c1c502361b5438887571c321f9c188830d1de20c1c82e47e7901604bc3d481f70b6a200c1a487e69cfb10c47b34bd58f321cda5e5c5fb0c652e0e21285a696fb0abc1814b5785963a3a5a4c7eb00ce01b48754b458f9a12ba3f5cbd507be))) (q (q (ReplayFast.packedGroup 6 0x1143408127093e0cbc4314127836a1a041ee812707c6367c0ca83e7008a046c03480670f9a05ac0f685130e721bac1bb87eb09e218ba3f5c06b1ab60de46bf82590fc50dde0f680d1018a0ddc41a8207069a1ff476487e28dbf17947c28d7a8d03065409381b507d20f9c01c8105023601a40338eb902d61dcc0f687350a2614542f284d909b63d6433e44618eda3ae20d9c06900ce05aa093c195023601a4033816b008a06d46d88461032a04140338bdb08820cac06a80d1018a01741038191024e06cc36f80c1027e1a0424f90e91ed237b40c38b768dbf019c5ed81d3169111860358067174a0afc1668bb30b9a2f9a0d9c067146a039c0798b4f176613c41dd4127810a021c5a781a716ed01160da819500d2019c00b802303662d8c0828bbb08821b7c0e9849f0fd62eb4093803f008a2d1c6ab8b96824f019c0d983dd032a01a45b18105177606d422083df176e1b7c0e9849f0fd62eb4230867d0cea30ec846806700d22d8c082806b01a2031423e81270322081c1b983208fd7019c0348b6300d62e7c15f80f321e11b7e0d98067036a1fac5dd4663869e35ea230c1b300ce06d45dd819500d22d8c08285e50fd50d5601f8105038a33145e641b386aa03ac0da83e71ade0d5407480e1036a0f9c062806d002e11845848c2719d610c431782af03650d560da83e700d60d546a28ef121a6346a1aac65306aa30ec3318195036a0f9c1ee8d550cbe00e4215842d184e02640c890a51bd1198e0ca81b507ce01a464b810500d635146b286530cea194401c83dd00ba3654045838720a22f5c68d8d67211a11f4247812703222f7c21b45e583a63d121aac1b507c60f9c6c341b580da2e1c1aa81b517d236320dacb8706aa01b40ca8069192a3634076806b1a8201743318d9103a6110c0da8d6d15360afc7458bd50ca106d61aa806d07ba06d42f286df160a03440628373040e0d1c74e908c8dbf01a403583208cc70d540368d8d09d601c22f2c19500d20d54033811b02dd0d560da8b8700da0d545f18d7917c60f743318195170e00e4012801701d6304408286df0bca096415f8e8b0ca6196433a86d10762031400b847d024e06445a246df81d600e403685e51d161944329867b0cbe434c615806d0132026c0cb8b5305121b7c65483391a093046036806919392f8e0b281b4812f0a3404b46df80da01a46448d23020a3e12331c1b5170e01b40b28c2c86ab0f74036835506f2034c06880c509e218bc827834d040d13c606880c509d2081a1aacd551b7506d65c3819500da06d467184f119be0d540368aab077610c4331435580da00e460a80e106aa3d5c1aa806d00d2320c082803907ba19dc093847d211a198e67483ed19e10d560368c1501c201a4641810500d6335c06980c517c6304467381d105963e14355868304aa1b7c665835506c60c0c142829f0cc63372608c0d3018a01b41b8833919ba3ba4331c06b00da335c10782c501c2198c13744f1832a01b403481b5190604140358cd7170e3a2c15f86510d6a19ec7c28ce709e2304460a8be3067240a466e4c11832a2e1c0da806d09e206440358cd71d16196436882bf04b203ac0628017168b3c7405644f180da01a4641810500d6335c74586530cea00e4093847d19e201b41ee8025002e0fb41d88c7a85630d1c0dc41b5856206d45c3819507ba01b40358069186a354c64d8d771d16096415f8dad0f3213c254dc06d00d643546a041b5832a2e1c15881b515362d1403680691516375a5a2c105168a0d8c7634b458236034c062887306052a6e1588195023601b4034806700ba05ac54d8c351936330c7b48c430d152a6e5c3819507ba30d43cb806d00d6354c54d82cb058a367419c8d6a953701a40368c9b00d6354c0748039002e008c2788ef11a5208c414282ad053e30a48198d6a89e3071408280e90072017432886530cf61cdc33a8767024e11f42788b4485632e1c0ca80e9018a01b40358069002e06440cc81930562354c64d8c2919860714056828515363a841518d291ad63bc410582c51e052a6e034806d193601ac6a98d771536096435542b1832a03440c88021170e0fb4158818f033206d40368c1114a238da626c4e1086d30460da8b8718220344010818f09c201b42168dbb0c5d30460688021031e13841ee84331aaa18ba54dc06d057e0b2c1628d730672358a158c19301d201b4035806900ba2a6c5f18cb1197631fc65f81c5086210b466083bb011610fc65c8e8b057e39aa0dacb87032a046c61d8c11056202540cc81b5186a01ac0368d530f42315412c8bc5055635da158cc3b00da3134608862d0c562e1c0ca82b1186a3156036806b1aa6330c694819304aa0d1c3d04c1180da06bc6088c4d986a30a261dc195023601a40338168982306540cc806d186a0d1c1a283370f4a30ec6b541af818a005c0d78c1098770a241458c3a988719fc3bb4c3b8c5a18ac0368bc51772342a5bec0d3018a2df25e8c06d002e008c11b8ac2978b005c79f4bb981a603147ba8302970f019c0368bb9178a2e1c5e88c358a1201c25e6c19917992f7e0628017054e02b25ebc089041e19025e9c03f179b038c04c4bc580da019c0b28bd28563005c01182b104612ebe01f80e3194d1f5e2d98ebc8aef13cc3e641958aee065403680670fae31a45dc47d7832a15dc3eb4b8580da) (ReplayFast.packedGroup 6 0xfc5e64b7989d2403a5bbc5b120712dd626c884c8eef01843bb476f81fa1dba3aec0e10eb906562a981948dc3012c37044c383c6130a5accb75010a02244288b590fe12dd611687f08eab021404487bb0eaa1e9a5b9c5490c7d2dbe0c384cc96d7061c19f4b6988ba0b7406e4b6588b23e6a5b1c6270d3606825afc22d05351e6e0c3879a8eab3eec1168fcb0ea92d6614d86bf1f751f0e11587c296ab160411485b510d12d46016801b046d2d3e1bc8206969b3ee43094b4b9f2a09125a4c0eb0c7d2d1e73a807685db0a1c176463f9f2a18fa5a2c45d1e852d0e10790b280af015c09a42138426384254dc33f053e38523fecbe50427368c10947eb82421fe23e9c20b059609023e2c29f1dbd1e6e23884ca8e7317cc1c786df8a4a00ca358c5fb1cc618ca340c3850825123e2ab90c288c7086c71043bb88aa0ede262850286ef149c21185a6836b06d4114822b112506d643f822d110106be13d82b2832b17b42f485f1043a0b4c128409780aa02b2022c5fd0a32429c307401580d206d400a8045012e0f9c650409780d2019c5b5404580d2019c00a8045036a025c0ca816516bd06561f3806902ca321204bc097002a06d41ee819507c6118c31784e507ba42341bb4195802a01a403381ae812f01140b2806900ce00540da8195012e2d7c0d7cc3516d1025e0b2862d0c5601a4035803907ce323c8698c8b04aa32140748ef10ca2194c32f809719260eec5dc8c0d050a3e4204bce8100d201ac647820b057e090c1db8097181a06bc6408087020e414204bc199012d118e0348d5515110f8612c82bf1d090dde0348b5107c60f9c64c42a589aa11ac24041278c6601c66e38612802b049c1ee80150e720f8478681b5032a01140938377002a0f84152816500d6019c0388c3516f50dd63268eb880e306d40ca8045024e0ddc00a83e1054a11041ee8d5502ca0414033837517122d0c045843100e2118c0e9849f027e0afc1dd8b7e86eb06540da8045024e0ddc00a83e1186a0a961ee8d5502ca019c01280170762123c35886df17b22e2c5a682a501de1a02152c10500ce1a040e28387088e022c06a80d100ce017415f82a506ea127c37f8bdd0ac2104a36fc06b00ce2e8a358c06706aa2e2a34ed0310a291a061dd8bb087c3005421583e107ba00546aa80451eea034c062862f068a0c0a1f0c015085a049c1bb804502ca019c1f08085169a30d45a143e1802a10b4215812706ee01140b281b5032a046c068806700420f845c58b7f16861104079868103a6072c5c78b6f098a34bc0df818e8d0300fc033806b16f60afc02e8e03051a434c5bc43e1802a10b41bb806707c230d45a64675898a063a1f0c1c506ee065408281b500d6019c02e819901c62f4c32f8c3506ea2e8c15f8bb0877317dc25742a5838a03bc09f401586ee06d403383b9002a02140438b4b035e2dd41ef8b72802b0ee40da83770cea019c00a8b55057e049c0228165170a03bc0e28195020a01741ba83e1178e0a941c1804717ad0a96033805d178e2eac1c180470c82082c5cc82a517890ee60da83770cea019c00a8b55057e049c0228165170a03bc0e28195020a01741f08bc70706011c340869d07720dd40fd8bd70c8206440cc8bab04162d2c5ef8b988d3b019c04480870f362eac5ba833906fd1a0633a82bf01de019c1b28bc32172019c5e380470706071433a810500ba0dd432f8bd70c822eac1058b99179a3b845a543758cfa0dd433443e186ee049c0228165186a2e121dcc69f0d3a19fc39b8375877204ea00ac377024e01140b281b5032a2e1400a80670c5618b41ba8b7d17722a6c5a5401580ce0ddc022812702ca2e1434081b500ce0ddc022812716ca173435886750c360f840b28b8505ca0f7c519862f0dbe00541d084e50fa51b7e033808501162d342178bd8802b06540da844f059a07141bb805d002a310c74d81f509d21ef2358cbe107be2f3a340cc35178d00560828383008e3ae43b886b104d2082c00a8e050dbd19d6035806716b22e821bbc1b507ce0f8c0ca8039024e01140b283dd06ee1a043f580e90cea1f143fe80750776434c68047fd87ce0f8c0358d51020a035406886510cf61bb42f287671aba0ed41dc842d09fe356425884128f8b03a41ee83e307ce0ddc02e87c521a62d143fe83bb1ae92d1677883bb1a191ff602e87c507ba0f8c1f3837700720414328867b0ece0ed421683bb1afa343404590508f8b071407481051d16096415f86510caa19ec7408767077a0ee47d14675a1a603a41f483e700720414035805d0ffa19d46af87c51a611ff607483e701aa03440358c21183a3bc4328867b0bca141461746758c3603a41ee83e307ce0ddc01c810503321ff45a280750ca619d477c4b45968a34023fec0e907ba0f8c1f383770072041402e87c50ffa3a2c6868b4597722a6e1428f928ffb0174328867b0eed1f1604287c48fd70f741f183e706ee00e4082806d00d6017463d8cd90fd6305c04280e121a633343e2c20b0f8a3bc41da902a8fd71fac8698ccc8fd701ac66c803900ba082c21683bb19ee3384045838720563a2a3e2c20b04aa02140708ef10ca219ec740905102760edc05d82428d03049c1ee86810e73123c8464681836a0fa41f383e3024e01141ee8da70c36139425744f18fa61e8409087c486ef355458c4127836a)) (q (ReplayFast.packedGroup 6 0x22b40fb8ca898bb07dc0d24c4f9fb630aa61acdd5185530b68558c2a8ffb186c5c046e386c20c9231ac6070add186671383108a5713bc27989f288370aa41358411193a186406580d90836115c37186290856174c2e7820705ca0a7c2bd852b0ffa2f646168c350c6930ee5ab876a986b30d423590990e4a1cac3b686eb1d720db40fb88e2986b236c50981f71db63ae2616c9d51382185c4e747fd8af62f643fe4c2b88d642623fec997134a26b430bc46b213217ec653452b853e0364065820708ae09dc13584110b1a164429582d90ffa2f6430b490b890212841ef850c8c2f242c31a8c2b0c2e186c2f98327022a11ea615c90b18560e84461891703ee08ac667490b9382242c62789b68ffb2f843fe8bd9185930ae6d48ced0a1236923fec97f130625e44c084ef074216e46d546e388ae106c06c80cb01aa174c64e826b0822081c6378cc117b21b8a109c2130ff91b8e10382a30dc610ea45ccdc51d551b8e00d839b053e0b941a28f47076230ac61d88b9186a431c1a783670dca1b8c3888dc5090e3aac09088d4986b05d461a4c3b98ba270261acc3511c617ec61e48b99172242c090822b187530ae00d83451e8e15ec28083ff1856431c614811302d53306151843b04d60e6c5f08bd91963269423590991c661202637c2a3087609dc70980930066063c02c83ad009e0d147a3862f0b9e179c2f48593218e15e4189831d02d130ae1a78c2a988f31bc5c74c2b98563202616c9a5115a263427781f7074233ba615cc7f1af613bc78a4bdf89de35ea31ac9fb119a24840fb84ef0456334230cc2a9193a09ac2088429005e007c1cb8399071604d46158c2d05ca0a7c65886290c32311c660834f0be617e45ec8bdf06ce1b9c371876d1b8a18d431b85b70b9e15ec3078eb2998309dc13a90c88c3310a41cc802501260bfc017801f026a0e5c13a8619218d32fe135841117b1313e1d0822b1a4e33242848d24988f0a7c13b82750822311c62746199eee17cc3038f270b9e164430c8081213a05a2627c429071600940498c4f17424322658c42907160a8c21d4c2d84ee0aa4214801f046e0aa4214802518560d1415c809304ea028c61680dc989f2694456898309de07dc8438cd10a6633ba5efc9c11172273c09084ef17be313c2998c66985b0d1415c80a304ee09d4616909d219132a64d29057133d30b6616836103d531260798e50985b07948634c2b855210a4017838b07320e5c64e8e1304d6104414281750672063c06381c103be075c65882a3053e30b465f826b087618a42f98bd91855311e1358bd8988316147974c2b8bf20b94017801f026a30ac50088cd138224840fb8585187f0db475f860e985717e46608c2b188e30f6471888f0b0a32a2615c57b0b9a32a409081f7185630d45f78c41188a312461f8c3d01ce0124032844d059e380a660c8b9139e242c27781210456313a623c12103ee30d461e8531188d32fe1c58399072e104421d86290be617e45ec8997134a23f44d68fa71c5e1eda616c429005e007c09a8399072e17d42f986071e4e173c2c88617185932c61548277068a32c415c8cb9085132ee0fb90569973007c11b4cb1855210a4017818f03be0ce41a2842f0ba6175c3178f270bce15641944ca991b6238c7d38ca79c5e183a650c51b1ffe1c9a64ec34504ea0bf464d8429004a00bc00f8c9d19420ae413b823699430bf464d8093014603741ad90c6993b0ce40c781d706fd326e22b85d28553324c1544c999e120daa64ace1b1d71324e27081871bc2132a3c4c7890c25168628f85b90b41323e755881721b1322e0908b74991316442eb42a9855232222c4c9c911aa27944948a0d0b123afc6fc4c8989c2132c2f58fd2990b016c21d4c83875a10ea3f5c8b90fd62722640c8cd138228044fb8df90bfe3eac373407180e23aaa63fc8e30fd6283263dc7911d5531de755899e983b03140518c1c98eb075c06e4c7184460c42635c0611d1d31a62a286b098cb0cac1904807802a201a631c5fb1ba131764668921140207dc115858519a53156279899e9887048461dc4870e2e0c4261ac121185e38d42434c2f83ee067a616c08102d530ae09081f70a2a3fec0cf4c29821e04d2610c1d7040d30562c78f2685530aa4270841d0842024c1a2818d067209dc3178c15181a3076019843b00b60bfc15c4c1794ee29cc2848a5e982b179c034806b065130462fd85b11d790aa6270841d01460aa2606c275031603725f0c99717b316c45f042a985520a8c5ec4be789062f962f1830c97c71db434a4be18a3640025ecc09317b218ba25ec12109792f7e83f89d497b30ce42fa85d70ba60b742e5858f17b217d40c5820707722f765e98b2c97b30dfc0eb80dd002a210c41d88470b6217fc75e4bd78b6226b25eac5b113052f4e557850916692f3e0fb869c979b16c440c470388961c0a022c57d00892f1e0768f0e978b03cc1794bc380c641225dcc0ed1e312ece2278f8697630b2c73c464981da19225a7c0ff169d2d4e0208b52839f073c85d4bab8b6242825d2c4e121352e8e227904c97430b548214b99807e3e425c5c4d31fbd2e261a39006970f039c7b54b85858e09ba3bfc2c90efd1df6032877c8ef300dc3bc4b7f89a637aa5b7c4e316dd1e6e26f879a8f8b016c3e24681887e1a025bec1e3077519d60f1867496f7) (ReplayFast.packedGroup 6 0x317a6d3c12111de08ac18886db0e2a2dd44b54ccb88c60c8a5f0c4bd11f62f8409084dd082216c45ec8d5b0c8a09ac2db8e270e7e21dc6658d51129e38fc47289450b0e2eaa665c4dd0b621d8c3a986450e261cfc7138d5b0b6e04846658d6d1c7e0c44186822b0bc6239c1d084849adb16c46b68d771b4e256a665c4dd0b66189c34d86451c4e0484188830d0bc24004135828b050e3f346f18175069e0d025f0c4bd1afa23ee20e809311f625042da84dd0c8a1cfc3b68be1135a182447e8b551b0a26a25f0c81909ba332c6d6898d0b1e175c1728be1130630340c58e249b6307b41b64dad8b0641ea665cccb135136ae0c58e250ba536a60fb836c9b4f39745d54da58b7226aa6d1c58d0b9d26062d88bd91ab6191413585b70e7e21dc2dc89811aee25e46cfc58317553676195832291f710446ce85b109ba356c32285b70e7e23ec72e8d771ad62eac6cf822911e9367e4a18e3f127123ee2db85b9135638fc4c58bab0b0e23ea6cec4dd1b1f356c2d885b709ba397483d4d858b1a0cbc30f47d78bf61f5a6bfc5b7212d35f609084dd198535e62db85d29aef163c2e74d758f02191438a873f0a76177c2404b6b868e2daa6b9c3972169317e62f86269adb34bc4ba4d5f8ec61d4c6974d5986863d1a6a8c22d06212f3606d80cb179934be28f85b90b35324e1a38187099630762f5862e981b0d0c1ab833c979b0c0c64d47af8242330a25ec41d179a13441a28f470c4a024c606833f0316061c26c84db119e23343d785fb1e220acc19d851b044612f47338dd0981b10742108bcd09a231bc1a2809304ea09dc6498c1d1a5e136c3d780dd181a0d848634d2f89b22f3266bc1f71de5332e2be90a2998741b4661436b8d361bac0fb83451c1e0cec0ba834f1f660dac04a82e505693206172836a98ff16e46ad4be18bf607dc5f04c6f88f206342654869845621a230cc22b0c3130f65f284848c6b163431a4c2989e643b45ba4c1789e6421a5f1cbd913592f56203804f08192f361a282a916d606ca18bc31702d112f6049845705c635620d9c2a903660d1425e842f056e2d4419d8b6301b207842148e1719712d8e0c7833e897305d425c484f86c20cea25ec4bd068a0aa4411c7eb03c20cfa3f5c345067512f61a282a9067e0d147a382a903661edc0ba8d2f031e0cec1a784bd19021fac2d8852b1d451fae4fe89f909de180c5ea44bd88220aa4427802d0fd612f441182e50b62378a25ec237056e02542d88781097a1ca47d388b68fd71fac63f85fb19ae332c61e484f98de00b441182e5046e0adc04a8b63179a17ec42788a909de2f562d8864e909f07dc7d9884f06d52f3645789a717ae07dc277908696c725f45ea8d5090f7180c327482396a20aca3dbc34505fa326c214802f1c1e13c619d81e1031d06ce154834509c20cfc0c581751e8e10746af81b3068a024c3db887b10461ebc27881f7012a16c45b1487b868a024c7888d590566088c19d82e30baa15ec6b5484f8d261b923dbc84f140223344e08f11056a02544908fb30b0a2f8a0d9c2a909c20d1419f8d5f0f6e05d47a38bcd002e30a40d9887a89e3005c0119068836737a40368067002e008c0d984af046e0adc216840b0af618bc60b84f1195308ac6b5487b8f7220c443d812119512f3604982a9083a0d1419f818b179a0cea6b5c51b0b6235966fd853697c72f8c75c4d6382ca0c9a5e6cf111d6e35623dbc34509c23d1c3db8bcd20fe20723dbc2a9068a024c20e84e11e8e0cfc0c58d5f06761edc0ba8f111ab20ad417180950baa15ec6b18d651f6622bc2d8907a9acb1a5434d876d0c4e3ae45eb4d6397aa41ec4c247b7868a13847a389ad115a260c2fd834509c23d1c4d6881902ea062c78882b5012a3ecc34a876d0f6e23f26afc4e1083a0d140498e0905fa40642f582b3056a132c19d80a903160d6486880dc9ab7146c2d890ac9ab33c4480680dc995317ec6544d5783ee33ea6a9cc3b0c2535463ab878d1d5534c606e8f1101460402697c01b003e063c06c84289a530e2c692413389ca0ebc0994d2786923d1a692c4ab0929348e2728e589a1b00544234843802a210a685c4a91cb534160c6827709ca303401980a319d30ebc21d4cdd99ba3ae2670c11b061932fe055834d09d221cc0dd811b02ea0c342f184ba804b009467042a9997e0aa25f0cedb0c2524be2d88fa8883733a47df42a98552106c274834d01563d1c5f08411125e33dc50084e909de34145c5909902ea178c0de81bb023607b418686db0e6a143a682c7250eda3ae4680c585124133de235841109de426439287230e261cc4287848303da046c439492f89d20d340558f4717c227ec50985fb125e33c6309876b19ba1b542f1830a925f08ac4974cef87362de2676c1fd01b933ae3b687b711f133a622b842907162de2673c2010375338606a8428996332c44cb4cdd89d21dac3888e5697c302ac135841117c2337466fc46b09d230ac39287131cad32c62748cb10736403a66ecbd9134933662fd8faf1855335e46d81211985334e1a88e0299a307d47284ccd8af63ae2665c46b0c261dac3ba87110e461bac2418fa703260da2664c325198b077c089818e9987184c5f3c76b0daa1c445f34cc19b7e38cc5ba4ca99f6e30ba653cc35142532866508c2a8cf31d5c322876b1c4e19e43074c6f9306)))) (q (q (q (ReplayFast.packedGroup 6 0x324e0d98c93197e0b946d844b9855209b44c984ef133217ec26984110b62193c5ec8781069e09ac39484b9068132666978e6f113d32062da8756975728346df8a12969b0e845d590830e852396116822b11c925be316843a8adf37ec84f42a984da15bc15485f5169a10444b78e4709b2236c66688a0989f16d46ea496f96d60aa62b7826d055225ba61ac41119b125be26c8411186a33644bb85b512dd30d626c89711c06284a616c6dd1b8125be66c8ca68553136413684110ade2d344b78c2d01560d1415482b7044633dc50985fb190130b626c8cb092df236c66c88e28adf15bc5a6826d186a17d472384110a3616c42fa8c2d12de173c6e384570b9610a41cb901e92df146c2d8857b036a14dc26c873b193225ba616c8a9185a22aa61ac56f16d717d47e984d109d206ca4c0cc7f114525be63f889c8dcf1cfc373492d80b60ec244fc5b90c0218ca2b7cb4d04da384c2088c4f113e26044968c3512e6237411684d91ab635ac2db85b90af637642748a11214a179c2b7492d8686104467385b1082213644b78c7f1ab636b42be85850b6e244c6bb892c92df146c2d885fb0c261dac39e874f1b3e34bc2cd895519be25ba4c0c4110b6226044d38b6b1941260626c836308222602673cc2b09de1c9c39487530f2624bc7d68e5499bf16dc6bb489f989e2d34136841119be227c61ac4d51869227e20884d9182225cc46e822d068e227a66fc4d919be30d62d88c3499bf13642d8907f134d313e62782fd09b2324e0d982a92129313e6278c93068a09b420884d903660aa405582b7044616c461a889f8b6227446b5877b0af61d3444f4c938bf60d1426c81b3055202ac15b8223190313646784c4f868a09b420884d903660aa462780ab134e0adc61582230e4a1cfc6778b76989f17ec1a2826d082206cc15480ab056e088c66f88f90b62146c83c4b4d99022d341368c4f192533362da8c34993338c46154c4f89ba04842088db9189e25c2649c4dd082226944a0846b0b6a1dec7188eb50969320626e819103652d365a6841109ba2f645b5c26b10ed2d365a684dd032206cc5b5826d0242137420885b11ab619143bd85b70b72389c39f874d1aa2384c2088d6d179a10a41cc8635189e25ba63fc22d1ad52dae26e8b4d0b6210443228d5b0e7e16dc5b585ce98f7179c2f4856e96d716dc2dc857b17562dac2c68d77131d2dae4d58e3f13152d6666685ce969b13742088d8e93ef127c60348b98b2212b4311487f90ee0d5c304832d1995202e2798632897b1d1c3b4426d84da21fc27084bd08222d6445c8c93113223342d9822d1016146c2bd858d0a6e375c46548b990fe09b45a688cd14020d1c0c385fb13ee0cf4309834f11721da25a6c411097a21fc13684e116b22d3464984e1119e17ec7eb822d08221cf46734b4d92c6259444c85fb16d609ac5a64b59932e229c1a3818716d62644135892f067a1d4c1a78c7a913f189c37586dd06161784800859b04d616dc19d85d511270d3c72947d789b61d5a175c50f09e62572136c87f09c212f4208826d0bea4294175897b1382251c2da822d09b637aa175c2eb09b61f5a429cc7f12c1202e28d8ce71afe173a3ebc7d712c616d40fb86270dd63b2449047d7913e356c2db85b91b462582175c99709b6356c2db85b91b462652136c411097a21fc136880b09b63784175841d012610443eb8855138608b45ec8d5b068635ac13585b711260cfa405c411097a21fc270826d083a024c405899712f6429426d85eb1ab6132c2db8daa84db09b4640469d8db20c42136c4db1bc209b4175ce03140109b66f085b316b21e043b187350e8241fc429822d17b2356c0fb850f1ad62ddc13685bb0d3a13e431883eb1ca20bac64c4de192c630444b24c819276265c4cc85b509b607dc6ad85b70c4e1bac83d90870af618c464085d49b8f3b742eb4d759dce175a485c7350e3e1c54301846909e6242a647c60b064d32262798c8e915734bc2cd88ab11f716dc6d148938af6062c71285d090ff224c47d84e1097a21fc6448347030e3d1c50689770c0613cc2da84d91b8d322645688a111c6136411685b51aea189c1cd83a10d92230c644843b05ca025414e487f912623ec25e84111bc221fa440ceab134121fe2708411110221fc26c889e9baf1cec3a68d2e913f08b42d88dea90ff16c426c8d5b0ec616dc2dc8741113e2eac2c3887e910316c445784d91ab61d8c2db87411c7e22945d585871101371e19e834f0c9d224e47d841d097a224c6eb84e11b8e228426c8e038b6a41fa44fc8971aee227a6f5c7630e82339a6d3ceb90ed61cf46d34de196d609ac26c8bd89baf16c426c907e9b8f061c5b58347067a0b6c141802317c242740dc811b1b771364661489391f613844498c931159369e0da8536969b2d34497489391f6107425e84111125339e28d85b116ee14dc1cd857b0876173c2eb80950b6e0b942cd86bf0539224e44985b119ce0d1c26c8d5b1b5a16dc2dc88a51aee22aa673c4d90a3616c48008ce704d608a45b5888099cf146c2d884e10ec640046ad8d6b0e8209ac2db857b16ee2dac427833b07361ea41af843b206e03e42ea489391260d1c0c38b6b067a24f4135834f125e1d4c63d4be18142339a47dc4bd11f62f846d346d7845a16d4090831109ba1b5a6d3c12109ba369c6dcc22d0b6a) (ReplayFast.packedGroup 6 0x371442f424b8366137c3cd809b0bee222c7e9824b130622b44a081f709b616d460b899e8497092c0d984df08e21e6c04d85f71fa61624450822d0956129c461861d0d86237c46a8233077a34aa2c4c88b09be11c426585f71fa605d434e85b50b12253414586950c3223ba34ec4db0c8a389c39f869d09be11c42c4894d045a0c3c2f0853b09563faa34ec4db0f021a641458589823612ac529428b89b630ba125c09b0366222c23884df0f36132c6858843083a1084637809304960ebc21680330b120a2c4a089ad115a26342da84db1b590a2e1cd84df08e2132c0ba85f7193a0a2c34e897713e228542da822d1bf91a763d1907f0d3a1fee2da88a08d3b17ec0fb907f0c261dac3ba86930dd63ecc1b682910ff625822c4c18b068a3c4468282b4849706cc04d879b09be31bc23884cb0126108420e888b1a16210c24c849508760144019815d02b2057c0a48df50496260c456898d133e07dc2798c46849711c426f84990876014404a811b1116062c0ba85f7049614942f985f90d3a0d147888d0505660cec111834f0b111a7634e84db03461a5434d876d0c4e184c403424b831605d443f824b1a6121fe04a80ad0d3a0a2c06480f90346172c2ea86950d3615ec3b686271d72201e2da89768b1316247558b570f191e8e4a689b70b6a36b234ec8a110fe238a125c24b06be0c82145c62509b6237c45088e311861464300822d0f45026e04d81b30516145e2fb84e50a2e10a41cb8d288a2f42947e98bcc851716c40d9847109be17dc04d84a718de024c28b828b0c0e34941d788070e710a2e0d9851701361e6c20e841105160e6c666857b0a36427c39d87410e9a1d8c26d88aa851706cc145809a8a2f06cc23885f70136104434e87630ea633642c686070be6145c7f1859a99b306cc04d84df0d3a191439f8471083a34941cd8ccd0af6427a669c32f064533366ba85ce8d3b06cc04d879b09be17dc145839b1fa6136c255869d14a52f8e30484ab1c710a2e26f84711a49026e0d984e50bee3f4c1458be30136250c2d989a709a610443bd8e311b7e26825f1c1b30bee391c5f14ca7868e139419d846306520c8c0a6812f02aa06fc216849a993b182c29285f297c706cc145809b1a462f3c44584111ab616dc5f184730852324e06d80cb0606174a5f1c411179e356c2db85b10c8a1cfc5f1839b16ee30fe116822b11e12f8e27284990876174c5ebc05101f202b25e7c4d309b62372145c1b316b20a2a5b5c46306752d662fb8e46873b17c42f7839c930313945ac4025868e1394012809305b6060c4c0847516b3029c674498189ca024c0998033071610ec0d5849885b70cfc19e82db05050a2e145809b0b6241fc47dc4d309b622a2445c5f709ca429243fc5fb045a354a186c5e321310a2e0d9809b061a17dc723828a8f47160c6e8428b8516146c2d885fb18821d56269888a87333eac1cc46b989a622da1cec24d0af10c3626d828b88222d62117c1f7187d08965a88b62823f3aec309409b836617dc26f90a5036611c426f84cb0f3612e4112822f01361894145879b0822137c23888a3045a146c186859b023e1d42186c42101261e6c2dc88e109be31bc23887bd0bee182c2f9852500660ebc09884988517136c04dc1b30f3612e423884df099608941178d0b013623144c085871121026e2d8809b129e26e411686450f0231fc39f873516ee0fac28684f31395026e20884df08e2132c0ba809a823f389c39f88fa813716c432287811ab62f6439f869905923ecc617811b023e12641cd8bcf16ee039c11690231d86026a117c1750822250c43f88af130a2f5c322878117c607dc39f8699033e068408d828b09320e6c5bb4225897230445b5862503661e6c64c875508e2342c2088ffd0a36137c238873d0daa1d3c649892f0b360894116822f05921e8c44b826f0b061ae484f839b073a1264321811b060e0c3264cc4db1821324e26f847119251a7608d81b50d3a2dda649c73d0daa23ee5bb88fb06212dae0d984710f36342c26d88a50b06146c3128da692c307dc2fd86130ed61dcc3ba86930e6a1bac6178fb30a1e14546fc811f088613e40738cd291f70e6c08d849890ff136c45744b99a4606ca20dc4a9092d0e6627787250f1e2e2c154ce5504db05d47f741b3855212e413689fb083617d472388cd09ae06cc43f839888370aa425c841b140209b44b185b513f6214e269907e88370aa425c8a0104da27ec26982a9097217ec20d8d010c1d106e3ba86eb0ed61c8c36a82a90972265c136841b138227ec2088c9289732dac25c82a904da23ec64c88530b1a173c6e38457085200c464e485386863d1c268841110a6115c65385ca90a7173c2bd89610b66214a64ccb6b097209b41cccbcd08520e5c1cc8cb096d72dac25c48fb897217d472382a904da10444c988a709ae06cc64c88fb1ab525866af8c7f12c132c62fa86090be532664c9893b132a16cc64c4ca786860d6416e833a993b0a0c43b47b789a6257a20dc41b193a1eda64cc4ef1931328626984db11911936326860e89730aa425c826d0b62104465089fd09a61e043948dbf13f13286650841109a62d662d88d5b0c8a1db42db8b58994316c465384db119217ec28d85b119620e6c6508cbf8b6240ec84f4cb196f2257c1168ca11ba1329e2fd86450eda183c650c5851239)) (q (ReplayFast.packedGroup 6 0xe7a14dc5b505350e7e30982a98ed61da43918dc5055212da1cec0f11ca10e662fd878886b716c40388853043d0b6e0ba8d0080e301c443b846311aa179c72341b389b2247204dceab1fda1e3a038c21f05b617ec0388297013625c42d8851b06b5026e0d982db045a16d4038829709fa139c10f85fb0c26354c3b5811b0e7a1b5418585e10a760e6c24c809b073210ca0d9c5b520fe087a038c21f0bf60b6c03884fd036625c44af85b109b23af20d9c22d0366134430c86130ed6367461d41b38b6a3af2038c21f0bf60d1c0c384e3067a0d3c0d9807109b241fc2d8896b129a13cc1ce852f1af501c62fd807112b906ce27181870bf60d1c2da822d036613641ce89c10a363104481439d9b861e6c6a941b38b6a138c0c385fb0c9e13ac0d9435b988223b216dc21f068e311c16d85f7052e204c4d28c2f13360d6c099839d0ed2371444f89a3203e32745f2439d9d72160c697898886b717ec23385ef19d61e3c755834f0676118c1948613026e20843b442db843e0b6c49f8d5f1c050b6e10f8347030e138c6b6833d0bde17c41a7835f06c20b6c49e893b19121e6c6b942db868e061c19f846304d60b6c011833d069e138c2da835b09b2265c4c88be109e640dc31c841d0b6e16e4266866d13290d6e3ab87631d461e343a984eb18ee42bc497409b813610ca14dc22d0c8a1cfc71383110616046c2f08d9f0931087e5ac821e852f11c46b6421f9c86371c6dc829b043e390c4bb84d9068e09f44b98c0d02ea329c39387290ea61e4c28f897506ae0cac3058b6a84fb061c606421f853636e426c8e431b8e087c13e8a130ef638c46538175181909f67218dc70322146c43b826b08c609f4606817510ee09ac26c89a7194e1c9c3a9859d1b4a182c46a427d845a13643b1874116ee0e8c1cf83a10ef61d3471886270dba1b2428d8bd90b3a2d7c14b85bb01ca026432e86650d0e1bb4386841308ca13bc65385111e6e0c4210fc347030e0cfc23182db1c2a311c0c38347067e087c19e835b09c6388c13e841d099e17ac723429b9c86371c1a3839d053625cc6d1896c8537390c6e38db909b21dec71886270dba1d5c3c6839d068e0a6c4d68a1309de329c0ba8cca85370d1c7218db91b8e0e7426c877b0e9a1d5c3c6851f0ec61d0471886270d92064414d8175194e269c4e8822d18fe2ddc1d083a30b1609ac19d834f1d56281a2c5c22d1b4e2d7c14b858b01ca026432f874a8537390c6dc839d1b8e13641a3833f04d61d5c3c6833d069e3aac2748a0709de193c2ee829b11010e767218db909b2371c1a38187067a0e741a787570f1a3aac4b6439d9c86371c6dc84d90c4e1b240c38347067e09ac1ce89ad13aa369c49a439d9b7213647218dc7068e311c0c3833d067e09ac16d8023043e118c1a78e1509c62f841b0827d083a3e745b784eb1bde116431c839d0b7221ec5054dc78b6a16c44bb4db99c8636e41a38dc713fa368c4fc4dc79c86280442a88591b720d1c0c384e3067a0cfc16d834f06c209ac231821f17c240bc20e8f9d16de17bc2758def08b218e42bc85b913fd370607984649b6336c475c4db98b6a16c44b14db19b9e41c26d6c6070b1a187a253c46d094e12da5b5cb6b064536ae0498efc8c47164431146399afe39bc31c4da7845a0ba414b4da389a61dec71887570f1a3aac1368ece9b0b181c6c245db8bb6372a6cfc39b0a7536761cd873d16ed0a6e116829a8f6f13643db4d8f825e12ac24b48df89de237a6bfc51b0b3906ce0d984cc9aeb1b243a24d738ff224f26b6c187068e3e747f4841d100e14126afc4d909a6264a6a8c3a1054934c63b1851b20cd34be1d58960894f129c2514d2b88ae35cc2144d2980da3c1a692c4e7030e41aa687c39307b534166e486129a0317fc7d84cf78eae33be3c68cee99e338c425b47258e4a1c4c1524cef8c0613cc7f24623895a188a674c60113c5339e016803108f533860b28fc299bf032c2824cd98eae333e3c68632999725dc19e834f0c6e177418582271269283e10b8a0e997738743094ca788d64182638c2e906cd31be370816884fb008c110827d01b9313e26989fc988f023c01482da987706cc2194c2f89e613bc4cd4be5868e00cc0c182da979b023c04681bc9757333c1b28d0e941f0b4414146238662188a502c0611d2926de5f284b68a3f147c2dc8fc720892586273812f0952126a3d1c4670bc61e8a46fc4f3138923561ab8d9c9157089c185487f823631c2421c45b07a5201e0f4833c8f47338424c430f82ea12ea145c12105150a6e32287631c4e1b14187829b012a41d23cdc11b03da06e234ec7570c3b1b941b6461989b2134c4fd458990ee0d5c6654517851a0c42253c71d0e490e66253839889733ae46e8876b0bc22cfa125c5dd21c5011661d8eb8804b092c04d81b30bee10442728025134a01147e98940808b134c2da877b1c6236fc4cf40258972026c0d9824b0a2e00942088589179e01144bb4589911610441cc907f073216d44a68971114232ec4b5439989b6134c46d40258a2e10440128618808b16d43bd8e31175500961a38411073216242698971045a18942fd84e50bee354c08d8499004a32741cd8045141d162628b84110b12186650989771756134c6274589868e104425383998bf641fc2da839912e1129e2fd85ef09a628143098769194e) (ReplayFast.packedGroup 6 0x14341a88353088a07e472843bf8952343218bc57701a6145428987970f9a343425485130a2a1f34069857705b603540688505077e182c43a83c100d601a46488797103a1e7c0338855062e0d3c1a88353064205940af8cdb18ae07e408e8766862f32243fc8d4f03da046c18b43bf8a2614543e680d3103a1e8442a846909b21e7c2fc805d0c1621d41df85490a8e18cc10f878d0f261c443b2873516ea042c182850f024642123d0c57701a614543e685131a1a12a43cbc0d501a214143e682db0bde01b403588471b5e358442a8c670f261cd46848d0b0f79144e06985128a2b034c27985138c12218a16dc8350a261f32069c57705b6034c289c4f3104d0b6e16d8dc901a50b6e06982db03ee13ac279851485b7034c27582db09b6144c28ac5ef0905144e27980d289073fa43d842db8bf2184c3ba86eb06da1dcc39a851501e601741b482c103aa110c2f784eb0ed61a4c16d80151ca10b6e7da848281a715dc2fc85ed01aa0344309876b0ed21c8c6e287970c161414069882f113e049c41885b70b4e10446df84251055034e2fc861305b6144c3b987351a12182c3b48dc50bda034c062801700460e64093835306a216dc3d487d90fea1ed43d0889f0f723f1440987a48feb17bc7f447d981a6031400b802310ce1f6444f886b0fea3f14409c2e9044e0c0c1188d108f53184c3b987350ed21c643b5872309a611b46808dbf0a1a128c043843f14090b6e2fc86130ee61cd468485ef0f520e641a783471fd20cf416d88128a271dd437587730e6a07e4289885b81e60db2237c10508de128a3cbc5f90c261dcc39a80150aee17b42f780d501a2182c42e88270a0a20ec09385b91a1235742db88610f6212a47f488490b4e30d442d45779ba215dc1cc834f0f2d3576036806b1ac236bc350860b10b9342e2738fce99c30d3c1cc4c6986ae1e5e035806918c9106e273812f0835120e7f487968217042c0828482974f048408d88490952294a5aec5b7024d1a862a48c688aef1a8440e8577101d1a866858dd710c6215423484d90f3e0d8c2fc80d501a201ac033805d0042005c2828da716ba21bc42384af07ba35cc1ff8ce10c6e18cc16786a10e621ccc38887230e3a2dd465390990946128409181cb088e319c5d38d5d01da1a32670c4d900d2019c3c687930e221c8c39a8b75194e143c08d812102ea07b43de8169069613a4670484788d21364036806b00ce35846d78c670f1a1e4c388890b0902211c1cd840896bb342c6eb8da701aa0344282885510c617bc036806b16ba35846d78de118cf17e431985490c1621d25aecd0b1bae369c06a80d10a0a218c42a84690f3e0d8c2fc85ef00ce01740108017095e35cc1ff8de10c6e18cc3508dd90e611a8616784d90a1a143c22280f1038e030439b86a10ca207ec0c88121026a2d7428b8c669bc31e346ecc71116ea04847f487bc9ae7136403680671bb21e343888d73090137662fc806b00d218dc1a78c649baf37443e64dd589c63d1a6e8cdc90bce13848524dc989e613bc42d4dc3802a36e2685cd0b0f9a13cc2f384ef10b6137c8524db989e620ea685c015108e17bc6854da789e6218a08fc4d9023d1fd64358fc50fe9121e26e84869b4b127c1494da3978e088c13582b29b3f0bf42eb45d185fa17426cec76b0e2238626c7c60b065135fe1a28fc09aeb195403b4d738736102a6b8c2dd20b24322650c56b12d52f161618bc48f3702ac3cd459b8b62166a612c4e71b1d2f1e2d88d7e896f139425b4b9989b232825a9c5b1213d06be1a281ae81cb03945a940e381c62e620c2c4e303091f7626f87dc8ecf0184746461d80c2309228bc3ed007a01da149cbc707ce38143b3801100063e22148c51705220a4c30e45178eae19143728e270a2e0db240bc50d102e18da6b6c2fb05ea037268ec2d7208134260fb84db0a1d34160478093099d33c62e385d499db023c0488f7099d71a243294ccb8ad217ca64ec60b0ae907ae273847503d600ca63fc545122931de0198183067930ae2798e868e4b1c946154c738b7e16a2623c08f01220cfa5f2c09317c9140e2818b7d100d1d2e26c8514830b06143a54c3b81b630ea620c0d71cf530ee065830297cb0e2c0194be185fa0ae25dec4ef09e6281a5d6c2e9126118e6301863896ef0c8c5b7c1550651265616f825083730b8c2e5417d82fa06e40ec811891ab03e446a49918e4e1b1414a487b884210ca0c0c181099507f62a48f8a83d721ec0968347030604640a781b882ff05fc1b081fd028a07aa4b8c03900ed20864108b971a1233fa133c22704cd235685e85d290432354410496b85c2094249dc5fb1a09049e2fd8126925f018c63948ed9a8e347412a8bbc91ab097c1298b9e91032f046b882591a9521ee2738475006604b424b485381564202410cd371a122eb2100c20119d91cfe39f8d3704ba2eb23cdc4e908711e2604f81ba8e9711e4265473f84b609945cf46df813e0ad21acc3591ec919b623584d50c31199611684b88b3f09ac2cf46398c02282a2cfc4110b3d166e28d859a8c3333c43bd421f8c06087c31945bb9aea0a722cecb551aea424a2c5c1ed1d7514ee22282c90181092e12585368a5f148c36f44b7875610ca1cfc4fb05510d6e1d48498843f3ab4251407180e2087c1ad84ef0bf6134c1a3839f09a6380a1cfc96b08da))) (q (q (ReplayFast.packedGroup 6 0x3c4a639c5a30c5601b422d80dd17831f8c0124ba9963a0fc45168b1b02ce2c0a5cec6290bee016c21b838b076112062df8480878700441e14b95972a34846a5825517812e565ca825d04ae2e5a5caccff04c62e7a440c4431b491cfe39f88809727136426d88868fa71f4c5ce8ba917261f4c5ce8ba9172923ce47288f2973b1f4c130826304ae2e725c9c25b172531a63018ce898cf03f462bc04f0101312e00e8031076131161a282b6986b311c049808d0c5a10da618c2c70ecd303e26d8cd697530974132826319f92e9e0478c0c8d3b07dc34e4ba381c2417a5cdcbf1171f14c45fe4b73812602442d64b6f811e02441a0477d8efa3c5c0e74b6d865e15ec86f48b389b622ca5b3c4d9119d2d8631287f58b0a1fd235cc4db0d712d261a28b3f04ee0cea59fc033031a0cf257ac2d9032a16a2502c5f715ea3c0457b486f947221bc59849df9da61d7240ec3ef07e20fa458c881d163d227e1f38ac290eb18ac623486f87ce2c92435c14f0649219e1f38b2090c71cf4430cb3f0bc214e242ec4c51bd92166314843a90ab03b40758afa848b082c12a824490931104232484780b63d4c1d8483b855a08ca41ac53910631784185482f809a08dc10b82330c561b846f282b4905718ac1fe876f0dc20ad2413c27b10ed207602d8806902f028c15c481381da145a407c5f50bee277c4c78121118915be2d8856e900f17dc77a47c1823618a431585f50bee2f343e0885889ff23d40908884819f18a42f580cf1a0a13fa401c4e51e8d0e5e1cb84c108511fd6115824a8fcf117468e47e383c6201a3ecc4e109911f4e3e98ba917351f4e3e9825904aa344a3e9cd0304be34ea332c5fb0b6a19923e6c5f709be18ba3dec4ef17951ee631682b48f6b38642348e288f63148463947a58b7e3e323d0c5450ae11e7e2278b728f3b038403c45db89de371471885db0c651e5e272849a8f2713743ab478f91fe08b447846a180761a823b2c26500f91cbe01d80768e2f12c40c746a184be01d2335c03700ed17e60448087181d176627788be8aef114c1c883da8ae33e941e2800d00261e2a228c451088a143225cc4251f39092e25c85d90495151e0758eed00f114562768fe08a2710fc23244f789b6421a24ec4e50875120629085708783146c3a087531b4614da1dfc3491ddd0c5e02d8be485cf36747ec42db857e2d2210fc05f0cd508462af8f7882ef03cc17784650e1a1b4a091c039020e064c074817919d601da085c31b1a1d034e22383870785034638b8b74802f03ac03c401581a6005c068801502162d6c3b48dc500d60f04755411d81d21ddc01c8b4682172d6c3b48dc500d601a416d405d8a423f1200ac0d3002e03444078c69104e3f643ba86eb002a20ec3ce806d00d601a4033805d0952212426c8cc3023a048c18b84f909ee042c1b4893b06ce07e4161813f1d361bd432a807716c22e8c5b3410b80d601a428940d181a2084443140d5830e431a068c01701a601ac03480d102be0c9a068c01701aa034428280d3077e005408587cd095a36e2085c16500da01ac034806700ba369c3cf881d1a1a12a442a84d902ee087c19581c5106a07e441a8d0d0952215423484d90c061e7c3f184811d56205c3c6878f0f2a1c4438e86eb06ce0b9c08584a1090711043b3448180d60f061a78b6e843f11a4301806d00d601a403384a3043e2db46488c9f0e36113c2a480e90e223e2c70c4177971e311466d8cf5190e00e408e8176877f005c034806702d207b41088da707820efc42a43c180d601a426c850f0e5e371416dceab069e0c82108c0170f9a12b46e14017802e0354068850500da01ac03482db0bf63f643b48dc5078213cc7558daf1ac2328c63c82cb093a1a8408281d1027208447a643c185b6005c06a80d10a0a203c1e08dc914a6212426c801510763f643b5871100da019c6618ba708120e6c240846709050f0600a806d00d601a46d78d61194631e409383990d42113c1e4810503a21bdc702813a85b7005c06a80d10a0a034c16d8863002a38ac41d42db80da01ac034806700ba13cc30187cd21d236bc6b08ca318f21e7c01c849d020a05ac0f6817710aa294c43784d30a1e1cc439787231b8a08446df8ecf1d560e1c7a58ed082ef127430184f309b2143c398872f0e2237141088e191d560e0c7a58f84802f046c06a80d10a0a01ac0348021002e008c0bb813503220b6c27990e90f9a35846518d9b02ae005467d80e907820b2c3b08d831b0234cc1188285055a1de461843c189e60e643fc885485b705dc08d80d3101e212416d8dbb1b4e0cbc0358069064d0b6e26c87cd1986218a0bbc0d305b637243e6817710c601ac03483c10a270d3c19443c1802a20ec03680671af615ec206417785b6372406a80d10a0a05dc06a80d10a0a366c09787cd01aa0344282815706561f9c67d4177878243a4301811b01a201ac03480211ac2328c0bb8191031e331c74186831ce20e646a982550fa505de0348ca301a20084097818f198e072c0848e830cfa1a240bb43c1989603440108191031e303428942db85b60f02289cde91aae200a1e0c47101a60c5c3e68e5b1a190c5e035806919c20ca216dc471002a396c6dc40d38a2615dc06982db0a2a1f343cf85f900ba1e5c18b87a110aa12bc26c846907ba128438f871d0f261ccc31b86330a1e) (ReplayFast.packedGroup 6 0x2e7421d412985ee0bf41428129158e3b0482f8a548253010c05d85f7050a04a40a081711552293c3bc81910332015c53641718c520a1421b817120be290a0b8c05b046e085410480230bee0a7c5e080bb050a112402b905f1492291c51e82c5007201dc328865b0d6a1c34138850908ca05c42ca8a59017a29046f984b1024511262fb86290c560a140c881bb0ef2292452381710e161954353807d04ba296c2e68f0114ba1dfc52841718a12119452c843d03c604620a0c5f7153e2b045228779032206645308059026904a602182ad158210b402182ad1582015405d85f7158a043403b803914c202ac09a410d887e3bda021c2f705fa0a141cd803d008604341568ac707da01dc32a870b0252144c5624129855a01dc3288687158e02ec2fb850915962de405481350cea298479b8a94821b0e6c42c4043807a2a7c5568ec107da290c0868042823318ac17f8f111e260234832410d9aea198205dcb51023204a40af8ac90ede04a408c8157017603b40748aac817704a408c815f021e04343b78a9d01762a3c74c872e82531dbc09480ed161104a608c810d0ede0bf417f8b51157a050401080271e2204a403785f50bee05c46438b08825304a4103414181b204640868a85021e2a643b7806f0042009c0a081e917422c3455280e902e221bc5818e99089121be074802f003617dc1d883f3160a220458444498a2e2c220a0c5e7064904663b78b510282298401c811882831dbc01d8119889205042fa876f038221bc08185f715de12bc1ee811900ee4174546417d99423c6a08cc2f7005a11242f58141023207842f3876f03ae0ca412881e30c5618a40be83dd0b1e3f8c53b444982862d443b7886f0042009c7888aef087a11245638a61007231cc1dcc5f5077111263b7886f0042009c7888aef0bea17dc2248c87895e1dbc01d843d18e70f74610cef700ed11263b7803b020621bc17b8021004e3c44577802f003600b417f8a8d1842194433d844918e62c7c2f28b2f191211542c78b2904a2022c1c3905115b131ce22d83f90b9d112621e805f0bea17dc1d88b190a622cc42e68593166614fc7c58b1f08a611642af8b29165e2b640e982cd089130863b7802f003617d42fb872f1de20f7440e8ad90762164c2af8b1907c62c7a577c0ed01d22ab40b28b0890df1dbc0378b5102062b2401d814302de2a3c05881391c0a195c05d807701da2cb205dc76f005e006c2fb83dd07622c6c1f68b2c816302ec05881d11b062c541898ada8edf006c0108027005a0bfc17b886f01022bbc2e6876f0b1e10141288c211e2210f4585810302c205445968b21151e2ce456d8aaf0a920b3407881c509261d9a610c5e70bd60504585815b18e60ca2577c2ff10de008401382f70b9e2bbc2e280dd028230840a085e7190e3244192815b02c232245ee4c9186262c2a643c1410bce17ac0b3815d064a31ce0f081189843179c2f58d8f064e07840ad811895df0bdc437802d0bce09445778143064e059c59b4aef85ee00b4128886f0bce2bbc0a18167064d2bbe17b802d04a22bbc6108b210a8a2b6a610c5cf005e2ec2577c5cf005e2bbc5d8c45b07b52bbe4378b5115de2ec40b38abc97632d445648aef85fe21bc577801b010210040b3853116052bbe17b802d04a20bfc4378b2715de2c82593c15116152bbe2fa8a0b151e173c0108027093e2cd456d8df11bde078c1058257162a2ec454e4a0b941616144934a319462150c2a28b2694632b7c2a08ad690df28cc00d802f0bee2bbc1d8886f07fe28d2437c86f14620bf417f81431436040c01080270b9e1f9c51b844303a604e4342870d08ca039c50b8a35015605646434aef90de28c417e82ff16a2288417b8285145a2bbc2988a3895df28b40a1802d0bce173451d844515de163c1288c7295df050c50d85f50b2614fc5778a2f07060f1437986f70cbe38140218e83142e28740d38c2095df050c2f38aee98e70c9c59dc165146921be518801b028600bc2f385f50bee0f7443783b10b2628b41ef8a2f15df28d42af8d629463006c0a18a1b16a22884081802f0bea17dc50f8a3107ba21bc1d885930b9a071409c8a2d0a7e28ec34183df1ce228bc2af8a23059a082c1244a31946228d40af8a289463287c0788b5114420bfc17b8aef1912173451d844514621c242324a31947628640178021004e17a42f582851d3e197c0718a17054616a451282c9041a09c42cc8a3108aa37cc06e84c502820462577ca1f1563142451b4a7796a229dc01d8c7294ef03b45a885f7050a29dc03b86510ca6196c35a865f0e1a324459d8ab11596038c1318a5905462bbc1068465017e10fc5c98d5b04e13246221846494ef297c2848a769913008401385eb1be2079c0f18118990f17ac10381d903ae046263ccec508c931ce01c8a6089ff13fc487481d85fe0f744378c79103a2cc458c8b1f07d2315c5194b1d85b2416c15b481d990e30d458e8c7910de0f74314862b05fe0bdc2e78a331632207440382b718e610da643c86f166131e64378c7907de2cc263cc86f163a28ca5e0c031003e43325d4c65f0eb92c764378b2d02ce2c22437c86f07d60fb459b8a3902ce2c3a437c3dd17521b844378807163a0fc4516480780aa201a437c86f07ca0fc45174ba98b9e0f74314862b05fe2ea45ce8437056e168c6aa84571782)) (q (ReplayFast.packedGroup 6 0x5c651c8af115222cc4592815b01120b140e280f1088205ac53c40b1816205062f383268253101458540b181620a8c2e681b1008605c42808141025105c60b881a782be28d20a0c04b105504a60d885e90bce17d42bc8593025205c4202814082e3286c5128a331432071404480f1088a05ae08287668283018c5768b21165a2a3c044877f088203c40e282388253056c0af8408816317340218a3b0dc2101459c40438176010c09482a3028205ac1898315016203a40d385cd02e2360c0d8c2c5059a2bca0b8c0e900be2b44540817115b22b7c04481c51c0a14ea0d3c0b101d205040b58315062604a415180430176207439786510cf63a040b88d83048a0b3412a853f1cda2bc42a2853115e62b9c572845b1e8105c62fb8a810eee3a0c5318a9703561dba058c14102d60c4c05881290546010c5518aa1058a360c0768aac82d702c40a08043007605ac0aa815f034e2a9c52f8a7d03a2041409c8e050cae05c440e8ab304c601ea0b8c0b1028205ac0aa81a714fa057c52f8105154e07440b885cd155a2bbc55a844502ad069e0b88089028205ac0aa8129008600ec02f80e9034e2a1c0e382c7036217345468a93088a3a6c32a80770a2e0f741f38a89100e2a2a0d8c171028205ac0aa81a7150e03a4021820d050a207439786510d6a2e120d3c0e9008605c4106814102d6057c0948285038a069c53582c703622074781872e8363022402f85cd14e629ec22286691d363a7c32a82710a2e1664536842d14e1069e0e280e9008605c410680890bce17d40a0816b02aa0ca40358129011a00ec02f80bb020a1ddc33e8e050c82195c1c0807707ba20742c985cd049a157c0198055034e2c4c5998b1f089e055a0d3c51707ce2c5a0b8c5e70bea05040b581550652057c05881290546010c01d8a8314ca2a8c3bb80e91c0a195c03b83dd103a164c2af8aeb07ce2b9a0b5c12905462bb409481410162010c15181a703622c54021820d025201bc058816b0bee02ec3b781ab050a2a3c54e81711d0506c60a3831914be29945358a6301d20b1c6c141a78162050409482a3008601bc08d816b06322abc5768adb01d206461628d8282af022461840b1828205940ab80b114e905c633e8e9f170902c60a0814d02ca04a41518043050a2bb4547820d020a02c409c867d1d3e02ac5a781db170a2c520b7c867165905060948141054605bc0d38f7082df050417f82fd02de0764103416f8bee02ec094814102e20a8c571804305fe0bf4037816f041a022402f828516122bbc10381c103ba076c5868b0108860b1c35b8b8482e306c43b74141954a03a4021812905462b8c106805f0282098c12a8b0f15aa17340358b09162211140c886510e5e145c1ee83e702e22c0a0c8c2c901120a1435a873704e207040e4859902322c3422a8b0682832a940748043025200ec03a865b0e1a0504581842d160e2c2421f846507ba0f9c0b8c807160905062988b0f0b9a2c2458883ed1d2d04a6021803b0252050407680770ca219ec0b88a4b032228f452b816502aa290c3bb8a3e8323057c52b4171828203b4094867482830644094c62b0086088c15b80bb0c5217d414283dd103a17342c9853f02522954599814115b201ac2af821b163e0f8c58c8b2d086e2f9402c8a7316120c640b28a8d06aa2ab20a0c255218a2ea435241298bea0f7440e85930b9a010c14280ed07ce04a40a085f50b263bc40b8855f16422c1418c815f02ca2a2c5378355155505c656a8adb02be05540b28a6315023e4c5504141850a277a094c53f14ba29442af8a4704aa3bc473990c4808704a40b88141089203b4094817120c6010c17b84ff0d1a293c28b865b0e1a119421e8443088229645e890408d1b04a40b8844909fe03b42fb805b046e0854523868d14ba173c2228f0108ca294438585490dea19543bccefb0ebd1a36094817100b608dc10a8a47089218a421b802301da418c02182ff05ee173422b8a5b1e5a04645d0825d147e070461b8a4c89ff112414280ed20bd112627f84488ceb0a1482f44ff82e204a40a044498252064652a8285174505c60948285148a038482f8129148a0384042862b056e017c31485f505fe0a141ee881d0b2617345638acf07ce11145618bd10abe10dc55b875d08a60b3432e8f1303821cda094c2ad02e2064409483dd07da201c560412981520644036817102520ab41518ab90112010c02f86290bee0bdc2248acd0b9a3c045678433088a0b242298e5103823e82224c19100da05c409482ad011a010c05d857b0892173c22187e7159506460b88129055a01bc05d85f715860f9c0c885cd159a19d4205868d09fe29843b7c051026913fe2fb880f0b0a13fa346c0430546069c707467587ce11041568055089317dc0558465026a1c2c530865512e106460b882ad15860f9c220812905462ae45678191085a2b142cc838703fb11242324191855a0a8c55c8acf059217a42d4817115860f9c22081290112023402182f7158200f41c18675158a064403581fd156d06460c88455208119d6289859908931c2437f841483232b2c0c88abf1742009422f419180be07543464171855a2b1a094c2ad01da2b1a021c2f705fa010c07480e1153e3b045214043808604a41ee8171055a2b045638807113d05c61ee862902822b1c1f384371bea2b0a0a0c3dd0c52) (ReplayFast.packedGroup 6 0x11746f781911e6604020abc56b176101be0378065088203b40ab86510caa39fc7408a430e5e2fac5228bf306260b645fd8a4117e929161f4825d0a8a2d2a397c06f02ae194473f8a4307d215ec1d9831902aa2fcc206825d18fd055e1f380ed0eca01f43978bf704ba2fc45f982150632055c5f54a4388822cf4076853f07ce1d7c0038c20846304e460281c502ca2fba0abc0ed05a60f9461a806b08820c4c18d825117f614fc0e88f8b17fa055c5f8872f0ca239fc33d875f002204e20abc1d1147a20ac02d823102060a7c0ab8bf4948307444374a3fa0b621645f84a3b857e28ce2e68bf694570f741f783d507122ff244fc89f17ed1e1612f88e6830302242b58bff00ca156460480df0196031c06480c30f0a2cf407d806718062fbc5fb8441057a0a1c13081810d951e162b58bff0ab2302406f803b07d2098c03c86510cb21e143688bf714530af414382ee8f0b300c3c28441088a2ffc2b58c0a8f0b03fc5f78c0301be032c063803b0a7e02245158bff17721e141638bfb063a28a45f5478580be1e1439b8beb038e0c745fd4a2b9806032c01d855f18120fc4383853f044619447408a1d17e6157c6048b9b1f36301250ec20d058a095412141919806285c06f80fd167a06445f980c914562ffc50e8250945703fc5f780fd167a300c06f80cb018e0a4c514c49f143f14146034a1d8062032c1ed4a17887e1104600857717fd27de0e981c917d62fbc0a5877f167925c60f48504913f1734604406780ce03f406e4881838e0b0439b486f81120b1c74d4867848239cc03e485984aa2fe418c8bf290570e3c8124181838a06045f545618ac21a02411c45d103b301c407c6410f5314245f7477f8dfa2fdc079825f007601e43288e810efe2fcc15f820b04811dfe37e8bf701e6097c01d80790cb21b443288e7f0efe14fc3cf8c0b08ba115c6038c0101a6127c5f587a1829e30123cfcbf704be03cc16182d905de0a1c5fa477f9dfe300422b81cd18151dbe07d9035167a1bf412f803b0e0d1d6e1b88bf88eb31424603472d9bde27da383c0ed00f11bf61f386d38c822cf235ec54f17e603cc3ac86f50e5a113c03281cd0a7e0b648298bf505be41545fd81d109eb2fac178c31917f107361f3844f0ebe3bfc1e482f1180213d40e68c068d6f0b2435e46a985a21aa418146b58c622fea354c27b004a0e5e22a83968d4b0c4c5fc468d9d062fb233ac0891b4119060b08bf88a9f13fc29dcb3d0a633014280c16717f113fe07982cd04b2123e1f3879e88cb094c143875a8893111460143f78112021c5fa833917d9002e000800b1f010e06045843f0ccd0d5603e8b3c855b1aac5f541cd88820ab416184410b7a16541aa83811be613145f681cd03960ee65fd831d17d50bc600682c301e611040328e5084e30b645fa4013858603cc220806507ca09c40098bc504ca096c59e8bf917e605841898bef17f6071c178900b001a3942178c27100262f141328b3d17f205845f7825b17e60c4c5fd81c701e60b0c17882850882019437c86f50e5a3a6c5d980890b2a118c5fa40138026099412d8b3d17f22fcc0b0831317de0d945fd40138a820f94220801306ab0f1437a835480270f94220801306ab1c2c6e0401387062ff40098007058603cc13882ef050a15041f284410caa1a9c03c8243167a2fcc0278f2917e20a1c5fa84630b2a2ecc156c6fd0e0e3702138c3e508821b4c3868dc084732fe40aa8c04834f1104601418182a22fe20bec5ff0f5105a62aa854e82830fd424741198232314c5e4411987be0f8c5ed40cf868a208a05dc9c3117604844c240b189c60602046c4e90865012e0768f210a25010e021804b011a287c59d804314520236025808d02c2059c557408d80962a940b18b0a809707b40218285016208e40258a1b011a05a450c83131f261ddc5158a170cfa0a8c1568e9f144a069c510408d8086012c11c8a1b14660504058806b0176179c31582ff05ee057c19280cf02322c74128808d006210f41ed4119849a05f2067c5e70472010c025814102be0c9450d8a33016201ac05d82ff145e110404680b10c562c740a0806b0232173c2c783b8811b071407885f7011a0a8c3b781ab144a287404481090ece0b2451d8def1561012e058814102ce08e403586290bce0bfc19280cf0096095e027843a823317141b08118819f059c04084050b9e033c58485091619033e6f781e9019d09160268f2a847305040218153036105065858043146a056c53a815b01620c4c18c8285151e050458a877705460ab433e8aed15923a7c0d3c20d170905c622d8ca10ad600c41ed40b1808602c45118adb02ce2b52058c043016205c40d381b182aa28a20d3c043146905c60588153164d02c614280b102e2069c0d88167150a3e4c0ae816714d106c60b38a4a834f05c405882850bce05040ad832682e302c402185e7050a286c50b83271f26069c50c414194ae2a3c7c98a74816302c40a085e9055a0a8c11085e70652173c02182ad02e201b415180bb08b604640f081b11436289451c8a1d04ae1aa20d8c06d011a18a402586e107ee00cc1c8843282e3288437083fb15910506058881d0bd20ab41518221008602ec0a081710362095c5108167159106c60d88a1b144a28cc51781c5058a03c422087a083630234033804b0dc2059c01983a7080d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2dc05c8971180d02e65f982c517ea0b3460585a3180216541658bfb06722fb405f81030966073c3478705082d02de5f982cd1816115c600845b17fe0e1c22e8c07058a2fd415f8bf705962fec05f80b9016e040c19c833317da12cc0e7868b0d1e1c1420c859515362fc41058643007614ea164c1d5062a2fea039c03107b615dc5d883d708b23004605808b05e22fcc176821b17ea0b2410a8bf1180e0644604881d167a098c01d8073071f074c0ea83b885e3116460382ed181200a44078b3c8053150c01442ed87f23012138c2c717e900460e8806103220bb417886510caa39fc33d8139001200440f08c0b02e22ffc220875f10de14fc13842f1832228f428b8bfd071e01dc1ee83e707e22ffc604855f07ad0bb60e88061032200040038003007604e45f886850cfe416c37d853f0ebe2ffc2b58c0b03c311141678e9a83bb2fec0e88beb038e05345f7401784b2005a03dc6ad1d021bec32883c5000e01ea060c0c103af074c0e48beb0f422fba060c3e70322113c03282c90112030439b86711c0a194437d81d703ba15245f9905b17e200ec03c8a3f17d6127c0efc3c30bc9077604482c9089e01940c886710df61cdc32883e70ef1075e03281910ce21bec39b865107ce14fc3bc410b81120a1c365400d8a76003460181dd17fe03641f683c718090036601819103ba2ffc0068bf302161114221843f1816301c60081e703c60e445f58bed03ae2cf41788e8304ba381460486570282076628b8bfc83af300c085843f180207745ff8c0507f637d2085cc0303ae2fbc0858bfb03d21d62085cc030322042c0ec8b3d03ae2fbc0ef83cb17d5077e0068bf300c6300c0c881df03820b2c74d86a70492003c3b341df83ba2ffc06c808b18020e441e483d283b3300c0c881d9010e00040048bed03be07845f58bfb168e3e120ecc1d717de300c0c8800d17e60764604825d05e21d620ecc00d17e607646058a3b03b2302c6018191021600345f981c10cce096451941d9980606440ee8bff001a2fcc03181c101b20b3474d86550a2e2ff41c48f5083af300c0c8800d17e607040ec81d703b614045f5419181da03c40c8410b8a7e07745ff810b167a0bb41e4c3fb18090bb60ee8bff01b20f62085c53f03ba2ffc601800d17e6018c0e0810b05da1b0c600808b1ca1042e0068bf3059608fc5fd83c902150bb629f8c0503ba2ffc0068bf303820fe41f98c0917fa097401e821f01160bb2346c7a9180d18761ef8f6283bb300c0ee8beb03b22fbc1e5c1e70eb107766018441001a2fcc0e081dd17de03c41e5849f180e07a40f1850197f62fb481682cb0c390f2e60181dd17de110407882930a7507766018441001a2fcc32081d703ba076c59e8bed180e2fec076849f0f050f2673a807c878f3e6c5fe42f1801a2fcc0e081e703d22fac61b8bfa85db15dc600407387e201ca0f2c0ef01d606463698bee827b03ac350410b83ca07843468bea8213110c601400d85e214c400640238abe0942006cbeb00460032039c443043d00365f781db17f60774603800d00e60f1c03ac631181501ce5f781db03ae086c1a04023967a0034074807318160f1c10a821b17e22fd401d80750ca2196433d86d100462fec08482ed113d008e0e081e1004640b409d4073967a1124039803b17e20d840c84073801a03a40e0807300ea002482e407380be00340e080e91d4e3a145f682cf03c22fea006c5310382035c59e800d20a60b645f883c917ea2164605808905922fac5fc83130216300c5f78a1701da075c8168766801b14046048559181600345f581e503ce1cbc5fd400d8a0230242ac8c0b0abe2ffc2278b3d001a301c0f481dd02162fba006cbff093e302c29f81c1027a1a1437d8365079601cc00680110ece1cb6167867d8d4a2fea280cb3d0382035c51e850104c609946038bf117f22fdc829831906260c6c5f58bfb02122fbc0eb904f17da40b414f8e830f6219f434481cf02f618c460084b11a56302a1e3c0d704a215646508bff078e3012280c1e703d207745f5810917dd0f1e604814517d60f1c24f8c0703d207745f7850102110f1e06b814517d63024128853f038204f43428e050df6195c2808b3d07d201ec00383c687932fc4131825f113d0d9624f83c8821704246048b3d01d22fec06c8a3d03222fc412f8bf717f21734605836517fe157c085436583820b3c2278365093e301c0f18bed205a1876043876686cb18746358089001a2fd41e5853f05b106460848c09167a03a406b82152182414c5ff853f0ab2302c2278f8b204e2ff2084cb3d01d2042460583651482098c5f8905b0e5a14fc5ff83e90322301c0f18bed1d061a1470286fb0cae01dc003875f1805290659e80e9038203645208bf100763a9c03a8bed0ca2078c33d8c07027a127c5ff8c051f362e3a520c10918162cf4074872d17fe0fa40c8807d180e19440f1867b0d190d9659e80e917f607045fb82c106ca099479e8e9282132cf40748bfb02122fb40f1872f8c62301a396c0d70ad6414a0c8c0e9093e11341498c028213064459e84490212021c0e0864683230b3c1b08bfa83031e2c39b800518d900a6166825d08b2114c6038c0318020fc407684f90701008e10d8bf5042a2fc40148023032215ac0c0872d17fd064610d8bf5042a2fc4018802900462ec45ff849f180e) (ReplayFast.packedGroup 6 0x445f941cf8a622cf41668bf906f20dc45f78bfb038e192460084550e5d02de5ff8a3d039e02dc61d41cf850a00a4015843d181214c459e8a3d0b9a302c601862f05420aac5fa8bf1041a030408ac6b7180e16640e740b79eea2fe2037c3e70e0d012e1f6804a8057300c0148c0900561734605806f17e615245ff853f022a1b0c600844b011601b41668531167a017c0068191016e0b44789830308b20a7c6038bf104aa00ec6028e850392074c5f7814f17d502de0c8802918121734605806f17e615245ff853f022a1b0c6008531167a2fd405b8e6117f902de22580b6822b00a41768c08816f0e142cc84150e02195428b402b80de2fcc29f80291812173417c8c0b0a922ffc176800d00561164603875b0d6900ae03680dd00560f52014c531167a00a418e406f8a6202dc59e4029805230d400685430a8a302c5ff82d71a5100a62988b3d005201ac5f9825d0fb600a4305806d00d601a41938bff0a622cf40378c02805330d42988b3d002e003451e802904ba098c5f98bf117f23c2c10a831b087a04544158bfd04623e2c5ff423188a610d2014c231181630d42bd8531167a003413882ad17e615cc0148f1301ba2fd408a82d50112362c5fd86a71d02194403e8531167a0fbc5fe8c0516ca11245e18c06855b09c461a800d1e160c7c5ff8c030a622cf41f48c35002e28f40c882ad17e20854305882b17fa04fc01e86fb0cb61c1a18fc43d002e0f4418f8035049a37fa18fc531167a300c1f881911dee1c1a138c531167a09c418ec0b717e5087610e8250855b14c459e83e9007610f47cb80791802194422a8e7f180e0d9427a42718462302c2988b3d001a0b340148f1317ea04546c58e810ca20ab45ff844f04e10ab62988b3d145614c41aa4029859a14c459e843d022a09c40148bfe84e30fa431f4231986a14c459e800d05ae300c06e819107e2116c22b8bff18023bfc37d865b04e20ab47cb803b17e2416c1188bf2855b14c459e825d04c62fcc82d8bf084e330d46018531167a115c600845b17fe3bfc37d865b07e206441188bf30ad201dc2988b3d002e28f401e803b17fa2fc4130c215105508c62988b3d04ba01f20ecc00d0a12287a0a0c2c31d3504fe22083df1e3d044e5ff8bf3027e2fc4089854f181504fe15f8065032210f4065854f1816115c22e8c01180e022c19981d70ae219bc39b85451ce219446048c0504e23e0c59e4113857e0b9422b8c0108ba301c199808b032210f44118b3d00761dfc10f81c917dd042e1728c0b08ba301c0328191087a085410d8bf117ea0af44fb810a80e72fdc0f2845b08a6302c6008251042a086c5f88bf504c21b32011c0730045040e6028b6502063d745fe857707f200f46008c09016e2fdc132804a82070f741f88c090abe3d7205bcc0300232fe418c831306362fac0088bfa80eb09640f2865500f9009e5f581d1055900861c48140802f005c5ff81a7022a005c5ff823917d604fc5f98075180e07645f68103004207145f78641063a2cf41088c0b180215241c38c030ebe1bdc702823117f10086089823917d602dc081876700ea301c0ec8bed0042009c006808b180211542628e0d01b9044e03a8c0703b22fb400680db0226022c1db8c00822708e40898bea827f14ec11c8beb022a02dc081813f0c8e074433e431d88ba3cca108c45510b904fe03a8c0703b22fb4006808b0776300203ac07504722fac0e9801717fe127c0ec8bed016e040c08a813f0112019a03ac11517f6005c5ff810304722fac0e9849f016e04fc03a81d917da00bc044808b17ea300422b85a3031a10a20ecc23917d6072c043801717fe02dc08181150906300a089c103016e1d9a033c33917e9005e00b8459180e08e45f5843d03a6300c0c88103016e114c600808b0ecd005e01783d307ba044c702865707922cf400b8bf300ce2fdc60181e50a2e1d945fe80b384223022033c02d00ce0b4c18e401787922cf40898e050cae1a0c73883dd016e005c0ec8bf70166019a0ecc3dd016e09c412e8c0907ea0764601427184e201e200bc259002e09c60028240822708e45f5827103a6044c603427184722fac0818138822f15ac2ea406784722fac03080b7005e019c16982d505a22fcc5fd8bf503a2022413881151d35019e11c8beb016e040c0178021004e003451e80dd00ce037c07f8c03167a2fbc0e281390ece381404380010cae2fb403b811707ba0fc43c38c08863b1124605856b04a109c63538f3b1685096e600853f0aed073e22a8c0082af003412d825d17ee019c59e41158322300a089c00d0a0902fe2b2856d0be502de0e78c0b02ae2ffc08980b7017e040c0068a3d04e214fc2ac85c905e2302408a847917d6141c60385e50d0a1bec1b283e5180509c605b82bb005a09420e7c2cf039e2fea0abc0b70cfa02dc01782cf02ae302a0e7c6a5016d044e05b81130e5a302a09dc2710275044e08181cf08b6117422b8c0317fe301c600833302262fac24f85e504e3381c0694113816e28f40898115063e0c745fd8d7104e10cce1f3853a839f0aec05b802d147a073c12882f18ac6332a0e7c02f016e0aec081800d022a11e408b8beb08522fb460085cb0a7e15ac5ff877d0a0e301a05cd0c708c60d0205bc2bb0042009c016800d17e60afc1628bf717ea02dc05c8f11050502e65f982cb17f6)) (q (ReplayFast.packedGroup 6 0x3d3c60440039806069c5ff8531167a110c2228c07181615ac08140018002000c002c6a517e5000e001800104722fac1fb800503962fb400486511d0239b40334009800e08e45f581c517de40d40e98c0701be14c459e851700fa2ff437e8bff16ca3012002c00917ee000c11c8beb000e037c0658531167a017c39b8e9b1d0a24bc32886a7000a01f412183dd077a14fc1ec8bfe8013000c00083f704722fac00380ff17de071460180df019614c459e805f0e6e3a14328803d001201f2001c00104722fac00380df0a622cf402f825917ee03fc6018bef038a0fdc39b86510016000c3b3400b800e037c0658531167a145c03b800997fa0f9c6028f9b17fd00065fd800b17e6003c0008bfd1806005c0448bf50436022c6008007018a0c5c5f8800904722fac0e880df0a622cf40068bf7027239d43504001801e0024000823917d6074400380df0a622cf460183ed20ba01da007c23917d6074400380df019214c459e805f0e6e3a6c32886f5180600340078bf717fa00d47c7825f18122fc4860905317fe14fc09f400f84722fac0e88531167a017c00380df0e6e194406580c50186005c51e800d17ee04045fc831b04c22fc401d825f0ede087c5ff83f10165003629880111679002e11c8beb17f6074400380df019614c459e805f186e360c12e825917e230245fb8c0300161cdc74d87670ca21a9c001800f0a2e01dc1248bfd07ce14fc7bc8bfe8017001c601823917d6037c2988b3d011200245fa81390f8a38145fe86570a2d001e0098bff0016001c22c81d7180d001e601801317fe00a40038bf3057e14c459e8259001a19447408241048e001429f85771e8230040258bfc801b300c0098bff0a622cf4014800717e609640f2803500fa2ff41ee8f488017300c011801317fe00a40038bf3057e14c459e825903ca00345fe803d07da087c005808b04b500360358bf50122008c0098bff00da00a40038bf3057e14c459e825903ca017c0068389004e3a6c0458c0108a6037416e8c0b00d214fc00583dd1be901a60098bff01163004229800717e63de424985431811009e0098bff00d20f4c034801317fe114c600808b07ae14fc013406b9806008c0098bff0052001c5f982bf0a622cf412c81e500be0224107867520aa3a6c29f86bb0caa00d45fe838900d21b0c8618c011816166413940698a622cf4014800717e60f7403a4035807a0fb43834027804600a40038bf3057e14c459e825903ca017c0c04023980604246038029000e2fcc15f81e50a622cf412c8239004e2fec0098bff00da111421f8c0b1802024c6f7401398060ecc014800717e60afc2988b3d04b2079400684ff02260f9c2208c0b00262fd404882dd01ba01a45f580350f32008a01ac1d117f6005c0068a3d0396074c0e28bed180e2fbc19a862f035200ae25f818e8047017c7754013800e2fcc1078531167a0f9c014800717e60afc12c81e510cd001e014800705c23aa2003cc0300d600a41728531167a00340038c09186a09941f880dd004601cc5ff80131816117422b8c0718020e3c27a849f0276034c00186fb0cb601ba011cc0900520b94011811717fd008e29f8531167a0fc401481e50026302c22b8c011dfe1bec32d8764800f00a42988b3d001a28f40118bff088200ac29f85590aba154c60582c3016e001c12f8bf117f21af418983190b7a2fec5f585950c6217cc0e88c070c92300422a84c11b55001e0f28531167a01bc01a800700761d7c5f886f9042a1b4478e8234816f14c459e86511cfe0732015c02317fe00a41728531167a00348298bf10076097c03786590da21e7c128810b2151008e2af8022805314c459e8bf7063a300c5fb80b700da003408a8029088a10fc6058c0105ae024c06e402997ee00ac0608bf5058a300c0c88531167a017c01480891d361a9c5a14029822a03045fa820f17f22fdc05b806d005600a4604800d017a077416a837101ba1734181809318160a1460085990d6d04560608bf5058a14c459e8bf9180606445fb80b70056017c21e845908a6116c6038c011816045416481d317d504562cc808920e503062988b3d022a2fe412a8bf118062fdc05b806d001a3c4c060845906f21a3208acc0303222fdc05b806d005600345fc81951e26045421e845908a6116c5f88c071802302c105808b218a0b3473881e10f1506565fc8c0303222fdc05b806d005600a46048531167a017c0068bf501120b146c586a71ce2073c0ca80dd087a11643378c0703c30b2485b8bea832b2fd404987df032a30020e7cbf5011206442988b3d00be0b5c16a8c0b17f607740f041958aa2155c2d78c0b0b321f8208acc0317ee02dc0368531167a003478987c508a62ff4600803d009502de5ff802b0a622cf4601819107ce110405b8263180102de05b800d01263c2c5f98bff0a622cf40148c090b9a302c60182cd046209545f88a3d022a18bc1558232822b14c459e8441032200ac2158f8b17f9030616890d6816f2ffc0158029181214c459e8a3d087a02dc31681cf041a17346058c03022a2fcc0ca8b1d0aba09c46008455180e03045fa86a90be509c62988b3d07ce0644131c6f11dfd0456142843d0a622cf4166823104aa2fc414f8bf50182083c08a42318a622cf40c8848e841b0bf40e7c029005630242e68c0b0a622cf46018c3b039e) (ReplayFast.packedGroup 6 0x17c464e8329076604dc2524531869e026a297c4f3024d0a760ce829c878316c41e041cf89de073a28bc34d037702ac27481ba8a0f13bc69c41bd89d206f2281c5c9217e114c7c6430f861e3e32280c34905d913fe26d861089ef1cf45da44f58e761d345e344c18192379a25fcdb101a90d561a68ecc859b17c41664015802a0d5218dc01506350d6e00a835a86a300541a84265802a0992084c015021100a600a8028809700540254317802a0c5a25cc015169112d600a8b3e894300546b64499802a1f9a107c015041d080600a820083d700540f5448f802a2f921acc01506b1123600a8738890f00547894483802a40ba23ac015174111be00a8f1088af00547d0444f802a37ba225c0151c49037600a80dc806700540194449802a11d2215c3e11f89106e0ba8ff6861f37d42bc41bd869a02ac3cd81bd08220c3a20cc5b50b62256220bc5850afa245220ac015097206347f98425067204242d58def013a31321fbc3471c790fbe1a3900487d317cc1f0c0150acd0f6e71d8d0887ab027c18e43d189ae18620cac3a903290f2e00a80ab21b60bdc17f84e910e606f41ad8853083e115401243c987060e921e3c4691c910f0e1298a2287772e045df850917750ee626f9010873f0d1c6964393970617c47f94205840a1e221c7c281067d0e061c085810b0e27ba1c0c9190afe24ca1b8d0210b350d96274843a86b7023c63a435588ea12621a8c47908ee00ca19ac04d046d044624681108667003c22b8fc48663014c11b431f8a5209e42d4431d868a09ec15a431b81222da217cc0871da90b6e1f382da84bb09741f883808593146411582c885db17dc79842df88ba174a101c3a704050b5e04482bd1d350b462da82e9045201b204bc437012e10ca166c0c50af10b262c08538802712a400942c78c0213bc31b411f974609a2072c0e51d221a8a011c02305be047a162c05b1e010ab60708f54833f135c0cf86950d22389c71889b6835313747f881a8855707dc27b42a189b222ca149ccb3194a32b463e876116e109ce16582c71a6909c623684fb0941099609581310065048e0e1812284c713647fc42618c06202a12dc4dd1f99092612c904a848f111c5a042418882187211cc4e506b508d6070866a836f0bf40db4231806e1e72110c0850bf1086e22a8502841f0d1c63b420d8b6a2d7a101c4e110f507ce1a48be083cb135465341e1813a320a0e7c4f313c106b66fa8436830b08cc11b82170f7100ae0f1810f035a00aa0bec4c51be504ce16e85a31f79047e2f78326823304646194101a1de363206acc55133e05f40e78185135a047c06a81e10af6134426984db134a22b47ea820d026637d44c68101135105f60c289ad02fa07920f0c99f09e606144d680d502fa073c4c18eb90ee61cd428790d91a1200942698997115a34944d2417d82fa06144d681cf03c2267a0bec1cf130607dc456899f02fa34bc4c6417d89e6073c4c181f7115a07cc0fc8185135a160c6bd835102fa080c4d241e189e6047a0ecc4b5082202320c2c5f51c8e22b4304899f1c8a26346c289a90c0a0ef44cf81cf130613cc8708d090e661cd438e820f094211b44d241339032206c26c84db132e22b42fb8471030a04cc297901c839f07640f089ad133e13cc10d89410b6a32040e7907a83c308844d481d90c46267c4c68605077a13cc44581e1132d08862c683312115087e1de84f30f6908762da8dfb16a9086e0ec85fb0732367c1a7857b077e162c30741e59d762d6a0eec2fd1dca2f8208fc997133e11a42ff84d91306184c08f876b0ed207dc3888719109a3864251846f008e0494339867b0eed035627580d4839f15ec67740d5933e13f40ee80d5131a073c456820f0e6a079468489971116260a107c57b0e861dcc75c89ad0bea16344d488fd16aa25042708fd2839f03544c684e3040616344d488fd039e1d0c5aa8ddd1281073e38f81e51c9a265c2338c2481ab15ec2c8858f135a26a447e809b16b60d3c3b58773039e1cf439a898316aa34244a080d511590836238841a840726b45ad877303ca0a5c4cb41e589b2242a0f0c3a10f6902de1a580b683bb3f9c87089ac83b3136c0ec834b1159076626c84d3132e1f344d241d796aa1b9c76441cf8d62428c2db876b0e7a2d547df8940839b093411040178692005a0e5c121090d06a609084dd033d069e2d885b512990656272849483230a041104181888a31220abc4db112d0506192832705be087209dc4db113104e611581158ec6189c3a086dd0229045e2da822d0e7a1b5408ac8310a6d044e00685f10971042e3ca86368213159c2d6410388820a4a080c57f077a36ca062c39307a5030626e8c42817b01547af40b78656080a059c05f07c101d6087818e80e70e4c1eb4035845600d4188406f8a520032036c5bb0a6d01ae13d8c4480d316c46984067828a1b8a02ec5bf00b9012e2e18f60806b1b6429c40298126115481f402786860df2011c5ef0649005e17e837a80270eac3cb401188da0e7a007c27b0b59003621285ac8017136c5b3400989b2313a003c4e7014e0ebc21c40058bda0c8a001c0ef028100060008bef000e300c06581d88003001c07f8bf700020b045fd82bf0009000600081a717fe02f411c8beb000e037c06580c9018614c459e800317e6300c222843f181630041c886ab02ae))) (q (q (ReplayFast.packedGroup 6 0x19ae26c89c28ccf11a45a6402786ae21ac013421388d2084a10fc601043d195e27284328c9b027421d413b89b204ea323c5a900e1095e3708257010119064b5905b0ba518fe1a2827b001e2d8a31bcd6b01a9029e10780ab069a436c0538ee4841f010c6ef408d868e260410783a908460232318c04f0761029e27480a71909188e27480a7190516a62748347183a188a1f4c44907d103ae07980eb17750dde1bb85a9050200ca311c425202518765868aa50a122c2220ac0311971083e20a820e8acb39942b28d7a8c3316d41168dcc8c27107c2d5460d89de342220ac28106750e4e2758392840313842128e370bd617a42648f9d1706078c100804a87830d2417e83c0801f10940078d7f0be210522fcc27b1afe0ccc80c83588bbf136c3aa45c989a6136c44e41af844606ba2e3c7691b8a167a2e2c4f311a1151e20890988a6735fc44981ae8a4f0484188853318791496172864c88e7048433c41918a52064216dc25905b5073629281cc8713149c2a3419588e606520dfcbcd037d030e061838885b7110416d45c3946a2bf412f8ac88b7b0cac1ab801687833efc2db83c08b770cac01345af8fc614122cfcd790f7913365cb83e31a2d023e04780930999166e2f881408b3321dc60682d9198a0c8216fc2df0a090dee1a1835706f5164614081ea8b1704848368be70c1d0ab64ef82ac8b072eb44b9457f8b6e01a22b9c5770ae513d627a8bb48af3033c0c74573976216aa2b8c58f0ba915b626d88e28ad7007405645698126030c04b45678ace2dca213c033084e04222b3c5f11a0912e625c8432893b0eac24e456589d616dc1c945638a32152c41f85368abf2dcc025853a8a8f108c2d64545805e0ec2187c5bf061d150e2a38b9e8873139421c45418a82150c2a28d928a8335042a08d4c8a5f23c429788ea8a8f35041f38d448a7716a42d5809307c10dc602c83b0853f0a7c507436f86e22ed201bc039006e0002080c1010a760dbc5dd453b97d20f7c5db45358ec61d041d085350bbe406a25ecb910ffa2e32240c4bd0c1d119e24089ba853b189476482e9044e0a72022c4670089148e450812112c5140e37082b8890b177c24241bd99f20a9408d81bc8797146c65f83cb176901d60978345188e01d413244b98aee102203ac277067e033c03a44b79be60092205c259081512d6021862e87df23944798229126d0f2e111839b06a90e061a683ca840b0d2410241cb83960e02138c60304e1040e0748102871b138c1f74111871a044211cc4730471076626981d88937136466e436b89b60daa059c0eb016501b62da806c83030b0c0c040ef81de220224bcb6f09690d561aa859f0f350b362f782cc8903137445a41bd873606f2233c11b0771105e26c84db1195102e15f8546880f062c3f184cc879f13bc50143cd8b621fea1d3c4a90fb90d761d584b71b6a0d72109c4dd042508060518436837f08040df439589b2136c453435d9c26101a173c8851222093e2798d08849b032c06c82068427048472441e1818a025a0eec2d920a60aca03fce5d0b6e01fc297860d0afa282a0e5c583082d01fe03f857b03ba0d740e541dd8c1601fc195857b1b3e02fc1a18b6a83973b2c61a857b0896175a062c0c719bd02e61a481dc80ff031403f80b903d2072c6bb40b9818a02e46bb85bf004a12da03fc0c5017212a461a857b1cba01fc0a281e117aa363c126856303a901fe06280b91cba17142e384a9186a15ec06e807f0756103a0f0c1711b1d07562fb84492039072e2e28504817315ec05c84eb1fcd02e60ea81cb049a093c0628c350172078401283cf0ac907862bd80be8313132431485f28173072c126824f018a15ec0f080b9017f16fc2e740b98bf6184c61a857b004a02e41e683cf05ce0e9c1d68033031205d405f821285cf10d47cf833b2162175a05fc7691b8a30d42bd80dd0c2a01fc05f839b05ce3f8c24b40bf8866102c31480be84271dcc39a876b0e46084c1ca84ef03ca342446343cf8b8a0f3c22f41e18c1630d42bd84d1173205fc1e685030b7e0ddc06e81e1041d0f36012885300e10e562c2892483ab0d3c2bd81d484bb3c8c19141cb8af6072c1a781d58b9e16dc49d41cb8af6182c2408025018a14ec2fd853f186a0c8c1948b7702a205340a38143028a184c206840f1cba1dac3b483cd073616dc2e387110e32037406f81d5072a11ec2338db7042624ec27083ad086e12e407c823317561f4c0da891b039623da0eacb15166a2b6c5958a35165a0754165825c892f14ac5e542f186be0d8406e42138b0a2412062ce5d0b8a16dc10985f70c16031424b81271276157c1a7847105e22dda24bc213186a15ec2918c9d049a139424d8497092a0ea4132449b89ca11cc24d84488a4730d42728522818b17dc062449b84ca0ebc24d45238a4a148a267c50503c6133a291c5f10a46099424b42139cba16dc093855f0b7e24ec1a784eb0b8e171461a8213049a159601280b903160e2406e455f8b06073a1c4c4e1189a132404e8350842718342578e5d0b6e24ec1a7812709d616fc2e2860b0af60c8c1948151004a13ac3058389193a084c2f887d9039d0e2642180c5071218a4219433185660cc415a40bd886602f421b454f808631022a4c5fb09a613bc65d453b8b8a0f3c2b944a586ae3324606402786ae009a233c60b08ce) (ReplayFast.packedGroup 6 0x142466a80ff1a6e031c06480cb08ae307c07d8b9f088601b41c382050eba198432e86f50dda034c2768412840b351403680df01920a14146828919fe34d47de859503f906ee3768e4e81df0924118406d9a8e351406580ef00da352c1f581ba80db03bc1ee86bb01de032c6a6806d03773e6c69f406d80da35246a283ed040a2e7a036cd45088a03bc1ee80df16ca37d469f8d4307da022c5cf816301fa03d40a98cd51a6e307c646806d058601840e28e8881df351406f85431a8203f407a80fb00ca11041f28d37183e33546a5808500da197c0778d4d05860a3a077c0fd1a6e01946a2844101f6335407a8c1f010a01b432e80ef1a7a1bb432f82751a9206ec6a1824709622d120ddc0fd1a6e03ec66a80f5183e021406f8ad5037634d415e828f8cd207140a98c8c84eb3514102c0fb0a1233520ddc5a3072e05a485e406d96f60574628400b94f218ba004c00900da002a004c1bb001107963738b548377390c00541b3a1222d52036c06d030f0a14323406d80da061c004c1b30011061e005818709a2002c0f2828f069606ec10282a1060e0bd413a9094860f00a442942a1851e002c2688ddb09950a3e03682a1051e0792150c06d03ca002c05582a1069a13441a88306836718940d943078c4a092c6af8eb91b9e0c1a0d9cd5f0fea06ca1a8c223096a436a183c6250a7a166425f42a180fe0a3e335866f0012002c1a6818717120e7c0dd811b069e07b41b486e50daa0c44115868284cf02ac212843683cb002c32387b682771824669406d8bea002c268806d1bba002c71e87b680db0d1c005c4d100da3d1c005839516c22e4a036c3950276099c0f2841717260ba411385190b022d5403687450dba22ac18883070dd63b2426c8bae83cb0794133c343054107960f2813b868a04ea0f2cb930c160e5431287f500162db417481170d5e1b94133836704760d3c66941cb9f3a432c1a8414ba18e0d3c607406983ca28544d5828f00d2052c4e988e103ee27fc0e585b1181e06a4148c34f02ea431a0f2c1cb051e27fc03488e10296274c43c827b001e28441b58ff70e560792147cd23039701a447084db0395069614881a50d2a1a647f88e270dd20c44147836c839724cc0a589d300d223844ba81cb03ee3b220e5c97519021b92034c9ab06aa052c4e981cb12ea01a4135861905d224ca034c1cb12ea0dec50884ef06aa01a42da822d06fe1dec31385b71c621b742d5830d86161044186437f8b6a08b43138c2d19b1072e034834710f209ec42781cb0b82012c23783d4839701a47fb818310f2072c311842a84372d1410d85aa86f716a4034435580d2134c2d48a1083970dec4f784e909b2072c1aa89750b6a14d21aac06904f60d1c25a909480d301c450a8b5913fe136472380430a3642541aa826b0af63abc034437b96b227fa196cef31bc6189c0f682e50dba21cc43f90da86430634213429f8e2a12120f2c17503c9052e19585bb000a21dc16c837b053e0d5c1908933029e052c47642e18ab20b848294301896213f213fc67d12850016606887704fe00142d1832d0ba60c041ad85ba865b107c002c357016e0d0c43b82810f4a1aa41ab832d06560012196c34310ee09fc5d38c0d06ae169c2e0831f0316112c1bf845718990c7e1ab832b0949016e02d8434859308cc566826f8f1e08a461f894284d33134706423f8956243a013c609065a009c725423d8e221b543c9821989ba149a0cfc987063e31a44f18519033e27942dc85b1122208ac2c0853709ea0dbc2b1873b0e8a09ac06987470d661bcc37d854d1d3e196c11f823d10ee09bc4d882e905a208d4134419f863e278c0cf89e70afa19944a9827b068a31a410c89b10c1e1dd4375876b0e7a20f448882c90736213c2998b7916a218fa0cfc9110bea08644d885f912a60d141768e371c82275c4f081cf117a07dc090841b033d17e618f89e30b0214642da81d705a204e40ce84d1202e22f22e8c34f1afd0866488831f13c6160410c89e70cca209c4a9421986860c7c4f1883d1e8e134410c821d12a508661a1827b05fa06dc19882190bf10c7e2e8831f0b6e16fc4f28d8513ce17ec03f8e650c1e0d3c3b5874f178e09ac3f545d18ba2244231ac07f0cc917464a989870b6a1fd42e8431f8c6a0c7c37146358dc614843d28df50c691b8e488898713ca146c2d8822b0b0a17466c289e68b0b01fc631452589c23d1a18fc91113ce161437189530bf60c7c37885930ba226c46bf827b068a0d3c29283308de31b8c02e89528dc7161433289868db30d1413d8b62806f00dc03b46d381d201f2366c0650116111c74d46bd8e1a113225fc24b097d15be22785d286ab16c42b78d6b0ec60e6c111875306a91aee2ab903c8d6f03d421a444d87be21220efc67b1cfe127c22681de8d6b339c6fb4545895a31ba266c01b0a89122e2668d148223122c08884088b97168c2e545758b1e15d2356c3d9207a324a355c45705711aa616c89950675171627785c48d4b138469346419fea38ec67c41d98736076210ac2150c811a8e02585ce8d4309ec6bf836b069e1e54755468f91c60484500468d8c9612e22ccc39b174912962cc860b09491a0e26c89228cfb259409088a28cf32de4429839b08221c920d9c4d3036519d648183a1120119ce06a822b01aa08b447746718742087a337c4d91331)) (q (ReplayFast.packedGroup 6 0x11e423b85ef0122032c07c809d0bae174c01980bd05023052047cc4d0bd6404c7ce818d003613842fa8091012e10cc06480cb01f202742eb808f0f4a0a040498032811f175c2e985f7050600c460a83b0803713841a2808f0036101c317804301de0ae415980a30636174a077c01b09c20d14317808f01de0a9c62640ef80860d1400c82b50fd6028c2b740938406164a00dc08f068a1384262841d003618bc1a280430fc6431c19f8483014603ba00dc08f084210742628093068a00b400d84970fc60cfc241846f01462d4415c408f89c2023c007802509c20d1460e84c881df0d1415a82b9087609dc18b40ed8c0613cc2348c17078e30ac3c08cd90c9e071c078871f088a0b3c0b584a281cf131c30a40e187b6098a069c1f910b61d2a063c07f197d02661a790c680ef30ec620848680db11ac0de40658bfa12042a6403989c6099a015c8f7045224f2014c1150c6d000e04c8b9f00560f740018c510072351407680770cb61c3401480c6805735140148d43005634fc04c8b9f1026194432986ed00da1a042778d488057351c0328e61005633540a78c8e80cb019404cc02b01ce335203ec45d037101965cf85430006314401c80291a8635042238d4501da3082015c0fb1a8e3524015806500fa02642a186e1183d01f66a480291a8600ac6a08447070e01f43848d4501e2144a03ec6ff0052350c180841280db1bfc180868080cb034c1ee80291a8600ac6a08387088e01940018c5100da10041ff8d45173e352c078803900ee30d403e86510d1639fc1e28541089e34f40e3886f1a6a0c6c0f18f37195d034e69f802b1a82351407880d3080a2e7c06bc0ef1025034e69f80291a86351407883dd1a82352c0698caf03c6113438587090dea1bfc09f86810a8212c473440d38052350c6a280f10006314422681930386041c023838700ca022c38587090dea19dc321868901a604fc09283050a3a05e423686050a5a142c6e9402b83da00a46a18b651a7e3514078802b07ba0fec5cf810d102500fe26784fc805711641e9800316ca00a421a8239095e10cc2708e0b0a8900a60018c5100523354015803f183d00ae6a2802919aa040c0158d41005233546a3800318a237d406b83dd07f632bc5cf83010245035e0f180e0805700a466a8d45005634fc0a48caf010e070c0ac817b0266035c049806d057603740f48d3d059e09cc1608d4d1a6e168c151856b050505ee0018029029210bc158415987be1104032839c8293035c09981e3076d04ce6a2802902b1035e6a2802919aa11540814029805634fc6a3809300da35140738b9f00be03b440986510d0e05240cb8d4108a60e4406b80dd00520d6c0e081db1a9232bc69e844305f20b3c1398d4d0b4605ec258842881af024c6a38d4501ce065c6a084530aee37d41fc814f191a00ac69f8b9f1026195406b8d45173e03b402f806d033234f40e88cf10266121c4378d3483330b8c1184197805634fc0738b9f1026196c38680ed0056113469f414980063144082820481cf058c6a3403787be11042f2849f0d0a1bec7b1402b9a8e000c628842d183e05246a08d450056039c0cc819719aa32bc0b18b9f0a8600dc328814f191a077c1088d488133000c628803f833200ae6a3802b1a8a025401f8d410132058c5b2815999aa040e2848d4881330fec6fa8434807f35140018c51007e11040818d3f07be0262081c02b00da100462b402b8006314401f8b9f020600aa0a4c3f31be9040e6a28b9f170e34fc56a83dd0a860fc46a58e610ab615442c684af091217ca070c459076d01662c089c6805708d40708e768007351c6a2805902b205740a48cd5173e32340018d4107e634fc40986510dda14246a48103005632ba081c45916fa078c2b08d4280573a64409400382b233540a48c8d038a05745cf805f1a8a03c402c83dd0882040c24f8d4900560ffc61a81ab195e021c03e86611d36000c69b81bb1ee6307a001c06d00060b046a6844f1a7906ee0ae8b9f02b233540a48c8d038a351407880590206127c6a4802b07fe06ac65783dd03763a64369407d973e195411a807d183e06ec39f41ab973e01641ee8b7d03c6350c1238655046a01f460f873f172a06ac7504247986a01b438586cd0576037422e8e971a9900ae0a48c8d02b233546a2815d173e040c24f8d491a7e204c328867b1d0632bc0158b7d086506ee41d8b9480b3351c02c815919a901666a3815d173e016469f8d45049234fc6a288130cb61c3407488491a8237d406340599a8e09d40ac8cd5029232340ae8b9f01d201646a08d450a861104081849f1a920dc41c584fd1a8612c40dd824680b3016477a82759a8e12a46a284911a7e092423e815d173e00f440986530dde0f241d28d41070a37d46a1424987da05745cf423188ea175204cc0e718f20262102c14f191904ce22284431a9a12646a440fb8a123512036c0c500d903be35e865a818f144c6a1406d9a8a032c06380c915aa3524221850919aa351c07d845701fe2e7c60f8d370266350403683f90d760f641668e0080db01b46a280df1dee03ba099cd49040a350c06380c9019635142848cd508ae307c04280fb173e017c07f8d3700da08c4142828d051233fc69a81331a9a13e40c04231818e03240658d450a12335422b8c1f01f62e7c221806d01be31e43ae42059a8a) (ReplayFast.packedGroup 6 0x2bc043808b0366088c185824b0bc6189425d40f983421c8c3498187010e022c0428fa7035603e412d827b0f6606ee10790948367061c29980b48357061c041800e83431b0405a808503421fc484987d483431b0405a80850112068410690930f8d06863f4808b010e1c8c7d387f70d26061c042825b0b521e9a0c3c0af00fe06840c38fdc8343021c0578fd90ed61c8c045801b171621b20c3c4610ea102d605a81739fb202ba05ac0b500361dac3a78723010e022c1a18fdd000a21b47d382ed10a105b600d831e81f3021c045880d1f4e205205ac0b5015e03e4419807f176a40847ee40f981f21eb4057806f0fda00e46bf882d069e13bc1cc40f9815e201403f80f90cca1fb207cc805003620b40d58d23104902d6402822b0f9102be05a81c1037a06ec0d980af01f202d4043808509b607040d1811b034207b419781870956294c0b6817309fa237c662864b1825070605780b5100a1a5c36280af01f202d43f680850112083205ac0f9016a1fa40d980f9016a3ed434a871303762f8c3f88c8b0fe502d60e0822d016907060e1808501121f1c17482950d8e1a640e040b58f8e021405a859d092502d60dd808f01aa1f1c17480b4838703e411981bb0c1206cc07c8187011602145f1832f1b0a391468c8c1b0d8610b4325848b0dae20e20d9c1870f56061c0d9801b0f6506ce0c380f90f4e021c045808501122e2c0d987268357021c0458085035506f60c380af010e02143d6880504b6209207cc1bd0376061c04481c30f660d1427781c70f7609ec6bf821b01f1071e0c381bd0f66021c0458b8b0e4e1d4c0dd80890b42361424941c389b606f4043808b0112070c7da86911c622e2c0e38bd910d9071e0e18fb50d321ba40fb812283870d140de80af010e022c0428805105a2e2c395869b04b6209440181ba837b0d140de41c1830e02bc0cb8804837b14940ddc0af106e061c3df80871f6a1a44718801b037621c20c3ce43037a21f400d8871030e1ffc1a28085011213bc13d8d7f043602ac61141bd9c86006c43884d3037a1ca42d88780837b021c0ddcecf10c9061e721881f1c86061c43880af106e021c045808501121f945c582e9044e26420d9c6c5041903e61978d6881bb020c06e80870112088465a845701ea03e418a8313052506ae7d3872104b502d62d98085011208a47ee86bf053102be01388650036009c0d5808b010e21c444588571f4e1c8c398872b0d36134c1b180af016a02143018cc10a2a129c40f825b03f61a7c33f87768357006c013887109da21920cdc41b1a0106661da870280df17ec2da819900fe18d40378610833301fc14281990cca33b40388297185e35ec1a7808c8333002470141979f6a1eaa0c9cee30571063608e8a90831724346078890830b085c2bc8e1680ab0ec402a82b882fb0e8401a402b845600aa0bdc2b9009a06120bcc625049505a61ae849d0b1e1a320accc5b1775009601288988293208430d87d2827f30f408d8381044620d209ac58105d208a40d9413383ca31c201ac12104560c4401a829f0db5049639e822b10c1048e2e8836881c3182471c8123001213cc25680fb1b0a17d409284690742038410f8e471119049627984ad01f6361448f83bd065e12b46c286090bea006c03984fd1b21048e0048d85095a009c07d89030cea087c48441139712191a083c5ed020d04360028588812302442c841078bd2166a07dc06d0bea391c0cf84f301f6240444282ab01f62404442819f0b6a16c447386a1122d03ee0cf888511ea03ec487812109ba1f2c3e7860309e611a43fc8b750e1e1c446e287190e6218cc251850f0a1a114416781c519a103ee07d806d08fa08fa07dce4b00db03ec47a891900da01fc75c87730e6a13942fb8901202a0b9a081c5b1079501b648c807f121e00246be8dbb1d72221408d876b0e221c8c33288e700da02ac1c6891281f7246403f891911ea3ae43b48dc50ed61d3c39e85fb0cca239c1a482fd0206245c2d883cb01f5040e3e882010b3e244a07dc4ff110903be5a8818e81bf0bc46bf40c38012191205ec6071c8902761a787ea811f163405f406f803623ea010c4b70037006c1198020804b07dc4a34021811e01bc010841d004a1414047806f00420094210817d03d20d02010c01b011e01bc038802109c215a204bc26f157901ee0da81f707dd008627084370036023c0378071012e03e42e985d7017a156401084c92196030a010c4e1086e10cc02a808f003601bc038809701f2174c2eb80bd0ab2072c0c6858d0aaa163c29f802101ee037c1cd864b09d6130c04e862f06760d3c07781b504de01ec176813480f701ec5948afb15d62ab45398ad908ca066c2cb8ea280f703ec5028af915c22b4c513844704aa0f9c03d8a1c81f703ec5688ad714460a1c1f3878481f7094c10582bf04861a9c36782f314522a8c5128ae715d207bc32440ef958e288455d8ac305b62ada04ec62b091901be27084250ace044c03785ad0b560c840c585f10096132404e8268817b10dc46a8096812718ac19f408f817a0d0c315808f084a0094049801b083a03bc620850481df109420e83970ba605a479340bd811e1094012841d0b5d028e26e858a8127023c2128025083a333400d84630a0a07a40f38d8e811f3134270801b011e0fdc04b808f09c218bc19b8f9d08e2)))) (q (q (q (ReplayFast.packedGroup 6 0x3740cf405d80020174035806d1316276c4da812103ee30a40cf406d9b5a003a035c05d001e36b400780011316276c36b86a512ad01760048001001e01746d6898a80bb003c30480010bea36b430f88c10af638f4044834d12ad000603586010002027c03680fb0a32160402e808701aa16c47e48e5f04d60272043c0fb1952230c1a2801b05da27ac4ee84ef047a333a02ec0fb00d6000404f85b911860354115834505da2774090805c80d7003c2fa8ddf013d019600d8b628003027c413800080bb01940cf4001801e03ec2c0805d014a088c04f82850bea3f4c1a2827b1bbe006c27288b116a225e40c2803900ae08dc198823d0242014c17286af023e000202ec0fb00ba027c29f809b12f2003c7258d2706920bf40db808705b2052202ec0fb033e026c2798601013e2024035805d002a2292052c0a5068a027a052c00f01f61604300809f0bea377c007822316a217d4072800f0bea0bb471b80a51312276411e81f70dca048a052c4ef0029027e03680fb043a24e407d82330137003c115801b065e13f40e78d1e80db01b4268800f0bea3f4c7a3834702ad01b6268800f0a3203ec2c0806d1ab23d1c4bc834703ae0b440ce88a480db03ec0078b550e8a1b2437584d11ab23d1c1a3806d116204cc09a834f047604ea036c4d1001e356414e84d7003626ca02ec09f014a35fc1788ff70666060c1f0400f80ba02dc7ec87690ee61db46e2873500da191420c85b110820344461819f013613cc1309003001e143422882cf03ea0322068c0d51fb21dac38886d50e7a01fc0558b5913ba36ec09f849a80db02dc037805d00da01c40ab406d816e01747ec876b00fe067c2ff80d100da0352068c74f0e7a040c26d84d3003622fa02ec0b700de050400280b70bf63f643ba86eb0ee61cd43b48dc500fe01743f78945112e37e411781f700360d4c4aa87bd01a22dfa02ec0b7029602dc7ec87691b8a1dd403f805d04f635fc1b5834f136a0b1c2b289b2829701fc00d8d7f0bb2198a036cb6100d9050605b806f16b205ac0a0413f88fe04fa0a0c0b71fb21dac391871112a2191c4aa846b09de076415240b782820d5c05b816d028326e400d89ed108a134c0a088c503ee05cc277817b13e216c40a58c0f0c4e1dec288817506a61bac2ed80d106d905ee02e8639002905ce4ad89b90282231400d89ed09a6263c42284ef03ee16d41168c81181e144484786e506a617741b680d119b1050600d89ed09a6263c1a3814112b613bc2da822d0f02423c39485e30bba372c1368506828305040b5c27b0375050600d89ed09a627c42d884ef0f021ca40a0841110a5050600d89ed1b7a067a096cc950a1d01564968054822b3b0421a410f85fe205a077c6e103e503b616e8c9b0b95030e06180691fb21dd437580ef138e267407689270fea16c45048345003609ec29981bb0217213c11240c381da2f8c4ce80ef138e030c469834d065e249c11589f50c1217d48448dd5033e0f3c27e83a11a3e362435a902681db26744b4810b01da2f8c004808882172db4076c99d12d201a42da80ec81df009c034899d1fb21dac39e807f124e08ac5da80051411030e4fa81f70dae08f44b486e506d20d3c8638d7f02ea28242d881a8811308b404440bd8b62030a01cc0ef138216c400480bd137e240c4bd8dfb007103be00480bd137e240c077821d128d03be07789c3017a18242fa8ddf068a09ec7fb801b01f3213c6628615065e0502077c0ef1fb21da46e280bd137e35fc00d834f058e26f205ec0bd1382023c4e1805d01df01bc4a340bd92f616c428d80bd01de03e205ec0bd120503e62c289c281df08ac48140bd92f6163405e89af137633bc115858709ed03b63fa892681cb3f4c1a284d11ad6230c13d8e37019e1b62003c00702d5037600380ec8167001c05940d1800e0602066c00720a103260038e50816b001c31e40af800e1b2a056c521061d022e1d78448811316d408a40878dc205ea042c69d13a1020e0c9833480cb034418840518c4e1a6c62f8c5d0456039201cc58110d100566bf827b069e0dac085400f89b607c427c850e800f02bc7fe8173001e001c3f4806f015d003e0038693030e02d40578197007220440cd8814800f001c0078232800f03e42728187001e17dc36a8015075e1e8c00384251c8e1c8c3608087011602140448064800f139436a83af0f461c8c3608087011602140448007087201441dc8065841a1fdc3d384d70975005607c8187002a108c1d48656802b020c07c80af09ca003c39e8187010a03bc2f08065050202b400a839b00fe032400083090a7103262728083030e01941408015010e022c0d0842d18720c2465540ad80ca020c0c3828104c901962f08083032203240568221021e019401940c9830e020c043808b011232dc2d6810f07c102b60c38083083e0194019812d021e02b40668341019203720c8c5e109ca020c0c881ab085a019400a41ab81160224683830918b10646042808918320c240004065815e01fc0c38083005a064429481cd06ee08ec24985b700c903be00780ee83430cdc17640ef815e1b54185807f0cca1f0a007c0b50eea1bac36a81870a66061c1a28083001e02d413d82230622046c7fb8d7f109e0d3c1b481ed10e603ba07cc1870106068400780af01f201fc0d087750dd6212c40687230daa) (ReplayFast.packedGroup 6 0x212007c00f1fb21da46e2803f00de22746bf885f11a100fe7ec87750dd61dcc39a84db03ee37e41a78d7f200601bc4b3400f807e010c312800e80873f643b5875700fe16c446d81f71e2a04b201fc8fb007e304406a403f915207dc7ec807f0eea1bac7e8836d069e35fc49f82e911f100ee00390dc806f33142318c64801f1fd42ef400d8a5200b4140838f001a13c2005c43f070a07f2003c05f001e00fc030815102ce001c01d83fd08062c840248a8f165a2c6c59a8105006d001e007803f0c56001c119804d046e002c0c9815101ea418c12285e7089e0ca2003c061001e002c00384050bad001e032804300ba1f0408d8061007e003c005862b0bea2b2459b83fd08062cb45908b1b04de0ae415980f502c2054416e8aaf151e07140828037166a113c003855903b901962bd803a80c3003c005862b00ca140c0304065905e003a030c00f007e059c56480430bea09ba021c03f001e058402184eb16b9017601f8049801e059c0ad8a74808700fc007816717b900fe005803f0bae04a4007403f8bea17dc2578b0a801f18a42f5800f0086002c2e9845d007d003e030800b0ba6017400785e90bce01242ba804300ca109403e40658086002c02485e705be079c194406189fa010a02fc00b0ba50126007805d07ba010c275800b0c56175c2e9857b0b1e0b842db82d9056601245108ac715762b0c8238ab9157a017c22082bd06320c4c53f8abf03a20322024c5f50d6209ba007c00f00ba00ec1fc8a348077002c2eb400f80ba002c2eb83f507f2163c42a85d307ba021c0b88577082a003c01d80790cb61c3402e83dd165a144c59540438092002c2eb805d00c221540218a8d151e0fe41ff8a8b01ae2a22021c04302aa053c30e4043965a010c58540618092286c0d88a3480bb002c2e985d70bea17dc35d805d000217d42fb84af02dd015e2ab85928093002c2e985b70bae15ec2fa80650446418c1198b51082a0b8414280870092018403580930b7e164c1ee80970bea26842fb89f90446002c02b88d70242030450c8a6714c60e8c20540978016174c2df85e90bce18ac2fa85eb177a02c40c4804b01da1b7a049c5f5001618a431585eb141a0dbc27a841104d6024c06784c9056a02ac0c7406b826e16dc035406180160182024c00b0bae174c0328415010e08cc14282e1009201865978a3715fe2c8c56e82bf07ce110412c8176809301840e9849f0091021e22d8f4e8093002c58f8af7145e2b5c0248443057e096405740658016174c2db85d70c5617d403280870076156416c81710566025c1378127093e2bdc12f8a2e812f2b2c24f8ac2810f025c2fa8137010e002c2eb85930ba618a4315809b166a2b2c1ff826f086603b4159409b8bea13ec00d8930812f002c2eb857b0ba616dc09b80870bee17ec30787710e92025c48f8519024e127c2a54097826e021c00585d70af617dc2fd860f0ed61c442e985b70c5218ac2fa800900de14bc70c82b3073603b421940878016174c2db85d70af616fc2c78559000217d42fb806b124624d4004866680d7179c194834f1275019600585d30bae17d42fb80650b7e163c2ac8001007624ac48d8929074217ec06340658bea002c2eb857b0bee019449588f71236028c444866521b623aa032c00b0bae17d42c980610ba618ac01d82d902e20acc03283ff005628845638acb15762ae45618ac110aa074c22182d70dea0902032c00b0b850126005885501e6289a021c14d17a500ee01d80431442096455b404384be0f0a01dc00b144e2aec12a8ad2801f00ec51680491441002e005806b00ca002c0218df50c52003c0d64043801617d42fb8043001600042fa85f707ce12bc596403b807a00ec560406b81fa021a032c00b0bea17dc02ec4af1469010e2578b20801f201c219400b90ea003c2dd800a800f2a3c5578b2d15b62c545908a7501e20b2c22080068017002c03282d30086163c2e68af504a20b64016805c80cb010c00580650bea153c007857b05ca08cc1818c3b1db20314035834f012e0fbc1ba826e812f2a7c5658509158d01ae31485e70c560c8c194833d0286051c0df801b031d019600783dd0bce0b54021823316ee09740328a34801f01ac00782d505a6179c782406b86e60de42f3886b1615003e0218e2c80170f74052800b00d603f407f840d008617d4119826f012e288454f815f02aa003a035c00b00d6026c04e80b68137002c04f406b801602942fa854f00d6010c61d8f6d1e1631ec518806880d7010c035400b87ba18a4315807f161e026c0b38165001502de315832b012e0bec250835903fe0df2052c0a5013a18a405f85771e8210ca052c3dd0c5218ac04f807f161e2cdc0b283fb0017057c0aa8ab314720634005409f8bea010c6e3809f014a010c2fa85f7016e26844fc86d712d902de2fb80090bea010c6e38cf6814b17dc00485f519ee235a04fc04300e1027606c80cb0d45026e03f8b3680cb2abc56d8b15159203a41658064812f17d41198096810f18a412b406d81fe081a035c5f50591019610582551ef63cd202ec62b00e2213c032400f94fe0474530400180022f8c007400180023614007400180ba002400089db13d201b44ab85b500d501b600780011316009c1a289b50002003c03681211c822302036c0010c8207dc33c88c080bb003c197805c80d7)) (q (ReplayFast.packedGroup 6 0x9428d85b1007635947588fc8802f005c01b82fd0086014402240438a02005c1a482fd00aa007c05c8431008501462808017095d00de1a4803701dd01162e985d700ae011200bc017004a09ec00b80250692014476b82fd056a0acc029842f16a2042200bc01b00de0bf42e9845b002e0d3c2eb857b078216dc03080690f221804063863a802f0d241df801700a205940b0840908620eb405c406f85fa174c03085951e4e01841a482fd0ba616540dc833a80c3163c6cf4025804a348c030402580e202bc01280a300de07dc0618c17013d018603080a10192025c25880c108d600940518099015e0f441488c0e813312c406084d501aa19b40ba8099004a0cb405140c98142030c33c80a1015e009405181f7019230a404f40c98192035204bc09701aa01c401280a30142135405780c901a707dc0d2400b8016062a068c00b04fd01a60058068819f002c13740c980161a3a063c00b1779030e0058dc68177002c05d40c180163aca05fc00b179d02f600589f8816f002c4d040b18016228a057c00b11c5029600589848147002c4ea40a18016280204fc00b1419027600589648137002c4a74097801625da049c00b1001024600588ba811f002c4b6408d801624aa043c00b1285021600588f08107002c457407f801623fa03ec00b11ad01e6005892280eb002c46740258b7a0092037c00b0ad90096038802480cb11c400740378dc23794041402590ee30341ab801b006d002e0058fd90ed61dcc388873500ca0004012806f00ea006c00780a71aa216f401c87570b62183446640759a46002a037c03b00150196042800b00fa01947ec876b00fe01bc431839b1c3e01d400785c71fb101d6151800f1fb21da46e2876b0e461b543de830b0b6e178c2a385aa80df02142ca800b00de004c0328fd90eea1bac3b587110daa01fc111822b010e0bf403c80750a66220a043c00b035e021604280651fb21dac36a807f02f20c2c00d85e3001e002c1a28fd9055201bc00980651fb21dac38886d500fe171403a852a810b01bc00980651fb21dac3b6822b017a248411e888e80fb002c2de808500ca3f643b587230daa01fc31684d109c2003c03e886307360c3421a407d80de004c0328fd90eea1bac005822304560ae4172807d110e36a401c407d9fb21dac03780650eae16c4115807d001501e63ba86eb00f1021603f8fd90ed6019421d839b10c6088c00581250e7a2d4c03780130eea1bac03c807d84461dd4375876b047a220c299888e80f300e4299892080df029c005406580ca009600585d10049019606a85b100363f643b68f6f001d012e0258612804b3f643b48dc500fe24ec72a8bdf0b6e0192005c06f004a002c7ec876b00f203543398b57111600542914079800a002a012c5fb004a003c7ec85b10eda3dba012c00b00fe3f643b5873d176a16c413e84ff03690046264800e8017002c03c80111fb21dcc39a806f001200941754079802201e42ca8013003601bc0008fd90ee61cd43b487191b8a1dac391807f0b92003c03e8e550d620b3c042889b1a122522042c46d04e239340cc8dbc80fb13bc00740798022006c0078fd90ee61cd43b5806f0b921d5c0d3860d0799004603c800b068e01bc0048fd90c8e003c008895c80f30d1c09784e7179a01c408984fd02fe08e4046835f130207ac048802d0a5204242af841f014206fa005c015001501d610c84dd08e5002e7ec87730e6a11f40378009001635f449b80739a1213bc030400b9fb21dd437587730e6a1dac388807f112a034c83d85b10036003c6a88617054a002c2a4406b83b611d435540658726003a02ecdb7001d01662a9855d00b9011608c840900010036032804512fa241402c80c31052087465489491392029c00d834504f6003427e83890ae6213c198846f083e170422f40459b0a0112032c4d300c3006c007404593963f643b586d512fa01142f08061061501164be8061139625f4032807f1fb21dac08b89490e7a2ed429c89c9073635fc02288df19c101964be8065116a272c01c84670f5d01964e5807f12fa17ec3328eb912921dac39e874f020605ac4e4406184562412003c0071cf9017e003807280bb001c2f94051800e18ba009c007075613942548961002604ac24a81310bde17c402e8b7307d2127421980510b4609e43258bd70ae212e2028c05d093a004c09884a9032a13941d5849502560e9c4b0853b00a2192c0888087081d017602883ab12c212a4272816880a312a41d5819500260e9c03a404989c2003a021c007214900fe0808000802b001c723400f800e391c007801511f618245f18d851c8a264c4d1899b0ce2000201ac1211851005601f800f0c122f8c6c290e11c8a00242bd80010112010c2d8804900a2180c01a88c90a56257c00a89fa806b0e8401a821f11b101464f9817d11a101260708924808704e429a891c807f0c7c4bf88b70d7200fc4e785b10c8a1c4c021803902422dd44e2404397c6003a01fc007063e003c04789cd0d721824483821d129609ec1a280f91fed003e18f800f13a200fc037894b138a14c46bf403f863e22dc64c89ce801f003c5e789a711ba0c7c01f8a130b62021460782c1008627f409080508087003c46e831f007e284c2d88bcf010a348c2c1403f801e00fc4b988dd0d42281a01fc00f179e237418f85b5175a) (ReplayFast.packedGroup 5 0x2eec1568159000609440188c4b0009004e2798d98802312ac000400f804e0002006c5b511d1002e6d68000800b0f5c01f40018002002c002803b001e003404d85b50025003e01d8015001e01f400880b0801f00ec00284ef0002003c12790cf04e1004600a8017000a13bc00d80010b6a19147138c810e3608b483e830a801f023c2da82aa800b00840028d23002a1394061800f03c20042010c015000a348c00b8065003613940108c170536023a010c00509ca005400d80650016348c00b829b0041005e00a801680273dbc38e827080030054000803b000a004c00d83b3002e0224047805500d2009406180cf005100963058093000a004c272800b0f620a042df87a5015a14842d2805903aa022c32680770ba5005e00580370149000601d800500260004002801300ae006c042808d0b6a30aa008c00f00ca0042005c88b000b002c195800b002e002401a87570ec61e343a98343000a0434012860b00dd002e00a800b007200d400d80bb0f021c545ba800c8017005401a800b008a012c02180350065010e06880211852023a019c01b0066010a025c083010e1f5c0fb804a808b002c00d809d00ea00d43ab86e503ee3b2403c40358b6a00ec04e808f0b62009400285b5002a00d201dc017001500d60588021006a00ea019c12101a5002e6918045004a16c40058015003600cc863817500e616c4313869b00e202f4145800c80e701d4021c04300f901c62d884f30556084c01c406f8a3e01a2036cd87177601860308d8c80a301446ca406b816a1972028cd99096632f2008c051002100de0198087006e020a025c6e5009500061f2800080c30f8c000405b87ce000202bc587000101561de800080a712c423d400f884a003a028c4df001d010e26c80dc80670114019403b8076005c2da8086807700ec0528043010e00de01b81f71a121cd4374804b9d9201fa021c043008b002c6bf4043804a16cc01980868077020c2da80a7010d00de27980b68067009400b80a50b62029c00d80830eae1cc4039401b803602fa010c0b103ee026a00ccce30c3633ca005cd23014e00dc00583450032006c5a88415030a008401980a900b5002e01b80250b620d1400b800b05660adc172809500120d3c19f86271bc605d434d80910176068a01bc00b068a006401b810f06c2012c06f403780160d1400d810a801709ec01285b1006e0ce428b801b017e09ac005857b0afe173a005c01700760b941a7800b1bc604e4052403b84f6009419c826b006e16c428d8517003602fc6bc8fc8806f076c01b8017014e01b201bc1db002e0d1483b80a70982081c12680f700d60ad418e822304d6))) (q (q (ReplayFast.packedGroup 4 0x4384000400f801e30ea00accb10001004e1978000801b12b400040098c120002002c6210001000e00088b9000600546c64003801e00046cb8df50012000c00284ab0026036c065843d08b23c946cc8bbb21c20b146c3803d001a02cc08a8d6e801b365c0e981c90019005600080050026032c7928d9709560ecc423806c80270004004800300c600146cb84ab108e10541198d8707a60a146c6803f0706054c0ae86e102c6013464b8c61184e339411b8105008e038c104806a801b325c0a78ce4801300040028dad0429001668d8005002a2eec00b800911ee08b447540098002003c6cb84ab0012004c275850d1d0e1cc400687111c3236b43568060802f003c68d8005002a2eec0ac802b04be000c6b782d30606031400940158002003c6cb84ab0dc2058c672807b06ca013c2668c4b091e4202002cd1b1b2e0a140028d6f002a309c00b8bbb02a605740b18c9718c23e4c672401784be0ab200ac2850dc200045dd813d0cb21b4412f80eb1b5a28a41778d67057e0b640014005800a309c370800101560abc6d68f47000e0124217803f06020f641eb805101b200bc38b400580020a1468d8d97008236b417f82f7000a054c0ae816318ce020464b8c6119ca361c00e801f020a038c12883d70cba000c6c68383019900160008d970956) (ReplayFast.packedGroup 2 0x4402d83ba802314246c84009800a003400a80110012017c1938325007e312c4ca4015800a0044006800902a6058c370815d020e019c00a8327064a008c80482d9132a42a4016803100a6017431886b712de039c19f40198012017a000c57b0036016c000400580120012000c0190001006e25e8000802f)) (q (ReplayFast.packedGroup 1 0x140048145001a005401f800300020c0422a804905be10dc003800e800300140008008800700240a28505000a000600a814f000a003400b80030002) (ReplayFast.packedGroup 0 0x26002c002800d0032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28142 : (runProg 6 (evenMask 217) (s28142,get4 s28142 0) p28142).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1.H4 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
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
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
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
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h44 h48 h50 h63 h64 h76 h84 h90 h91 h93 h102 h104 h107 h120 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u112 := (R u48 Z2454 48)
  have u114 := (R u50 Z2560 50)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s28142 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4248,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z795 76),Z5784,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1859,Z6895,Z1859,Z1859⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R Z190 u84 84),(R (R Z4905 u84 84) u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u93 Z1067 93),Z6182,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R (R Z2157 u44 44) u58 58),(R Z7183 u104 104),(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,Z3427⟩,⟨⟨(R Z386 u104 104),(R Z5115 u84 84),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u120 Z1228 120),(R Z6534 u28 28),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R Z7496 u104 104),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,Z3665⟩,⟨⟨Z629,(R Z5347 u90 90),Z629,Z629⟩,⟨Z1659,(R Z6783 u28 28),Z1659,Z1659⟩,⟨(R u50 Z2670 50),(R Z7727 u44 44),(R u50 Z2670 50),(R u50 Z2670 50)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4308 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z859 u89 89),Z5974,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u102 Z1902 102),(R Z6966 u104 104),(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R Z3120 u128 128)⟩,⟨⟨(R u102 Z288 102),Z4933,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1104,Z6298,Z1104,Z1104⟩,⟨(R Z2210 u44 44),(R (R Z7283 u44 44) u104 104),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3472⟩,⟨⟨Z459,(R Z5153 u84 84),Z459,Z459⟩,⟨(R u91 (R Z1388 u89 89) 91),(R Z6638 u44 44),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨(R u121 Z2544 121),(R Z7529 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3733⟩,⟨⟨(R Z676 u30 30),(R (R Z5388 u90 90) u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u50 Z1726 50),Z6810,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R Z2745 u61 61),(R Z7799 u44 44),(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R Z4050 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4497,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z938 u27 27),Z6038,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u7 Z1984 7),Z7075,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3319⟩,⟨⟨(R u7 Z317 7),Z4997,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1137 7),Z6370,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2332,Z7377,Z2332,Z2332⟩,Z3528⟩,⟨⟨(R u76 Z520 76),(R Z5204 u90 90),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),Z6715,(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨Z2619,(R Z7590 u28 28),Z2619,Z2619⟩,Z3780⟩,⟨⟨Z705,Z5613,Z705,Z705⟩,⟨Z1782,(R Z6846 u28 28),Z1782,Z1782⟩,(R u120 Z2854 120),Z4116⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4606 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z983,Z6114,Z983,Z983⟩,⟨(R u48 Z2035 48),(R (R Z7132 u28 28) u104 104),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3375⟩,⟨⟨(R u7 Z335 7),Z5049,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1174 71),Z6450,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z7439 u104 104),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3613⟩,⟨⟨(R u76 Z589 76),Z5272,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u93 (R u91 Z1591 91) 93),Z6751,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨Z2651,(R Z7627 u44 44),Z2651,Z2651⟩,Z3830⟩,⟨⟨(R u71 Z745 71),(R Z5672 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1821,(R Z6877 u104 104),Z1821,Z1821⟩,(R u57 Z2946 57),(R Z4176 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4268 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z811,(R Z5807 u107 107),Z811,Z811⟩,⟨(R Z1866 u104 104),Z6899,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4912 u84 84) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,Z6202,Z1079,Z1079⟩,⟨Z2164,Z7208,Z2164,Z2164⟩,Z3443⟩,⟨⟨(R u1 Z398 1),(R Z5122 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1296,(R (R Z6550 u28 28) u104 104),Z1296,Z1296⟩,⟨(R u48 Z2463 48),(R Z7512 u28 28),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3690⟩,⟨⟨(R u93 Z637 93),(R Z5355 u90 90),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u65 Z1689 65),Z6787,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2686,(R Z7745 u28 28),Z2686,Z2686⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4436 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u50 Z877 50),(R Z5990 u28 28),(R u50 Z877 50),(R u50 Z877 50)⟩,⟨Z1923,(R Z7017 u104 104),Z1923,Z1923⟩,(R u126 Z3205 126)⟩,⟨⟨(R u102 Z292 102),(R Z4944 u90 90),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1110,Z6318,Z1110,Z1110⟩,⟨(R u76 Z2283 76),Z7313,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3503⟩,⟨⟨(R u76 Z467 76),(R (R Z5161 u84 84) u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u91 (R Z1393 u89 89) 91),(R Z6654 u104 104),(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨(R u121 Z2551 121),(R Z7547 u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3739⟩,⟨⟨Z682,(R Z5408 u90 90),Z682,Z682⟩,⟨(R u102 Z1743 102),Z6816,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7812 u44 44),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R Z4058 u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4554 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z943 u27 27),Z6054,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u7 Z1992 7),Z7081,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3326⟩,⟨⟨(R u71 Z321 71),Z5013,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1145 7),(R Z6386 u44 44),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2342 u125 125),Z7403,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3534⟩,⟨⟨(R u76 Z576 76),(R Z5238 u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u126 Z1541 126),Z6722,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2632,(R Z7594 u28 28),Z2632,Z2632⟩,Z3789⟩,⟨⟨(R u7 Z714 7),(R Z5621 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1790,(R Z6859 u44 44),Z1790,Z1790⟩,Z2863,(R Z4139 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4631,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z996 u28 28),(R Z6130 u28 28),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u57 Z2086 57),Z7152,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3384⟩,⟨⟨(R u7 Z339 7),(R Z5063 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1193,Z6470,Z1193,Z1193⟩,⟨(R u126 (R u102 Z2394 102) 126),Z7461,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,Z3618⟩,⟨⟨(R u76 Z593 76),(R Z5280 u107 107),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6759 u104 104),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2657,(R Z7649 u28 28),Z2657,Z2657⟩,Z3858⟩,⟨⟨(R u71 Z751 71),Z5682,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1828,Z6881,Z1828,Z1828⟩,(R u121 Z2951 121),(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4279 u90 90) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z825 1),Z5830,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1871,Z6925,Z1871,Z1871⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4919 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1092,Z6226,Z1092,Z1092⟩,⟨Z2177,Z7224,Z2177,Z2177⟩,Z3451⟩,⟨⟨(R u65 Z422 65),(R (R Z5129 u84 84) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z6566 u28 28),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R u48 Z2478 48) u64 64),Z7519,(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,Z3708⟩,⟨⟨Z652,(R (R Z5373 u90 90) u107 107),Z652,Z652⟩,⟨(R u65 Z1698 65),Z6791,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 Z2709 120),(R Z7751 u28 28),(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4454,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z6006,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u102 Z1968 102),(R Z7031 u44 44),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u7 Z304 7),Z4979,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1119,Z6338,Z1119,Z1119⟩,⟨Z2295,Z7325,Z2295,Z2295⟩,Z3512⟩,⟨⟨(R u76 Z481 76),(R Z5170 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u76 Z1439 76),(R Z6682 u104 104),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u50 Z2576 50),(R Z7559 u104 104),(R u50 Z2576 50),(R u50 Z2576 50)⟩,Z3759⟩,⟨⟨Z689,(R Z5589 u107 107),Z689,Z689⟩,⟨(R Z1762 u114 114),(R Z6834 u104 104),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u62 (R u50 Z2777 50) 62),(R Z7828 u44 44),(R u62 (R u50 Z2777 50) 62),(R u62 (R u50 Z2777 50) 62)⟩,(R Z4086 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4575,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z966 u84 84),Z6074,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1997 7),(R Z7097 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3351⟩,⟨⟨(R u71 Z327 71),(R Z5021 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1158 71),Z6402,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2348,Z7408,Z2348,Z2348⟩,Z3550⟩,⟨⟨(R u76 Z580 76),Z5248,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u63 Z1562 63),Z6733,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2642,(R Z7607 u104 104),Z2642,Z2642⟩,Z3805⟩,⟨⟨(R u7 Z722 7),Z5630,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1803,(R Z6864 u104 104),Z1803,Z1803⟩,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z4144 u84 84)⟩⟩,⟨⟨⟨Z157,Z4643,Z157,Z157⟩,⟨Z1046,Z6146,Z1046,Z1046⟩,⟨(R u121 Z2115 121),(R Z7158 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3390⟩,⟨⟨(R u7 Z343 7),(R Z5071 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1206 u56 56),Z6486,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u48 Z2406 48),(R Z7469 u104 104),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3642⟩,⟨⟨(R u76 Z597 76),Z5288,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1637,Z6767,Z1637,Z1637⟩,⟨Z2661,(R Z7695 u28 28),Z2661,Z2661⟩,Z3862⟩,⟨⟨(R u48 Z762 48),Z5703,(R u48 Z762 48),(R u48 Z762 48)⟩,⟨Z1837,Z6887,Z1837,Z1837⟩,(R u121 Z2961 121),Z4215⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4298 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z847 65),Z5958,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1897,Z6947,Z1897,Z1897⟩,Z3106⟩,⟨⟨(R Z269 u38 38),Z4927,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1099,(R Z6254 u28 28),Z1099,Z1099⟩,⟨Z2187,(R Z7267 u104 104),Z2187,Z2187⟩,Z3456⟩,⟨⟨(R Z436 u89 89),(R Z5136 u84 84),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u91 Z1375 91),(R Z6610 u104 104),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u57 (R u50 Z2509 50) 57),(R Z7525 u28 28),(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩,Z3716⟩,⟨⟨Z663,(R Z5380 u90 90),Z663,Z663⟩,⟨(R u65 Z1704 65),(R Z6801 u104 104),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2735,(R (R Z7760 u28 28) u104 104),Z2735,Z2735⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4475,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z6022,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R (R u102 Z1975 102) u118 118),Z7062,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z312 7),Z4987,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1128 u118 118),Z6354,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2319 u61 61),Z7346,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3521⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z5196 u90 90),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u93 Z1487 93),(R Z6698 u44 44),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R u50 Z2584 50) u58 58),(R Z7583 u104 104),(R (R u50 Z2584 50) u58 58),(R (R u50 Z2584 50) u58 58)⟩,Z3764⟩,⟨⟨Z701,Z5596,Z701,Z701⟩,⟨Z1770,(R Z6841 u28 28),Z1770,Z1770⟩,⟨(R u63 Z2836 63),(R (R Z7844 u44 44) u104 104),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4106⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4584,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z976,Z6090,Z976,Z976⟩,⟨(R u71 Z2021 71),Z7112,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3357⟩,⟨⟨(R u71 Z331 71),Z5031,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1167 71),(R Z6430 u104 104),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u62 (R u48 Z2360 48) 62),(R Z7418 u104 104),(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,Z3568⟩,⟨⟨(R u76 Z585 76),Z5254,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u93 Z1581 93),(R Z6743 u104 104),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2646,(R Z7618 u104 104),Z2646,Z2646⟩,Z3821⟩,⟨⟨(R u71 Z736 71),Z5664,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1816 u107 107),(R Z6869 u104 104),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u57 Z2939 57),(R Z4158 u84 84)⟩⟩,⟨⟨⟨Z164,Z4704,Z164,Z164⟩,⟨Z1056,Z6162,Z1056,Z1056⟩,⟨(R u121 Z2128 121),(R Z7167 u44 44),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3417⟩,⟨⟨(R u71 Z363 71),(R (R Z5080 u84 84) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u120 Z1217 120),Z6510,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u63 (R u48 Z2411 48) 63),(R Z7480 u104 104),(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,Z3649⟩,⟨⟨Z621,(R Z5340 u90 90),Z621,Z621⟩,⟨Z1649,Z6779,Z1649,Z1649⟩,⟨Z2665,(R Z7714 u44 44),Z2665,Z2665⟩,Z3868⟩,⟨⟨(R u48 Z778 48),(R Z5759 u107 107),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1852,(R Z6891 u28 28),Z1852,Z1852⟩,Z3018,Z4235⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4262 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u76 Z796 76),(R Z5791 u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1860,(R Z6896 u104 104),Z1860,Z1860⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z194,(R Z4908 u84 84),Z194,Z194⟩,⟨Z1072,Z6186,Z1072,Z1072⟩,⟨(R (R Z2159 u44 44) u58 58),Z7195,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,Z3428⟩,⟨⟨Z387,(R Z5117 u84 84),Z387,Z387⟩,⟨(R Z1229 u84 84),(R Z6538 u28 28),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2451 u112 112) u127 127),Z7499,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3668⟩,⟨⟨(R u93 Z631 93),(R Z5348 u90 90),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u1 Z1663 1),Z6784,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u50 Z2680 50),(R Z7734 u28 28),(R u50 Z2680 50),(R u50 Z2680 50)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4430,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z864,Z5978,Z864,Z864⟩,⟨(R u102 Z1903 102),Z6979,(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R Z3123 u128 128)⟩,⟨⟨(R u102 Z289 102),Z4935,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1105,Z6302,Z1105,Z1105⟩,⟨(R Z2212 u44 44),(R Z7287 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3498⟩,⟨⟨Z460,(R Z5155 u84 84),Z460,Z460⟩,⟨(R u91 (R Z1389 u89 89) 91),Z6642,(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨(R u121 Z2547 121),Z7532,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3735⟩,⟨⟨(R Z677 u30 30),(R Z5392 u90 90),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u50 Z1732 50),(R Z6813 u104 104),(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨Z2761,Z7800,Z2761,Z2761⟩,Z4053⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4498,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z940,Z6042,Z940,Z940⟩,⟨(R u7 Z1986 7),(R Z7077 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3321⟩,⟨⟨(R u71 Z318 71),Z4998,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1139 7),Z6374,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2334,(R Z7378 u104 104),Z2334,Z2334⟩,Z3530⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R Z5206 u90 90),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6716,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2620,(R Z7591 u28 28),Z2620,Z2620⟩,Z3782⟩,⟨⟨(R u7 Z707 7),Z5615,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1787,(R Z6851 u104 104),Z1787,Z1787⟩,(R u120 Z2855 120),(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4614 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z986,Z6118,Z986,Z986⟩,⟨(R u48 Z2048 48),Z7145,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3378⟩,⟨⟨(R u7 Z336 7),Z5052,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1175 71),(R Z6454 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u126 Z2384 126),(R Z7446 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3614⟩,⟨⟨(R u76 Z590 76),Z5273,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1606,(R Z6754 u28 28),Z1606,Z1606⟩,⟨Z2652,Z7636,Z2652,Z2652⟩,Z3833⟩,⟨⟨(R u71 Z746 71),(R Z5675 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1822,(R Z6878 u44 44),Z1822,Z1822⟩,(R u57 Z2947 57),(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4274 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z814 1),(R Z5809 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1867 u104 104),Z6900,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4913 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1082,Z6206,Z1082,Z1082⟩,⟨Z2166,(R Z7210 u104 104),Z2166,Z2166⟩,Z3445⟩,⟨⟨(R u1 Z402 1),(R Z5123 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z6554 u28 28) u44 44),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u48 Z2469 48),Z7515,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3691⟩,⟨⟨(R u93 Z641 93),(R Z5358 u90 90),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u65 Z1692 65),(R Z6788 u104 104),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2691 u56 56),(R Z7748 u28 28),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4438,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u50 Z879 50),Z5994,(R u50 Z879 50),(R u50 Z879 50)⟩,⟨(R u102 Z1955 102),(R Z7018 u44 44),(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u102 Z293 102),(R Z4947 u90 90),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1113,Z6322,Z1113,Z1113⟩,⟨(R u76 Z2284 76),Z7314,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3505⟩,⟨⟨(R u76 Z470 76),(R (R Z5163 u84 84) u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u91 (R u76 Z1426 76) 91),(R Z6658 u44 44),(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨(R Z2556 u114 114),(R Z7548 u44 44),(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3741⟩,⟨⟨Z683,(R Z5410 u90 90),Z683,Z683⟩,⟨(R u102 Z1749 102),(R Z6824 u104 104),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7816,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4559,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z954 91),(R Z6062 u28 28),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u7 Z1993 7),Z7088,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3328⟩,⟨⟨(R u71 Z322 71),Z5016,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1146 7),Z6390,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2344 u125 125),Z7404,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3545⟩,⟨⟨(R u76 Z577 76),Z5239,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u126 Z1542 126),Z6723,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2634,(R Z7595 u28 28),Z2634,Z2634⟩,Z3794⟩,⟨⟨(R u7 Z716 7),(R Z5623 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1791,Z6860,Z1791,Z1791⟩,(R Z2877 u127 127),(R Z4141 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4634,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1023,Z6134,Z1023,Z1023⟩,⟨(R u57 Z2089 57),(R Z7153 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3385⟩,⟨⟨(R u7 Z340 7),(R (R Z5064 u84 84) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1196,(R Z6474 u104 104),Z1196,Z1196⟩,⟨Z2401,(R Z7463 u104 104),Z2401,Z2401⟩,Z3619⟩,⟨⟨(R u76 Z594 76),(R Z5281 u107 107),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z6760 u44 44),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2658,(R Z7668 u104 104),Z2658,Z2658⟩,Z3859⟩,⟨⟨Z754,Z5683,Z754,Z754⟩,⟨Z1830,Z6884,Z1830,Z1830⟩,(R u121 Z2952 121),Z4202⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4282 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z827 1),Z5833,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1893 u38 38),Z6929,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4921 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1095,Z6230,Z1095,Z1095⟩,⟨Z2180,(R Z7243 u104 104),Z2180,Z2180⟩,Z3452⟩,⟨⟨(R u65 Z424 65),(R Z5130 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1372 91),(R Z6582 u104 104),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R u48 (R Z2479 u44 44) 48) u64 64),Z7520,(R (R u48 (R Z2479 u44 44) 48) u64 64),(R (R u48 (R Z2479 u44 44) 48) u64 64)⟩,Z3710⟩,⟨⟨Z653,(R Z5374 u90 90),Z653,Z653⟩,⟨(R u65 Z1700 65),Z6793,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2716 u84 84) u114 114),(R Z7753 u28 28),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4455,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z6010 u104 104),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z7046,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z306 7),Z4981,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1124 u118 118),Z6342,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2310,Z7332,Z2310,Z2310⟩,Z3515⟩,⟨⟨Z484,(R Z5185 u84 84),Z484,Z484⟩,⟨(R u93 Z1475 93),(R Z6686 u104 104),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R u50 Z2579 50),(R Z7561 u44 44),(R u50 Z2579 50),(R u50 Z2579 50)⟩,Z3760⟩,⟨⟨Z692,Z5590,Z692,Z692⟩,⟨Z1765,(R Z6835 u44 44),Z1765,Z1765⟩,⟨(R u62 Z2781 62),Z7830,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z4091⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4581,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z971,Z6078,Z971,Z971⟩,⟨(R u71 Z2016 71),Z7100,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3352⟩,⟨⟨(R u71 Z328 71),(R Z5024 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1161 71),Z6406,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u62 (R u48 Z2351 48) 62),Z7409,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,Z3551⟩,⟨⟨(R u76 Z581 76),(R Z5249 u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u63 Z1563 63),(R Z6738 u28 28),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2643,(R Z7613 u104 104),Z2643,Z2643⟩,Z3806⟩,⟨⟨(R u7 Z723 7),Z5645,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1813 u107 107),(R Z6865 u44 44),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R Z4150 u84 84)⟩⟩,⟨⟨⟨Z160,Z4695,Z160,Z160⟩,⟨(R Z1049 u29 29),(R Z6150 u104 104),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u121 Z2117 121),(R (R Z7163 u44 44) u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3412⟩,⟨⟨(R u7 Z344 7),(R (R Z5075 u84 84) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1207 u56 56),Z6490,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u63 (R u48 Z2407 48) 63),(R Z7470 u44 44),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,Z3644⟩,⟨⟨(R u76 Z598 76),Z5290,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1640,Z6771,Z1640,Z1640⟩,⟨Z2662,Z7698,Z2662,Z2662⟩,Z3863⟩,⟨⟨(R u48 Z768 48),(R Z5753 u107 107),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨Z1846,Z6888,Z1846,Z1846⟩,(R (R u121 (R Z2964 u89 89) 121) u125 125),(R Z4219 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4300 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),Z5962,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1898 102),(R Z6949 u28 28),(R u102 Z1898 102),(R u102 Z1898 102)⟩,Z3117⟩,⟨⟨(R Z270 u38 38),(R Z4928 u107 107),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1101 u30 30),Z6266,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2188,(R Z7273 u104 104),Z2188,Z2188⟩,Z3458⟩,⟨⟨Z440,(R (R Z5148 u84 84) u107 107),Z440,Z440⟩,⟨(R u91 Z1376 91),(R Z6614 u44 44),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u57 (R u50 Z2512 50) 57),(R (R Z7526 u28 28) u104 104),(R u57 (R u50 Z2512 50) 57),(R u57 (R u50 Z2512 50) 57)⟩,Z3718⟩,⟨⟨Z665,(R (R Z5382 u90 90) u107 107),Z665,Z665⟩,⟨Z1712,Z6804,Z1712,Z1712⟩,⟨(R Z2740 u61 61),(R (R Z7763 u28 28) u44 44),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3923⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4478 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z917,Z6026,Z917,Z917⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R Z7063 u104 104),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R u7 Z314 7),Z4989,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1129,Z6358,Z1129,Z1129⟩,⟨(R Z2320 u61 61),(R Z7355 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3524⟩,⟨⟨(R Z515 u12 12),(R Z5198 u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R u93 (R Z1495 u89 89) 93) u125 125),Z6702,(R (R u93 (R Z1495 u89 89) 93) u125 125),(R (R u93 (R Z1495 u89 89) 93) u125 125)⟩,⟨(R (R u50 Z2585 50) u58 58),Z7586,(R (R u50 Z2585 50) u58 58),(R (R u50 Z2585 50) u58 58)⟩,Z3775⟩,⟨⟨Z702,(R Z5608 u107 107),Z702,Z702⟩,⟨Z1771,(R (R Z6843 u28 28) u104 104),Z1771,Z1771⟩,⟨(R u63 Z2839 63),(R Z7849 u44 44),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4107⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4590 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z977,Z6094,Z977,Z977⟩,⟨(R u71 Z2022 71),Z7121,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3359⟩,⟨⟨(R u71 Z332 71),Z5032,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1169 71),(R Z6434 u44 44),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u62 (R u48 Z2364 48) 62),Z7420,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,Z3569⟩,⟨⟨(R u76 Z586 76),Z5256,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u93 Z1582 93),(R Z6744 u44 44),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2647,(R (R Z7623 u44 44) u104 104),Z2647,Z2647⟩,Z3823⟩,⟨⟨(R u71 Z739 71),Z5667,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1817 u107 107),(R (R Z6874 u44 44) u104 104),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u57 Z2940 57),(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4714,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u93 Z1058 93),Z6166,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z2131 u107 107),Z7170,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3422⟩,⟨⟨(R u71 Z365 71),(R (R Z5083 u84 84) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1222,(R Z6514 u104 104),Z1222,Z1222⟩,⟨(R u63 Z2413 63),(R Z7483 u44 44),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3651⟩,⟨⟨(R Z625 u29 29),(R Z5342 u90 90),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1654 u128 128),Z6780,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2666,Z7715,Z2666,Z2666⟩,Z3873⟩,⟨⟨(R Z779 u12 12),Z5764,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1853,Z6892,Z1853,Z1853⟩,(R u63 (R u57 Z3019 57) 63),Z4237⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4263 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z798,(R Z5792 u107 107),Z798,Z798⟩,⟨Z1864,(R Z6897 u44 44),Z1864,Z1864⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4909 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,(R Z6194 u28 28),Z1076,Z1076⟩,⟨(R Z2161 u58 58),(R Z7197 u104 104),(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3430⟩,⟨⟨(R u1 Z389 1),(R (R Z5118 u84 84) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1244 57),(R Z6542 u28 28),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z7505,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,Z3670⟩,⟨⟨Z632,(R Z5350 u90 90),Z632,Z632⟩,⟨(R u1 Z1666 1),Z6785,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u50 Z2681 50),(R Z7741 u28 28),(R u50 Z2681 50),(R u50 Z2681 50)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4431,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u50 Z873 50),Z5982,(R u50 Z873 50),(R u50 Z873 50)⟩,⟨(R u102 Z1905 102),(R Z6994 u28 28),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u62 Z3191 62)⟩,⟨⟨Z290,(R Z4940 u90 90),Z290,Z290⟩,⟨Z1107,(R Z6310 u28 28),Z1107,Z1107⟩,⟨(R Z2213 u44 44),Z7295,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3500⟩,⟨⟨(R Z461 u12 12),(R (R Z5157 u84 84) u107 107),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u91 (R Z1390 u89 89) 91),Z6646,(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨(R u121 Z2548 121),(R Z7541 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3737⟩,⟨⟨(R Z678 u30 30),(R Z5393 u90 90),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R Z1734 u38 38),(R Z6814 u44 44),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2764,(R (R Z7808 u44 44) u104 104),Z2764,Z2764⟩,Z4054⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4505,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z941 u27 27),Z6046,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u7 Z1987 7),Z7079,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3323⟩,⟨⟨(R u71 Z319 71),Z5000,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1141 7),Z6378,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2336,Z7380,Z2336,Z2336⟩,Z3531⟩,⟨⟨(R u91 (R u76 Z525 76) 91),Z5235,(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6719,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2623,(R (R Z7592 u28 28) u104 104),Z2623,Z2623⟩,Z3783⟩,⟨⟨(R u7 Z710 7),(R Z5617 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1788,Z6856,Z1788,Z1788⟩,(R u120 Z2857 120),(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4615 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z989,Z6122,Z989,Z989⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z7147 u104 104),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,Z3380⟩,⟨⟨(R u7 Z337 7),(R Z5060 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1182,Z6462,Z1182,Z1182⟩,⟨(R u126 (R u102 Z2391 102) 126),(R (R Z7448 u28 28) u104 104),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,Z3615⟩,⟨⟨(R u76 Z591 76),Z5275,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1614,Z6756,Z1614,Z1614⟩,⟨Z2655,(R Z7645 u28 28),Z2655,Z2655⟩,Z3835⟩,⟨⟨(R u71 Z748 71),(R Z5676 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1824,(R Z6879 u44 44),Z1824,Z1824⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4183 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4275 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z817 1),(R Z5812 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1869 u104 104),(R Z6912 u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z3071⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4916 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1088,(R Z6214 u104 104),Z1088,Z1088⟩,⟨Z2171,(R Z7217 u28 28),Z2171,Z2171⟩,Z3446⟩,⟨⟨(R u65 Z415 65),(R Z5125 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z6558 u28 28),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R u48 (R Z2475 u44 44) 48) u64 64),(R Z7517 u104 104),(R (R u48 (R Z2475 u44 44) 48) u64 64),(R (R u48 (R Z2475 u44 44) 48) u64 64)⟩,Z3696⟩,⟨⟨(R u93 Z644 93),(R Z5359 u90 90),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u65 Z1694 65),(R Z6789 u44 44),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 Z2697 120),(R (R Z7749 u28 28) u104 104),(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4439,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u50 Z882 50),Z5998,(R u50 Z882 50),(R u50 Z882 50)⟩,⟨(R u102 Z1957 102),Z7019,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u126 Z3209 126)⟩,⟨⟨Z294,(R Z4948 u90 90),Z294,Z294⟩,⟨Z1114,(R Z6330 u104 104),Z1114,Z1114⟩,⟨(R u76 Z2288 76),Z7320,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3506⟩,⟨⟨Z473,(R Z5167 u84 84),Z473,Z473⟩,⟨(R u91 Z1427 91),(R (R Z6674 u44 44) u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u50 Z2572 50),Z7549,(R u50 Z2572 50),(R u50 Z2572 50)⟩,Z3756⟩,⟨⟨Z685,(R Z5413 u90 90),Z685,Z685⟩,⟨(R u102 Z1751 102),(R Z6829 u28 28),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R Z7823 u44 44) u104 104),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z4071⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4571,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z958 91),Z6066,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u7 Z1995 7),(R Z7090 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3333⟩,⟨⟨(R u71 Z324 71),Z5017,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1148 7),Z6394,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2345 u125 125),(R Z7406 u104 104),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3546⟩,⟨⟨(R u76 Z578 76),Z5243,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u126 Z1546 126),(R Z6726 u104 104),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2635,(R Z7596 u28 28),Z2635,Z2635⟩,Z3801⟩,⟨⟨(R u7 Z719 7),Z5627,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1794,Z6861,Z1794,Z1794⟩,(R u120 Z2911 120),(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4635,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1027,Z6138,Z1027,Z1027⟩,⟨(R u57 Z2095 57),(R Z7154 u44 44),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3386⟩,⟨⟨(R u7 Z341 7),(R Z5065 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1203,(R Z6478 u44 44),Z1203,Z1203⟩,⟨(R u48 Z2402 48),(R Z7464 u44 44),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3620⟩,⟨⟨(R u76 Z595 76),(R Z5283 u107 107),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6761,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2659,(R Z7690 u28 28),Z2659,Z2659⟩,Z3860⟩,⟨⟨Z758,Z5685,Z758,Z758⟩,⟨Z1831,Z6885,Z1831,Z1831⟩,(R u121 Z2955 121),Z4203⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4283 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z840 65),Z5864,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1894 u38 38),Z6939,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z247,Z4924,Z247,Z247⟩,⟨(R Z1097 u30 30),Z6238,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2183,(R Z7250 u28 28),Z2183,Z2183⟩,Z3454⟩,⟨⟨(R u65 Z428 65),(R Z5133 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1373 91),(R Z6586 u44 44),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R u48 (R Z2480 u44 44) 48) u64 64),(R Z7523 u28 28),(R (R u48 (R Z2480 u44 44) 48) u64 64),(R (R u48 (R Z2480 u44 44) 48) u64 64)⟩,Z3713⟩,⟨⟨Z654,(R Z5377 u90 90),Z654,Z654⟩,⟨(R u65 Z1701 65),Z6795,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2719,(R (R Z7754 u28 28) u104 104),Z2719,Z2719⟩,Z3886⟩⟩,⟨⟨⟨Z35,Z4462,Z35,Z35⟩,⟨(R (R Z913 u84 84) u114 114),(R Z6014 u44 44),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z7048 u104 104),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z308 7),(R Z4982 u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1126 u118 118),Z6346,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2316 u61 61),(R Z7333 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3517⟩,⟨⟨(R Z491 u90 90),(R Z5188 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u93 Z1476 93),(R Z6690 u44 44),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R (R u50 Z2581 50) u58 58),(R Z7568 u28 28),(R (R u50 Z2581 50) u58 58),(R (R u50 Z2581 50) u58 58)⟩,Z3762⟩,⟨⟨Z699,Z5593,Z699,Z699⟩,⟨Z1767,Z6837,Z1767,Z1767⟩,⟨(R u62 (R u50 Z2790 50) 62),(R Z7837 u44 44),(R u62 (R u50 Z2790 50) 62),(R u62 (R u50 Z2790 50) 62)⟩,Z4102⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4582,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z973,(R Z6082 u104 104),Z973,Z973⟩,⟨(R u71 Z2018 71),(R Z7102 u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3353⟩,⟨⟨(R u71 Z329 71),(R Z5025 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1163 71),(R Z6410 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u62 Z2354 62),(R Z7413 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3564⟩,⟨⟨(R u76 Z582 76),Z5250,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1574 u27 27) u29 29),Z6740,(R (R Z1574 u27 27) u29 29),(R (R Z1574 u27 27) u29 29)⟩,⟨Z2644,(R Z7614 u44 44),Z2644,Z2644⟩,Z3809⟩,⟨⟨(R u7 Z725 7),Z5648,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1814,Z6866,Z1814,Z1814⟩,(R (R u120 (R Z2929 u104 104) 120) u128 128),(R Z4151 u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4702,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u93 Z1051 93),(R Z6154 u44 44),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u121 Z2119 121),(R Z7165 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3413⟩,⟨⟨(R u71 Z361 71),(R (R Z5076 u84 84) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1210,Z6502,Z1210,Z1210⟩,⟨(R u48 Z2408 48),Z7471,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3645⟩,⟨⟨Z599,Z5305,Z599,Z599⟩,⟨Z1643,(R Z6774 u104 104),Z1643,Z1643⟩,⟨Z2663,(R Z7707 u104 104),Z2663,Z2663⟩,Z3864⟩,⟨⟨(R u48 Z773 48),(R Z5756 u107 107),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1847,Z6889,Z1847,Z1847⟩,(R u126 (R u121 Z2992 121) 126),Z4222⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4306 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),Z5966,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1899 102),(R Z6954 u104 104),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R Z3118 u128 128)⟩,⟨⟨(R u102 Z286 102),Z4929,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1102 u30 30),(R Z6278 u44 44),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2204,(R Z7274 u44 44),Z2204,Z2204⟩,Z3469⟩,⟨⟨Z450,(R Z5149 u84 84),Z450,Z450⟩,⟨(R u91 Z1384 91),Z6622,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u57 (R u50 Z2516 50) 57),(R (R Z7527 u28 28) u44 44),(R u57 (R u50 Z2516 50) 57),(R u57 (R u50 Z2516 50) 57)⟩,Z3719⟩,⟨⟨Z667,(R (R Z5385 u90 90) u107 107),Z667,Z667⟩,⟨(R u50 Z1715 50),Z6807,(R u50 Z1715 50),(R u50 Z1715 50)⟩,⟨(R Z2741 u61 61),(R Z7777 u104 104),(R Z2741 u61 61),(R Z2741 u61 61)⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4480 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z921,Z6030,Z921,Z921⟩,⟨Z1977,Z7068,Z1977,Z1977⟩,Z3317⟩,⟨⟨(R u7 Z315 7),(R Z4993 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1132 7),(R Z6362 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2321 u61 61),(R (R Z7357 u28 28) u104 104),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3525⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R (R Z5199 u90 90) u107 107),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R (R u93 (R Z1496 u89 89) 93) u125 125),Z6713,(R (R u93 (R Z1496 u89 89) 93) u125 125),(R (R u93 (R Z1496 u89 89) 93) u125 125)⟩,⟨(R (R u50 Z2586 50) u58 58),(R Z7588 u28 28),(R (R u50 Z2586 50) u58 58),(R (R u50 Z2586 50) u58 58)⟩,Z3776⟩,⟨⟨Z703,Z5609,Z703,Z703⟩,⟨Z1773,(R (R Z6844 u28 28) u44 44),Z1773,Z1773⟩,(R Z2848 u56 56),Z4114⟩⟩,⟨⟨⟨Z88,(R Z4602 u107 107),Z88,Z88⟩,⟨Z980,Z6098,Z980,Z980⟩,⟨(R u71 Z2023 71),(R Z7123 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3372⟩,⟨⟨(R u71 Z333 71),Z5034,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1171 71),Z6438,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u62 Z2367 62),Z7427,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3570⟩,⟨⟨(R u76 Z587 76),(R Z5268 u107 107),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u91 Z1585 91),Z6745,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2648,(R Z7624 u104 104),Z2648,Z2648⟩,Z3824⟩,⟨⟨(R u71 Z740 71),Z5668,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1818,(R Z6875 u104 104),Z1818,Z1818⟩,(R u57 Z2941 57),(R Z4171 u84 84)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4715,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u93 Z1060 93),Z6174,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2136,Z7176,Z2136,Z2136⟩,Z3424⟩,⟨⟨(R u71 Z366 71),(R (R Z5084 u84 84) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u120 Z1223 120),(R Z6518 u44 44),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z7490,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,Z3661⟩,⟨⟨Z626,(R (R Z5343 u90 90) u107 107),Z626,Z626⟩,⟨(R Z1655 u128 128),Z6781,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u50 Z2668 50),(R Z7718 u104 104),(R u50 Z2668 50),(R u50 Z2668 50)⟩,Z3874⟩,⟨⟨(R u76 Z785 76),Z5766,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1854,Z6893,Z1854,Z1854⟩,(R u57 Z3020 57),Z4246⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4266 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z808 u112 112),(R Z5794 u107 107),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R Z1865 u104 104),Z6898,(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4911 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,Z6198,Z1077,Z1077⟩,⟨(R (R Z2162 u44 44) u58 58),Z7199,(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,Z3441⟩,⟨⟨(R u1 Z392 1),(R Z5119 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1245 57),(R Z6546 u28 28),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2453 u107 107) u127 127),Z7506,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3689⟩,⟨⟨(R u93 Z635 93),(R (R Z5354 u90 90) u107 107),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u1 Z1672 1),Z6786,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u50 Z2682 50),(R (R Z7743 u28 28) u104 104),(R u50 Z2682 50),(R u50 Z2682 50)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4434 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z875,Z5986,Z875,Z875⟩,⟨Z1914,(R (R Z6996 u28 28) u104 104),Z1914,Z1914⟩,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u102 Z291 102),(R Z4942 u90 90),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1108,Z6314,Z1108,Z1108⟩,⟨Z2282,Z7300,Z2282,Z2282⟩,Z3501⟩,⟨⟨(R Z462 u12 12),(R (R Z5160 u84 84) u107 107),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u91 (R Z1391 u89 89) 91),Z6650,(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨(R u121 Z2550 121),Z7543,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3738⟩,⟨⟨Z680,(R Z5395 u90 90),Z680,Z680⟩,⟨(R u102 Z1739 102),Z6815,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7810 u104 104),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z4055⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4506,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z942 u27 27),Z6050,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u7 Z1990 7),Z7080,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3324⟩,⟨⟨(R u71 Z320 71),(R Z5012 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1143 7),(R Z6382 u104 104),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2339,(R Z7392 u44 44),Z2339,Z2339⟩,Z3533⟩,⟨⟨(R u76 Z575 76),Z5237,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z6721 u28 28),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2629,(R (R Z7593 u28 28) u44 44),Z2629,Z2629⟩,Z3784⟩,⟨⟨(R u7 Z713 7),(R Z5620 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1789,(R Z6858 u104 104),Z1789,Z1789⟩,(R u120 Z2858 120),(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4630,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z992 u28 28),Z6126,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2083,Z7149,Z2083,Z2083⟩,Z3382⟩,⟨⟨(R u7 Z338 7),(R Z5061 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1187,Z6466,Z1187,Z1187⟩,⟨(R u126 Z2393 126),Z7454,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3616⟩,⟨⟨(R u76 Z592 76),(R Z5277 u107 107),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6757,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2656,(R (R Z7647 u28 28) u104 104),Z2656,Z2656⟩,Z3854⟩,⟨⟨(R u71 Z749 71),(R Z5678 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1825,(R Z6880 u44 44),Z1825,Z1825⟩,(R u121 Z2949 121),(R Z4190 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4278 u90 90) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z823 1),Z5828,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1870 u104 104),Z6920,(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4917 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1089,(R Z6218 u44 44),Z1089,Z1089⟩,⟨Z2173,(R Z7222 u104 104),Z2173,Z2173⟩,Z3449⟩,⟨⟨(R u65 Z418 65),(R Z5128 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z6562 u28 28),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R u48 (R Z2477 u44 44) 48) u64 64),(R Z7518 u44 44),(R (R u48 (R Z2477 u44 44) 48) u64 64),(R (R u48 (R Z2477 u44 44) 48) u64 64)⟩,Z3707⟩,⟨⟨Z647,(R Z5361 u90 90),Z647,Z647⟩,⟨(R u65 Z1695 65),Z6790,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u120 Z2698 120),(R (R Z7750 u28 28) u44 44),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4450,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u50 Z884 50),Z6002,(R u50 Z884 50),(R u50 Z884 50)⟩,⟨(R u102 Z1959 102),(R Z7028 u104 104),(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩,⟨⟨(R u7 Z302 7),(R Z4950 u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1116,(R Z6334 u44 44),Z1116,Z1116⟩,⟨(R (R Z2289 u107 107) u112 112),(R Z7322 u28 28),(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,Z3509⟩,⟨⟨(R u76 Z479 76),(R Z5168 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u91 (R u76 Z1430 76) 91),(R Z6678 u104 104),(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨(R u50 Z2573 50),(R (R Z7557 u44 44) u104 104),(R u50 Z2573 50),(R u50 Z2573 50)⟩,Z3758⟩,⟨⟨Z686,Z5588,Z686,Z686⟩,⟨(R u102 Z1756 102),Z6831,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2771 u125 125),(R Z7827 u44 44),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4082⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4574,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z961 91),Z6070,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u7 Z1996 7),Z7092,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3341⟩,⟨⟨(R u71 Z326 71),Z5019,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1149 7),Z6398,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2346 u125 125),(R Z7407 u44 44),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3547⟩,⟨⟨(R u76 Z579 76),Z5245,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1553,(R Z6727 u44 44),Z1553,Z1553⟩,⟨Z2640,Z7602,Z2640,Z2640⟩,Z3803⟩,⟨⟨(R u7 Z720 7),Z5628,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1797,Z6862,Z1797,Z1797⟩,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R Z4143 u84 84)⟩⟩,⟨⟨⟨Z141,Z4642,Z141,Z141⟩,⟨(R Z1044 u29 29),Z6142,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u57 Z2099 57),Z7155,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3388⟩,⟨⟨(R u7 Z342 7),(R Z5069 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1205 u56 56),Z6482,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u63 (R u48 Z2404 48) 63),Z7465,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,Z3633⟩,⟨⟨(R u76 Z596 76),Z5287,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1633,Z6764,Z1633,Z1633⟩,⟨Z2660,(R (R Z7692 u28 28) u104 104),Z2660,Z2660⟩,Z3861⟩,⟨⟨Z761,Z5700,Z761,Z761⟩,⟨Z1834,Z6886,Z1834,Z1834⟩,(R u121 Z2956 121),Z4205⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4295 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z843 65),Z5954,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1895 u38 38),(R Z6941 u104 104),(R Z1895 u38 38),(R Z1895 u38 38)⟩,Z3105⟩,⟨⟨Z268,Z4925,Z268,Z268⟩,⟨(R Z1098 u30 30),Z6242,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2185,(R (R Z7252 u28 28) u104 104),Z2185,Z2185⟩,Z3455⟩,⟨⟨(R u65 Z431 65),(R Z5134 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1374 91),Z6602,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2507,(R Z7524 u28 28),Z2507,Z2507⟩,Z3715⟩,⟨⟨Z657,(R Z5378 u90 90),Z657,Z657⟩,⟨(R u65 Z1703 65),(R Z6796 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2729,(R (R (R Z7759 u28 28) u44 44) u104 104),Z2729,Z2729⟩,Z3899⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4463,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z6018,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z7061,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z309 7),Z4983,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1127 u118 118),Z6350,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2318 u61 61),Z7337,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3519⟩,⟨⟨Z493,(R Z5195 u90 90),Z493,Z493⟩,⟨(R u93 Z1481 93),(R Z6694 u44 44),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R (R u50 Z2582 50) u58 58),(R Z7578 u28 28),(R (R u50 Z2582 50) u58 58),(R (R u50 Z2582 50) u58 58)⟩,Z3763⟩,⟨⟨Z700,Z5594,Z700,Z700⟩,⟨Z1768,(R Z6840 u28 28),Z1768,Z1768⟩,⟨Z2825,(R (R Z7843 u44 44) u104 104),Z2825,Z2825⟩,Z4103⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4583,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z974,(R Z6086 u44 44),Z974,Z974⟩,⟨(R u71 Z2019 71),Z7104,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3355⟩,⟨⟨(R u71 Z330 71),(R Z5027 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1165 71),Z6422,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u62 Z2358 62),Z7416,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3566⟩,⟨⟨(R u76 Z584 76),Z5253,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u93 (R u91 Z1580 91) 93),Z6741,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨Z2645,Z7615,Z2645,Z2645⟩,Z3818⟩,⟨⟨(R u71 Z733 71),(R Z5663 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1815 u107 107),Z6867,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4703,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u93 Z1054 93),Z6158,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u121 Z2126 121),(R Z7166 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3415⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u120 Z1212 120),Z6506,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u63 (R u48 Z2409 48) 63),(R Z7474 u104 104),(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,Z3647⟩,⟨⟨(R Z620 u29 29),Z5308,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1644,(R Z6775 u44 44),Z1644,Z1644⟩,⟨Z2664,(R Z7713 u104 104),Z2664,Z2664⟩,Z3866⟩,⟨⟨(R u48 Z774 48),(R Z5757 u107 107),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1848,Z6890,Z1848,Z1848⟩,(R u126 (R u121 Z2997 121) 126),Z4223⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4307 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z856 65),Z5970,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1900 102),(R Z6961 u28 28),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R Z3119 u128 128)⟩,⟨⟨Z287,Z4932,Z287,Z287⟩,⟨Z1103,Z6294,Z1103,Z1103⟩,⟨Z2207,Z7275,Z2207,Z2207⟩,Z3471⟩,⟨⟨Z457,(R Z5152 u84 84),Z457,Z457⟩,⟨(R u91 Z1387 91),(R Z6634 u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u57 Z2518 57),(R Z7528 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3722⟩,⟨⟨(R Z675 u30 30),(R (R Z5386 u90 90) u107 107),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u50 Z1720 50),(R Z6808 u28 28),(R u50 Z1720 50),(R u50 Z1720 50)⟩,⟨(R Z2744 u61 61),(R Z7778 u44 44),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3967⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4495,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z924,Z6034,Z924,Z924⟩,⟨(R u7 Z1981 7),Z7073,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3318⟩,⟨⟨(R u7 Z316 7),Z4994,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1135 7),Z6366,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2325,Z7370,Z2325,Z2325⟩,Z3527⟩,⟨⟨(R Z519 u27 27),(R Z5200 u90 90),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R (R u93 (R Z1498 u89 89) 93) u125 125),Z6714,(R (R u93 (R Z1498 u89 89) 93) u125 125),(R (R u93 (R Z1498 u89 89) 93) u125 125)⟩,⟨Z2613,(R Z7589 u28 28),Z2613,Z2613⟩,Z3778⟩,⟨⟨Z704,Z5612,Z704,Z704⟩,⟨Z1779,(R Z6845 u28 28),Z1779,Z1779⟩,(R u120 Z2852 120),Z4115⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4603 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z982,Z6110,Z982,Z982⟩,⟨(R Z2024 u104 104),(R Z7130 u28 28),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3373⟩,⟨⟨Z334,Z5047,Z334,Z334⟩,⟨(R u71 Z1172 71),Z6446,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u126 Z2380 126),Z7437,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3611⟩,⟨⟨(R u76 Z588 76),Z5269,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z6749,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨Z2649,(R Z7625 u104 104),Z2649,Z2649⟩,Z3825⟩,⟨⟨(R u71 Z742 71),Z5670,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1819,(R Z6876 u104 104),Z1819,Z1819⟩,(R u57 Z2945 57),(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4904 u84 84),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u93 Z1064 93),Z6178,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2145,Z7181,Z2145,Z2145⟩,Z3425⟩,⟨⟨(R u71 Z368 71),(R (R Z5086 u84 84) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u120 Z1224 120),Z6522,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z7491 u28 28),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3663⟩,⟨⟨(R u93 Z628 93),(R Z5344 u90 90),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R Z1656 u128 128),Z6782,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u50 Z2669 50),(R (R Z7723 u44 44) u104 104),(R u50 Z2669 50),(R u50 Z2669 50)⟩,Z3875⟩,⟨⟨(R u76 Z790 76),Z5781,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1858,Z6894,Z1858,Z1858⟩,(R u57 Z3021 57),Z4247⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28142 ok28142)
