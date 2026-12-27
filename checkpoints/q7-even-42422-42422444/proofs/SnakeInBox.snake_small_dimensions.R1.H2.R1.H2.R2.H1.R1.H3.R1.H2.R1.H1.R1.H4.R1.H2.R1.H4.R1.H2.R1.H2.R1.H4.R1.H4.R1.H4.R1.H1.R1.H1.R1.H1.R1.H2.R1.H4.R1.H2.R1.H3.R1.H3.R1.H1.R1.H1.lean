import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s31203 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375461) (lf 57349) (lf 57349)) (node (lf 15235063971) (lf 981879282806915112) (lf 15235063971) (lf 15235063971)) (node (lf 1477229061188665412) (lf 136354877866086) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 129207851638955) (lf 7969741118750436147220) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1663115) (lf 1035911486239457304) (lf 1663115) (lf 1663115)) (node (lf 11068262641749675245580) (lf 1026915279751774252) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1531274456747098132) (lf 1103500666028621846) (lf 1531274456747098132) (lf 1531274456747098132)) (node (lf 8121147495) (lf 1071957877390688292) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161207443) (lf 12886040640) (lf 14161207443) (lf 14161207443)) (node (lf 169328347856916) (lf 136347495497780) (lf 169328347856916) (lf 169328347856916)) (node (lf 1826911) (lf 792718205939744794) (lf 1826911) (lf 1826911)) (lf 3187075)) (node (node (lf 14698111123) (lf 83566373699608) (lf 14698111123) (lf 14698111123)) (node (lf 12819292319) (lf 9371999931821271629878) (lf 12819292319) (lf 12819292319)) (node (lf 6778806307) (lf 1071975467697684568) (lf 6778806307) (lf 6778806307)) (lf 3457325))) (node (node (node (lf 1204359) (lf 3211631) (lf 1204359) (lf 1204359)) (node (lf 55528894275589) (lf 981884780365135912) (lf 55528894275589) (lf 55528894275589)) (node (lf 5436465223) (lf 9371999951612480929882) (lf 5436465223) (lf 5436465223)) (node (lf 13503584176538449985582) (lf 7305649325995941199894) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 647199) (lf 125353386082344) (lf 647199) (lf 647199)) (node (lf 4228259887) (lf 8486367059599694495788) (lf 4228259887) (lf 4228259887)) (node (lf 14966907031) (lf 134702523793446) (lf 14966907031) (lf 14966907031)) (node (lf 25233924214) (lf 7231916401692590342182) (lf 25233924214) (lf 25233924214))) (node (node (lf 87421443301523) (lf 126452897726536) (lf 87421443301523) (lf 87421443301523)) (node (lf 101717107859607) (lf 1035951066443415604) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101321375) (lf 101166076723236) (lf 15101321375) (lf 15101321375)) (lf 3326221)) (node (node (lf 1302559) (lf 1026904284635496472) (lf 1302559) (lf 1302559)) (node (lf 141300197744825) (lf 8634058116775067467840) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876069) (lf 8781316788803793485836) (lf 1876069) (lf 1876069)) (lf 3522871))) (node (node (node (lf 9463472261) (lf 3473785) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120685952419553286) (lf 15033172008) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14966972615) (lf 134700107628564) (lf 14966972615) (lf 14966972615)) (node (lf 16040730801) (lf 7453340374375221149722) (lf 16040730801) (lf 16040730801))) (node (node (lf 1695919) (lf 1053936877918584839) (lf 1695919) (lf 1695919)) (node (lf 16040452263) (lf 8486484153190006341676) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769417) (lf 765688911594078220) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105565) (lf 909828291610361904) (lf 2105565) (lf 2105565))) (node (node (lf 1261056276323049492) (lf 15704612970) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 136352328261814) (lf 8412580088802280210486) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332555800609) (lf 882802293115224112) (lf 53332555800609) (lf 53332555800609)) (lf 3408153)) (node (node (lf 12819095707) (lf 1035911484024619032) (lf 12819095707) (lf 12819095707)) (node (lf 15235326147) (lf 15704342600) (lf 15235326147) (lf 15235326147)) (node (lf 13208400242012121219142) (lf 7969741114352389636108) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3342663))) (node (node (node (lf 1237127) (lf 3473791) (lf 1237127) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 1035953265466703912) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 680003) (lf 134706147426414) (lf 680003) (lf 680003)) (node (lf 13651140118577370775602) (lf 7674701306558673305632) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 11879587985) (lf 136347495333899) (lf 11879587985) (lf 11879587985)) (node (lf 12953460909) (lf 864791188308672564) (lf 12953460909) (lf 12953460909)) (node (lf 122610379350219) (lf 972858892500008980) (lf 122610379350219) (lf 122610379350219)) (node (lf 1153061708850118878) (lf 999913478834339920) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 101715631349897) (lf 1026943869403299936) (lf 101715631349897) (lf 101715631349897)) (node (lf 69823350956063) (lf 8412697182392592056374) (lf 69823350956063) (lf 69823350956063)) (node (lf 123709890961617) (lf 999903580008464446) (lf 123709890961617) (lf 123709890961617)) (lf 3309861)) (node (node (lf 10805780625) (lf 9371927857734559154200) (lf 10805780625) (lf 10805780625)) (node (lf 125357547602052) (lf 1144050653250650184) (lf 125357547602052) (lf 125357547602052)) (node (lf 2040037) (lf 7969876222341210996748) (lf 2040037) (lf 2040037)) (lf 3539285)))) (node (node (node (node (lf 286731) (lf 3506533) (lf 286731) (lf 286731)) (node (lf 12013887651) (lf 1116987273641295912) (lf 12013887651) (lf 12013887651)) (node (lf 12175328513094792527882) (lf 139654620758136) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 129207784521898) (lf 7969786154746709934100) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 9887652990688889487364) (lf 9060122664) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318390292645) (lf 1144008871808237612) (lf 97318390292645) (lf 97318390292645)) (node (lf 14967054547) (lf 1103472079396962336) (lf 14967054547) (lf 14967054547)) (node (lf 7986798647) (lf 7674728330355460833316) (lf 7986798647) (lf 7986798647))) (node (node (lf 3556974613) (lf 1026926274868150283) (lf 3556974613) (lf 3556974613)) (node (lf 34638307581975) (lf 15301640244) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701855) (lf 909811796251590682) (lf 69825498701855) (lf 69825498701855)) (lf 3260675)) (node (node (lf 14832378011) (lf 1116976278524985368) (lf 14832378011) (lf 14832378011)) (node (lf 140200551833775) (lf 1008911876090298432) (lf 140200551833775) (lf 140200551833775)) (node (lf 7181459523) (lf 6051198665889813790732) (lf 7181459523) (lf 7181459523)) (lf 3244337))) (node (node (node (lf 1335435) (lf 3309935) (lf 1335435) (lf 1335435)) (node (lf 94569074278532) (lf 1053942375476805672) (lf 94569074278532) (lf 94569074278532)) (node (lf 6375989323) (lf 9150612004428334268512) (lf 6375989323) (lf 6375989323)) (node (lf 16040943823) (lf 7231871356900223533078) (lf 16040943823) (lf 16040943823))) (node (node (lf 1187975) (lf 136348502523944) (lf 1187975) (lf 1187975)) (node (lf 7449468971) (lf 11543314476) (lf 7449468971) (lf 7449468971)) (node (lf 999917878626533526) (lf 1103500667370799146) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 16712130745) (lf 891813892429758502) (lf 16712130745) (lf 16712130745))) (node (node (lf 10671562903) (lf 139646433034251) (lf 10671562903) (lf 10671562903)) (node (lf 135802505322647) (lf 1035953265466703924) (lf 135802505322647) (lf 135802505322647)) (node (lf 17114587355) (lf 972867688593031204) (lf 17114587355) (lf 17114587355)) (lf 3260687)) (node (node (lf 6375612447) (lf 100065759117336) (lf 6375612447) (lf 6375612447)) (node (lf 1153027620231119008) (lf 8634085138372831739968) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1603340847750594596) (lf 6272586616372495335436) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3350935))) (node (node (node (lf 10000375941) (lf 3219847) (lf 10000375941) (lf 10000375941)) (node (lf 819750800901554310) (lf 17046683688) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1712209) (lf 134701181370404) (lf 1712209) (lf 1712209)) (node (lf 17248690353) (lf 7674584212968361459744) (lf 17248690353) (lf 17248690353))) (node (node (lf 3288473613) (lf 100064618266676) (lf 3288473613) (lf 3288473613)) (node (lf 35737416622121) (lf 8412724198492798189612) (lf 35737416622121) (lf 35737416622121)) (node (lf 15101272217) (lf 909804099670196236) (lf 15101272217) (lf 15101272217)) (node (lf 69826975227999) (lf 7969876242132420296752) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 88520954929289) (lf 17046683659) (lf 88520954929289) (lf 88520954929289)) (node (lf 12819259563) (lf 981884780365283382) (lf 12819259563) (lf 12819259563)) (node (lf 12986944728738600452128) (lf 104465953783870) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3162395)) (node (node (lf 14966841503) (lf 119856968712216) (lf 14966841503) (lf 14966841503)) (node (lf 14161633475) (lf 1026940568519524424) (lf 14161633475) (lf 14161633475)) (node (lf 15504007367) (lf 7969759128750899150860) (lf 15504007367) (lf 15504007367)) (lf 3195211))) (node (node (node (lf 684626317392527492) (lf 100064618266635) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 129204227498147) (lf 1053968763756265512) (lf 129204227498147) (lf 129204227498147)) (node (lf 1728659) (lf 1103496267310956556) (lf 1728659) (lf 1728659)) (node (lf 2007219) (lf 7231871364596804927524) (lf 2007219) (lf 2007219))) (node (node (lf 1204243) (lf 100064618414134) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 1008906378532012084) (lf 1466419) (lf 1466419)) (node (lf 999920078253867210) (lf 738672811387944982) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 1148553160883421374) (lf 7969876249829001691198) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 6789122479188201341064) (lf 1117015860944044043) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 96114251527134608588390430) (lf 9371927874227233570870) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123709622460577) (lf 972885280779075652) (lf 123709622460577) (lf 123709622460577)) (lf 3260711)) (node (node (lf 15100813457) (lf 8486529178191163850776) (lf 15100813457) (lf 15100813457)) (node (lf 56630151028807) (lf 128657491050586) (lf 56630151028807) (lf 56630151028807)) (node (lf 59930565173323) (lf 8781559983183671934988) (lf 59930565173323) (lf 59930565173323)) (lf 3473755)))) (node (node (node (node (lf 548899) (lf 3424615) (lf 548899) (lf 548899)) (node (lf 29139809902627) (lf 426024) (lf 29139809902627) (lf 29139809902627)) (node (lf 129207314768067) (lf 9150593986731289870426) (lf 129207314768067) (lf 129207314768067)) (node (lf 7315693613) (lf 7674728321559367811092) (lf 7315693613) (lf 7315693613))) (node (node (lf 11610988677) (lf 105562176487464) (lf 11610988677) (lf 11610988677)) (node (lf 96768634470564) (lf 8412535047308448284716) (lf 96768634470564) (lf 96768634470564)) (node (lf 16577716441) (lf 1103475378200330276) (lf 16577716441) (lf 16577716441)) (node (lf 17114783975) (lf 7969885242734605287460) (lf 17114783975) (lf 17114783975))) (node (node (lf 10268876933) (lf 589831) (lf 10268876933) (lf 10268876933)) (node (lf 11437512780695877238806) (lf 17046683700) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12913288357932668928030) (lf 101165808287776) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3449251)) (node (node (lf 10805747853) (lf 8043555118842196099096) (lf 10805747853) (lf 10805747853)) (node (lf 35738356162593) (lf 125357211287616) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789635) (lf 828743704692031500) (lf 15369789635) (lf 15369789635)) (lf 3424565))) (node (node (node (lf 1597603) (lf 3391859) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 1026926274868150312) (lf 1368103) (lf 1368103)) (node (lf 7449862223) (lf 9371999954911015813216) (lf 7449862223) (lf 7449862223)) (node (lf 17114718415) (lf 936849887629803542) (lf 17114718415) (lf 17114718415))) (node (node (lf 1302667) (lf 94561490010119) (lf 1302667) (lf 1302667)) (node (lf 11879702699) (lf 123156845821996) (lf 11879702699) (lf 11879702699)) (node (lf 1108007568218308758) (lf 134703329247300) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1040507) (lf 999900283486847014) (lf 1040507) (lf 1040507))) (node (node (lf 6715326495144419672198) (lf 15033171979) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076626847213796245654) (lf 1117019159478976564) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 17114587295) (lf 882796795557085222) (lf 17114587295) (lf 17114587295)) (lf 3227925)) (node (node (lf 4228112407) (lf 9371765728147973521432) (lf 4228112407) (lf 4228112407)) (node (lf 4765294659) (lf 9150611986836148224064) (lf 4765294659) (lf 4765294659)) (node (lf 15369789637) (lf 7453205258689818394636) (lf 15369789637) (lf 15369789637)) (lf 3522881))) (node (node (node (lf 13221666949) (lf 3441021) (lf 13221666949) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 1053962166686400552) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1513254010252492816) (lf 16443179144) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 974931) (lf 828753601639006240) (lf 974931) (lf 974931))) (node (node (lf 5436219409) (lf 425995) (lf 5436219409) (lf 5436219409)) (node (lf 91880723694654925561987088) (lf 8486529189186280128556) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1794139) (lf 720657313366802452) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902398014) (lf 936853188446388286) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 119307280507017) (lf 1008926169741606923) (lf 119307280507017) (lf 119307280507017)) (node (lf 12752142506) (lf 119858981978166) (lf 12752142506) (lf 12752142506)) (node (lf 123710025212113) (lf 114361558433872) (lf 123710025212113) (lf 123710025212113)) (lf 3293467)) (node (node (lf 53330676293649) (lf 128653061865496) (lf 53330676293649) (lf 53330676293649)) (node (lf 6778560579) (lf 1026943867054456904) (lf 6778560579) (lf 6778560579)) (node (lf 16040911015) (lf 855785093665898508) (lf 16040911015) (lf 16040911015)) (lf 3244369))) (node (node (node (lf 1138699) (lf 83571943735320) (lf 1138699) (lf 1138699)) (node (lf 15771984035) (lf 1144042956669141032) (lf 15771984035) (lf 15771984035)) (node (lf 6241804357) (lf 1103473178103300116) (lf 6241804357) (lf 6241804357)) (node (lf 1859795) (lf 828759099465662500) (lf 1859795) (lf 1859795))) (node (node (lf 1812127763) (lf 981884783385329718) (lf 1812127763) (lf 1812127763)) (node (lf 3691405331) (lf 1144014369366392884) (lf 3691405331) (lf 3691405331)) (node (lf 999919527894007962) (lf 882787999464062998) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 17249067201) (lf 8191291221909447508030) (lf 17249067201) (lf 17249067201))) (node (node (lf 7969822190145161576584) (lf 1117018059967332363) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12953575583) (lf 9371954895824997842998) (lf 12953575583) (lf 12953575583)) (node (lf 9445746397716005191840) (lf 936857583271673926) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3424553)) (node (node (lf 8265006124671624741008) (lf 9150638986443679940632) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12027736546106338197510) (lf 126458870415456) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 109412288176133265261609034) (lf 7969714097152671875092) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3391851) (lf 1204357) (lf 1204357)) (node (lf 55528894308389) (lf 128649974415400) (lf 55528894308389) (lf 55528894308389)) (node (lf 1053962173196812426) (lf 9150612001129799385178) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 69826438324303) (lf 8781587009179482718228) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 253963) (lf 327691) (lf 253963) (lf 253963)) (node (lf 96768634421388) (lf 105564659515436) (lf 96768634421388) (lf 96768634421388)) (node (lf 16577667223) (lf 1103496268921569316) (lf 16577667223) (lf 16577667223)) (node (lf 16577781943) (lf 8191327236412815376420) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256524826167014998022) (lf 119856096297032) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 101717107957911) (lf 1053962166686400564) (lf 101717107957911) (lf 101717107957911)) (node (lf 140202833862875) (lf 972865489569775648) (lf 140202833862875) (lf 140202833862875)) (lf 3178765)) (node (node (lf 120957017735316) (lf 9150359763266782461976) (lf 120957017735316) (lf 120957017735316)) (node (lf 1441187619047604256) (lf 139650862661696) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504007331) (lf 7453151215494289850380) (lf 15504007331) (lf 15504007331)) (lf 3359031))) (node (node (node (lf 2483134469) (lf 3375481) (lf 2483134469) (lf 2483134469)) (node (lf 56628540137507) (lf 119852807815208) (lf 56628540137507) (lf 56628540137507)) (node (lf 16040730831) (lf 9371999957110039068772) (lf 16040730831) (lf 16040730831)) (node (lf 9372022478413690945710) (lf 7453250302382673575962) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1433735) (lf 11543085067) (lf 1433735) (lf 1433735)) (node (lf 11745452199) (lf 136350985551916) (lf 11745452199) (lf 11745452199)) (node (lf 6510288921) (lf 134705074077790) (lf 6510288921) (lf 6510288921)) (node (lf 1007709) (lf 909828291207708714) (lf 1007709) (lf 1007709))) (node (node (lf 48930482233367) (lf 15301959780) (lf 48930482233367) (lf 48930482233367)) (node (lf 136902151184567) (lf 1144050653250650164) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690051105) (lf 882798994580340778) (lf 53332690051105) (lf 53332690051105)) (lf 3227927)) (node (node (lf 10805829783) (lf 8633941001194523066392) (lf 10805829783) (lf 10805829783)) (node (lf 5570617411) (lf 14630469704) (lf 5570617411) (lf 5570617411)) (node (lf 1099004218327990436) (lf 7305649320498383061004) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3211591))) (node (node (node (lf 188423) (lf 3359103) (lf 188423) (lf 188423)) (node (lf 162730942472230) (lf 1035951066443415592) (lf 162730942472230) (lf 162730942472230)) (node (lf 15101206673) (lf 134703731507274) (lf 15101206673) (lf 15101206673)) (node (lf 1007667) (lf 828759099197227040) (lf 1007667) (lf 1007667))) (node (node (lf 14026940557) (lf 125351036878855) (lf 14026940557) (lf 14026940557)) (node (lf 106114751783085) (lf 8634112148975479734316) (lf 106114751783085) (lf 106114751783085)) (node (lf 104576584825608357357961242) (lf 855765302188163092) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140204310388959) (lf 936856486981271620) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 119307817394325) (lf 1117012563415990362) (lf 119307817394325) (lf 119307817394325)) (node (lf 104465551409306) (lf 128655075131446) (lf 104465551409306) (lf 104465551409306)) (node (lf 123710025179297) (lf 882809989696618558) (lf 123710025179297) (lf 123710025179297)) (lf 3244321)) (node (node (lf 87046201075363972919787536) (lf 8412697165899917639704) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 11953940559313576148996) (lf 1144037459110920264) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870067985174806694) (lf 999900281742016524) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391829))) (node (node (node (lf 614411) (lf 10200743947) (lf 614411) (lf 614411)) (node (lf 26941055131661) (lf 94562832252972) (lf 26941055131661) (lf 26941055131661)) (node (lf 6241853461) (lf 1103512760522489876) (lf 6241853461) (lf 6241853461)) (node (lf 2040053) (lf 882806693040783396) (lf 2040053) (lf 2040053))) (node (node (lf 12013707411) (lf 1116992771199516683) (lf 12013707411) (lf 12013707411)) (node (lf 1466531) (lf 1035933474257109044) (lf 1466531) (lf 1466531)) (node (lf 794717) (lf 999881589775908886) (lf 794717) (lf 794717)) (lf 2105569)) (node (node (lf 10404368998033136959498) (lf 1117019160485757030) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 140200686117047) (lf 9371972910223507357750) (lf 140200686117047) (lf 140200686117047)) (node (lf 1859683) (lf 972891877848842320) (lf 1859683) (lf 1859683)) (lf 3195179)) (node (node (lf 2886000675) (lf 819749693805658152) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453701) (lf 126459138850916) (lf 44535120453701) (lf 44535120453701)) (node (lf 109412288176132714901618730) (lf 7969732111551181389844) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3440993))))) (node (node (node (node (node (lf 548869) (lf 3391845) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 1008900880973791272) (lf 11476983971) (lf 11476983971)) (node (lf 1477229061658452038) (lf 139653412798566) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 130857656139978) (lf 8781397857995132813332) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1155085) (lf 1116976279532273688) (lf 1155085) (lf 1155085)) (node (lf 11068532859376786292772) (lf 1035922479140732972) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1531272257321074708) (lf 1103472078994309146) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 8121147447) (lf 7674701308757696561188) (lf 8121147447) (lf 8121147447))) (node (node (lf 7748434236364146507923) (lf 981890277923356683) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387137825643986964) (lf 139646433034292) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332690034767) (lf 101165405634586) (lf 53332690034767) (lf 53332690034767)) (lf 3195139)) (node (node (lf 1794203) (lf 10200875032) (lf 1794203) (lf 1794203)) (node (lf 17114325175) (lf 9372062982216054931510) (lf 17114325175) (lf 17114325175)) (node (lf 7181492323) (lf 5534689831825006821388) (lf 7181492323) (lf 7181492323)) (lf 3522861))) (node (node (node (lf 1335431) (lf 3244399) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 1008906378532012072) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6376005711) (lf 9372063002007264231514) (lf 6376005711) (lf 6376005711)) (node (lf 13503584176538181550126) (lf 7674584207470803320854) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 647215) (lf 126450682626055) (lf 647215) (lf 647215)) (node (lf 7449485359) (lf 8633941012189639344172) (lf 7449485359) (lf 7449485359)) (node (lf 16577716375) (lf 882796794684669990) (lf 16577716375) (lf 16577716375)) (node (lf 206716307161176) (lf 7305703377987562766374) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 100615582834835) (lf 128651921014856) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802102669463) (lf 1053965465221333044) (lf 135802102669463) (lf 135802102669463)) (node (lf 140202833862863) (lf 882795696045457444) (lf 140202833862863) (lf 140202833862863)) (lf 3162383)) (node (node (lf 2214846491) (lf 1053925882802372632) (lf 2214846491) (lf 2214846491)) (node (lf 106115288670369) (lf 9150566950839874437184) (lf 106115288670369) (lf 106115288670369)) (node (lf 59930162520101) (lf 6272568601973985820684) (lf 59930162520101) (lf 59930162520101)) (lf 3162431))) (node (node (node (lf 10000343173) (lf 3506553) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 15301640232) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040714439) (lf 134700241846294) (lf 16040714439) (lf 16040714439)) (node (lf 2105553) (lf 7010501426313609642016) (lf 2105553) (lf 2105553))) (node (node (lf 7600842271574581133446) (lf 1053936877918584843) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040583343) (lf 8634058105779951190060) (lf 16040583343) (lf 16040583343)) (node (lf 53332287234073) (lf 101164466110476) (lf 53332287234073) (lf 53332287234073)) (node (lf 2007261) (lf 936849889374634032) (lf 2007261) (lf 2007261))) (node (node (lf 88520954929301) (lf 16644104312) (lf 88520954929301) (lf 88520954929301)) (node (lf 136351858475160) (lf 8486367065097252634678) (lf 136351858475160) (lf 136351858475160)) (node (lf 53332287299617) (lf 891809492369981488) (lf 53332287299617) (lf 53332287299617)) (lf 3424537)) (node (node (lf 14966579355) (lf 1053925882802536472) (lf 14966579355) (lf 14966579355)) (node (lf 13624729795) (lf 16643981384) (lf 13624729795) (lf 13624729795)) (node (lf 13208400242012121219110) (lf 828755799320117260) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3424585))) (node (node (node (lf 1368199) (lf 3506559) (lf 1368199) (lf 1368199)) (node (lf 11745468587) (lf 1053967664244621352) (lf 11745468587) (lf 11745468587)) (node (lf 6107586627) (lf 1103463281961631756) (lf 6107586627) (lf 6107586627)) (node (lf 2023669) (lf 8191210140623480274976) (lf 2023669) (lf 2023669))) (node (node (lf 14027071633) (lf 136348770959412) (lf 14027071633) (lf 14027071633)) (node (lf 11879686289) (lf 100060390408244) (lf 11879686289) (lf 11879686289)) (node (lf 121510733373595) (lf 999880490264281108) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153061708850118846) (lf 1071971072872398928) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 119307817394313) (lf 1026943867054456843) (lf 119307817394313) (lf 119307817394313)) (node (lf 69823216672799) (lf 8486484158687564480566) (lf 69823216672799) (lf 69823216672799)) (node (lf 123709890961569) (lf 891820487486259268) (lf 123709890961569) (lf 123709890961569)) (lf 3162407)) (node (node (lf 12953329817) (lf 8412724187497681911832) (lf 12953329817) (lf 12953329817)) (node (lf 15302434948) (lf 123159932829786) (lf 15302434948) (lf 15302434948)) (node (lf 16644882660) (lf 7674755338759085572108) (lf 16644882660) (lf 16644882660)) (lf 3359067)))) (node (node (node (node (lf 548875) (lf 3539301) (lf 548875) (lf 548875)) (node (lf 15235113123) (lf 1144008871808172072) (lf 15235113123) (lf 15235113123)) (node (lf 120410416439491) (lf 8412724223781565628506) (lf 120410416439491) (lf 120410416439491)) (node (lf 1071985919098699946) (lf 882806691967041556) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1206988890464952330) (lf 3489988619) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 97318390292621) (lf 100067101294636) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564352199) (lf 134702523744288) (lf 14564352199) (lf 14564352199)) (node (lf 17114800375) (lf 7969876235535350530084) (lf 17114800375) (lf 17114800375))) (node (node (lf 3556941829) (lf 1026926277485690944) (lf 3556941829) (lf 3556941829)) (node (lf 11437260579116744491030) (lf 15435874356) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 69825364451407) (lf 936833394015862810) (lf 69825364451407) (lf 69825364451407)) (lf 3293443)) (node (node (lf 10403094669) (lf 774702702281457688) (lf 10403094669) (lf 10403094669)) (node (lf 140200551833759) (lf 1116998268757803072) (lf 140200551833759) (lf 140200551833759)) (node (lf 7181459491) (lf 6124985642184786214924) (lf 7181459491) (lf 7181459491)) (lf 3309873))) (node (node (node (lf 1597579) (lf 3342703) (lf 1597579) (lf 1597579)) (node (lf 125355869642914) (lf 12885426216) (lf 125355869642914) (lf 125355869642914)) (node (lf 7449731147) (lf 9371972933313251541088) (lf 7449731147) (lf 7449731147)) (node (lf 16040943791) (lf 7969741119849947774998) (lf 16040943791) (lf 16040943791))) (node (node (lf 1302673) (lf 136347495235595) (lf 1302673) (lf 1302673)) (node (lf 4228243495) (lf 1008900880974020652) (lf 4228243495) (lf 4228243495)) (node (lf 1108007568621060246) (lf 1103512761998884906) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 17249018041) (lf 909828290939273254) (lf 17249018041) (lf 17249018041))) (node (node (lf 12282175639) (lf 14630469639) (lf 12282175639) (lf 12282175639)) (node (lf 7010591510958326464662) (lf 1053967664244621364) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967070879) (lf 765703205245239334) (lf 14967070879) (lf 14967070879)) (lf 3293455)) (node (node (lf 2080595991) (lf 8043600154838469885976) (lf 2080595991) (lf 2080595991)) (node (lf 1153027620231053472) (lf 9150593972437638709312) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1603336999258325028) (lf 828747003226963980) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3375425))) (node (node (node (lf 11074117765) (lf 3375485) (lf 11074117765) (lf 11074117765)) (node (lf 1035923583015338118) (lf 1008926169741606952) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 53331750412361) (lf 134701315588134) (lf 53331750412361) (lf 53331750412361)) (node (lf 140753461969072) (lf 7969732118148251156512) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 5435957261) (lf 105557411659787) (lf 5435957261) (lf 5435957261)) (node (lf 35737416605737) (lf 8634085127377715462188) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711884953) (lf 936825697434468364) (lf 16711884953) (lf 16711884953)) (node (lf 69826438225983) (lf 8191327243009885143088) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 101715631349911) (lf 17046790270) (lf 101715631349911) (lf 101715631349911)) (node (lf 12819259547) (lf 1008906378532159542) (lf 12819259547) (lf 12819259547)) (node (lf 12986944728738332016672) (lf 107764488667204) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3195163)) (node (node (lf 8191210140627843104918) (lf 123155503644696) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15235375299) (lf 1035947767908483144) (lf 15235375299) (lf 15235375299)) (node (lf 15504007335) (lf 8191120057635816423436) (lf 15504007335) (lf 15504007335)) (lf 3342667))) (node (node (node (lf 79174032212100) (lf 1105931) (lf 79174032212100) (lf 79174032212100)) (node (lf 15772000427) (lf 1117019159478976552) (lf 15772000427) (lf 15772000427)) (node (lf 14698569923) (lf 1103500665357533196) (lf 14698569923) (lf 14698569923)) (node (lf 2023651) (lf 7674593222366639472676) (lf 2023651) (lf 2023651))) (node (node (lf 1543675923) (lf 12214255623) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 1026920777309929524) (lf 3691421747) (lf 3691421747)) (node (lf 999920078253867162) (lf 747680010642702358) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 17249067257) (lf 7674737351848366751806) (lf 17249067257) (lf 17249067257))) (node (node (lf 7969714099905612644488) (lf 1144037459715145824) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11732696719070564040734) (lf 8412724203990356328502) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 141302345441441) (lf 999906878543347780) (lf 141302345441441) (lf 141302345441441)) (lf 3309863)) (node (node (lf 15101075617) (lf 8634103130781108699160) (lf 15101075617) (lf 15101075617)) (node (lf 12027628456416746422278) (lf 136354072559706) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 61030076801099) (lf 8191327223218675843084) (lf 61030076801099) (lf 61030076801099)) (lf 3490139)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457383) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894275619) (lf 119852807651368) (lf 55528894275619) (lf 55528894275619)) (node (lf 981897982089117834) (lf 9371954915616207143002) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1957999) (lf 7674737328758622568468) (lf 1957999) (lf 1957999))) (node (node (lf 774698310208405636) (lf 105557411561483) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 792728653582860428) (lf 8633895976193365557292) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14967054487) (lf 1103478676735262756) (lf 14967054487) (lf 14967054487)) (node (lf 2089207) (lf 8191246171619522560036) (lf 2089207) (lf 2089207))) (node (node (lf 83572884127876) (lf 1105992) (lf 83572884127876) (lf 83572884127876)) (node (lf 11437512784544503480342) (lf 1008926169741606964) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12913288357382577569822) (lf 882793497022201888) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3514795)) (node (node (lf 14832377997) (lf 8264916047727113371672) (lf 14832377997) (lf 14832377997)) (node (lf 175926223028272) (lf 126456722931776) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789603) (lf 7010429357724455305228) (lf 15369789603) (lf 15369789603)) (lf 3473717))) (node (node (node (lf 7158066364012550996100) (lf 3424627) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 30239321546787) (lf 1035933474257109032) (lf 30239321546787) (lf 30239321546787)) (node (lf 14027448523) (lf 9372063005305799114848) (lf 14027448523) (lf 14027448523)) (node (lf 17114718383) (lf 7969930271034297679894) (lf 17114718383) (lf 17114718383))) (node (node (lf 1433739) (lf 94561490010123) (lf 1433739) (lf 1433739)) (node (lf 11879702695) (lf 125355869110316) (lf 11879702695) (lf 11879702695)) (node (lf 1777753) (lf 134703463465030) (lf 1777753) (lf 1777753)) (node (lf 1007723) (lf 1071957877524906022) (lf 1007723) (lf 1007723))) (node (node (lf 1253401) (lf 15301640199) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651826838) (lf 1144040757645852724) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9371954918371161129118) (lf 891803994811842598) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3277077)) (node (node (lf 6375596055) (lf 8043645190834743672856) (lf 6375596055) (lf 6375596055)) (node (lf 5033730115) (lf 9371972915721065496640) (lf 5033730115) (lf 5033730115)) (node (lf 15369789605) (lf 6272631652368769122316) (lf 15369789605) (lf 15369789605)) (lf 3547567))) (node (node (node (lf 13221798021) (lf 3473789) (lf 13221798021) (lf 13221798021)) (node (lf 26940786663461) (lf 1117012562409111592) (lf 26940786663461) (lf 26940786663461)) (node (lf 1513262256791076880) (lf 134702926200894) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 974899) (lf 7231871362397781671968) (lf 974899) (lf 974899))) (node (node (lf 9731940489) (lf 1138740) (lf 9731940489) (lf 9731940489)) (node (lf 11215841098488869093392) (lf 8634103141776224976940) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52233044189267) (lf 747678911131074580) (lf 52233044189267) (lf 52233044189267)) (node (lf 14093884496544365527102) (lf 972881985465417790) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 119309428007063) (lf 1026940568519524359) (lf 119309428007063) (lf 119309428007063)) (node (lf 12752142490) (lf 123157516910646) (lf 12752142490) (lf 12752142490)) (node (lf 123710025212065) (lf 118759604944984) (lf 123710025212065) (lf 123710025212065)) (lf 3326235)) (node (node (lf 10625612834976808763408) (lf 136349643374616) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 6778593349) (lf 1035951066443415624) (lf 6778593349) (lf 6778593349)) (node (lf 16577781959) (lf 909828289194442764) (lf 16577781959) (lf 16577781959)) (lf 3260753))) (node (node (node (lf 106507) (lf 819738704125280280) (lf 106507) (lf 106507)) (node (lf 8633859947400709554314) (lf 1144050653250650152) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6241804309) (lf 134702523645972) (lf 6241804309) (lf 6241804309)) (node (lf 1859763) (lf 7231916400593078714404) (lf 1859763) (lf 1859763))) (node (node (lf 5570224147) (lf 1008906381149601846) (lf 5570224147) (lf 5570224147)) (node (lf 1499315) (lf 12885426228) (lf 1499315) (lf 1499315)) (node (lf 1810525) (lf 891795198718820374) (lf 1810525) (lf 1810525)) (node (lf 2105593) (lf 7969930297422576746566) (lf 2105593) (lf 2105593))) (node (node (lf 7969822190145161560200) (lf 1117018061242564708) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 17114341567) (lf 8486529194683838267446) (lf 17114341567) (lf 17114341567)) (node (lf 9445746397716005126304) (lf 972886380290703430) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3457321)) (node (node (lf 1335331) (lf 9371999915328597213208) (lf 1335331) (lf 1335331)) (node (lf 13893165251) (lf 128657893703776) (lf 13893165251) (lf 13893165251)) (node (lf 109412288176133265261609002) (lf 7231862348601457147924) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3342687)))) (node (node (node (node (lf 1335429) (lf 3441003) (lf 1335429) (lf 1335429)) (node (lf 55528088969221) (lf 136347495333928) (lf 55528088969221) (lf 55528088969221)) (node (lf 8634058124478159274122) (lf 9371972930014716657754) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826438291535) (lf 8191327227616722354196) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 385035) (lf 123154362794024) (lf 385035) (lf 385035)) (node (lf 1433647) (lf 8043645201829859950636) (lf 1433647) (lf 1433647)) (node (lf 14967005383) (lf 1103500666968145956) (lf 14967005383) (lf 14967005383)) (node (lf 2023607) (lf 8781650068370359042084) (lf 2023607) (lf 2023607))) (node (node (lf 10256632912558071889926) (lf 123151745351687) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105015777091751) (lf 1117012562409111604) (lf 105015777091751) (lf 105015777091751)) (node (lf 123710025195679) (lf 999887087334047776) (lf 123710025195679) (lf 123710025195679)) (lf 3195149)) (node (node (lf 120957017735308) (lf 9371720692151699734552) (lf 120957017735308) (lf 120957017735308)) (node (lf 175926222913568) (lf 8265123235300205346880) (lf 175926222913568) (lf 175926222913568)) (node (lf 15772442819) (lf 7674512144379207122956) (lf 15772442819) (lf 15772442819)) (lf 3408183))) (node (node (node (lf 4630618117) (lf 3408249) (lf 4630618117) (lf 4630618117)) (node (lf 56628540203047) (lf 123151745351720) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893198023) (lf 9372063007504822370404) (lf 13893198023) (lf 13893198023)) (node (lf 2105583) (lf 828759098794573850) (lf 2105583) (lf 2105583))) (node (node (lf 1695879) (lf 981879285827190828) (lf 1695879) (lf 1695879)) (node (lf 12819226795) (lf 139649520484396) (lf 12819226795) (lf 12819226795)) (node (lf 8120901705) (lf 134706147819630) (lf 8120901705) (lf 8120901705)) (node (lf 893021) (lf 936849888971980842) (lf 893021) (lf 893021))) (node (node (lf 48930482233365) (lf 15435874315) (lf 48930482233365) (lf 48930482233365)) (node (lf 136901614297241) (lf 105565330604086) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332690018385) (lf 891806193835098154) (lf 53332690018385) (lf 53332690018385)) (lf 3277079)) (node (node (lf 12819112095) (lf 10201137176) (lf 12819112095) (lf 12819112095)) (node (lf 13356277955) (lf 15033172040) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 7969732107153134878732) (lf 1892455) (lf 1892455)) (lf 3227975))) (node (node (node (lf 319495) (lf 3383707) (lf 319495) (lf 319495)) (node (lf 162730942472228) (lf 1053965465221333032) (lf 162730942472228) (lf 162730942472228)) (node (lf 123159329751184) (lf 134704134160464) (lf 123159329751184) (lf 123159329751184)) (node (lf 811091) (lf 882806692772347936) (lf 811091) (lf 811091))) (node (node (lf 10805715081) (lf 125353654517812) (lf 10805715081) (lf 10805715081)) (node (lf 11879702701) (lf 9150638997438796218412) (lf 11879702701) (lf 11879702701)) (node (lf 104576584825608357357895706) (lf 882786899952435220) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204310388927) (lf 972885284000301124) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 101715094446217) (lf 1117012562409111563) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564735) (lf 136351656640566) (lf 1564735) (lf 1564735)) (node (lf 141302345490641) (lf 891817188951375934) (lf 141302345490641) (lf 141302345490641)) (lf 3277089)) (node (node (lf 10805829785) (lf 8486484142194890063896) (lf 10805829785) (lf 10805829785)) (node (lf 15302435010) (lf 1117018059967332424) (lf 15302435010) (lf 15302435010)) (node (lf 1892581) (lf 1071957875780075532) (lf 1892581) (lf 1892581)) (lf 3424597))) (node (node (node (lf 1155211) (lf 1008889888475185176) (lf 1155211) (lf 1155211)) (node (lf 24741897609229) (lf 11543150636) (lf 24741897609229) (lf 24741897609229)) (node (lf 5973254165) (lf 1103472078725873686) (lf 5973254165) (lf 5973254165)) (node (lf 2007269) (lf 891813892295540772) (lf 2007269) (lf 2007269))) (node (node (lf 14161191059) (lf 105557948628999) (lf 14161191059) (lf 14161191059)) (node (lf 1466515) (lf 589876) (lf 1466515) (lf 1466515)) (node (lf 15101305051) (lf 1071939183813967894) (lf 15101305051) (lf 15101305051)) (lf 2105537)) (node (node (lf 1302683) (lf 1144042956669141003) (lf 1302683) (lf 1302683)) (node (lf 140200686117039) (lf 9150620988537844842550) (lf 140200686117039) (lf 140200686117039)) (node (lf 6913040483) (lf 999913475613114448) (lf 6913040483) (lf 6913040483)) (lf 3375405)) (node (node (lf 11208532131) (lf 864785690750451752) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964805) (lf 128658162139236) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407411962059) (lf 828753600833699860) (lf 131407411962059) (lf 131407411962059)) (lf 3490145))))) (node (node (node (node (node (lf 286727) (lf 3424613) (lf 286727) (lf 286727)) (node (lf 12013854883) (lf 1035922479140667432) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 136355146301546) (lf 1663051) (lf 1663051)) (node (lf 130857656139946) (lf 828755799856988180) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 9887652990688889487364) (lf 1116976278524854283) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11068532857727317475340) (lf 1053936877918650412) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1531274456344330260) (lf 1103475377529241626) (lf 1531274456344330260) (lf 1531274456344330260)) (node (lf 8523800679) (lf 8191210142822503530532) (lf 8523800679) (lf 8523800679))) (node (node (lf 1220629) (lf 981890281211904064) (lf 1220629) (lf 1220629)) (node (lf 169328347742228) (lf 14630469684) (lf 169328347742228) (lf 169328347742228)) (node (lf 69825498701915) (lf 882790198487318554) (lf 69825498701915) (lf 69825498701915)) (lf 3227907)) (node (node (lf 10805797013) (lf 981868287690604568) (lf 10805797013) (lf 10805797013)) (node (lf 17114325167) (lf 12885491776) (lf 17114325167) (lf 17114325167)) (node (lf 6913024067) (lf 5682263784414951669772) (lf 6913024067) (lf 6913024067)) (lf 3178801))) (node (node (node (lf 1597575) (lf 3260783) (lf 1597575) (lf 1597575)) (node (lf 125905692565667) (lf 1026920777309929512) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449747535) (lf 8486529217773582450784) (lf 7449747535) (lf 7449747535)) (node (lf 16040943847) (lf 7969732112650693017622) (lf 16040943847) (lf 16040943847))) (node (node (lf 81605370723245044590002182) (lf 126452897726504) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 9150449846254446313516) (lf 3154468903) (lf 3154468903)) (node (lf 16577519767) (lf 1103500667102363686) (lf 16577519767) (lf 16577519767)) (node (lf 25233924184) (lf 855785095410728998) (lf 25233924184) (lf 25233924184))) (node (node (lf 10268893331) (lf 136348502523976) (lf 10268893331) (lf 10268893331)) (node (lf 105015642841239) (lf 1117015860944044084) (lf 105015642841239) (lf 105015642841239)) (node (lf 140202833862815) (lf 891802895300214820) (lf 140202833862815) (lf 140202833862815)) (lf 3211535)) (node (node (lf 2214846487) (lf 1116976278525083672) (lf 2214846487) (lf 2214846487)) (node (lf 869299194036617376) (lf 8412724209487914467392) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 59930162274341) (lf 828744804203675660) (lf 59930162274341) (lf 59930162274341)) (lf 3277119))) (node (node (node (lf 11074084997) (lf 3539321) (lf 11074084997) (lf 11074084997)) (node (lf 127005875298467) (lf 15704342568) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040845519) (lf 134700510281754) (lf 16040845519) (lf 16040845519)) (node (lf 2105521) (lf 7231862355198526914592) (lf 2105521) (lf 2105521))) (node (node (lf 1187857) (lf 1116987273641295883) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 9150566939844758159404) (lf 1450033) (lf 1450033)) (node (lf 66526963769369) (lf 882782501905924108) (lf 66526963769369) (lf 66526963769369)) (node (lf 17181868252) (lf 972878686393663536) (lf 17181868252) (lf 17181868252))) (node (node (lf 84122774184073) (lf 16643981323) (lf 84122774184073) (lf 84122774184073)) (node (lf 1116998273120780440) (lf 8633941017687197483062) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 12986944728738600517712) (lf 936845488643768368) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3490073)) (node (node (lf 12819095703) (lf 1116976278525247512) (lf 12819095703) (lf 12819095703)) (node (lf 14161600707) (lf 17046683720) (lf 14161600707) (lf 14161600707)) (node (lf 13208400238163494748198) (lf 7453250294686092181516) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3490121))) (node (node (node (lf 1630343) (lf 3539327) (lf 1630343) (lf 1630343)) (node (lf 129204361732267) (lf 1117018059967332392) (lf 129204361732267) (lf 129204361732267)) (node (lf 1794259) (lf 1103466580496564236) (lf 1794259) (lf 1794259)) (node (lf 2007267) (lf 8781587015776552484896) (lf 2007267) (lf 2007267))) (node (node (lf 14027202705) (lf 139646432870411) (lf 14027202705) (lf 14027202705)) (node (lf 12953460881) (lf 12214255668) (lf 12953460881) (lf 12953460881)) (node (lf 122610245066955) (lf 1071938084302340116) (lf 122610245066955) (lf 122610245066955)) (node (lf 1153061708849987774) (lf 7305793463174249873470) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 119309428072601) (lf 1035951068658057312) (lf 119309428072601) (lf 119309428072601)) (node (lf 11732417495893667069982) (lf 8634058111277509328950) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123709890896033) (lf 909834885995774020) (lf 123709890896033) (lf 123709890896033)) (lf 3211559)) (node (node (lf 15100813465) (lf 8634085116382599184408) (lf 15100813465) (lf 15100813465)) (node (lf 1630279) (lf 125358956118106) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 7969903243938975268876) (lf 1925227) (lf 1925227)) (lf 3391835)))) (node (node (node (node (lf 286739) (lf 3359079) (lf 286739) (lf 286739)) (node (lf 8338730055520019054755) (lf 100059182432296) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129206509461699) (lf 8486511200076538052698) (lf 129206509461699) (lf 129206509461699)) (node (lf 7315742821) (lf 891813891221798932) (lf 7315742821) (lf 7315742821))) (node (node (lf 9731940485) (lf 9328558120) (lf 9731940485) (lf 9731940485)) (node (lf 95119232770189) (lf 8043600165833586163756) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564352151) (lf 1103500666699710496) (lf 14564352151) (lf 14564352151)) (node (lf 2040055) (lf 8781532974780047196196) (lf 2040055) (lf 2040055))) (node (node (lf 10182836929063844724740) (lf 1053947873035026443) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11437512784544503578662) (lf 15704342580) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825364451359) (lf 972862191034892314) (lf 69825364451359) (lf 69825364451359)) (lf 3318163)) (node (node (lf 14832328853) (lf 774702703623634968) (lf 14832328853) (lf 14832328853)) (node (lf 9371810785588483047582) (lf 119859653066816) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 106993846205060452603936802) (lf 6272559594774731063308) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3375413))) (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 125355399856260) (lf 981890277923356712) (lf 125355399856260) (lf 125355399856260)) (node (lf 6375989319) (lf 9150621011627589025888) (lf 6375989319) (lf 6375989319)) (node (lf 17114718439) (lf 882806692101259286) (lf 17114718439) (lf 17114718439))) (node (node (lf 1433745) (lf 136348770959400) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 1116987273641525292) (lf 7449468967) (lf 7449468967)) (node (lf 1108004269683425430) (lf 134702523875376) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 16711884985) (lf 936849888703545382) (lf 16711884985) (lf 16711884985))) (node (node (lf 12282159251) (lf 14630469643) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925158) (lf 1117018059967332404) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140202699612367) (lf 101166210940966) (lf 140202699612367) (lf 140202699612367)) (lf 3326223)) (node (node (lf 4228112411) (lf 8412535036313332006936) (lf 4228112411) (lf 4228112411)) (node (lf 1153027619828400288) (lf 8486529200181396406336) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 13134568224772871192612) (lf 7453178237092054122508) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3408193))) (node (node (node (lf 13221601413) (lf 3391869) (lf 13221601413) (lf 13221601413)) (node (lf 1035927981061849222) (lf 1026940568519524392) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 53331750363153) (lf 134701584023594) (lf 53331750363153) (lf 53331750363153)) (node (lf 1007735) (lf 8191093047033168429088) (lf 1007735) (lf 1007735))) (node (node (lf 3288604689) (lf 105562444922932) (lf 3288604689) (lf 3288604689)) (node (lf 35737416605713) (lf 9150593961442522431532) (lf 35737416605713) (lf 35737416605713)) (node (lf 136904298930329) (lf 675621317093015572) (lf 136904298930329) (lf 136904298930329)) (node (lf 14093884496544902529118) (lf 882809992917844030) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 119307817394327) (lf 1008926169741606919) (lf 119307817394327) (lf 119307817394327)) (node (lf 12819194011) (lf 1035927976699035702) (lf 12819194011) (lf 12819194011)) (node (lf 12986944727638820388896) (lf 108864000294982) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3244315)) (node (node (lf 1318945) (lf 125354526933016) (lf 1318945) (lf 1318945)) (node (lf 8338874188302428700867) (lf 1053962166686400584) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16577847527) (lf 828759097855049740) (lf 16577847527) (lf 16577847527)) (lf 3178833))) (node (node (node (lf 83572078723204) (lf 123154362793995) (lf 83572078723204) (lf 83572078723204)) (node (lf 11745452195) (lf 1144040757645852712) (lf 11745452195) (lf 11745452195)) (node (lf 14698569875) (lf 1103464382010146836) (lf 14698569875) (lf 14698569875)) (node (lf 2023635) (lf 8191102056431446442020) (lf 2023635) (lf 2023635))) (node (node (lf 1812111379) (lf 12214255627) (lf 1812111379) (lf 1812111379)) (node (lf 3557187603) (lf 1035927976698888244) (lf 3557187603) (lf 3557187603)) (node (lf 999920078253801626) (lf 101165137199126) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 2105599) (lf 7969885257028256448574) (lf 2105599) (lf 2105599))) (node (node (lf 7969822190145161576596) (lf 1035953267681312868) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12953575607) (lf 8634085132875273601078) (lf 12953575607) (lf 12953575607)) (node (lf 9445746397716005191888) (lf 1071964472581406788) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3326247)) (node (node (lf 123705863905425) (lf 9150611964845915668504) (lf 123705863905425) (lf 123705863905425)) (node (lf 98531217785703672605851654) (lf 139652607492186) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076604459) (lf 7674521155976508391444) (lf 61030076604459) (lf 61030076604459)) (lf 3162463)))) (node (node (node (node (lf 1106053) (lf 3539303) (lf 1106053) (lf 1106053)) (node (lf 29140078370853) (lf 123151745187880) (lf 29140078370853) (lf 29140078370853)) (node (lf 1053955576127045770) (lf 8486529214475047567450) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 69826438324327) (lf 7969903248337021779988) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 139275) (lf 9060286504) (lf 139275) (lf 139275)) (node (lf 96768634470540) (lf 9150404810258172526636) (lf 96768634470540) (lf 96768634470540)) (node (lf 16577667271) (lf 134702523777060) (lf 16577667271) (lf 16577667271)) (node (lf 17114783927) (lf 7969930278730879074340) (lf 17114783927) (lf 17114783927))) (node (node (lf 1237015) (lf 1138760) (lf 1237015) (lf 1237015)) (node (lf 105015777091763) (lf 1026940568519524404) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101321435) (lf 891800696276959264) (lf 15101321435) (lf 15101321435)) (lf 3547567)) (node (node (lf 14832279693) (lf 8412490000317058220056) (lf 14832279693) (lf 14832279693)) (node (lf 175926223028256) (lf 128655746220096) (lf 175926223028256) (lf 175926223028256)) (node (lf 15772475619) (lf 7231790286609372577804) (lf 15772475619) (lf 15772475619)) (lf 3506485))) (node (node (node (lf 1089541) (lf 3506547) (lf 1089541) (lf 1089541)) (node (lf 30239724216359) (lf 1053947873035026472) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027448519) (lf 9150621013826612281444) (lf 14027448519) (lf 14027448519)) (node (lf 140203773485263) (lf 7453205266386399789082) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1695883) (lf 819749699241558060) (lf 1695883) (lf 1695883)) (node (lf 12819243183) (lf 126455380754476) (lf 12819243183) (lf 12819243183)) (node (lf 6510288969) (lf 134704134553680) (lf 6510288969) (lf 6510288969)) (node (lf 1007707) (lf 8781623047872106397734) (lf 1007707) (lf 1007707))) (node (node (lf 18143619768341) (lf 15301927012) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653868811560468630) (lf 1117021358502264884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 936839991085629478) (lf 1843297) (lf 1843297)) (lf 3162391)) (node (node (lf 6375858207) (lf 8265006119719660945432) (lf 6375858207) (lf 6375858207)) (node (lf 5570601027) (lf 8634112159970596012096) (lf 5570601027) (lf 5570601027)) (node (lf 125909316706469) (lf 828752500785184780) (lf 125909316706469) (lf 125909316706469)) (lf 3178821))) (node (node (node (lf 7231862348606289805445) (lf 3506557) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1333091880732508196) (lf 1144034160575987752) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 12396644407632502259728) (lf 134703328854084) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1007715) (lf 7969741125347505913888) (lf 1007715) (lf 1007715))) (node (node (lf 10805715085) (lf 119856096297012) (lf 10805715085) (lf 10805715085)) (node (lf 11215908654132681342992) (lf 9150611975841031946284) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232909840411) (lf 792714907404861460) (lf 52232909840411) (lf 52232909840411)) (node (lf 141304358953151) (lf 999903583229689918) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 88520954912905) (lf 1026940568519524363) (lf 88520954912905) (lf 88520954912905)) (node (lf 12752076954) (lf 125356540198966) (lf 12752076954) (lf 12752076954)) (node (lf 123710025179345) (lf 122058139828318) (lf 123710025179345) (lf 123710025179345)) (lf 3178785)) (node (node (lf 10625756950164884619280) (lf 139648178307096) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 55530236715013) (lf 1053965465221333064) (lf 55530236715013) (lf 55530236715013)) (node (lf 15503777959) (lf 936849886958714892) (lf 15503777959) (lf 15503777959)) (lf 3342673))) (node (node (node (lf 221195) (lf 83571943997464) (lf 221195) (lf 221195)) (node (lf 1417261) (lf 819749693805723692) (lf 1417261) (lf 1417261)) (node (lf 5570600981) (lf 1103496267847827476) (lf 5570600981) (lf 5570600981)) (node (lf 1728691) (lf 7674638258362913259556) (lf 1728691) (lf 1728691))) (node (node (lf 10134659219) (lf 1026920779659116598) (lf 10134659219) (lf 10134659219)) (node (lf 12282388643) (lf 981890277923356724) (lf 12282388643) (lf 12282388643)) (node (lf 6510321755) (lf 936831194992607254) (lf 6510321755) (lf 6510321755)) (node (lf 17249018081) (lf 8191291228506517274698) (lf 17249018081) (lf 17249018081))) (node (node (lf 1269787) (lf 1144039658134208519) (lf 1269787) (lf 1269787)) (node (lf 106115691372719) (lf 8634103147273783115830) (lf 106115691372719) (lf 106115691372719)) (node (lf 9445746397715736690848) (lf 999907978054975558) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3522857)) (node (node (lf 2617548835) (lf 9372062965723380514840) (lf 2617548835) (lf 2617548835)) (node (lf 15503843527) (lf 136354475212896) (lf 15503843527) (lf 15503843527)) (node (lf 109412288176133265261412394) (lf 7305649324896429572116) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3375457)))) (node (node (node (node (lf 1597573) (lf 3457387) (lf 1597573) (lf 1597573)) (node (lf 29140078338053) (lf 139646432870440) (lf 29140078338053) (lf 29140078338053)) (node (lf 1695823) (lf 9150621008329054142554) (lf 1695823) (lf 1695823)) (node (lf 69826438291503) (lf 828752501456273430) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 647179) (lf 123151745089547) (lf 647179) (lf 647179)) (node (lf 3288719403) (lf 8265006130714777223212) (lf 3288719403) (lf 3288719403)) (node (lf 14967005335) (lf 1103512761596231716) (lf 14967005335) (lf 14967005335)) (node (lf 2039929) (lf 828755801064947750) (lf 2039929) (lf 2039929))) (node (node (lf 10256632915856673923078) (lf 123154362794056) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 105015777091735) (lf 1144034160575987764) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101321423) (lf 1071944681372106784) (lf 15101321423) (lf 15101321423)) (lf 3244301)) (node (node (lf 120956615032972) (lf 83567715975192) (lf 120956615032972) (lf 120956615032972)) (node (lf 106115691389105) (lf 8412697187890150195264) (lf 106115691389105) (lf 106115691389105)) (node (lf 15772442787) (lf 7969660049559096819724) (lf 15772442787) (lf 15772442787)) (lf 3424567))) (node (node (node (lf 2483200005) (lf 3424633) (lf 2483200005) (lf 2483200005)) (node (lf 88858040197222780681601030) (lf 136347495497768) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14966972619) (lf 9372063010803357253738) (lf 14966972619) (lf 14966972619)) (node (lf 1958097) (lf 7453277323980437848090) (lf 1958097) (lf 1958097))) (node (node (lf 1433759) (lf 1008900880973791243) (lf 1433759) (lf 1433759)) (node (lf 16040452267) (lf 8265123224305089069100) (lf 16040452267) (lf 16040452267)) (node (lf 5973286937) (lf 1103500668712976446) (lf 5973286937) (lf 5973286937)) (node (lf 208915397443676) (lf 999900283755282474) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 10330573015638421454868) (lf 15704342535) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 136902151184537) (lf 8043645207327418089526) (lf 136902151184537) (lf 136902151184537)) (node (lf 53332690018337) (lf 936842190108885034) (lf 53332690018337) (lf 53332690018337)) (lf 3293463)) (node (node (lf 14966595743) (lf 1008889885857742872) (lf 14966595743) (lf 14966595743)) (node (lf 13624713411) (lf 15301640264) (lf 13624713411) (lf 13624713411)) (node (lf 61029808365607) (lf 828753600296828940) (lf 61029808365607) (lf 61029808365607)) (lf 3260743))) (node (node (node (lf 581639) (lf 3408255) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 1117015860944044072) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 134704671031384) (lf 1728595) (lf 1728595)) (node (lf 811059) (lf 936849888300892192) (lf 811059) (lf 811059))) (node (node (lf 11879456905) (lf 126452897726516) (lf 11879456905) (lf 11879456905)) (node (lf 12953460911) (lf 9371999926323713490988) (lf 12953460911) (lf 12953460911)) (node (lf 104576584816600607743361050) (lf 891794099207192596) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 140204310257855) (lf 936857586492899398) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 119307280490633) (lf 1117012563684425818) (lf 119307280490633) (lf 119307280490633)) (node (lf 69823350956087) (lf 139650191573046) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025113761) (lf 936853185225162814) (lf 123710025113761) (lf 123710025113761)) (lf 3178789)) (node (node (lf 12953329823) (lf 8634058094784834912280) (lf 12953329823) (lf 12953329823)) (node (lf 13222035588) (lf 1144039658134208584) (lf 13222035588) (lf 13222035588)) (node (lf 16711999717) (lf 7453340366678639755276) (lf 16711999717) (lf 16711999717)) (lf 3473749))) (node (node (node (lf 1269899) (lf 1008889885857349643) (lf 1269899) (lf 1269899)) (node (lf 26941055082509) (lf 981879282806980652) (lf 26941055082509) (lf 26941055082509)) (node (lf 6241689621) (lf 134702523662358) (lf 6241689621) (lf 6241689621)) (node (lf 2023543) (lf 936849888569327652) (lf 2023543) (lf 2023543))) (node (node (lf 10403111059) (lf 105562176553024) (lf 10403111059) (lf 10403111059)) (node (lf 29140480991253) (lf 119852807815220) (lf 29140480991253) (lf 29140480991253)) (node (lf 1810651) (lf 738675010411200538) (lf 1810651) (lf 1810651)) (lf 17248821441)) (node (node (lf 14698143899) (lf 1144050653250650123) (lf 14698143899) (lf 14698143899)) (node (lf 140200686117023) (lf 9371981917422762115126) (lf 140200686117023) (lf 140200686117023)) (node (lf 7181475939) (lf 1071971069651173456) (lf 7181475939) (lf 7181475939)) (lf 3391789)) (node (node (lf 11476967587) (lf 94562832187432) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852103) (lf 136354743648356) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407411962027) (lf 7231871355800711905300) (lf 131407411962027) (lf 131407411962027)) (lf 3514795))))) (node (node (node (node (node (lf 155659) (lf 3457381) (lf 155659) (lf 155659)) (node (lf 15235080355) (lf 1053936877918584872) (lf 15235080355) (lf 15235080355)) (node (lf 12175256455500754599946) (lf 139653681234026) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 130857655943338) (lf 7674638249566820237332) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1206973497100812292) (lf 94560953106443) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11068532859376786243596) (lf 1116987273641361452) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1531274456746983444) (lf 1103492969715548186) (lf 1531274456746983444) (lf 1531274456746983444)) (node (lf 8523800631) (lf 7305793448880598712356) (lf 8523800631) (lf 8523800631))) (node (node (lf 3556941843) (lf 1008911876090232843) (lf 3556941843) (lf 3556941843)) (node (lf 1499191) (lf 15033172020) (lf 1499191) (lf 1499191)) (node (lf 69825498701903) (lf 891797397742075930) (lf 69825498701903) (lf 69825498701903)) (lf 3252619)) (node (node (lf 10805797005) (lf 1026904284635398168) (lf 10805797005) (lf 10805797005)) (node (lf 17114325151) (lf 981890277923422272) (lf 17114325151) (lf 17114325151)) (node (lf 6913024035) (lf 5903624713299868942348) (lf 6913024035) (lf 6913024035)) (lf 3211569))) (node (node (node (lf 1204363) (lf 3285391) (lf 1204363) (lf 1204363)) (node (lf 125905692565637) (lf 1035927976698888232) (lf 125905692565637) (lf 125905692565637)) (node (lf 5302214727) (lf 8634103170363527299168) (lf 5302214727) (lf 5302214727)) (node (lf 17114718443) (lf 828753600967917590) (lf 17114718443) (lf 17114718443))) (node (node (lf 1187979) (lf 126453166161960) (lf 1187979) (lf 1187979)) (node (lf 4228243499) (lf 9371810775139363586092) (lf 4228243499) (lf 4228243499)) (node (lf 1108007568621060294) (lf 134702523826218) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 16712130777) (lf 882806693175001126) (lf 16712130777) (lf 16712130777))) (node (node (lf 100615985504407) (lf 139647037456456) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015642742935) (lf 1144037459110920244) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967070927) (lf 936838891574001700) (lf 14967070927) (lf 14967070927)) (lf 3244303)) (node (node (lf 4228128799) (lf 819738699897421848) (lf 4228128799) (lf 4228128799)) (node (lf 1153027620231119024) (lf 8486511185782886891584) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1603340847750594628) (lf 7453160222693544607756) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3309887))) (node (node (node (lf 13221568645) (lf 3187075) (lf 13221568645) (lf 13221568645)) (node (lf 127005875364007) (lf 16643981352) (lf 127005875364007) (lf 127005875364007)) (node (lf 8781650092566125297862) (lf 134700912934944) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1712305) (lf 7305649331493499338784) (lf 1712305) (lf 1712305))) (node (node (lf 2214731789) (lf 1116987274916986924) (lf 2214731789) (lf 2214731789)) (node (lf 35737416622125) (lf 9371927868729675431980) (lf 35737416622125) (lf 35737416622125)) (node (lf 16711950553) (lf 891789701160681484) (lf 16711950553) (lf 16711950553)) (node (lf 2089087) (lf 999900284157935664) (lf 2089087) (lf 2089087))) (node (node (lf 101715094462613) (lf 16644137080) (lf 101715094462613) (lf 101715094462613)) (node (lf 136352328261784) (lf 12214403126) (lf 136352328261784) (lf 136352328261784)) (node (lf 12986944728738600517664) (lf 972874285662797872) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3522841)) (node (node (lf 14966579351) (lf 1143997876692123672) (lf 14966579351) (lf 14966579351)) (node (lf 15235342531) (lf 1008926169741606984) (lf 15235342531) (lf 15235342531)) (node (lf 16040911075) (lf 7674611223571009454092) (lf 16040911075) (lf 16040911075)) (lf 3162443))) (node (node (node (lf 684626317392527492) (lf 9060024331) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11611234467) (lf 1144039658134208552) (lf 11611234467) (lf 11611234467)) (node (lf 1728707) (lf 134702523580428) (lf 1728707) (lf 1728707)) (node (lf 2007251) (lf 828753601907441700) (lf 2007251) (lf 2007251))) (node (node (lf 7674638256168252833928) (lf 864791188308672523) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 864788446912544912) (lf 981884780365135924) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610245001371) (lf 720658412878430230) (lf 122610245001371) (lf 122610245001371)) (node (lf 1153061708313116862) (lf 7674728344649111994430) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 119309428007049) (lf 1117015861950873696) (lf 119309428007049) (lf 119309428007049)) (node (lf 11732696719620923834398) (lf 9150566945342316298294) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 141302345441489) (lf 936856483760046148) (lf 141302345441489) (lf 141302345441489)) (lf 3227943)) (node (node (lf 12953329809) (lf 9150593950447406153752) (lf 12953329809) (lf 12953329809)) (node (lf 56629748359235) (lf 126458467762266) (lf 56629748359235) (lf 56629748359235)) (node (lf 61030211084363) (lf 8191264172823892541452) (lf 61030211084363) (lf 61030211084363)) (lf 3440987)))) (node (node (node (node (lf 548883) (lf 3408231) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 105557411659816) (lf 1351717) (lf 1351717)) (node (lf 129207314800843) (lf 8634085152666482901082) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742765) (lf 936849887495585812) (lf 7315742765) (lf 7315742765))) (node (node (lf 11611021453) (lf 100064618266664) (lf 11611021453) (lf 11611021453)) (node (lf 97318390243469) (lf 8264961094718503436332) (lf 97318390243469) (lf 97318390243469)) (node (lf 14967054535) (lf 1103473179177041956) (lf 14967054535) (lf 14967054535)) (node (lf 16712130743) (lf 7674737337554715590692) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268876947) (lf 1144019866924613643) (lf 10268876947) (lf 10268876947)) (node (lf 11437512784544503578646) (lf 16643981364) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12913153249393756454942) (lf 999883788799164442) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3416479)) (node (node (lf 14832328845) (lf 94568200896536) (lf 14832328845) (lf 14832328845)) (node (lf 1581121) (lf 123158187999296) (lf 1581121) (lf 1581121)) (node (lf 15772459235) (lf 6493920523659648335884) (lf 15772459235) (lf 15772459235)) (lf 3391797))) (node (node (node (lf 1597587) (lf 3359091) (lf 1597587) (lf 1597587)) (node (lf 125355869642884) (lf 1008911876090232872) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449731143) (lf 9150639026026098540640) (lf 7449731143) (lf 7449731143)) (node (lf 16040911055) (lf 891813891356016662) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695889) (lf 139646432772107) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 119858310889516) (lf 7449600047) (lf 7449600047)) (node (lf 1108007568620961942) (lf 134702926594110) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 9445854497302812229816) (lf 972878685722574886) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12282224791) (lf 15033171975) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651925142) (lf 1144039658134208564) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17114587343) (lf 855775197792813094) (lf 17114587343) (lf 17114587343)) (lf 3195157)) (node (node (lf 6375596059) (lf 8633895965198249279512) (lf 6375596059) (lf 6375596059)) (node (lf 1597507) (lf 8634103152771341254720) (lf 1597507) (lf 1597507)) (node (lf 1603340847750348836) (lf 6272613637970259607564) (lf 1603340847750348836) (lf 1603340847750348836)) (lf 3440961))) (node (node (node (lf 11074183301) (lf 3416479) (lf 11074183301) (lf 11074183301)) (node (lf 1035927981531652230) (lf 1035947767908483112) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12396644407632502259728) (lf 134701986676784) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 974947) (lf 8781388857392947822624) (lf 974947) (lf 974947))) (node (node (lf 5436088337) (lf 9060286516) (lf 5436088337) (lf 5436088337)) (node (lf 35737416572945) (lf 9371954890327439704108) (lf 35737416572945) (lf 35737416572945)) (node (lf 136354476007576) (lf 693635715602530324) (lf 136354476007576) (lf 136354476007576)) (node (lf 14093884496544902529086) (lf 891817192172601406) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 101715094462601) (lf 1008926172358901850) (lf 101715094462601) (lf 101715094462601)) (node (lf 12013887643) (lf 1116992771199664182) (lf 12013887643) (lf 12013887643)) (node (lf 123710025212121) (lf 111063023550538) (lf 123710025212121) (lf 123710025212121)) (lf 3277083)) (node (node (lf 53330676293657) (lf 126454038577176) (lf 53330676293657) (lf 53330676293657)) (node (lf 1613893) (lf 1117012562409111624) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 7453277316283856453644) (lf 16040911047) (lf 16040911047)) (lf 3211601))) (node (node (node (lf 83572548509830) (lf 126452897726475) (lf 83572548509830) (lf 83572548509830)) (node (lf 15772016811) (lf 1117021358502264872) (lf 15772016811) (lf 15772016811)) (node (lf 5973368853) (lf 1103469879568367636) (lf 5973368853) (lf 5973368853)) (node (lf 2023603) (lf 828755800930730020) (lf 2023603) (lf 2023603))) (node (node (lf 5570207763) (lf 12214951990) (lf 5570207763) (lf 5570207763)) (node (lf 3691405347) (lf 1053942375476805684) (lf 3691405347) (lf 3691405347)) (node (lf 990912328639266970) (lf 855766401699790870) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 17249067233) (lf 7969930293024530235454) (lf 17249067233) (lf 17249067233))) (node (node (lf 7969822186296669536392) (lf 1053967664244621323) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953575599) (lf 9150593966940080570422) (lf 12953575599) (lf 12953575599)) (node (lf 8302034753247350751392) (lf 909835985507401798) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3408169)) (node (node (lf 123708011454617) (lf 9371972893730832941080) (lf 123708011454617) (lf 123708011454617)) (node (lf 12027736546106405347334) (lf 125359358771296) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 58830516477995) (lf 7674566191972782178324) (lf 58830516477995) (lf 58830516477995)) (lf 3277151)))) (node (node (node (node (lf 1138821) (lf 3359083) (lf 1138821) (lf 1138821)) (node (lf 55528357437477) (lf 126450682724392) (lf 55528357437477) (lf 55528357437477)) (node (lf 1053962173398212746) (lf 8634103167064992415834) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 61030076833839) (lf 7969930269934786052116) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 139271) (lf 4832165899) (lf 139271) (lf 139271)) (node (lf 95119165653132) (lf 9371765739143089799212) (lf 95119165653132) (lf 95119165653132)) (node (lf 14564253847) (lf 1103486373316771876) (lf 14564253847) (lf 14564253847)) (node (lf 2023655) (lf 8781587017975575740452) (lf 2023655) (lf 2023655))) (node (node (lf 84022336846697872777953286) (lf 119855827861576) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107957927) (lf 1035947767908483124) (lf 101717107957927) (lf 101717107957927)) (node (lf 123710025195727) (lf 936836692550746144) (lf 123710025195727) (lf 123710025195727)) (lf 3383707)) (node (node (lf 87971266199692) (lf 8633850929201975492632) (lf 87971266199692) (lf 87971266199692)) (node (lf 1441187619047604256) (lf 136352327729216) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504007363) (lf 7305577262904345001996) (lf 15504007363) (lf 15504007363)) (lf 3522869))) (node (node (node (lf 1409392645) (lf 3252619) (lf 1409392645) (lf 1409392645)) (node (lf 56628540153895) (lf 589864) (lf 56628540153895) (lf 56628540153895)) (node (lf 14966989007) (lf 9150639028225121796196) (lf 14966989007) (lf 14966989007)) (node (lf 140203773485231) (lf 828753601236353050) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1302663) (lf 864785690750451723) (lf 1302663) (lf 1302663)) (node (lf 16040468655) (lf 128654404042796) (lf 16040468655) (lf 16040468655)) (node (lf 8120967257) (lf 134704671424600) (lf 8120967257) (lf 8120967257)) (node (lf 1007725) (lf 828759099868315690) (lf 1007725) (lf 1007725))) (node (node (lf 48929945346069) (lf 15301640203) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115288719513) (lf 1144042956669141044) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332690051161) (lf 972868788104658982) (lf 53332690051161) (lf 53332690051161)) (lf 3211543)) (node (node (lf 10805829787) (lf 8412580072309605793816) (lf 10805829787) (lf 10805829787)) (node (lf 5033746499) (lf 9150639008433912496192) (lf 5033746499) (lf 5033746499)) (node (lf 15369543845) (lf 7231862344203410636812) (lf 15369543845) (lf 15369543845)) (lf 3162439))) (node (node (node (lf 1105927) (lf 3539325) (lf 1105927) (lf 1105927)) (node (lf 162730472685604) (lf 1026943867054456872) (lf 162730472685604) (lf 162730472685604)) (node (lf 15101206735) (lf 134703463071814) (lf 15101206735) (lf 15101206735)) (node (lf 1007699) (lf 828755800662294560) (lf 1007699) (lf 1007699))) (node (node (lf 11879456909) (lf 123154362794036) (lf 11879456909) (lf 11879456909)) (node (lf 11215908654132681310224) (lf 9371972904725949218860) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 104576584825608357357961290) (lf 101165002981396) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141304358887615) (lf 891820490707484740) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 101715631349909) (lf 1053962166686400523) (lf 101715631349909) (lf 101715631349909)) (node (lf 11946770586) (lf 126456051843126) (lf 11946770586) (lf 11946770586)) (node (lf 141302345490649) (lf 130854232850542) (lf 141302345490649) (lf 141302345490649)) (lf 3211553)) (node (node (lf 10625756967207516225552) (lf 8265123213309972791320) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 6778560517) (lf 1117015860944044104) (lf 6778560517) (lf 6778560517)) (node (lf 131407143297191) (lf 972878683977744396) (lf 131407143297191) (lf 131407143297191)) (lf 3375445))) (node (node (node (lf 352267) (lf 10201653272) (lf 352267) (lf 352267)) (node (lf 26941055131685) (lf 864785690750517292) (lf 26941055131685) (lf 26941055131685)) (node (lf 6241853509) (lf 1103500665894404116) (lf 6241853509) (lf 6241853509)) (node (lf 1108019663920054450) (lf 855785095276511268) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10403094675) (lf 1026920777309929483) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 1026926274868150324) (lf 12282388627) (lf 12282388627)) (node (lf 761947) (lf 972859992011636758) (lf 761947) (lf 761947)) (node (lf 17249018049) (lf 8781623070961850581072) (lf 17249018049) (lf 17249018049))) (node (node (lf 1270031589404983306) (lf 1144039658134208523) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 106115691372703) (lf 9150611981338590085174) (lf 106115691372703) (lf 106115691372703)) (node (lf 9445746396616225063072) (lf 1071965572093034566) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3162411)) (node (node (lf 2885984291) (lf 94561490010152) (lf 2885984291) (lf 2885984291)) (node (lf 1035941177349128326) (lf 139653010145376) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 109412288167125515646877738) (lf 7674584206371291693076) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3408225)))) (node (node (node (node (lf 1138823) (lf 3506539) (lf 1138823) (lf 1138823)) (node (lf 55528894341157) (lf 12214255656) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436465227) (lf 9150639022727563657306) (lf 5436465227) (lf 5436465227)) (node (lf 13503516619794991923246) (lf 7231862349700968775702) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 385055) (lf 125351036780551) (lf 385055) (lf 385055)) (node (lf 3288719399) (lf 8412580083304722071596) (lf 3288719399) (lf 3288719399)) (node (lf 14161600663) (lf 1103478676869480486) (lf 14161600663) (lf 14161600663)) (node (lf 206716307161176) (lf 828759099599880230) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10256632915856606773254) (lf 125353386082376) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135802505339063) (lf 1026943867054456884) (lf 135802505339063) (lf 135802505339063)) (node (lf 17114603743) (lf 747687707224096804) (lf 17114603743) (lf 17114603743)) (lf 3260685)) (node (node (lf 120957017686156) (lf 10200973336) (lf 120957017686156) (lf 120957017686156)) (node (lf 106115691389089) (lf 8486484164185122619456) (lf 106115691389089) (lf 106115691389089)) (node (lf 8634112179769926238370) (lf 8191020978444014092300) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3473719))) (node (node (node (lf 4630683653) (lf 3449251) (lf 4630683653) (lf 4630683653)) (node (lf 88859811084653856798556166) (lf 14630469672) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040714443) (lf 134699570757644) (lf 16040714443) (lf 16040714443)) (node (lf 1958065) (lf 909828290133966874) (lf 1958065) (lf 1958065))) (node (node (lf 1695903) (lf 1026915279751708679) (lf 1695903) (lf 1695903)) (node (lf 12819226791) (lf 8412697176895033917484) (lf 12819226791) (lf 12819226791)) (node (lf 8120901657) (lf 666609719791747084) (lf 8120901657) (lf 8120901657)) (node (lf 2105589) (lf 855785096081817648) (lf 2105589) (lf 2105589))) (node (node (lf 1261056276323049494) (lf 15704342539) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 105565532897432) (lf 8265006136212335362102) (lf 105565532897432) (lf 105565532897432)) (node (lf 53332689952801) (lf 101166882029616) (lf 53332689952801) (lf 53332689952801)) (lf 3326231)) (node (node (lf 10671579287) (lf 1026904284635660312) (lf 10671579287) (lf 10671579287)) (node (lf 14161584323) (lf 15435874376) (lf 14161584323) (lf 14161584323)) (node (lf 61029808136231) (lf 7453232280287582666764) (lf 61029808136231) (lf 61029808136231)) (lf 3293511))) (node (node (node (lf 1122439) (lf 3441023) (lf 1122439) (lf 1122439)) (node (lf 10994466657705893576714) (lf 1144037459110920232) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 745555) (lf 134705073684574) (lf 745555) (lf 745555)) (node (lf 679987) (lf 972878685319921696) (lf 679987) (lf 679987))) (node (node (lf 14026940553) (lf 128652189450292) (lf 14026940553) (lf 14026940553)) (node (lf 106114751766673) (lf 9372062976718496792620) (lf 106114751766673) (lf 106114751766673)) (node (lf 104576584825607806998102042) (lf 936830095480979476) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 140203773386943) (lf 972891881070067792) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 119309428007061) (lf 1144034160575987723) (lf 119309428007061) (lf 119309428007061)) (node (lf 69823350956079) (lf 8265123229802647207990) (lf 69823350956079) (lf 69823350956079)) (node (lf 141302345490593) (lf 972881982244192318) (lf 141302345490593) (lf 141302345490593)) (lf 3227941)) (node (node (lf 15100813471) (lf 9150566928849641881624) (lf 15100813471) (lf 15100813471)) (node (lf 125357547602052) (lf 1144040757645852744) (lf 125357547602052) (lf 125357547602052)) (node (lf 2040039) (lf 7453367388276404027404) (lf 2040039) (lf 2040039)) (lf 3490133))) (node (node (node (lf 1400971) (lf 1026904284635267079) (lf 1400971) (lf 1400971)) (node (lf 59926672416805) (lf 1008900880973856812) (lf 59926672416805) (lf 59926672416805)) (node (lf 1531274456747098180) (lf 1103496267982045206) (lf 1531274456747098180) (lf 1531274456747098180)) (node (lf 8523817079) (lf 972878685588357156) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013723795) (lf 12885426187) (lf 12013723795) (lf 12013723795)) (node (lf 169328347856932) (lf 123151745351732) (lf 169328347856932) (lf 169328347856932)) (node (lf 1843421) (lf 747682209665957914) (lf 1843421) (lf 1843421)) (lf 3162371)) (node (node (lf 1269907) (lf 774702701744554008) (lf 1269907) (lf 1269907)) (node (lf 12819292335) (lf 9150639002936354357302) (lf 12819292335) (lf 12819292335)) (node (lf 6778806339) (lf 999917873659625560) (lf 6778806339) (lf 6778806339)) (lf 3440941)) (node (node (lf 12013838499) (lf 11543085096) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852101) (lf 139653278580836) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407411765419) (lf 7674593213570546450452) (lf 131407411765419) (lf 131407411765419)) (lf 3228003))))))
set_option maxRecDepth 524288 in
private def p31203 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c960228f24a093037c7de5047808e3ca2128c06304a1411603081b9029604c2817c075205d410e2cd8032a0831e4c3c0c82d0f0140fe31d86c49fff06b402d83091ffd3fc62998fcd88ca13ba7d1c6270dda1b9a3d3c7f10f4d1f2e3d487ca9e8f01147a340678086019a3a4c8470e911dae0098ff10ed51c8e02c8fa28e03033403c8fcd0a861c04391503d81d604d408b503b84323c2a81cc0630ba2092a81bc1b901851ca60918102814b029439488270fde143a81ac2bd0c7140ce21b864aa0631ca40524fcd883e3f32795c0451e5540be0768176a05b008c00d806aa0570394814c437018502267e1808880cf05140334733904e1cca80cc0a520321c8a120c2410149409e0729022a04b1ee43e4c8490f91408e03f82b10185105e0408416a0430b8c061441b8102106a80fc0630566030a80ec1ad00ea4072796c5351e59407607883090e0d406e0478298a033211c3e684508e5b1cb405250178a7e3c8280ac723014908be117823e9063213c4188660a0270e4416b4fb58a7e1152120cfb504813e7636583688f4b209c3d241d9814a3e740ec50118e721d327d6c013014a3eb4381500f845608b4806c1fd0529402e07a8fd28f831ea43e04fc39f860292804c04b051a401e0fe82288e4b1c940524f21814a11547908722a00b035c173500385c20a527d9c1fb1f6540060ab83469fff03c408b425f80ee097a3b9c77310813ff6165839a9ff71ce43ac4ff98d5a0d1a7fbc7d50f521c827fac83d0f5d3fce025819c9fe31fc43854fef856609227f6c6a11fd71af441d884f10993e8e0e98fa30eb11dce416877304a93fa63c98fe7905a1dca7f2c041033d3f8e0f183a89fc3117c25f84f71f151c4e38987de9fbf19fc3504fdd90ba1f9642787e49fb71404255483d907e20f2395c72b01491f6642787d89fb304d4180470f8e1e1af242cc85b10b23e127ebc43901853f5622285329fa701840e2831d02611de613080a51f5a1de23bbc8470eed3f263418fc89fa301147a24fcf80be037c0374767906e1d9a036c05f008601b208cc05902311c1e02c87069f9b03440524fcb81c615a40f84fc985fe3eee7c186a08e371c6c7dd82d280d3010c0344f0d90921c6a3c2c78505a51c5e33086bd1e1a20ba368c7170da13f1e42487789f6b3ed43b34fc5834602940438fc38e46211c38c4fc18082010c0ce47278e4e02923ddc8370f753efe3b587f10f7d3ef60228f229f7721243c34fb9810210cc0614fb79f6e02923c5c78b01491ce641b87389f6f1ce47dac8370e4d1e2e39485d3022d1c1e05287270e0e1ce408f42d5814a1cac16a870d8e1a1e2a39ac8470e693e9e02c8fa69f670afc031831b04911d3e413874e9f6306ac08b4faf80be019a3a5c8490e951ede42387b69f5b212439247018e023eae3aa81d49f3b3e743aa4fa981560b9a7d3c0f11f4b02943938fa38e0e1ce408c473b8e76209c3b4472f90921cba79bc0811e6d3e86386876a9f3f217440cc84f103108be3b580a50e1a1caa115c22b003608ba168c2d10f0b02943c28f9d908e1c8a7cdc67f1f021b3a7ccc5050a893e5e00e8f95806208a27c9c0471e353e4634286cf0e2f216438b884b90961af27c7c3e509593c0e33f8f029f1b1bb431686e28f431a6c19b812b05ea0cba38ac7150f41081e10282070ced3e2e24086a38fbe1a8c389c71310853e0642c87171f013e2609583309f0f1a0434f4f858cfe3dca7c1c83b0f1f213c3c74711907a1c443d783929f0320e434f4f75858a0e4a2a4c6bd0a923dd44264f7f8d1e19e437b83390d5d3df634386d09ef7073c1ca4f79872a0c3c7bbc7ab0f33216c3cc4f75909e1fda7b9c6b10da11e463c883950e221eba7b8c85910b61e3279dc6bd1e761e427b7c237061920ce41986608fb720fc3ed4f6d8d161b8a3a2c7130e893dae3eb87e390b61f8a7b4c7e310b620e27b3c0e105cd3d960f585769ec71c443ce830e9ec30d4c1aa82f904e53d7e41f87909ebb0eac7adc2e505ba030a7acc02d005e167a7abc20b057a09ca7aac2b904e53d4e2a28f51907a20fc3fc4f4f8d0e0d741864ec9803200bc1ee4de19bc209f476441ff83fe07f41ab4f4d86a60d5c03f81fd057609ca7a5c37306a53d26250849b02053d1e02f80dd00cd3d1602f806c895f0f0c25747a3810210ec1e1841a8ec70b4c3b188470f090d9e15082d506ce1e1442387a280d3017c06d815500d13d0e3de85d3904e1cea2e4c3f70b92174c33b4f41816a02ec0194f3f8b5e3cf635e88051e7720fc4284f3983fe080433b4f37887a106a79ac6ad1e6705942674f31888a030a797c66b0ce212aa796c41f08a53cae06d805f02c2019a794c0db00be058c03447ed908e1fb2793c6790d161aba792c05f01ba01aa791c05f00d53c8642387cc895f020421d8412895312bc33684a89e3f156c2a886c49e2702041de8f129e3b01941dd83f69e37017c06f806a9e3310dc2994f1780be10d41fb4f1580be037c0344f138866104a788c6bd0726213442787ac8e1f21443888791109a1c3c41d8efa9e1f1af43f18f0d90b6212a785c6a10b523c2641d8803909e200a783c2830d7a1e0441688528a171ad428584df08561b32782c4f509b13c0e35086cf10723c0642d88589dff13043524efd8d061a8a77dc6a30ca60bfa128c2030572094277cc23704a9) (ReplayFast.packedGroup 6 0xc4a8b2c29f0546380a8b1c04f022545860d580f102ed457e3fd884ca2bb01fc15d80c2a2ab03c48aa515b857e09228acc0eb01e236128abc2fb00653e9602c8fa4a2ab06ac7e2874d02ed454e14e81f704ee098238dc27d0e3602128a8c0c1015e40b6816824aa26f10ec89b4fb7834a3edc08e510189f244042a2514f86b609741a8514d8c9e1b328a5c34b2119452606b8092a28f3d7c3d7514586da450e1798350a27f44fc1d651419e021b3289fd02b0aed44f62bd85a8a2771bdc362513985760e3289bc3c307ed44d6402881a87c70c0c32e85ac87b70f6c00e83e2a26719e437986c4a26301341de83dca25f0bac3cb82fea25b1f7c426512b839a15c2894c6f50cf21b12893c50509ea151a86fc60d21bd44960c1819ca24704ac890c69b0961447e34d832ea23b0bac1ae830e8bef20bc40e85f6a23714047c251198fce20f435051178d3604ac197511584d60d5a889c6f90d8944462c78602a21f07ac1d4510d86b60d4a885c50509b5442603a807921a6117c3f387db0901441e23290f789fa43da882c67f0d3d440e37d86c4a2031fdc3fc87d9107a1204328869ea1ff073c2a650fd8b261644019502185b6408287dc67b0d8943e633386c4a1a713dc86950f7830613aa87ac6330c62030c87784590ae543ce31980c2a1e33fd41ca50ef83d2077c06150ed86b60e52875c26b0c0943a60af8198a1cf1af4326869ea1cb09ac1a850e38c4e1b8a870c1fd04e5437e03c807721ad43767f5869e8dbb1b741a950db8fce20f434f50d9886e116406150d78afa17da86ac6fd0d89434e22f84dca1a3016c3df87bb1f421c9c004823ea19f01ec06a80c2a0f3074c83c8084a19b013c11650cb9e1a1ee2864c1bd01c640a2863c03700b2031c0428835218b1cd438c50c38cf608b2860c5950c0542fe27f819ea14b00f4852457588ca13a22b7c5750d8215ba85ec0dd2177011c79150b983620c2408b50b788ca13ec28a84e8a16b04c42498172a167032c01d8084a087167482150b18b3e19da857c51f0ad942b61e383c50ced42ae21a83f6a15318c437050a783fe08b2852c2150219428e37d83a8a143108c3e3509f8aba07c284ec6930dde147c372509b838e04c284cc6450d89425e7bb8392a12b05ac2658340a12718d4370509181ba4182847c6270c0d41860219060a11b421c1c6503780c240da845c0c108b5422635684cea10f0bcc1ab508586e2030a324c6490d8940ae15a81c92055420e0e48f30a103150c227507f87620faa83ec629018541ee0ea808720f33c343ab507787820f82798c2c31e6141d60e68196a0e70bfc3c787ad072541c62a181d4a0df0464836c5d30e1141ae21a845aa0d3065482e506787760f721efc03107bd000e00183eaa0cb14f40ea8ffb9ff60462831c1ff04513eae3e38faaa0c3056c7d7505f823240440bc505d8c861b1282dc1930d8915ae2b586c4a0b31c2c3c65057808a3eba82ac3b107d9414e34986e0a0a303d4098504f8f621af2826c037010940f636f82c30719407607881a30e321d240bb501581b2024a809c3bb07c13f1639c81189f7f1af47dac7b107290f061e083bf0ced1b5e16186d707193c9e3758f269f371bbc349851f0dc13df63cc878c9e0b010c7d74f03909a1fec2a2485b81c6116a42bc7690ba6047a355c6ab0d89215634d833486671a6c196432b865619bc19948539f7e0fb2428c0f1023d02260398088845f016c117424180b60902368c6b10da1213e0638fc48b9301942e4484988463ed2423c2a1202520fe155901c906f1ac47814835834a40f2035c06500d520ce0278228905b1ac47cd482b8d623df22fcc6b30bf117d635985f48bef1acc2fb45f38d6617ca2f8c6b30be1137e35a84de89b71ad426d44d78d6a135a0bbc07502ed08f602d823c84c301dc130417980ea05e21f6c05d07d902160398084881301e420443eb80ba0faa1f8c05d07e10fbe02e83ee8487016c121423f80b608fa08fc059023d046e02c811a823b016408e411780b2045a203c079080d021e0398086811701cc04546cd8d621b3226ec6b509b9136635a84d890531ad478246cf8d621b3a369c6b10da5019e0308066904f20fc4194811907e20423e1c83f0f851e7641f879c8ee320fc3b84743907e1d0a402c83f10091ff642788348efb213c3be458d906e1632382c8370e091d7e41b875e8e6320dc39847c7908e405237fc8470dfd1ece42387c68f631ecc3d847978f661e5a3c1c7b30f051dd63d987748e8f1ecc3a347fb8ffa1fea3f5c7fd0fd51f7e3fe87de8f8b1ff43e2481d905a2072409c82d1025201e41688068e17216c385481790b6205a406c85b10191ea63d4882a8fe71ea43f947d58f521f523f8c7f110511d863f887608fdf209c3f7475b904e1d6a381c8490e051af642b86bc909b215435e4835909a1af2417c8530d791ffe42886bc8cc320d4330470b905e19822c6c7ff0b19004e38580128e131c2400947058e0a004a381c70300251bfe37f80129f6303c402c8fb0a05f068c817504b81a601047d74fef80c63fba7abc07f1ead3d5603f8f5488270204209409380f6024a124c0630491105604084148833020420c424d80c60932125c0630495093e031824e84e701fc13943f780ca0fda098c061026101be02f806e8b7319ec2dc46af8cf21aba805c1472015)) (q (ReplayFast.packedGroup 6 0x9400a88730bc20f8435688dd112a017c46488a091bb17842ef8025002a0f84032805f11ba25b411b8d4b1a9a0fe4490496d80be23a4464c3d31a95223e43886ad00c6017c6964889a196021a43dc109090d21c6719888f10f602dc054805f1afe497443881f1248e3462438c05f0042005446488711112044c47ac10919c123267bf806300be34dc0308cf7002a008c4b6822d1a52094c6a3839d1abe0c24464821911e938ce43d887300ca017c01280151ae60fe446b8d68911f21ec8b4925d0676223c2f088a1112a017c012801507a60f846b4488f80c6017c00a80231a6e17841168d290bbe223a43dcef310f61bdc8db926090f721ec930868f017202dc031806106761abc19583310dd60d248a5491f85d641ca43dce3310f5235e2f083e090f721cc43d806300be005401185e1119e08b448f82191a3d21ee032806300be0ff46994873a48a48ec921887b0676235c439491780ca018425648d78d1a019403084ad0d1a496c7798e330bc2177c48b88f311ae259248bc68d24b63bcc2ef8e330bc212d4474892111af14a422e8015004608b40318025002a0f8448b84b511ae258410c83d31cd1245e34488cf123e245c17582190af61ad482c82fe9de7226c25a88949c6738cc2ef84b524bd38ce2ef923692db177491b488f911e086446ec8f5046e25b2447c8c9046e2372439d23b10f60cec921924510e6223a48ec2531a8d22468eb82fe911f018c02f8d370bbe017c48e888f114a224431e8ceb80ca017c6c085bf1ae5224605b806500c238cc77983090b7e3bbc81e8ef690f74914448887b19d5496e05d80b700ca018492d853299d721c402f891d9af2018c02f8d37002a008c32385e11a8e08b41298d289123178443980b7015207c4922805f002a008c1168ceb123a498c6bc8d191122094c3238d46a4cb0d6c19a526380be34a2675c0150042498c0898ceaa4c7018c02f8d3690e748ec922806300be0cf44398d3700420054089887b19d7018c030805f19d6018c02f813719a521ce91d833d10e6498648e887b90f612d443a491d897a12e448e525f91e608dc4b24873a476490c922805f1af2018402f8cf706720cf437b80bb016e019401080150d1a12b423281130a6633842ef8873026a34641cf863d1ed9490e922916890e721c49218872a4bb02ec05b806500c2468c37585330d1a496e23284aca4b31bdc8d152579aa604e46765253a4a6335c030805f24ab04d4676525380be344242bc8570485494601080150225224644d81cf112145068a087f4a49f0d74415924d8726492e3d88864a49313f40c18198a48f247443a81cf11f94916356923aa48708dc440524186e60eaa91fc4fd0d8948f6031806107060bcc19a523b80be354491cc0bb0152116a91bc8e9046e248291ac22f246700441f8523180ca017c6a6522f802a008c116522d80c601841bc832a89c7138c209522b853e08ba7bcc1ab035a3de2914c2f306a5489e0fa9225855a08fa911c0471e8948867a083f6a43f110c1fb50a98dda42a290ec0af015a1b7c31c521b877a104a90cc6950dc5485e26a8178a42b01dc03a8d3d069a342a428c1ab10a1484e02c81b30e55484623383cb0ced483e27384aea0bf06ac078813520bd48360698f22a417073c87886a4a41310fc2fd83cb0829481e417881d0be1481631686910dc116b634d867687c70f4c1f184830cb6197c2d691d706010f8e3ee87e1100e1e5c1f1520387a648062be85a6a393194432991c8a3ff13fc2b951bd8d2a0de48de51fd88ca13a489b84b0a3f7194c3504f9f8be23e7c36644758cb611d42d651f98d36129a8fbc4f50a0a135a143c611042e0b2c14351f586ba0e528f9c7ff23e33d7c17f51ef8d12160c38b4f8d8d223e328f6c27d1b8547ae10b85aea3d30edc7d6515fa2be151a8f3c4c7234507be0f783ac8cc319843ef847ea3cb01ec013801700fa044c0ce51e38c261b3a8f0c30123bf1e5c422869ea3bb01ec00b807f005208b414b51db80f601fc14a51d98b52475e4038792a3ab0bac18051cf80f601f48e751d38d061a828e8c57d0b51473e27f81eb0335473625c91cb88be12028e4c481238f0c048e2c7970fc1470e03d8027002e01f40898196a383078c1a151bf80f601fc14b51bd8de21b922e3c5c70ced46ee26591b98de6468a8dbc33d234546d641788070b4d46ce00b80290459400e03d807f200546c6040807f211d46be34191ae9ec73d8c42f51ada35a0c3a8d7c30f0d3e46b638a8844a357147c2b851a98a0a13628d3c08100fa3f328d2c07b00fa13fc0f2819aa3471a3435751a1904e217a8cfc2e1075944b6896847ea33b189c325519b8d1a132c37b86aea3330ae4101824aa32f0acc8c85195809a024a7c8c6b10c1e082e30a8f90841308241058676a32719dc1058356a32307ec12546ff80b607d437f518f81c20e8c173518d8b7e0fc28c5c2ab036a1c9a8c4c0d70516024a8c3c6850d9d461607091838376030a8c0c0e122ff06f4061517d8562180c139517b81b6415a8bcc3950f5a1ebc3c7883d1df5216642c8838a2ef15f478551759e121a828b4c06122d145ce2be85aca2e34574061807d06ad24d648983d3126945b68b68344a2df3fac77e516d8d1a06ec0f884c70dea45ae19f86aea2d30194254516788861b82189c0e301aa366a185c30b0ca6) (ReplayFast.packedGroup 6 0x4d408c87390eb248e46b880cf03aa112e29f844a913701dc0fc8702907f00dc270c0c7010d0da6032805f10da35cc0308cf301d602ec054889b06d2116c6b8436991520e3c02f806500c233cc1cf8d5b0362018c69983a31a860a7c184811f0e7a1e9c1b486c701a21384383883f00e6341c0c38cc689c3017c0328c57017602dc211841f1aea35bc29984e120bd2376363838c9137019402f886d1ae6059435681eb068d21b6012801500ca017c23d83dd1ac51fe630790dc804721b444d88dd0046017c3568f35220233443fc8133099d008e46e8ef700460194031806100be015c6288cd71a9a34b46768d4b085a06cc1d8863d0c8e355c69f85bf07e21f0467890691985237677b806500be2374675cd4d1a960fe46a848dd9dee33ac46e4d1380ca017c6898d1707f2345269ac3f91a69351666583f9198935066a083f91a8933c6039829f01921cb244dcef710da019402f889b18a235346a583f90c86354244dc4ff1135253e030805f19e20fe467a489b9dee21b44a786c50ace226c46ec05f11ba337a4a7c05f004200544a78c40a203057c844505fa226417a87dc27d0109432e42086a48c87190c2b086c49f4f1ec41c94eff8e5a1f542294d778fe6143a6b5c1f5047933ae44d886c8e271c4c3524ce580ca0184338866b0961338e2b4923899bb0fec6a54cdb8e2611fa436c0230a0245a22a7c1f9045d008e2a7806500be008c4368d731ae20ffc77b8d6290db017c436896b9af20fe477b8d6890db017c1fe83fb1dee359a2adc8591fbd008e011854f22d2156c2a8886d12d61b1266ac27d0f0925ae032805f18ba315c1fd8c5490cf094c915454f90ce017c2a7889b1aa9153e433802300be153c2ab925102be31443624965830648a24b0c4f72395253e0af81129137057c928486d804a005487d83e080471a9c43688671ad6008c35389671136259443684b30d021a7c41c8f0110761f6466a806300be34b46aa85bf1aae18f46a883f9090e13dc366894f0a5225aa44dc025002a25840118cd500c6017c66d8d2d1a960fe46a886470bb634fc44d8253245e348266dc86d0d4e35ac43349618bb60f82436ccd500461a9c4b3806300be12ec69b886d1ad20fe41e98d7919b62582436c06300461a9c4b384bb00be34dc0308cf71afe01941e786a5107620e43ec8f01090e120c27b845d0ca2253c29484ad12d61a6c4368f7299b718f42ed8ceb12c9335601188670d4e259c032805f097635cc6b5923099a7194c18048f390761e3c8ea486790ce017c0328cdc90db0c24479486780be219c35384c719b63382433c02300be338c6bb886710da04cc0318cd300c233346208cd700ae009400a8cd519ca337c46e842107fa338479a83e10912124466885b10cee0694067844d1f4e33641a58cce90cf018402f8867099205aa672c13300be018c669806500c218f43fc8ce519a216fc0b289650d2e176433884ac9aef017c6bb8cdb87f63bdc66d4d7780be31046708d770a9e155c3624d7780be133c6704cd580be018c66982ad053e339431f8cd49a8f1a7c385883890cf15642ae8ce107fa337a011c05f0a6a112c35384b50046335c67084cf02ca3344099805f19be1fe6030805f199a06940318cd300ca337402b86470c7a33546729165019a10bc2df854b07e2002c0078fa48a971ef43dd85d30e4e001c08c4023896a14d4353806500be008c6a68d6b1ae5008e25a92510d4e112c2a5806300be008c6a88d2d1a4218f46ab85bf1aee176c917402382be152c02f8d29089635e40318d370d4e0054011863d045a33ac2ed8d768e8715f430685a88a97112c3538867096a017c2a587f9107a1d0c0a08d471dfe354c0ac8d109dff057c0ab8d189a8f3bfc44148698ce219ac2564867a1961a9c31e864710d235ac031806100be34b46768d571a7e07d40d2842f0b7e094c0668867245521a6865864708961a9c25a806300be34dc6a3825310d11f163e28842a197112c02f90cb096a35e2865c05f089635443538d6a909f01d442750738af6169a82fd103115135de88089789acb1e3c18248a9816e02a46b24869a20222a2225c06500be21a42258d4c9a7719fc366486b8dda1b12226c30905563eda225c4b510d2017c0328d7510d6112c2268d7320e604cc0af816519ba345402f806500c233cc0d280eb00c634cc05d80b71f4a0ab415282ab1aee34ec6ad86df0a6613441a6905f1a0d41ce02f886900ca1a9c2678d729ad7057c2674d6582ca07c2682c4f90d4a183c7f5486987f2112c22686a700be3bdc6a58d6b00be0fe40308cf107fa35a42678f350266057c2488d1311ba069407581190e6e1cf439c87c90fe21d6443484d120be34142738d6520b30edc203486980be018467881a500c634c405d80b70a661b1c91e81d310d20e3c6ac903d1ada0ab42df8622835706ac7d34ef7804a00541ee486980ae0c2415588691f6d3bce41d8e338f1e0bfa439c21f0c2216ba438c0b7015204cc0f888c88d4f21cc43886ad0d4e019402f8d4d00be009400a83f911ae352a353c8711c6602dc35380a9026607c443886ad00be491c6884e6989f2151a719c4cb10e9223e30891ea8d4f1bdc4388679017602dc032806300c21ab4353888f245a0cc433a84b1247e14ca4b6c05f1a952376032805f19ba0fe466d48c980be494a447c88f10e2))) (q (q (ReplayFast.packedGroup 6 0x47da88cc45f23ee19fc88c52718d2642a2937c03305f649b62348676a4d71a2c854526788be499c8695269896612a2933cf6b08fd3e9e7d387e0a4c704b4930c4690205497e282855aa4bb30bc2828c1ea4a715f481d47f58fc61fd2923c01d0459491637c8572a2770b7c14c504f8cf244ea1cbd04f072d3d467a886a490b3216434f52438b0618542fc523d83fa16e291dc6a308fd23ce4798efca46f218436750f1a1e23bf2918c83d1fbd48be1708cdca45b1ff441d8fde9f6f01647db45f78d6617da467c023119d48ae25a84b717b5489624391c50609485e34586e4a4171acc306920aa42b37c470b853f1c354836240865f0601482e2be85f6a40b1ac4901c67f21b93fae7f586a4a3d73bf457851e7868232da8e6c4b5096e2c028dbc4c5241542d60e390b4a0cb06a48324979887e25e287dc0cd21f546ae06882d6a317016c8c54d0780f6341a8cfc03921f5466e27b91cca31b06bc90b51858c1a480a8b9c0cb010d45b615a9184a2171bbc8d54d4189ea442a153c2a704bd21260678848908f0334423457589fa15d2102c2051a81332e20f8ccaa2d3058c464488183862202884c6fb233d44063069172a1730d74415503d839240f2844c4f7221120d602c8834a0f303740354dbf8de236fa2b3c5cb0acd41a637a91e6a0bf1bb49024ffb808248327e2c33d23353d5e2fe8f569edb1bac7b64f319e62024c00d801d04e6030420a4f8183063d56275867506ad3cc605680af04e600c420a4285843e0a1278fc1eb23fd3bde179832c9b7f0de490c4d75842e184489e4d6d8566093a6aec2170c22095c89e8d5990061dba6a2c02d003208b26a0c317049934f60fd824c9a7319d4198439f873e45b269ac44503921b7c2994d3399da04e46884d1586ae0a247a64d1387a628da683c05f01a63cc2679c73b023933c60fa82ab0479338e0658425011116662cc8032926b19fc49a4cdd8df6192a665c3b3080d33162e7921e92f317fc20a494f84063d52464c0db00dd220621e84e70a6521de070886d03e11a9e00e81128c8707141c6456b84d60a422b3c66b0cca19c410382b3049515860238fae8ab30374037436985d61c5a05dc57b0d4220ec40188310d6e169a02bc5bf2449008e1b4802300ae018402f8cf707fa33d4353916900c2017c6218f1e80af015c0118369017602a4012801508b60f744a7405780ae018402f80231886190a02bc36900463bdc4a7402380ae220401188c900be21dc09a90890ab215a42b38561188e1b122acc0231192220402b8ef710ee04d4844806500c2344c2ac87231dee220401188c900ae21dc09a90890ad6344a43bc05710ed25b627b845f08fd235e22f88d6926b3e0436648dd834a2292433c1f510cd226e38886a490df3e8411f40579dee015a391c6670cc612c2381c1a519b9112e11485b880af220402b80bb0152116c2b085670d8a017c33d893518a9015e1b4805f10de350444088c902ca344c06681a50266008c075844b0e46017c1c88d5d242a015a270c6ed0dc1015e02f8d67007e0ec40d2896d01d6015c46e8f0d11361c0c69e81f51a4e13848048d4491bb1cdc08c444b86d2017c4378d41110223240b28d13019a06940998023089622960ea81a501d63fea450c0c720f121be1b4805f0046232444086470c7e2294217896d0b7e059468981a5026603ac00a886f1ace033c450807700e634e48c48cc491430ab405c80b700be015c3c5872d060e0c243d48d590c460e7446e486f86d2017c46488810c8e18fc452896d0d5a059468982c507f221bc2ed89791141250e7a183f09143250c1e988a092f3017c00a807700e634f48c48cca9287008c1b4813300ae338c4a148a59afa0fe46b6486f86d2008c46488810c8e25b435681651a26069402f82c5026603ac02b842f0b7e0ab443788a512f2338c6b380cf1f49338e15685bf085e03ac1d8803f19e2208c3118fdf10823f9c12d81f50e12174c69990b90ab525b6031805f1a6a34c24b5c55508b5259e03980791b7d235e3ec847e910325ac353836912d60fec1fe805f1102359c011813712da259c012801511ad259e02f810500c2259c441496d897625aa4b3c1e502d52206011896b06d2220468386a780ca018425485010d4e12d425d8966910304dc082806100be05ac77b83fb00c6017c69884bb1106177c44085bf0c7a35b24b5c023020a018402f896d12d605ac43b4cdd819a3e924b5c05f06d234544b5496d80be0da401180b7015204cc09a8d191dee35a41fc8d7912da341c0f8496d83d648e2464c02300be3374464896d026e354a4b6c06100be33b2464cef700be008c0828cdd11920da44b683f919c6354266ec05f19ba35441b483f91dee352a66ecef719ba1cfc3e0836900be352c1d880631a5a18f46ab842f2319337602f83691dee33746a980bb015233cc02f802300c233b40758d11034a04623b0c761044535be0d28d5b81d604626a1c1a903a934ce0d981189a2f0e647fa86a49a2b341c91c456b8ac615aa683c55d22d133ce2b4845a889714d42254cf18e7203ac41a82330e09331e361819e915303ac7e2486d89fe444a1b4c06500be008c62b8d4d10da35cc1b48d151152331c3218d70998f14d402f806500c233cc0d280eb026a046439c8759019e0752454c05f00ca018467980231a9a0da468a81a501d6) (ReplayFast.packedGroup 6 0x17d488392a4a54f014c1f052a58df2105c219843f25a248bc162927f981249fc35987fd0f5a20ec5cc86a5073612cc0e6856ea50b49fc359932f109a4a0e12e87eb21a605d48468354a4ff18345ff52378c1e21328bbc58308be1acc3f288191062434c9959242a28709741ab4d478d662af49788c0c8ff3446425b87f90cfe2a6c56085830c2a1a7c41d883910323c042fc92a10d9e0974546835b2285304e25d84b717b117d62fa8c131a8e45dc5fa9107080a176c5f592730a0a1fac4318c01240f185434286cca2ef481c88384050bb62f8c22f8bf1246e18548bb9284a40f441c20284b7223210641e583bd0bb616e41079105107620645f3928b0c2a490c8bbc83705d2453a6a3d337182717d45888c13181130ee22f912c98272fdc88384b70cf610641e483cb077a16e4107928b05d20bac33b869b16b920861758d468d93085c7854623a5fe1f7423f45f59042441c20286230bea304c22f84f70d6630ec999860d0afa481c905884b04ba1f8c26b90d30d9205d49944c3b88be13dc359867f223245dc306857d25061ffc902871708f6201461d51779592183c955920488eb11d438b4c13880a304c35d84f918222af4605867f043e45da609cc13158a4cc49994c138d6619fc609860d0afa4a0c3ff920508de2014413847b18770bf48804c13957e302c3078751896e48122fad33b0ea217d43598c1324fe2c92609c45f0bea1acc33f9119163e15f42fb884b0e2e09743f182e925491d4699d85f50d662c4c9698b1a8c4710149868c13266a1acc3118c3b15be4a9c306821f04ba1ffc4258f5f0fc64bdc8698b8302ea421a311c45f266a1acc99f860d240e482c94187ff10960aa4083883d0fc6135c8698431035e05dc3a887f125fa188a99fc6b315ae30ac30784b7109643743f1864f0d06434c2fb8b7902ea09748434c13a66a1acc6098c2318362b1c25b860d043e1c3a986d3350d6617d45978b1d1672482c986884b04ba0bcc3f192a4a6534ca438b5295a5a2105a410d107252a208299ec35b05d20d4294ac40526724a545fa92d70d6649fc5f55295a6724a5496c9288a52b19fc25b929517ca18349025337a20e4cda99dc4f709f22c4a99bc405266e2c3a99cc4f709f22f8a99bd337160d2bfe25d8afea66f19fc25b929516092086883882116214cd627b84f9182520862028417083a30245fb882117fd3bee08491c8904309d430684b709f21acc90587ff240e3d7c41e82a91f0e188c4108fc704be07dc77d52e3a5c6105a995c25d26554cce3598c2915aa3064307927ea663087c96052838d664a0a997d20b17fd4cb69058bfca54b4a941ab532b82ea4ca61748356a64f4bb458b927316414c968e38486a6470bcc8a2836d0d1e0ce44a7832c94170864505532180363fba98fc68f06720cb2876c1cd21d94c762bd86811e154c6e17586890e1517d6306860f150117c6307867f0d3e20ec42288190f620e6c162864b0c2617c42fa865d04ee4a2a3fcc6b10ff14c668eb8304a62f09fc1c9531588ca47e2989cb6f25f22b32988c57d0d660bac34392f70f261e34403870b08e24402987c21f1de73bcc77e447d8d3e20ec401878f220211f418247f98cfe1fe287cc18321f14c365788b270d064a4e27c9292a6171a6c09584aaa50718349415309839a0e6a983c4bb1df94c1659393038c2a2c82980c68b0dc14bfe4039200a5fb1a0435052fb8892184c32552f9843e4bde17582fea5eb11ec8804f8189fa3e02979c45d23f14bc6307882f103a4bb2971c0af25c54bbe10f8304a5cb183497252e18062007497052ed8b0618542f852eb8c1e29ea87cd0f909d544be89786bca5d30bcc1b68352a5cf2fec3088ab6a5cb183c55952e38de6030417392d0a5c30f2c1de844aa5bf0f742dc52dda3ae0c0a906c60d172147268e4920ca5b7183458452d98c1a2fba96bc60d17f94b5630a9206a5a719fc94952d1886610fc32552cf843244f27a5c66f1e954b361c186950dc94b2e1e1843b0829286650b8a1d143218548c34fb59f6a21927b4cf6921a54b260db81bb06a94b1e5b48efd18454b16179838106a14b0e22f9284a5831acc2be860d257f3cf42d44ef385d63bca95ec1650661481e359857d0c1a481a95dd2750d3d4ae605f838ca56f19447b952b58d2619da959c6eb242d249e0118926924b008c49248fd804623f2958c35d21e1248e01189228d4f00bc35352af896e1a92954c2eb060527ce4f98109097e4aa2956c10906014aae25d8bd09fc304247f052a9a3923f8286bc60d21ad4a9e9058c3aa54b05d486952a3868e3252528c21914a14a86343835d0d9d4a7e0ed80c2a52f0e0c94b529d81c6066a94dc7eb10c61b3294cc6970bb14a1635985830d0220c494252978d2a1ba27c1cf831fbd4a5686d9272a46348c442f4bd5896e12ec5ea5281824a00ca91bc6850c2a490c940881d06b648da940c45f0d66160c34292431036207c41387eb05d24a048695293896e4372906c69f10761e3c3ec920ca523197c240528f841e4a361e785b8a5173bcc35252898d6248b2943c66f094d4a1641d86a0a5071ff43ff883b1ebe334e66986a0a50305d41a9527f9e1e49ca93ec2530b8549ee30a8d569d8f1e3417f4e599d86396429f8ec6a4f3032c0445277879200bc33c868d096248441798130a4eb359441d527388be)) (q (ReplayFast.packedGroup 6 0x437252fd0db15551fe699c8e63270a301c35986bd0ffa1e5c41d87f90d4a12dc52f4e63a6724a247ef883b0fca244c5558d4797d2183c5574aab88be46a2489cbf30c1e2ac243ac505153521c60308871004605a443a47f9a3f60bfa225c2f3273e112c2c985911cc6179e011891288970bcc2ed867b089616e40ff820f02ea4ea41ad869b0cee117455593390d4a4a2c41d86590ca61f9486e93850ab620b46a3850517d2179c3fc4d479a8e179c5f94d4789ba351c60753ad8a52441a5ebcbd713894eae25b84bb097e26f291dc65f0ca648ea5ebc4b9097a2f5a9d4d00704524e9e17c83509f232dbc25a8b4e97b30bac341830c97ab0fd494c4bd38ce6164c99e4aad959a12d45564aab97aa12dc25d8bd3178e2aac5ec84f71f214e961658392a39b117c6084aff95fe2c0425a8b2495ff473457f49e789762d2a4e2c9e7096a27129bbc0b126ed007e03e801f2729499e60884f724cd4e8e8ab8350a74301f405880b3071a4e529cfc07d00524cf25bec67f0d061a045be539d966e141458c539b882e4e6621e843f2601339635a86b316311fd627a85450fea136a05bc0b70a6633929cbc4f516094e561a9835500fe455a9c9c07d00fe0d52778c0d72329398e8ab803302fe4cf2730ce611de2150c7314e618a7a14ec730515785f2455a9c8c07d00f606729c6c35506a601fc337938c9e973d2c9c4538f8d6a1acc60f50e7908a439a9c6c6f106e63d841aa938b857a1b8a9a1c2f307061a549a18334a7131bc41b986e4a70f19ec4355385980e183c55d5383980a183c55c538183ce0eaa9bfc69b1ded4df617482fea6f749343675379842a0bfa9bbc0bd03923d829bad2a106ba4932996c25d26594dce35886b518414dc608281cd03314dbe179838306a54db6179838306a14dae10a92f698771ad461d53018dd64c029b4c67f0d062e029b3cfdf26cb3c2c41d865d1c654d8e3298890a6c349d4352535f89ea2fa29aec8451df94d6e1ad8710a6b32b743088c38a6af089c1128032a6ab475c89e53538c224d229a8cd6510b94d3e27a8be49407087c10c8a02a69b2b1497c8b66a6972fac27a8bf4a693087c8975347843e4d1610c8a08a687253c1a85341a67a19bc2ec89f3129e0afc1aa533f963a13d4593533d86ae0d4c15d82729e3f1bec78f5337a2de2de2999cb8f09ea2e32997c21f140117de1aa825d0bed4cb61ad8354a65719cc1a853299e121a7a993c10523a9297e567821514bd4c660e7813ca61b085452b52ffa6324402976d1d90609150606688668a6f0d7497685410a6e0e54925882aa5db0d7477e92b1107214e4780882aa5c70d742ad52db8a0a1f9c42f8d4125ab3e140ba910ca5770d7478852ab8cf20bcc3478676a54b3d7c97b523da47a09ca942c417083210cc21f922f25c14a0e3069282a4ff0b14388c7110d4149de1798358a4e70d7448f51758c1a45d490052718c221ff2929c67b072d188e1e9862293f7087c10c89fa93bb0f244ee40ed81da441c9388416a2ef13dc5f24f3d9e7a4802528c57d0d660da454749f384921762076d10701da1e8e3d18417083202fc1e4868d13bb49dc26584a681db45dc55280ec8e8f042424045f182124aea076d10701da45dc37c85f113e6277422f84f7220e17c437c8a51166a13fc8ff856d039a079425989f1021212043f0874702812946883867f161a3f842f886f923fe07944e849dd8df227cc58c8c17183e19fc27f91ff0ada079425989dd02121a7c41d878f14a20c124f9cc21166e30f427b91ff03ca27ca91ec59324791c3e9228c21166e2b7461e8c310d6a184410f84b70e1d491627b84f9181d45de88380ed080a2fa45f98c07223230122fac4b507a611fa076c0ed0de6441c92285e10bea17c478f92e28beb101420b841925ca4ce406080310bbe09cc2fa925326622aec55791771569494e9298bfea2ef117c35985830c2a1a14976917710362174413933d0d9d491607686f30cf2441c36285e109fe1bcc33c86c509e6101420b80c1017e10cc21f922f0bbe4914929927f250a49cc96a8bf0a50b18343598f0ea4ff4b545f3525397ca2fbc5fc85050d0a45dc42e9206a48b4a145f645f5a5b62c4458485f510023da68c28afa8beb1f8c40b932681db17d40768aa58cf621b21cbc4ff0d8903b688385f50be203b41cb8f688be310cc20b43978df2101420b841901824b4401882c504e6494c1cb84f309ee49142b68aaf17d607340f584b30be22e321cbc2c50df2494c93f8f1f25ca1acc27f91ff0d8a0734334835106b60e5c5d89331154949fe97286f925fd494e95586f923fe07ac93f4f6981da17d48838405082e10640578433005e00740498b11160a2c3c37c84ff23fe07942b681130966067488281751ed103b62fa9107254a494c07652d3900a1eba941c57d043216a2929c405082e030405f8433087e4a0c35d84f717d628fc5f2867f24a54a0e91792d317d64b5c359884d25064cb2969c6f90cfe4b4c97fd20509664bc627f856ca5a718345f291ff1fc207944e640eda20e03b4398c4f7160903b695285f5220e1be43d18405082e1064057841d086610fc00e83af245e13fc2b684b3161e2c1422f867f220a20ec3ec87e522ee120423f84d721a603b401f850d02ee1d343dd873107e204340998faf068e3532952d107254a4aae27b8beca54b) (ReplayFast.packedGroup 6 0x9741414f098d3e3c248e84a0b8c663d6c4d8d381018526be17587ff1ebe4de452b444b889609b45f7844b17e64ec42258ab10d66183499c882f100e2c1c10f91010e2f0f4c5dd46d183e24f12225c44b04da464c7e293232762471a225d19326464f2413693b10ff2112c368871725ce4d7c7e293230ffe3d7c3ed93cd26e626ba38bc71711bf13cc89947178afa18347e2884b0ffe1f8c3ed88df0a0a117c9b98aab02ea1c5c4d448df9ebe237c10f8a8d1322268e17592ac91bf3d7c8f8830505d604244d546d188964f249d887f904da464c7e293230dee4e5c4d88b19273a237c57789a325ce1a1c368835b10961f8c55584b902ea457c1aa8f61039a3d4a4d8c57d0c1a112c9e493b10ff2464c991884b0fc626c42828f3d08be2aac1e9817515c61c5e3fe885d0d0e20ac38b835b27e526c653e92c1042e284a225d3c927621fe4136919326464cfc225935918422b745c084f52691112e3068fc509f21ffc7af87db089626c417591f113c3087c50549b1a6e626c2225cac713c2087c225533f966e2a2499f8a1d042e4b02997c219265d4f365b292f915854a9610f92a4a69f05d40cc4a0b94162a228c9d3c904da464c3fc93c7279a4d3c5f28bff0a0a2fec3fe885d240e177c5fc514da29a17ca9e6c26d278e4f248c987f927e24f3c9fb84f510961f8c35e87970f064fbc5868ab7279a0bcc9f68a4504ba4fd29f7c50509ea1ff442e920727de177c55a53ef89ea4cc427a8afb08be4fba9fbd3f109ea4f248c987f904da4f1c41788071622301c55d821f22020f4c5e253cf84da4fc49e393cea7eb087c1658282a6fb4df41a953f385d20d4a9f8d19317d22abc582933926614fbe25a83d322594fb628284f506a20d5c1ad81750da219463288828a28345042a353eba1723dc67b892f6a7d315f42f95193a79219e40c184fd0d1a469c88384650a56149c27791932596105417982fb003a4ea406a80ad0226024c265819b2337050c2565193a3264cf279ec6b31e793dae7b5919a9303085c4c053e7896a4f961e9896ca7c71ad43598ac2912322448e853e18d6a1acc60b53df9ef6451c18053dd846e170a9edc147029606628e3cb09238e2f929ecc21f23e54ede9db90daa7af085453153d5a3b20bfa9e8c799061d26be4cb92f9135d4f3655b92f916b14f2613693cd17f64f349e386791eae1acc27c8b0916aa2acc9e487fea79b4f1c33c8f570dd64f349e8923f17d14f4e9d68be8a7a319e47ab84f927a21acc3ff880523094f4635993d0a79b13e49e686b509f24f463ff8f5f15522d1c97c8afaa79f13e45c293cd896a0f4c61d51c7939a471c5aa53cb87a62bea311c4b50c454f265218f5f26d54f1e97292e6a77312ac25684410a65488600d802d2771418e8319221077616e29e2c19903364f0e0248112a38f0bac8e352378d6648da9e0c0bf08b54ad623392b4a77f10f420b53bd88ce19da9ddc7e309b14ee608980d4a76f1f9c3ed896ca76b01340ce51c78212471c8cd53b3955e2d4497b8215147d4ec627e91329f2b014c7ca83dca6e312049b8915e84db1784136513986ae44e41a950e982ca43a27abc6eb05e60e0c9a1936d259a3db47ab849d25694ebe16682c72061112e084830484db09b4225538d86e64e329d4c38d1ec14e1635886b3187909b60c184fd220e09b433a84ef25c24e0e21e841484db09b41ab528fa51e436a576d16f15d94dce084919aa5d704ac9a1529795b60bcc1a9835b1ee6194c17f821514dd3bee25f8efaa35314043724b71a2de48145b848d7839e0e6a225c8d7161e235c2258b0715fe46a2947c501247b1a4c9c451a9a72e33948d451fba2de2b8a8d4d1a91ebb45bc5724f5385620eaa46bc44b11ad351e0bd81891eb9235e46b93391a8e4e3c5f5845f270630145ad82eb23de176c6004d47a67212dc7a98d4717d22d44359916e9ea712dc35a923d1ea61a0c8fd523d8d6a12dc3fe916f10763e1c2ed8b568d471a0c35148d791ae2fd2489c50120bd235e607891311ad47ee22f82eb0d3e20ec3c787d910620bfc4b68579251d3d4e5ac8f4d8c1e2a2a351c6a312d92f4e0bb874f0e11235e46b894f89762eea46bd33922de2d4a398cf530d3d112e22588d726de4db40ba894f0a022c1c58287312352339478790da91af112c57f8b070e6246a467282f3109a1fac58291a911ae30ec0ba83cf17a63d342dc51a9a5d62c3246bcaab1621112e225938f26964e0c46b936f26da05d442687eb17ea253c2808beb21b7117c414494fa52e0af48d448d7a6964e0c1798bf5129e235c136d33d003600c413683dd247903560cc819d01aa024a46bd38f109a1fac46b4a5f825621524a7d383271e21343f582f306ae235e0ba8beb15563022225c44b26724ba486d894f14be235a8d4d23d04e6439e00d803107b9297e25b8175270a351c33f8a5e91af436c46b494fa28a253c1b682f321ce244c99c90db240a2fda873d0e710a9436e8a2867b21b64d0a225c67b08964d0c86d936c981f1ad43598c0ea1cf12ec25f812b1379436e34a838305e61bb496692191eae127433b48d78ff24ce43fe883b2512304c352444b88960f3c99c87f911ae4e1486d48d7a6724a247ef89131a8e20ec25b88d6a1b71ff45fb883b255d1fe6359937288970bcc225801b267a05d43fc4e63a1ce1e5c17f86590ca6)))) (q (q (q (ReplayFast.packedGroup 6 0x20ec41c87e51e024b5426c49e58c1a085c78446c98afa183436448598cfe21624efd0cb0b51264e308920492b30f44387847512b212dc30884f92409257633f8611043e4d9a40bc81712b32b0c306875189f21d4240bc4f9096e25723c1c183220e14ac89c47338c1a4d62387c3d1021a112c39987f90e1e183445847498c1a20bc40386bd0f2e1ff441d91eb22de22cc54b473387a2043413684f9096e1ccc56e935913e22cda399c3d1096e13e40c1835704ba13f4359860d0ffe482c3ed840509de15d422e850126e11866965934087a309b422583d117f917ce988912e87a3112c5fa844b07a22ae22a4c2eb0d0e209a23ac183267a060c01884fd220e1194203c527082a13ba1e8c10d07a20ba427c844b0e664e149ec89e487a3256427c844b0e6604349c2899313be0f4460f85050ffa212c42e87e3155605d4974835316fe0d6c41543d188961ccc4ef9385080e451412e83d1161d101e2be844b0e66277c27c938513ca087c35e884b105e1e5c3f1880707a209749f68b6705d61a1c23a830287a3087c27c882f100e44041eb83d107a6212c40b87e30d7a1e5c3c1857d241617cc14282830c32032404387190e421d243d987d5080e11442828aab0a9240bc18249e588962c3a4efc4f9270a2ce4611821f0d7a1ffc3c187970fb64dcc4fa81e325ee2e0c8a2836d066e09741d282c50505264e0c18357267a13f491081e303363cc47e6495988962ae42258733021a4e1427c884b0fc61af43cb87fd10ba264c4ac8c3d166a307c97c850515562dfc0ba9296935f2f5460e4993889613e40c184fd0da20d5c4c9825d15b6482c2028fcc8da313f40c1810d0cea19bc17982fb21ee13bc8d385270a564ea405686d1082a4b2c00e80d50126066c0ac919a9327112c08693850e6613e435e878303060d5c12e8959166a2edc9fa8a6e92b3112c27c89de922703b4276484d8efa1eb2399c6110c1a2b6a374c4f90a0a2aac7ee882a89af0d3419a410d821a09b426b8ac90e662c7c613860f0d664eb460584f708be1a4c4268b6b07064dbc9b692eb02ea09744f186e90c9e3f82426c26d184e1acc564860f09ee26ba26bc733021a09b427c84b7109a2b4c54091c9021226549d68abf08be264c4ac86b31dfa208441d85830bd21f94568891309ad264e56986b322de25669758a90909b1ccc136810d096e13e49d693e1109a2cac8e4810913d625649758b7492b312dc27c93c722dd21369f084b71a091cce086844b04da30a456a8c3709f21acc3078733271a05d40c18c191e1e4a3a399c26d08962b545968c370c1e1acc61484f9109a1f7c9d68c1926e627b49758ad5186e13e49d68c1908be1ccc359860f16ee0bac8f78f8d18691cce5d8860f0d660d6c78882cb14c9043639993ad021a303c4ac8acb14fe2af4306857d09ee117c3fe87ff10763d7c669810913264bac547868306d12566308810d0e664eb4607895915b22c8c922821f2692398c5b684bf25d6279256ccad909ee4cec10f847d0d023e346064ad98c221ff43ff883b1ebe201445992fd1f1a2c824acc611275a0434607838312b22c8c922934916d925661c193ad021a1ccc607895909ee4cec5af821f0d0611f24acc3830c221ff43ff883b1ebe201445991d315d122ce308821f25de4bd47314733a75a04346078693089630448e6934b0e66112c6178b25159a15f430687ff1ebe4c4c9b7936d02ea0974374d23710961fac40b84d90dd217ca399c10d089630bc30693ad2696303c1c18b251e764c4a086d3ad12b22bb408693e3096e13e434988b323920424399845f116218347c6899715b24bac2bd882115251cce4c892eb0e6522ce9f184b709f229f4542845f0c1a22cc53a936f26da05d412e91f110763e1c7c68a82916715f430686831dfa20ec41882e906a60d440ba825d23e104369f184b709f20d6c1b98383021a1ccc22f88b10c1a2a4c17588210b464a2a458c4b709f23faa399d3e315862a34306916e8e13117c410410da7c612dc27c8a7d150a22cc4588a7714ea117c2be86831dfa20ec421884510061f6441887fb0f6246144b6848105de0bc41e883d70e0a1c243e88733021a073c1cc85470a9a140c580c0d108a12bb64ac84b709f2184458089f10c2212dc27c93ad0d26339442687eb17462bb49b7817521b6140437686e495db184425b84f90ffa20ec7c38f8d15d92e8e3088ce50ffa20ec7c38f8d162d2c063088959096e13e49d6838312ba27c425b86b50c2213e461d83d323f52576308895d13e3087c731495d99ca45bc573495989f24eb4225938f12b22a1c56d8ac50c1a1ffc7af87db26e6266497592ff15292566580844b275a4e3c27c861112b21ffc7af87db12ba277e9988b0e92bb2cd49b992f913e24bac5bf49598c22112c9d6938f09f22c6c4ac8ba325ce1ff497593430e82277c08a810909724c624acd3ad12ba2564349938d0de2464a580c44b275a4e3c27c838316022a1c56d8a950c1a1ffc7af92ffa68a4bda580c38308964eb49c784f90c224b9c3ff8f5f16022cd497c8b7e9603184427c845f2662188c58052e78c222c6c79d934ca55b1bb437150cb900e432a90cc6ed243147c63f2881909b24fa4374c5010c261ba28e3c0d105461e128c9d38902f61b8c2978a0a90431a0c410447d88fa11dc23c92fe9ec3440423d83049ea7) (ReplayFast.packedGroup 6 0x25b45f6432b82560caa5d5c69b0cea0cb25c5d123099d2e265c48b8b096a2eaa5c4c4bb096e2e225f0cbe1096a30ca5bdc68516f5305e7698ec50722397a608cec109aa38ea607c051022530365938b9697ab1a1c950835d1ec503ee3ce885e81f303e407d867697a702bc05f81f0976f3c8c0f08f449763078494f4159833605640ce4ba389fa13a25c0c46707992dfe7b892a096ef44cc27e841296e308dc7a74b6d96222c9c5874b378a0a2faa595ca5d046e30b2581c08f03352b8e23684ea95bb163c135860515ba2b8c0c184fd1eaa0d5416186df03924232571cadd0b1e09ac3028609087e020433d84af082600941e48b030c4e18ec31f862b0d8a0a54047818f06ae0d543378ae2964f48c469d4b19a5162c72581c02504d60bcc962835106fe45c431f8aef811e0a52576c35d10592b8e841864309612b7633d881704d6163c3048605087e2a4c0408413004a2a6c1aa817b0c56030a54dc36f21092a5e27f90d49527023c16f8294950b43dc2ba846b082927c610f92ec93cb0e5454d498d86ba20da478c4bb097e2632461c4bb097e270a460c2fd090922ee22f84f7118522d6256909b094d22ce9df80ec8e93060c2774733815a02ac1c646c988ae11648b8447d89ee2d421ebc3d70cd211d6436826c87af1d241eb847d08ea1b2439984f717d11cce9e392048d931ccc4608adc88fb0f5c3a4860d08ea1b2423e84f7240a2aea23ec60d158e29f433f9205265e11f2364c74907ae183435986c909ee30ec41786bd07a6201c3cb88b324062c0a364c74907ae11d430686b30d9219fc4f29203152e284a364c57d0c1a2c9c58e45a38a0247fa2c0c2b507190f5e3a483d716561b242c086b509ee117c45a8a8515263bcc41085a322dd22d6308916f13e22bba2c0c58116311b2659586d107ae4e7c13686b30c1a15f436484f708be22ec7ae8821116a2bb245dc4f70c1a1acc8b787ff18763d7c40283d311662b8a364c26d0d9222ec57646c98d9223c457646c98d063bf4364883b0f1e4be45094b2b95d209b2593c21f13bd2c861c18f8c95db147c349847695d30e0c84e4add966e27c456e4adb86ba0e4a56cc4c903ca442a547c85f25411d26547874918092b461b9909c8e9309b45478ac30e9209b4561938f278e2ae43ff880523a2085c5234acb8dde42ba561c515220d2a3e1368a5189fe44ca4facde11d15264e0bd937691874eec42548c189ee30823a4c4f717d51b461c3817b06a518661e98bc28bdf1ab471645eb870a18cc371447987a62ee223bc6ef09fe43d4370444b870a4e2c1a843d784da0f4637784ff0a3243e2136c3d704da0f445f7410d87ae09b41e88c270d662b24307844b185204349168c2a87a30f5c225826d07a230dc25b84f904da112c1eb83d1186e043461c867f08ee2dd417985eb182e117c23c45eb85e611d223bc26d08960f5c1e88c3715a62cac9eb8ef287a313e4136847725ca0bcc17483d107ae043430c85ef096e1b44282845f0bd517be1e884b704da0f5c1e8810d08ee0bcc30c91070a0219fc34f867509fa060c277883910863c043fd8f730a8e0d6c0e683551e62066a2f5c67f0d661a7c88c883b107220644188f010bde17ac8a6470f8df60eaa368c6b3157e183c3684619896e1862368d16f16c118663598ad70c1e4cda23bc4f9021a0f441eb826d08ea11dc3078ad7157e12dc22f867f08f314144fa44778d6612dc9018b2f15ae398c10a8a6687af112c38782e905e60f5c23b8b23185e2b2c5b6821f1f9111de368861907a204341eb870f05e611dc23c93350cfe2b6223cc60d15da2a3c55e868308be294223bc6d10c321c3c174874915da11dc23c8b768e9313f43878675030613bc202810d21ee14041e883d7159e2b6c7ef46d187a20f5c38782f314fe2ba43418ad08c330f4408683d70e1e0bcc30c87490afa1acc460821f0da23bcc27b8b5e91832a3c3848abc8e9318641e8810d07ae1c3c1798675030613f487b84ef0a0210143a4821f1de62d4a3a4ca8f159e1a0c59046d18c1a1acc5b8461987a2183435983d70e1e0bcc5748619267645ba30cc3d107ae1c3c1798ae90d060434593857d0c1a0be43398675030613f487b84ef0a0210147cf86130c324c122c0cb65261e2b0a1ebc3d1096e1c3c17983d10e9204349b48b7f09f21b443fc899315862b7446188c11526117c28288210d3e15fc2c0883b10721f643f28f0112da12045558f8507ae041c5d149938ff218449a48b8113262d92368c70f0da219a440bc4fd22051b465bf870f05e60f443a4810d26d20ba413686d10d3e1fe427c883b21ba1e3c3ec873305fe205c2d2896c974706b45e94b7f8e922c325bbc21f25ba4402590c69f15b720ec41c88191e02435c9968f848e931c3c27c810d07a20bcc25b860d0d66480c359874892b34d8c2d445998d2e19dc2cbc5970b311c3e4ac870f15b62b2c10f861107a20434618867f26cd2bb630686b3043e1ffc7af88051ec12b6627b8ad895b71c3c4ac810d07a211d456d860d0afa19fc5018f0a95b718343598acf266a1ffc7af880511652b6655e8a97843e11f24dacb9b1fc226d24acc70f16461c3c53f8959152e19fc568c6c914292a5e387810d164d2566387844b16491c3e1e884b712b20f4438785050cfe13d4537869e932713d44c949f593ea1a7a537c45f13eb)) (q (ReplayFast.packedGroup 6 0xd54174835b0f2104b633d886d03222f8425981cb21362b7404885db00f616e433886730cd616442c98a851f3e2e8c131812d06a6060c0bf80b6825b0d6c2ad85010aea3cbc05b812d0c8505ce57f8b8917c212cc56e80911ff601ec33d820f044a0a342d98de10682233c0bd817f02e62f5c0988fdf1a6620ec3c792f71351233e259835706aa0ba41ad82ff0f221e5c7be8845022a04e47ef8171138906460e5867b10da176c46781870322133c79a81db166216e43398593210a44e2598c1cb2136233c33d886d030e073456e85db041e0a341ab835505d20d6c5988b97161e1e463c882fe96632cc4588917917312cc6352883b0f1e0bfc5914a6d8a0a2e320c8c1cb213619ec0c986c50c76061c0c885db1ff6354c56e80911ff601ec1a3834127b60bcc1ab828d04ce16e46c086710b22040c01989271246008c49048cf8396426c56e80910cf621b42ed8ffb00f62cc42dc86710ce619ac2c88593119e2a141459199166a30cc5364b35899e19cc338834102be054c79d834d21d2040c27e80b6950b0a441ab8645031e1b12467c0911ff601ec46789250066354c1a3810f1da1233e048886d1ff6354c7fd807b068e0d0459a8105021e00cc7a088cf24b62a1499c91c8966b3b040b5806100652cc60e5909b15ba024433d886d0bb63fec03d820f044a0a342d990af099e37841a08871020a06540c586c506ae0d5431d82e906b62864578cc0915e21404599885d0f1e0c0c598927b16692cce7b9882b16f52bc60768575161e0c0c3c68f01185a355492e8615180128663528b7d107620e43c78f010f320c0c50c8b2315e23dbc5994b23906e156c28080ed0aea2d3c591487190e2398c0b48033092e42d424680ed079937861798de10d360d4433b835b08ce00cc49389230046249441b89218c2a2482857c28d1ff6432c8578d52a1970a347fd818b06ae0bcc1a08d52a15f0d1c1a0816b05e60c741a8509b8cf621b4136858f0b72012c114900903fe18140c7903ea10b04ac610911f1f930afc1254f9fa26e4e0c2534f85858618e2562c44107ed2a5619a83408dd32a5456686e915893df63c687970f3221147ef8f91153b1a1c88e4875945e085443a8a9c9da33b441a34f5d943a0b2c5444b3f967a141459f40b79e8202dc019440789fa101a5d1c4b31ff601ec4928bd7006604940b9810f24c1101e2368181080e13f45d184eb082a06047a04bd5a5ee3df488e4b23a6062c8a0bec17d09d52e2e36084fd25292d3e9ce85050c2a2c5a5a5c67b14e740fc88840b985f602e48ab4a6d806622560118c2f1129072e2ed81ca94d72d2c25b8b4e94b7217442f87d9107a44147ae4a53926a29749db8a52864720f43ed896d258d072e33d886d039609b42c791310c1244443098629009a3fec804863f207e3c7404984fd032a064c0c783dd01560efc299832314b629ac89c4a5ba3320ba433782f31aaa30bc258811514b62922191c3bf068e0d041798b8b07820c8c0b54a6b971647e252dca2317aa28ba0e5c04d07ba2b74047867b10da3fec2db8a5b20ba18f4323845b1a0a13f40ca8193031e0a4405f81cb077e0eec7c29199185e0ba433782f306924a1c53684b3096204546ab8d5514461b2c5388ecf1d4a16fc5354a718cfe46b488241cb877e0eec1a3834105e62e2c91483c1065205aa093c17b0702076c09381ca94b701341ee83bf07763b244368ffb14e2296c16d9189213206540c9818f06ae0d5433782f30c860d040b484cf1169296e02683dd077e0eec012808f226221b41e78ffb00f60a44325826323321b043a48a5b078229cc7e48c2f0d36354c5c48be11fba05ec0b980c317ae111c2808f9e9fbb0d4c89c86431ec13f261a38341063e297a539d339011e3fec03d84b3099e1a6c2488341088e355461780c302f6076c1a9819906b604145398a231f92441452e8fcd8a0a294a7e4c83b10721e3c78091d5143129ce539923b14d9296e3a4919905d219bc179834f068230bc5368a5b1aa62e2425385011f3e28f425a8a5c9f3f156c593835d144e18545144a5ba6720f3c2598a5b033204145238f89a20a20ec3ec848694b7133c2599339039a05342588501148e441449a88430ff6151c52c861514b529c602683dd077e0eec018886d1ff6184c31f903f19ca0a4427e818f206a02fc2228a71250e3e161e0869b227129c62598b8b068244e461782e91aaa29b45118a2f15da291a517ca2f0a0a28b2536ca7314da29549618a709ee34d4436740b99e8202e431c4c33899e04940878c3302053d8e4b68b1c985f30bc6904255842a09527b0c1c909513d764b68a529eab1a6c1e04f3b94be133a6f0c69b24d90bd617a8de09e1f013480a4f098d3604ac9dc84ad017e0fda771c4991da7123433b4ed186823b06091816a9cc704940b44e3b815a02bc31c4c2f985e34fa6f0c2f70065341621b845a99cb0b041254cd3897e12dc4de4173830e062c0b5817302560d0261ec131095130661a38d529753493c5ad4ba797c230625a2cba90c2a2e9a5a1cb450c2a2d0a61bc491094605aa61acee30d963b42619c18701fa05a2617c2531a59288e510850514452f866098be096db04ac98584a908ce0fda42acd350a66071c42a4b1b964a2c6c2828b6c985b1b4c8c38c1d184f14146164c218d363e2260ccc190d4a302260cc83b0fb2) (ReplayFast.packedGroup 6 0x2ccc7c889250d0e0bac01983030b22119c3c686771e021a5c48e882a966706441758f8306052cc61b6835b09b62b741078b3118121fd627985db16fa1a7c41d87d90fe92cc61b6837106b613f456e84db09e6083c58e85db17ea2cc469a85f0966348bc5998b310a652cce5238b330a0a35fa599cc1f183a2d9c30a82371d692cc621a843709512c76882883b0fb2176c3fad2911431074e26d80b903a62f843fa8b13a7562f5a3fac4b309e604342c784fd041e1bec57f86e9200e07f40278045032e05ac0ba834d02560eac31f917d080a13747c882eb05fe1e345f58bf50fc6350226ec4b71669074e0e984f3021a163c27e84db041e1bec05c91c30dd2401c0fe8015009e01140cb8175069a0d3c1d483ab1a8e0d0c323863f22fa101421d888109ba3024352883b0fca1d5e8698bec89bb133c26e8bf50be32cdc6bf44dd8cfe441441d87e50eae17c497984dc8be32c4c2f889d68eaf441441e921525b62c1408489c883a713cc086858f09fa136c10786fb01721ba403f900703fa005402780450bb6065c0ba834d069e0ea41d58d47066e191c31f841d22fa101444081d318122df434f883b0fca434c58e8ef316d1074e19b8133071e2dec5fa8beb0a0a35043fa8b5b0fd61f9443187f71666151c1b180cf03a61d5c7868b31242a20fc6f54b3197ea04cc0a98beb0a0a35045ad87eb0fca1a1c43187f70d9a2cc45994b7b866e441441d883d0f1e1f945bd8ba39746434c5894ba3a1a64eca5bdd2db27662c1226dc6fb0cf6136c3624895877a00ca26dc0b905aa13cc27e84db03c6079c0c48b1b03ba176c08692e90b1e1ba42dc807f233209bc7648131112a133c88884af25c2104c21e84a8912b01bc314863f112a030a58dd2e9068529ae1de85b889b702e416a86fb09b60ea41d684fd09e604342c786e90b7209c41a6863f22fa065c970805125bd233e00d803125bd136e27e84f301720b5437d810d0b1e16e41e784db099e0d0c974836d02ea0eac85e863f222210142578881119e2f845eb91f91fbe12dc22e883b0fca13745f148cf899e29aa114c22919c1136e2ed80b905aa13f4279810d0dd246642c785b9079e1bec46783ab217a191c31f9111080a4b841ee841300a2107421e819702ea0d3c26d8a6b17c22c6c5fa8b359fbe20ec3f284bb21a62f1a58dce611636346c2a18d7a963714f4365853b1cc929ae5d38a539abe35fc3658d8089b70cdc2598153174e04cc52992670cfe1a7c41d87d90fca279c58d8a6b09b62f8a535c6cb19f60c245358e02963719fc34f883b0fb2156c6778cd914d706cc6ad873f0fe625b42874a5382660e3c5358ab9169e2dec58d8b351d3608545294b7b8d962cc43fb87e509b62faa5a7cb371ac129ae099838f0cfe1a7c421883d0ff64b6c5358b31164e2cd668e853f1af92cc615786cb0a8e15140d380cf03a61d643aa873919f20164542c119000e1f1a535c67f0d3e20e43cc8a6b14262c5c573923b1edd29ae33f869f10761e3c9d948cf89e6043427e86e904e2163c2dc8ec90bb602e41a6819700a2402c0af92df20c64b848888d3509511ba62c786050c1218a41dfd2e108250b561708298845333dc096c1351a3102e609686fb0cf6440c0c980b922120eb4778909a817302e4096867b2206063c974819304520dc41ad819509fa21b47fd839d05aa163c56e85b9232a3c3c1e7804d22620f740578cdd0c120eec1df85330c260d2433b867d0dd22f8457f9269106e04547c882eb061e1c5443286ce8dd319f41a18133174e20dc3748153119e34a2374c8370dd233a4467cab90e5f20dc3678b1b042a296a374d1550dd2343c66781b301d6046439b872f19fa29ac8528fcc85ab04b433d9103031e4ba41a18133032602e4114839d0bb60dbc127835b032a13f4279886d1ff601ec1369285011e02441488349119e0f3c1ee802507822a6c33e8c3705aa12cc0a98ba7083a2cc459a8a8519f12cd68aa8a851a1d2cc613692e9071e20dc2ad8b23220a184c41d8843245e1f643fd8449166206cc8aa8ccf01d6046439f87390fe61d644b6850f0a9a074c0668d009663441441c879910761f642ad848719d20bf418789e70a0a2d424f3c96d16bd0b569748c370cfa05ac08a82d517c22bfc4f38f9105d60c3c38a88651ee6247692e8bf50a0a1b3c30a8c1c85ab4ba420e867d04da09d41c78d2905aa35fc48e8c090d3e20ec3ec8f6305fa46bc5ae491d883a247454249af8c26185461389ae950b2cdc5fa42d59c0237c47048e151c36016c14f82d4923b09b413a838f106e156c5918613150a0bf45388a23123a34da542ce011be2382470a916500b60b560d480cd00f20b52467c12d0cf6440c0c9818f017208a41ce886d04da0a441a4826701224ba41a1819509fa3fec03d85b90ce216444678153020602da467d2e9068605ac030928084531bec1a983ab0ce60b8406b91950b7102e6096867b2206063c27e886d00f6012c80481ff06ae0d5411486750ce6023c56e92850bb616dc05c8025079a0fcc54d40b985f602e47a088ce94d72b3452e82151649279e5f08b7d1fbe064441c82eb27a1233e22d922e89830f2420941cba0d612a20c8c9e7098229aa0b9cb9706ba2d6a096c1cb21362b74048867b10da176c03d819117122bfc096820f044a0a342d98173259237840e681872272))) (q (q (ReplayFast.packedGroup 6 0x18ec0e9834109fe043405c867b10660f74374822702222f8414b829923320b141798a5f06b60d340cb81cd1a2d20ce1a082f31ea91ba6086863b07ba089c05c810d05320b1414b91990cfe074c1a082f326b6297a31dc1d309fe2e245cc910503a613fc5c483cf068213cc33d82f319b63d5422e810d03a60d0405c83dd044e044414b919905e613fc27e8f0914be05941a68196890312042f8c45f171904362ed810c89bb18ac42a864a877f18ac302419d8a0244ac1ca410d8cf621b42f8810d017206740c183bf17c10676136858f033a13742dc81ff10651376136805116964b841ee43bf84da163c086867b0d8a17c40e980b90dd2466426e8a2f0b722e2457f8bd70c76083c59a9111009e44dc1df819d087a0d3c1a6926914be04547c88f7d25ed28be05c81d3021a17c426e826d0dd2163c33d86c50cfa3e545eb8aad0c76444489b83bf145e10f40ce819f24d20d34095814b02e62dea26ec26d0b1e19ec3628b6d0b7218ec59a9111009e101426e4b6d84da163c33d86c51f2a18ec8888405145e13760ce817509b92da6688925519ad17c655285f0969f18943024b338d2e49b2598c07d00fe0d5a2f8c5f104d929ae27c8bf48e5f044402a45f18e5e17c460447579d6e47b473745f1821a19f42ed858f0e5e074c05c867b0d8a18ec302911104e24b842f88757145f16e40288a6a8be3466403f8925033a067c440817f03060d3c1a6803317ea2ae451780450be23cec79a81731a9128be2dc871b169e05cc79d8a2f1b012c9e27c8bf6945f1b2c517489581022252563c533110229ce0e4835294d729ac96f472f8e5e09b2517ce991bd609f47654a23833640040ce49e589f21532397c10d0e5e4b845a5472f821a19ec3978a728eaf013c803472f8e5e0efc2c7810d017219ec81f86050eae401c02791248eaf043405c85b925be0144892472f8bb610140e986a510761f942c7810d017202bc05f8629081e10f430291990e5e2e644f28b35009e06740ba875693cb21143d8883b0fca16e496f80511492067c0ce81cd02ea3ff4563472f8b1e18140e9872f021a02e45118b35009e067c0ce834f039a07c40ba834d14be1a9442287b110761f943c7883d17464b6c51789e527664ac47fe8a0c93cb2a341ae89e4945f4ecc5794a238b724b7c0238051033e06741a781cd03e20d3452f8341185e355451192b1145d2c6e05380b305cd2b8e1968a5f068d296e0c08ae28b5b11942d6498d9fe213b243ac0c11635215615882b70c091cbe086867d8cf64262086c4ff0cfa2f840e9810d031213f4360872f04da2e240e68b310bb6216c32586130c5621d45eb892503c2076c42a80c306b64e4a43ac4b3164e26342808b6d275519f633e810d0312074c27f84fd0d822ccc13681cd1662176c604885b0c96184c5cb885506b648a40b948559f6a30b2397cf6705620ad41aa467d89fe09b42c7810d031213fc27e86c103a61ba41378f6716620efc88886130bb61a9442287b1039a466433e872f041e21541cd83951eba0d6c9f9928a90ab1a9442287b1164e2bb4416835b06a60ba4179928b14463ff453a472f8d4a21143d881cd0b721c6c3978a491ffa2aea397cb2715da20b41ad835305e60d046178a228e37011c5db467d8d4a20ec3c78b99181a2bcc416887506b64df21e0c0ab278104363608b3309e613fc0868b3109fa02e437483bf04de444431e867d0d822ccc27984ff021a176c27e8b31077e163c2dc8ec9222218f41e082f30dd24664138885501724dfc1a6819700a2421408943c189e613fc08684fd0dd209bc3608b33166202e41e0867d966a3074027817b032d0f060e984f309fa13fc3608b33021a176c59883bf2222184c33e86e9233221542c780b90cf616e41e084cf1cfe375c72f8eaf1d8a00e40638253053e1c6a33ecb8917c22bfc4c686b102e62ab47c88c2d05d62174432878f0ffa1ec498b82fe87833b241e788e9233213cc27f810d04e201fc27e872f06b60d343998349032e04440198f23078230bc33e8a4914b61b3a397c3cf233213fc27e872f032e2da45cc8a49182e05746174b6996d205cc55c8b7b9d7e374413e8e7696d324d42808b688e5f3b241e788e909e613fc086826f04e201fc27e817b069e14cc06180e7008e00cc1e0867d174e2da40b98ab90e5e39da5b4d105126a20ec3ec8b6915da288c4f38e590a0a0b2c5464b6995e62cfc43a8ef290ab13cc27f810d09fa1b045998b31077e444431e86c1166613cc27f810d0bb613f4374919904de074c1a38b6905e62cc405c864b10aa049c5bd8c1d8dd201fc59a8015008a039c0614b7b96d20bcc27984ff021a13f42ed86e92332074c1a3858f017219ec2dc8a5f063e0d341e0819702224b7a5b4c1d3068126364c6819096cf0b2c12d48e9924e23f44928023106e0d744744b37817a3ea259ad0070dd12cce0e984fd09e613fc0868b330dd20ac417380af166a401a563d0d3158d2cd600e84130c7e4442599c58f0b7218fc8888605077a0ac42098b1b815e0b9a0e9c67b10da074a26dc03b22e5074e37d867b0d8a136c0e981e322f6062458d8b13099e354a598c62925a2444248ec1bf01fa04c20e9c4fd09b6083c37d80b90cf6074c8018add044e0b841129109052a0eac1ad8fb306da0d241a68343032e056c082810f028e057c5988be115fe) (ReplayFast.packedGroup 6 0x5cc5f58ed50a0a2fd2054c0b9021a015414c84ff0d822b742db85b3002a13f460488b3052a098c11381fd233224940e980a909ae12640b9864b078241241c68d4880ab015433e40b7a34e101c019405580aa16cc31f81d3021a0a2456e84fd116613fc00a8c09232e3c941128227041e02dc16d82e3124a02e405484d702e60c0c0158467079a0fcc0618bb102f6065c1ab810505d22bc2181d3a10c7502a60e9867b068202a4179872880ab074c27f84fd016e04341628015124a02e414b85b9233216445cb830300aa135a181cc0917ea2fac2828ba8816f16dc08680b90046043456e80b9002a074c33d85b1217a0a5c2798c09172e46641e782db05c60b1405b8105031a01441ee83bb1066135c0b98fa71a92121c1a484b31fb902de27f84fd18122e5c8cc80b7068205cc6a4834d071a05660dd8196816f24941798a5f06b60e041a6915d032e07341cc87ab1e0230b405b89af24b902de7b98685180101861a08a2305e602da011c67d05310056086867b10da005436281d301720c8c322829500fe098c8cc84d70046060c883878302b2066c293866f24b62ec2011c10d15ba22cc00a8061064602e40e9867b0d8a089c11283610c8a0a548cc84d716fa098c107886d0b661a8441d878f0be2466426b848100fe008c49384471731008e8cc84d716fa1a843fc848100460c0a240c34d071a06ec0cd430380fe0c0c223c36308ce0f341f98bb10336305c1a784950ced0c0e41d878f00fe23f4579836308ce0f341f98bb1033e0414181865d09010d862db80608647043433d86c503a602e41a082f31446191414a9199016f0d3452f4061802a19ec08686c50172191414c40258b26233a00ac4fd021a2b74459802500c2074c27f80b9002a089c1128361052a0b148cb84d716fa02dc191810d01720a54112822715ba074c3fa89270e1102de27f84fd0ce616442238b31016d1fd608680b9052a08941138add03a616cc3848023804623a449089228e131c2401593a08e130b6c107863b08ce0f341f98bb1204205ec1ab819706aa0ba4082835b143118ee8ab803302fe34521b0c015041e018427f919909ae2df4350883b0f1e0d842f8caff25ee06421b0c1d309fe043456e86c1002a0a24030919909ae2df435088430ff616cc5c5826300fe0894113820f004a13f42798361124e2e645fb84990c9611241e090490a9a15141c681cd182e21c4082818d0fea0d4c1c882e918222c6224cc07f206a110c05f838d09310d8600a84ff021a2b7436082890b662e2c030919909ae098c03f8225044e083c01281d309e619ec1b085f10c960f04824838d24720d8c23383cd07e62ec460b849510e219dc08282e9163a4a2c1ae8ae48be301fc3099035088620b4474835b09332e041b1436189fe1b048cc84d716fa1a8442187fb10761e3c5c584fd09e62bcc1b0864b08922e3c7cc8b8c86c700cc0bf939486c323f48cc84d700fe083c27f84fd0c2640d471d8443126a20b47de8b3f06b60bac6a98303020a21c40c48b8127290056012810d15ba01840e984ff09fa13cc05c8297053216e403f826723320b142bc86730b22191c31f84d716fa111c05b8015006a0c8c26b807f0ff20d845f68b5d0e122c421b0cb7d0d420b143fc827509021c441ad835d06be0d841a9817b204210741b18c350d963acc24c8dda86c720e47808a6f06c5126602d927889032bcc59d85f11041111e339867102fe043c092c125020500962db802486c72d8c9038b64804b01840e984ff021a02e414b829923320b1426b8b7d004a0c8e5c48be103220d74388402583a613fc191859100c2043405c82970532098c1de802500560f3c56e84fd09e609d45d390bd2332354c26b8b7d0d4220ec3ec863f0c8e0b141e7867b06c6111c082848686c7466426b8b7d0d4220ec3ec8363020a12021b1d0bd233234841e78363007a3e22191c3cf00c2074c27f84fd021a02e433d83dd044e0444023829705324664162863b17c22e646a984d706461ebc1cd81cd032e05a41a78499091a16c433b463b817204341ee822705320b1414b919900c2074c27f867f0c762e2438884d70dd30d740c8463b821a02e41ee8227052e46641318299008e044401a8015002e2b7427e841900c2074c27f84f304ea16c41b1c4d7058a19ec323863f06c5135e1798c2086c70f3c1b18d53088f441442187fb10723c0441d87d9088e42e44f38547039a065c0b4834f1dc5111e42287b10a02135c2238677069e4c240cb44478916123422343639d9218ec88288430ff604cc49a855b168a2d0c1b18547039a22840b490b51bb118ee5368b8e89af126424a844782d2111c5d8406183a60d0433d82f3145e074c0308927068218ec08680b901520152030c1d306820bcc33d8a2f09ae19fc08681d3068218ec05c806101530434112822715ba074c1a082f3166213fc36080b90cf62ab433884690dd23d046f080a9206a116c42a4aad82561a6c17984ff09fa19dc78480b702be05fc081406185e60a5c14c85b900aa4664162866b00c2499438844d7821a074c1a082f30c7602e433d88fd09ae1ba4517c5910e512156144864a8e531a6c9de46e985e62cc49ab805489af0bcc0bf810f0246498202ac2f316620a5c2dc8267233219c43358055006605fc087872880ab0bcc088805502c2053c26b81968c77)) (q (ReplayFast.packedGroup 6 0x49da52ec08100fe182251ec5051aa928563e08a909407086493a8fde93db1aec61649c58a52414a4e1c6c30d7e13242bb49bf858618120b7c803017738cc32e85aa80c3014c4df80bb00c212cc08286630cce245c67c84ad095611040b789c30cf219ec35f85e30baa173c32584b301c619e46878a6d0cd2078c1a0837f14bd270e36180e12722198c334867922da0e8c80f8a94938332643238c9282df12cc082816f01b63c8c023847b1961014e03080bb029626fc33d867908f627044e184bb15fe30a40298a5c938719e457f8a3b00a62f424e0c14b0cf619e425a84b715fe48ac51e80538432014a4dfc0bb03ca01824d8c6831f764bda4d2ca15163e085c53f45618b8a158418540bb88f602ec62a899d8cf60f6a4c4ca03261a2b22441c65d05fd158638a881489031ce43ac8b7a87bf198c33384ac83d341e47fd8294817704143618ffb033d018605d84bf00c1077e0c192e880c304ec67d810508f619e403083471962322c62881e90ac101860f580612096311a05dc0bb0cf212cc677847b138a19e44d2867b13da262410c88830d861afc1ef81df1a350f7e36186bf0cf234640298c1906863d6c0f585770ae20eac1ba90d880a719ec6588c9500a60f7c11640bb817611be25d899c86c312044d840bb897611bc23d89bf19de19941b0867f017625748ba89c111e2270c1358b4e937f19ec25d89be86c312cc48b8cd306c2271a4acc61112b10d86361909d1f362b2c88582c319f20d826a3c1eb0ae134ee135914485fb0f9425340bb8af61a0435080bb10760bf440185aa9a670a7c11f47b58f6e1ed2444c0cb111226d268ec57b2369346e29085709a331b0c35f851d08ae15b21dfc665077d345e3068f3c9a2b14bc8544a6d99f2245c331866714da030a5e8c67b0cf248ac5e84d0f814e02d422d4d07808e404a67dc679097204245924cf98cc6199c0de81b9095533be08286c3272133a63348b30922f198c333891699c30f6c62a4cdb87ea12a266cc6990669333e34493dc84ab3fa412a41b7837a06dc7a54c3b842e1d0a1e4c3c909ca106a61bc0f90065256610f8958986b099c1ab4c3380360f7a616c21912b10c8e2228322984f1a4c29886e4983f111421e90c094e7070c5394c1d88ca130260cd129068d305e29f81d6982307ec8664c0d8d3604ac2564be1a60240ac7b64bd78a0a34ea086c04102191a8e25b86a297ab461425d9328976f16545a7476384fa03243b142d38f120b4a596c62521812a460d380cf0e5919462828f010fc619443664a75a49647d250dca651436087c5044973842a085c59648e391c62bac10a8a9091c7086410b8a74918f25cc463821f11c52ea621e921a8407080c81c45cb8b9619da5d3c07700ea36a25d1c1351b210b4603b829d04ee0b425c5c0db037207c25c4c6f50aed2e060e38f1896f7033c83842b984060ae41244a2f945e093c08080bd0261044e021811296db036c0f84011a1a20fb40058011045d2d961fe908096c7183c30f4b4b886210942a24b4580b2016c1884b3b86222cec02c906c96870b0412749599686193c4ac4b43a6ca1a8259fc41f08a10f2e33884eb09de0f2c9c14b3b861a0c440d88118966b46847b94b238d261b842948b1d887a104a314d2d10c52180a274c41109d12c6623484ac8e9315f4403881d0e9216a2578c2e10e1d22560298894955b1a1c5ea4a6da19210d42534a5b84de098c1364a2f840e0932511c1b31ab5286606f805f039240a24f3c07f0572030a4dac427076e0faa08fc1b3023d26be2c78604926b189c302492786b646a2492c59521d5248e33a83528dbb19bc33681830dba43da490c42503a2406247ec0d1073523a60c18352893310bc0fa8498919f101430148b3a54203ec7a748a19a5a16fc6a6487185e643923a4c749041e097414848558c4e4442429d0eb04d64caa2ebc5d719c91dae0fa876b19e120ce01b90fa8feb0a8c8d5478b826a35ba2f5c6ed0bd51d2630693e88e23183490047098392341a374c0c9233d19f6063904c888f1bac223464589fa296a226c05b089918ee02c878a8be3068c7bc454b80b2152a24cc5bf10a6015a0d5c0750355120616f82d90185111e34586e10586485a205c4c922150e6626686ae86c3038c7eb43338c6243ca191c2b723010c0e1be837b018507f6282882a83a7023c89d4191863e19da0b9c675223d007e03e807f016202cc846801e824b455c019810f02fe11a4092410d81a6024a05cc4f7171902de27b8c3a815313f405b406183d642fa02ac4f91775008e0c88f90802b176c02a81d3002a043405c867b10da008c1138f45099e0d1c0304055802a13fc26781d3068e043402a82271e8a01860b984cf068e4eac6a9405580c2043456e801509fe133c0e9834701720a5c14c85b923320b14171867300de02a40b981fd06b601541a941fd8cfe13f427f855b16461c4453689b480c3043400a81d3017219ec2db8ec9181e13fc2678347052e0a64171806f015201840b9cbd71aa502a62678be1183101868cc84ff099e01540cb887717a606e40de8f1d24d2354a02ac4ff099e0d3c1a683331aa635243748b88802b043405c8055052a098c33d886d01520a6411381fd233201fc00a892503a6018426b848106c6119c0b981830e92102c5d8819a82e730240b98d491e4602ac05785330682) (q (ReplayFast.packedGroup 6 0xff42f687d090a3367441ac1671b2119f60d2867c845f179430f41f3853e016c117872b0f0a07cc0fc87f104ea363430f834d0bca0d2499e47598c3e179420a473d8942367a33ec4a11b0517b63dd83ee8b9b07142e68131092600646ce83fd1b363c5465f45cd8b9a36421cfc5ed1b0e41140a580fd1b0a06b46c9839f01b632fa2f6c1a31b0a24742e6c14f197d171e06e852b890201ba252c01d1e3512060a78d9084bf16fc1d8842f07e107de0fb827704bd11460b38fd087bf21448089160855317342e342a7a74a451c9bc42458dda030c1999033215105f66b483f91af105c629f8e5682db184455d416b9dfa2de2090c57b0b89046e29580f0822f129433b40f189fa05f2029c6ed184d00d6170803500a6346c62385ed18a2014e02980350cf20b84078834702c2338c6378061191903c601a8c8b01e245a465b40f18e7a014e01a811705c641840898155191500d617182e1006a0c1c2288cab00a5021629584ae80a70b8433c8035060e0d046398275010a319c22880f118fa046c0298c7081e319f438e87390f1502161708035060e114417180411e4500d60e682e104ea00d40b681711a361144621808502d2310418d90c7106a314c61f873705160a3c7e38c4d02423122042c2e102e2346c099816d1886191c62d845102d600d403186630cd20b8c16d815f065e02142ea8d5f049603c4018841d07ed0216331866902da0b840b8845102d6346c0af832f0266310c3238c5b006a018c1718c57084203c46af8245010a013c861408582e230fc3238c5b019e05b4621827518920a5c01c834d010a407462240f1834a033c03d828b03163134622807701e23ec431d873905521d6463081d5210614fc62f417182d6045c6b781cd0d860b8c7f28f2282db05ac17182e102da019c08d416d98f2346a0b5c11705c205ac0b8816d02260f7a0b6c16b02e20b8c0b6806703d31cf465b416d839a05ac0b8816d00860b8c7914171839a0b8468d8c5902e105ae01a81cd0cf6198c33c866705c20d1c1a08321063604cc0f48c4302d6314c6088c49054e357c2ea84ac854f09d41458c4d031607dc6bf8c4483d3191c848803505c219e41a0832103d231b40d28c77068e04cc63a8481023907a6848867905c200d41a0831b064209d40308c8118d632f441a828b051e1cdc6548c9b1f8e04860fb82a6806b0b8401a8c4b03d232946509091024107a66718ca0806b00d40f48c5898f3054c6284c5985c2346c095845083d300d417182e100ce046c1ef814f18e600d417082e300ce046c1ef814f03d10f7e33c834718b207a60308cb68237073436181512096067a01ac11705c209d40f4811b006a0f7c6718c7d218e31e46b7c15d0225338e33c8167068d31e662c816718e50f7e6b7816718cd00d601a83de823700d40f486630cd20b8413a8d1b08a2310c62b8c3f02660cc40d280c7218e31040af8c5d023a1cfc3ea811b15ff10845b2403583d21b0c33186690cf20b8413a8d81068e0d040998335006a310c61f8073018e431c6208aff02be31e462d863f18c20ab46eb4c7980ca199c815930a806b0b8433c81e91b020d1c84881670c8e00d2634c01d07ed00d613a8c6b18d200d40308c6c806b016c13a81a500c2318c31f907918f200d41568ce298d731ac64090c718ed31a66348c75218e31fa6c0c6630cd20b8c1708275066211446338c7d218e31cc655c0431e4507a60f486630cd20b841988ffb08a107a66c0828b0c7e32ac323867905c20d1c6ec81e91ba137660998c43189a316c03b80cf1baf10947db41e9808207a26e8c67b0cca198c33c85d90bc5360631f8ffb18c132ae15282ad195535fe7d887371f8e0a9a6bec3db196135ee0d2811c9adf19e41a38c669a8719e49514c718cf2479a62cc679068e31ca39ec06118e5045e00c82e31e46045a090c06118e1045e08b811b8c8e316a08bc019005e19ec1f08121022e0b841718c550c7e3184212811a8bdb05940ab826198ba0184620411b803235bc228812318860c1c09980e90cf619e42f185bb04c2315c1d883ed0f7a174c08d42618246008401386630cd2175419a83f522d9048608b82e105c600646b78451024600bc33d86630cd219e41f085e318aa0fe41ff8c5718ba175495e411785c20b8c00c8d6f08a2048c62183070cf63514624813301d200bc33c8c4702420f842f1863f034a045c62a85bb18c21cf41fc8fa118ae175462582ad03ea090a090c2e105c6098409044518cf20d0462842618032043c6b74121988e033c33d8d4518920b8417180191ade0b6c6a1863f18c2109409087cf08a104866308c41005e008401386650cd2199c13a8fc71e1a19f461f828b0c0a313415481f704c217b462c843d1e6e030c27381210205350e62380cf003235bc0998c5f109214fc3e9875b1a8535be7d78d1a9ac33fdc2284d5fa332465c14b4d1b8cf20d1c6284d19a18a0472687c163033d003e7d2854b001e0faa67dc35703820d4267cc0d91a0933be33985fd06ad334e33b83490c112636299898d0185324e0b38fce9833037c7824bd1941e27ec5184b4f81ba2c7e0b3806e94bb400c598826d0ce6297253aca752171263605a80b1010201f44c64aff80f601f40ab819a803f00ac00b801e9593109c8f44a95a19a065a548c7bb136929fe03f807d210d29b603f807d0706) (ReplayFast.packedGroup 6 0x42f46388d950186407c1d883fb056e362c6d08c9b0931071e7c9904901be10dc08e8d9700be02146ca83b107f607dc6cc8081018636441018c6d1b0e03341628d891bc2360c0d283c5085e368416082bd1b1636341498253038d0f162a583ea83ef04746cb8d9507f6080c6368d87019a037c03c84271b2237846c181a5001d071e13b89fc823b047400e8f1b037f007483c8d8f040631b46c380cd0786366403c83bb1b2a366c20f848f1b3a150c1ff844f12221f3433e87c6835731cc6c4411d958a04742ea8d8a8343021414d82a3037d047622084a11b06126c56285bb18c606846cd811d09e2173c2e48da1055a06ac0068d850696364a0dfcc111b1d04760d08d9b084a04720d0c4a1023204766628da0823331b46c38d83034a326c0fb4085834204746c585d31b361cec6cb84f10232367c0e381c90386360c6c98d8522b20aac1848075037e021431d41bf8232367c0e38d83197e31b46c3873b1b2e04e411f4119997e174c6cd84f10e76365c08e8d8b034202fc0558423023204cc82b8faf1b1200741fb85bb037e219c6714119997e02ac08c852b1b0504662e98d9b084632fc6368d8709e21cec6cb811d1b1604640e08d9305560c244de85bb226e366403c8fb6823332fc08c85d31b3604746c580ab078a0a7c6c78d91169e367485d83ff1b290f166c285d31b36108c27881aa8233174c6cd81190846367c39d8d97010b107c0428d988233174c6cd84f103420f146b78d87197e2c7c6c981c5038207246c191591b3e2e8c08c873f0faa21225d1c1bf0ba6366c278811d1b160684055813302722e8c6ce9057169e36244338d8e963f174c6cd84f1078a06fc6b78d87023a362c02d81a1055626f46c181c70eca367a4dec11d1b16174c6cd84f110af0aac00641bf8ba6366c278811d1b1601d404d8d85037e07046c1800d1b2513c60678d7e878b16ec65f8c6d1b0e1cec6cb811d1b1602fc05583f7226e00741e28d991f5e01e409981291b0611346c981c1039236142788d9f09aa2ee239dccbf0e76360c4de815110ad2a461fc907e937b174c6cd873b1b0606e46c381c71b3e14fc6ce856f19520ff409489bc90af02ac037473b997e1cec6ce80ab163e364239dcd7f0ba6366c0678857027204746c58d7b152237422e9ccbf18da361c08e8d8b0c8e363c14f80cd197e02ac08f811d1b1632346cf8cf10ba601d40038d85037e07046c18d931bb20c2439d4c8d991a071c6c14c8d838636140e48d93023a362c1848fff0e771cec6464cf1885a375c6cb4c8d9b2604746c58cbf209236246468cf08ba732fc08e8d8b00b6068481885d31bd6376c6c14deb815614aa6f0c14f00dd376e65f8c6d1b0e04746c58dd922b207042268d929bb3068408c4c939b22324c6ce4dd7886210a46d08d99078633126e8c3091b2536060668d7f9b0e35be6368cbe952306840e281c11522360a622cc451b252a468ac81188903070c0cb411d815602f408e8d83197e2a44124801b09023eba548c11d1521338e2ac8d8e823b338c08e8cbe99c702f4124801b015632967918cbe823b338c2dd80ab0ba217546d08d97023a047e099806e823b10bc05590bb1b2a0c1c6368d87023e366c08e8d93194a357e0668c80823f10bc1d880cf07f232941f68d930f7a07040e485d322b2047c6cf4ce3815602f48164cbd838a3d82654cd9d197e31b46c381391b0606fc0cb4ca583420abc21789438a963edc03b800b1b1a0fc42dd919890af2bfc3ea873e8813038481b43b3883e0ecc20447698036092a08ec2bf01be31b46c381a51f263c8c6ca801b0762092c2dd894302391c1e85683f684870b0c66284430056030a006c1b100b20c243b487270e0e1d9c00682428ed3001c00488568ecb108c80b423f891e36720fbc2ad01be08fc6cb843503ee32942dd84a5894a3c5a0fbc05f0eca1da47e385d3023a046418491591b2601f47de81c122ba36240618d8d056a07dc6c74ca5a44e3ef46c4423f855a16fc217823f04be0fc46ca83af07bb011c1ee423f8f7a1efc2e98fa10232003411f4c9b81be3ef46c48c8d84a632063238d8e98f301146c482531b1e171c6c880dd00de05846c38b4f003a33146d082ad18f2191c6cd4c799b0601bc09980cf18f210946cc843b226e1a5c0d58d85241e30742554a858fa21f3439c8a8498f3107c03c80cf217601bc7de8f231b2a362400e8cc51b4231dc6c5805b055a094c6c88d8f169e053c6ce8d830a860ffc0d28f2098ef17548a883f698e3005c0538f229823017c06e80c296cb069c15087c6967f0a7c1528d8f204e3632548cd910642360a30bcc710c2d1f260d28c108c2f033c02e841f00f2185c6c7820315221f4439381a9034a367c6c18aff0926367230bc0cf083e156430b81a51b06054463b4617819e0edc20f861707da1eec3e88b3e8c2f185c6ce8b4f1b21185e06783b700ba107c03c8b650f9e1f343e487c70812185c31f8da098ef36745b28a910fa131ce41a8fd084070a6c14e829f054636346c582031b4131c61fc8d95008e0ff46ce88351e8931be0b0806e98db23240b08d9098d70c846c84c67885e0fba62cd3211e45313613580ed189710f41e44c4586363642613c28910e9153e03b854e9823124c6c145ed84a6362465f84512092366a228c5bf085e034465f8d9108a23cac6ce8d8715fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53c6f081311e8a02bc24f8319003a172208bc1171b2a011c6c8814f1e89045e2108c6d1b0e13c41fc83b10232124c6cf853f022d04661d883f918da361c21084f11b3a150c08bcd9118da361c008814f1fa6364c1f583910f7a1d6c0eb4103834a0f1207ec83501f9040621083f920a903f66368d870c2e3664210855900de3d140768d8f015a02bc00d801d0f7e0a8c12587f10b761d62074cd9701d2362c22885bf1b12489c10487670f121fd41c78ff91b2103a607487890f7620d4076c42100de488c7a280ad1b2a006c1fc83b1049616ec1f640e998da361c3fa8847071e364c6c8831b0d5a059c1a240a3a26e42ac1e38602813f04646c540278b1e16e2010c3bb19890036006834d1b250046008817f1b0900460138021002205d4017801922ae4982035cc6d023a04e46c34057860e0932008c01100ae368415e80fd058601aa02bc01100ae363c07e82b5056201ae07f835880af015c6c58d9101fe04040168321054a093202bc011015a006402b85ed197e01ac6cb40579b0203a46cf84310146016c07e8d8500ea027c39387bb0e563e840768d970b7e48cc02b40ed8022030408080ff005e318c2e440e9889a016c6c080a3002203f46c28075013e1cac3868fa101d2364c65f8c6d108e361a074c2bb1b1a07e402b85ca814703f41208d84802303f46c2822f1b2e00440d7873c8023009c010808501da030c0088d870626048c6d084091b1e109408180c50932364c0518d8b01fa361403a80e903e500460918da1089a0042074c22f1b2e03b401780e8802303f46c281a301da08bc6cb802f002203a62dd83f68023028c6c5805b01fa361403a809f004e008404280ed01860314818874f045e365c0088d990206040407f80e9005e318c2a78d8d02f2134420d8601022d08be0918da10206009c010808501da030c06280a31b1603f46c28075013e16fc2178d6f1b0e068c86892348023048c6d0842b004e008404280ed018603140518d8b00b603f46c2807501fe027c07480111b2e3d241178d9e8023048c6d080a31b1616fc008412381fa040407f8c63073e048c67786768247048c076808501fa03fc24c8d93073e0edc6cc8103004e008406180c51b0a027c0748329071a0e3c7ad8d8f05ae1e1c3a5918d0946367a1dbc5ff06ad0e7e09180ed0932364c08080ff18c60aa47c240118206009c010808501da030c06284991b26028c6c580fd1b0a027c0748427073e367c0088241834635fa008c0750482004418385cc873f016c03a822f835e40c43a7918c8247009c010808501da030c06284991b26028c6c5805b01fa361403a810101fe027c0178c630d8e1b6c36f86771b3e06bc1f78d990852135481887ef0a25040e076810101fe00bc63181030b92365a081c027010a03b40518d8b020636842f68d8f182232fa081c02701da008404280c30932364c08080ff18c60aa40818d8d024618e431e85ff1b36366465f8c6d0c2e361a091c0ff02020aa4017802d0db6110c33b82730b3e0b8c2d98298820703f407f914281db03b465f84f11b3631b46af8d8681db12646c980ed1b220c741cf40ed883a028c6c5805b01fa361403a809f20621cac3a787f102063684091843b087a365c2df822f01d9048e07e8d8500ea027c20e80a31b16016c818874f0206368439387bb015e12646c980e9003236648c68d9f0882365c2df83b707da32fc2e681231f5d040e0748445087e040c6cf45cb8942365a24cc0fd06b603fc1a9444d81fe03f4218842f1b3e3d246cb40a398d6028a152cc630d2e172a051c02d0491027e04f829b005a028c1244103a31a3662051c09f014636841578c448147027c14d802d2071027e14d8021004e00b40428d8b053e0a946c78d8d0932027c8108272813f362c1528d8d0556364c1a6802f004e008400c9157055a36840168c630bfa027c6cf846924de128c081409f9b160a946c682ad1b4217fc6cc82ab1b260d346c2829f1b1e009c24c802122da361c2268d9b0146027c074853f09aa46346bb87528933362c1568da1087e36642228d9f004211346cd82a51b1a0a7c6c782ab1b2603a41a68d8509aa46343a987cb1996365485e8cbe889b0ab46d0808508722cfa221c6db0bfa19da20fc6e10cd6180a1f7c5fb08290f26018801b07ee02bc65242d183521d92160cd8b0ba24662149c443010a0adc608801720f1090e03c842309e231b46c3805f010a04e42268d930526363c06e8242852704e402d81a9053e1c020d5c4f100b631b46c392231b2a06ac1fc8d9f112e1d92104cd8b03ea365c02b876d0ece3e843e0842f055a16fc099805b18da361c12f83f107de365400580470412367c0e38d9b09e20ff439587c91b3908266368d8703521c9c0628f2283ef1f0412f41ab98da361c30b8d99087a020404281ab1b1e037480f863f1b1616fc6d041ab8b7606ac6398d8904a636446c5816700de3d140568768835731b46c387c90356080c16285bb18da361c30b8d99084213c402e805f18c6083c14981f71b1a08246d085bf2332362a104c0ad087a17fc71d83c90db2082414c8272852710f4040842109e2017404280c30526362c2df8da121060af46c98d8d07220b42149c08513ce0b046c68da100ee09dc8e341c7838e324a0fbc07704ee1e120e3c0df086e04746cb805f010a41246c481c71b1e) (ReplayFast.packedGroup 6 0x92a074c1b1061233cc0744a1d8af608642d5486990d23cba076c0ed1e45017e02f8043186d27864f08a1d042e08645444a918dda192c37080df1a09064617a81908c1702d420784ed09de420c338860a950b19c430141b9838a06e48518b3686471b8c19186e494bb109c81289b494771bc49204a0b97fa184455c49fd8d0a14147b945b38b660e524f3d1c512c127762618140937b12ec35249438af24a32492c7f70f5a073c4928f7a924f39fc76282531d5d1c4e38985f4924b249c2a3491786b60ada460c20f0b7122ee21f8412916304e46664897872a3fd47ef4869958a21a215fc173057e070208ec6e51596047488548918ce60cba3bcc2190ef1220e4418bbb097226ea441c4b5097a272a428c62713891d3e2979166823b038c08e42ab836a1d3a074c2ab01d117d627c85f4908f06f484f4835884a2c02203c02d080d0f5e2d083d68a931ac42a44427884e4162360c6fd0d811fd62108a908f971bb487147c981ba31623e3c55119f11f068e78a5c8f7f0b84148414982922e2a031c06313cd1ef63498d148f1301cc5d347878df6282a2f9c6b10be51e0e21e8ac68ef31834448476d8de645aa311c4f90c451da635a88b087870f0c4ee44078032101a142d3ad0f0504de3088284825b04dc096476589ee2aaa3b1c4fd21f11d660ad8c188ea7032466a474f855e3e7239fc13920c907063368d3882fb07040be83fd07f6359a0e0c1c11ac60ffc6b8473d857e093a39dd00f05311c3e3ce830c8e1b18b46df470186e62bc236fc52d21511b6e170900f05a91b668cc835083af1bf427f913f03ad1b5627f8f6489b3117c8e584d9020a4d3a360c4ff1a8d19f62bd8cce823b10e408e464f8df24bc20e3c6fb038d18e612987628c2f1a5c25645fd8c1a184455145fb8352069c42c45ed8cf21a3460e86768ba701dc3bc420d84e208322e6c68f0676132c37986ae8b9713fc2bb45c78dd6110a197c32f06620afc03545b39eee0c322b3c36d05e6445a2a7c6831fd9152e1b9832986524e22295c76f04ad144e10c84508a23204466744f19d460fec75044a38fb223044184451905e1af4403879708a11266308821f10061e3c228c8830b5111362bc864f23c6181209fc059027d110e19d84098996468a1f7cf5b0e1d0fb68218608876f399c73b83091c390e861db819b030634d40cf83a110da245c2649250879306940ea43a1858607241db819b030634d41d0819f02fe01f443690d91386044c31f80e6876f13f427f8d3487431b7c0e482c3088a420c8ae807d211a066c8e784fd1fa90e7e09d8b7a86b30c0c029833286531bc41d483a706461b8a18fcd13148509e602886a707c1020e04182790ead0c6e19b8fe28633189c6df43138866104a16bc19b00920662160c04f1fe50af603c8ac8856f189c152c69325590a4e282914084bf146c07842498432081c182424383923e32120c26b052d08fe3068be8847b2c545098a7d1aea2c5a117c62512490826315907c840f475c2d54203810210f48bf41f9939612dc4e941f399ca18120ebc6fd221d071e17083a6838305f46b941bf8cf21a3c37b8f7f263e0cbc1d385671da506be92b8d1083574eb400a41a38502410417f41a1819a1e120bcc35d27490566135860882470c7c1d086d50719047e35a88ba823b0b0c8c14011819a004208cc6c1033d045e0e081588207033c85040fda12a0cfa076c0ad049103a6184823c813f14fc28840858ad23cca006c00d197d019603280c300560fda035c2070495015e791915118d100461518726801b015c6cd80111b0600346d0806b1b2e173c6629137006200740df8d990bae3d146cf8d8b04862142035c00d1b4202146c7820300ae366c2788c6d1b0e00446c181a500b210840358d9d013e04cc9118fd11b2a36241fc80e90e4e1eec07681011b16094c0d540e980ee225c6c682530581027e6368d870022360c02b8d9b09e202146c7820300d6367421081a501d2027c00740e9810a363c10180111b06015c6cd842118da361c0d284f100d6367400583c5013f0fe46ca8835244501ae21081a502720ff4035800b001d00360428d8f0406015c6cd84f118da361c0088d83034a0164212800d1b2e027c6ce8139150a2bfa04fcd9700ae366c07e8d8b0bda03a2035c13907fa040a006c0571b3610940428d8f040613c40088d831b22027c6c5806b00ee01e403a8d8d1b32361489b85bb001901ae0088d83022e367c035823e822f015c6cd84f1084a00446c18059010a363c1018c6d1b0e069429f8efe813f318c2ea8c77040a0f241e387290499021663880851b42027c6c8408580ae366c6368d87010a0a4c08b8d970c2e366204fd0bd1b2a03746368d8718e2015c6cd8f23023e2d3c00e8d9d0a860ffc04f8d97023a31dc2b78118813f015c6cd8d9d07fe10942788c6d1b0e00446c181a507ca185c1d883c50952366421e81a080af320402b863d1b42004406f811f1e46007463b809e80af080c6c0863d1b4200446c18c6d1b0e037c08f81c71b3e10c40d28d971e36006c023854b1b2a097c1d88d8b07e216ec02b8942802300446cd80df0a5500466368d8718c600440d481a70346367c6c98d850942128c6cb86171b3210f4273841306964842008c0110b8e363a08cca3b18f2362a08bc43f056e3042008c011010a318c08b8d971b22)) (q (ReplayFast.packedGroup 6 0x151c2808c80851f0a3c8a44d8b93de26b41ae89b686cf0e441b34d89809e065a6c3c53120a53616341868116e5360e5ed828919f5014e1c380529b0313e45f74cf9897e33e26bfc4f9160d35ee27c8b529aef00bc23388b4997b077465e83aa816f0b8405b4d71a70e00526b7c0d90529358e3c687991e9d068677e88450f622bb421892b115b606a40d04d5f8d060bac08484bf23c1351e27b8b609a73012c027819e87130e243199218815319ec2d6859301511bbe85b92cb0ddd07ce8cc81f29a631a7400a4d15820a2dda689c61324312dde5bb896499f312dc4f14cf385e61b6452f411b88ca046a678c4f7147d338e27c8a4099ab4cbc5094ccf815602bc299414d82ca05341984ccd86fe0e040614ac985222b2414a4c7188ae030a61cc035166d11de23b8bbc88df12fc23747318cfe13d42828730978307240614b77a1da492259fd1bd088a36fa08ec51f02391bbe28a9314823b1bbc08e4ad9870625921b0c44506c10a961bc82a4952313e477d49938d621acc61c459988ce16623a4c60d0e91245637e81eb075507be37e81ee83af07ac8e781d70d811e1e638855a8e5f0a5479c8ac883870bcc0e183528a5f42b42e444b18c7e4c0223cc6930dda2452194c35b236d0a9634a83370651047608e86e084bf14bc06141c5838a12c20f6c37327261e1c0ee8af11325015602a8373272602dc172808c816f0dcc9c986f1270202363de82a480ab2e140f6825f016e12cc02a8bbd0f7a0f6c34585eb0cf2107c9d68b3f0c4e46c43e58ad926020d6c1c18387169208ac4288f110eda030c1a48271058a2f040928a91011a1cba05bc1ed04be1ef402a868b0bd619e4376841f275a2ef459f862723621f2c56c9301070e2d242808851018602dc3ff915f1e060d241a688050fb607342248bc10c962ddc06b8603032e15e408285a712c211e259fc41f08ee2bec2898a3695b3189c13588512601097e0f68ad904bd179e2f38b3e8a97179c2a5411d8bce0472191c5e70645182e2f3860a8323179c0c841d78bce075a194c5e706510fb62f383ec8407179c10145978bce165a2ccc5e70b310fbe2f383ee8413179c10442a58bce0a92665c5e71f7122562f38894848b179c12243618bce0d8265fc5e721f926362f3898c9953179c9374be18bce2f82652c5e727450cce2f383328153179c05443638bce0d8a092c5e702492ec62f38bb09537179c54d46c98bce1b2217ac5e705e91e1e2f387869947179c8ab4c9b8bce4e52649c5e7204532362f3918098f3179c8ae4c738bce45c260fc5e722d92f6e2f39020979f179c8674bcd8bce43ba5e5c5e721b12f262f390c8978f179c8414b4d8bce3d6a061c5e7018500ce2f3803295b32f0c25b8bba84bf2f0c0f68055177a1a4c37693ad04be11dc48a8b4884bf107c3ff883d1dfa3e1c12f8501168e0e0c9b78f8d02ea047c5e540b78e2e02da48ac62704d62b6212fc6ed20be4b345a641ed84be147c5e385e7099a4c04959863d070e15bc0f6891506652f1e34586ed0a3e131c966876c95b32144370425f84be13fc56c425f89fe479412f89bb17862e1c5e3425f8bce097a5e3cefb15f502de05b8bc69783166c95a4b8789ee2ee25a4c6111551146631386ed1f461b84336866b09d60d3449a44778c1a2f0212fc51908ca1a4c12f8476960308642bd82eb26363b1a2d2c5a5251528e63138f9a9233035c0cd4851a11e324c49a44e58b2a2cb460f84af082600c44f944c18cda130427290928d7309ac99581588c9b18041ab441f883e1ac45e246378dda214230cc61917b513a62f38b0109d200ca291c5e72085107e9d686b50d662f3415b85e70d6a1acc5e686ed0c6e326c3d78919058a192c2248523178e32345c386b90c9a0e141c38a39179e12dc6398731020a1404370841f0cd63ee430280d918f128e635a838316920e142f085df179228e41278bcb07b611e411b8ca299371ad431b86590c9a20f43ce86a1179e3db42ef835b070628e45e58f6f1691246635a86b3179a32345c38917922e0e4a31bc6b50d66189c5e645238d261bbc35a86b3179a18dc48c8523212518de1c286370dc524662f386b519362f3c3778c8d170e1acc5e689190cb2193431387cb0bbe28e41ad8383070e2f2c5a480c3046e2b1c18682c5212d326e2f386ef0d6a32345c386b3179a246432686270f960d6c1c380c324fe2b1a649c59b1639323634986b50a521acc5e683730f9514a6294923c9903179c7c090f704ce2c0263cc35b069a41d41ca4c779a6216fc6b14c738c9a195c7c54c718a021b02636cd111aaa14fc6a84c6b9ea2151a26cc4f90a0a1362634c4fb2225318e268841298b314548fe4c459cf6399c2df8e809607079c5814c3784e20d5a60ec05127691b5e135911506aa19a433982f303921b1436b90ea8a970dcc9c9854a974f466477b438b8d7648921acc695174d0c0e1c58052854b0d6418182a4974f09b45d1c3830f9526964c489a48f6b1afc1d6442b884a10c42158ef487b309dc6da43c580760fe41d881010f6a0f62007c00f00160f125c5c07300f236b2272c4e5087a13025a7c07700e601e46e24b3f8cee2c062368b00963f079427f8198960311ac019411d8dde0472565c159087e43aa564c04b04592b1e22c864a955716741348604951309ac14a405798ee17540188057015a) (ReplayFast.packedGroup 6 0x224634e85e28b33234c521407d80fa020427645918b32263a1a7c5db0b2234c41a7869d11220d1c48049438d2a2e8a467c613119d240634a8383174e4db2448c38319e5130626086028e030cdc0f183ac8b1319c4448434f8b2234c41a7863f1b7d159e19b8566869f1a741a782990cf61bec3808014869f0d3c2c4826c89f713ec62c41ef866e07ba2c8c5911202008c4a0c0b71a6116462c8834f04d9164669885890b22009a380d05b0e01240634e858f004e005437689408b131a742c780270cf61bec00a923f0c4e2404301922f25c216224a0c6270c060ef4591458986e6162249ec0dd053124e634191df26d524161b982b68b23189c37689c5120902a633d85ad0b2202a2499c0bf187912fe25d84bf138d241688889010c9621d490d49018c7a3c4c88848f18c222a2a469c61113fd1276047929c866b1a545d5849d0669213631f884c918704640cb834d0dc5230689b921f0c0d1b9e21c84370dcd213631e80e706650a0e141884d2749215e79c90b0851f012c1474821842e4afa30cc5a50c311fe630286070b36104a24ec469093a3f4c372458988262ea42c4476f841218123b4c16d17fd1d363088ab08e1f4b5c60246a38d621ad4611469f8c222a622bbc35119f60e32034c069183215da336c18309fa11ac20884ee8c6b030495c43cd8cda19ac1e645fb9faa12a22f8c6870d9e1c3c42f45e996922ef22d2c3d317f9166630889cc8b171b2c6ab45898c6a1b9a0e2c66f0cea07240e2454f8d2e165c2ec4547819e215a28ec5210a3a2d32298cb330b3200ca28ac8f1097a2662286c1930755142e2c985b8890b0f4c5aa447d9fde456c1d5440b87b605f21e7c3db19d5076606381d8868b1dbc12d41ab905e201c1e985a70cb644b205ccbcd05ad008e01180b916b1008e011834f068a02e401181ab0992079423e84f30a2a1be42b841ab868a02e401184ff234a06ac35992891fd612cc08e8b5c804702e46bd80b9079e0d1405c80230d661a747f58f4d11de2b948e481051181008e05c8d7b00450f3e25b8b52804702e40d586b30d3a008c7f541ab8c1a2d5205cc3cf154a06ac05c8b0d0d061a8441d878f1482256455b43cf835609b21c0c65b090906ae1a280b9079e1a0c350883b0f1e250c42287b110723c043f2813303562c7c29a81e509fe05d449f893d03062fa42058c0708be0d7495090b90a16143456d8395019a0a8c7d541ab81721a0c350883b0f1e250c34e854717e612dc27c8b0d136214c410786b7070206ac5f4453192821a0c8b785310d6a4f4a2a3c0b90d061a8441d878f1286153c5868bf309f212dc4a08bfb0d061a8442187fb05d6169435185468a9f02e45f984b70d061a8441d878f1286153a1e5c4fd03060f2a2a7cbf309f2250434186a110861fec3b485478a8e2fa2298c6a110861fec86e92890ff2151c61843cf81722e521c0c4b7104105de7fd8d2c81730e0405c8177068a1be434186a110723c0441d88030992079427f91a5023a15c428090b917fe46145e240b981720e060bb834f8d3a13fc6b840b982ee0d1490686b309fe079426486f90ae2145405c854e82ef05dc4a784b702ef09b41a281771dfa20ec3ec878f0d3a35c400a84fd0702234c5828961020a0d3a1c0c9b123aa083c08291bf069d05de1e78efd10761e3c1c0860d25b22c2417589b123aa00f408281070c1a24cc49b89390d763bf442187fb10761f9441c86b30d06151c5f2845f0e1616242c585e90e0a434c3a685f102ed0e0635986830a9e4a4c6bf838117dd0f3e1e785310d061acc9498b8e879f1a0c34f83450bf61a740d5933312020f3c460c015069f1ef402986930bd6121c11382250cf62f6c5d880c3024a023c2c892b5032e0d3c14a4487a37e2f6c80d80c2879f20ec3ec878f068a1a74082810f0222121c4b083cf03562bd448292a9197e23022fdcb6b172111be2fd8540868b11bc461834492874c9c586446f928611bc1a284bb134d11be1a2846f068a250c34186a110761e3c8ea8a91139a19ec43689a8952311ec8ba49a98d3a07e24a1c4bf068b0d145ac834513522742410c45f0d46250c4104a4194c64dac56949a9868a1a0c34f883b0f1e268c586460f84324bda1a2c3451352183c1a2869d14823bec5724a4189e635c2307c345143e2904575860f1df62b0c6a34a4195ca15f4306821913bd0d166408aa50d3a0d1452084cf1fa2354a520c69d068a32042ed8025049a133c73f8eaf1482094c6a985591d8929065208a111522260a6c6c23715f132066408b0919021a0c34f883b0f1e268c4e64c8187021a0c5eacbd515f52dae2be860d0d0628ac81d8af293f727ec5e8821714ed183e57589ad15222daa298c60f15310e063068efd10721acc34182eb1902437212fc53104bd070e1c081c2823b1a4c08e4ac78df22b1a04fc423013d2bfe0678afe982f033c60b46d58dfa1b52652c4fd22491d3e349874e97bb0374637484781c6211a203c02f080d2e2e02a8bdc8c7301d45c54339853e18e20dfc339037d1dae02d876a966b1ac459a45f38c1a17ca15ec05d05790a4e27a829281070b140414b65819a2d92081c1a90205027e0d4809e982f06a460b46238c1a188a1e1c68d07852e1e9c98ca4850b0a145c3475380e61d4a640c57d22ea11c43854c73870e0e14639454789fa492489281cd0122))) (q (q (ReplayFast.packedGroup 6 0x36c637440b88160152310c5e100a91076344868517050fbe2f083da874321b422d4365886e2f02157c709074101ee5e3807b07410aae8a28a650bfe180469d8a1b04560c6437d826f04e209741798b3125d20db40df85e5071e0c1c0ef817b07de1074314843b087a10cc16281ed1e3e1a8c4b9934b16d60d941558e9b1d2e0abc72743659c863a1474182af8a7e2c94566893918510aae1578621104a1e941b282ab034e3932310c2af0c42187c36585bb1d26164c2df8e6c96d7463c0c48c9522050fbe1f78b4983ce030a532cb2d143606fc2f14a1b863206fc00a4973943629944b99347150d2996532897315a920ae0e48c7887331bd41cc40fb8d0e0c3407d882a924b0bac1ae93de84ab08dc9b582cb04a91d1e27c810909722494271c78f0fb20c0432f874683ff09ac17087bf15122b246a286db009608040ff83ed1596138a5a1c6db02b12cfe8a78f0696670d6c93f8ac8963f34a4568cd2707fa3492561c5e100292a4619f868f068d29be6d283091b790ce614f82531ad5044e0fa833904a634ca07bc19f033603dc0894a55934a073c4d4c9a917a22bdc10a8a9e948312b42548465199d28560378f450156006409848b1807e008a26acd4f1aaa1354681449b893617223b7c74d17dd0f1654d8352845320ec41c87e51e021dba080c1010f723c348598217078904b611488b1025a04ec67348b191623342141c2cb050527fe8df8b1a90b72f4c42d4413a422104a49ed04b127a01ba4fdc0ad2115278e39e8b431ed9190602e8d4c8b7319045f04593a3323f241a842258b2608942dc42f785ee498a4efc6b10d6a306a4c5caf7039e26820c0c1fb03012406590890093030864960497f99aa4cbc10b8a7c86f30de44bf8219131505ce09781bd02e644820dfc2f306da06fa4a7c611129d195e32b85a6929f087c95f47a18b3621a232bc657129e20222ebc4f915610de610f8980865704ac6df83790f420cac0b985d71819271e0728c70935316844fd49a784d201f24a7c7df0be9247613393a6830333948cb864a821f19a443640d58032060408780d48f0f1a742d085e287c3011c1f046f1818e41ea368c17f06ad01f627e864500f9112e0bf810f03310d8637883730da2112c9c483610dc51c1610c8b0c8db700c492345af95262a6a23ec78706c508d648e813105f60d4a01fc5a1007e08ce05b8998807f1bec34e89a705c21b9c0f683a7041e0d6c36d803f08fa2c4201fc67f1fbe20dc2ad883b107210c4401878f0f321d0c5228b0d16b2253c1758bd925524c7478585af168a0c3c11a8233007e03ac2bf861f104624fc38246db8d3a269c17086fb074e07b42d091dd09fe07ac69c86db011e26a422b8a9a935348bc5e38f1e8dcf168434e81ed0dce178a4d3c5a1133308ac0f648218c22208249cc611043e3c1a467c26b0aed1e1e1388b86836f1efc0db82d48edf2f5c46791f68e271ac435a8a548dcf2edc135822a8d831bb48ce420d85f20832260c67109811a4611b8b288c6301545e2460b86b649fa2bcc5bb0bc502f605e82bb0edd13a612f923c89cb0f4c4dd437d8c2229ea1bdc5a10e1d08362ce820c86ef13dc53743758c4a1392168c0cf05a101f603e84e8863712dc38941f9815e182a0f6c1f906362cfc6df831903da46f218dc34f03f21bc434e831b05c2400c0e983a706fa0dec12286910bc50c6e18d826d120a07e218dcad103f106de378837304c62bc40db8bcf0c621b9c91741f9863624e40fc837706ea11f6524821917ee301c25b857d0c1a277a1bac1f9069e2ffa18dc31b069e1a748e781eb0f7e0dd48848af1069a13fc58190e915361b5421b86c083f3266418d87bf03a60ddc3c382e10df63f7c41c8f011076200c33f834f0d3a269c2b5826708fa15e44d4898f098a07e24d4cbe9250628fa2bcc9cb1fc22f8a23ec6fb05c23f7c41d878f100619fc34e81e30e022bc423e894f06b620dc309864b20d6178c4d48579253126a681d831f0b4d266618d82d50122074c1bb87870f7e0b8437d8fdf10723c041a789a704ce266467c89a9131e2f924d4c67f18163f844f149998df6400c170869d03c61c04578847d06b62a6c41b8613024a00bc1f9854f0bc505660ac8acb0825253e3068a450c1e2d621bbc94f16210dd60f586fd05c24424578834306ea0ddc24385e30c5e115c325494f929e19fc49c8bd51619263e5eb92fb0e6124e649c831a8f0f1efc1708787122a0d6c15d83770ab6121c28084571e3d253e1a78b088f0f13fc0f5869d0f7e2bc4884835b069a0d0c874878692730b842b5431b8636271c50a431b927228541a789a912ba253c4ff895d13321bec77d836d0636263a4a7ca1512720d3c4d4895d129e13fc4f6821922063bec64a8337131d26a653d894f1fbe20ec3088217135128561a78bff12720d3c50a928903be45da50ac6bb0df62c2477d89cd06da0c6a49cc939069e253c5244873a3ae21ca4a7ca4313fe25745084939929e0d3c49c89c7957625645884939965e2de456b893909762e2a4d4c80309324f2c2d7494f869e3f7c41d8803129e26a44ae93cb111d26a67ef883b0f1e26a24a7cfdf10761e3c559894f185a29ea1f5ca1507d526a6584936b16a90e9e1d591c1074d269e0c18763247e1404334910d0ab526666c089ed1afd253e30888f10c1e29ea469c3d317dd) (ReplayFast.packedGroup 6 0x3ac415487371e1a136c75383a1808e419a070c3f901c10aa60818dfb0116125c15442d185a234b2192c433000632841d042f5820637ec757847b1a5a3a9c168c3bd07b90abe23d8ea68553288c71341d982c601ba0d3cf931a59057685d8d2c828b3acc1518e9e8207040c696414185d6358c8ea4103800632aa045c08b1a5903fe1a68ef681c3032c6b08086811704cc04540a18e82050204fd04b1b79022e03780038b92000c75884531ca206a42eb8ead0a7e108c1d980c500e6113c3e787cd0fa63c343ad8c1703aa021c09980010072040c7338d2d1e8e3a7c163808a800734b407080031d4e175c75680c501a6036c0508dbd1ca23aa424784a11d5e389c2a1809f0e3e1d6c1e440e19a5a036c72880a11d52123c2508eaf0272389a050c0031d4e034c6de803b0bae3ab43fa87b91e1a0572001c5d71d5a000c2128421123e3aca001c0031d5e123c2498e271a5a028475483b3018a037406d8e9f1ca2069400782a305523aca050c133244634b2001c0a11a5a12cc001866f0cea029c02380e1095a0eec65140e181a636f402380030cde19d41d985d71d5a029c19280ff094222d475481451bf600dc4448eab077a328a050c49f1d4a0ecc06281cd034e34b406e80471d3e0e9415080a11d5e123c2498ea91c4e003c0999222814334b406e8e9f07220a840d385751b7a01cc00183b30bae3ab405580a70a860284099813b027237ec71384a120a23aa417a805d075e0faa050c07311f60762001c0031a59027e2eb84db1d59000e0698dbd0bae3ab41578ea700063aa40708eaf01b639442a1809f0766031426d871f0e421d6c3ea844f01422dec09c84a11c4d0abe0018ea9013e02bc65083bb0935000e2eb8ead0842036c72880e11d5e0ecc57f87d10f9e1eec786800302bb034c6de80c5010d038604f80e11d5215d46de8d2d08363a9c2eb8ead01b6394406e8e9f07660abc75988350f9e3c340ae42af80ba175c7568421084e3a941d980c5055e34d429a82d1089d109e06d8e5101ba3a7c03983b30bae3ab406282a1034e4062157c5d71d5a108402e83b309a20abc71b84e714ba3aaa157c03b01b6394406e8e9f109e0a841578ea4883734b406e8e9f0aea36f42eb8ead01c23aa421083b3018a106c7338d610dd1106e696809f1942011c24884890cee16d483b42d18fa21eec3fa40e1891e027e070809e853b1254245852e81c3175c7568eb10a7e127a04fceb108363aa42ba8dbd093e01cc02e85d71d5a0ecc168809f0bae3ab421183b31a5a037474f829d1d3a15bc3e887cf0f763c3407089b51d55038606280ad0bfe1ba473390e104ea022a04fceb3084e3a7c0708e5100ba0ecc2eb8ead0e3221243e887cd0eee1fb430e809e8eef0ecc3dd8c668e33394403985d71d5a0ecc168442780e601742eb8ead07660a8c168849e88373ac420d85d71d5a108c2b787cf1e1a109c74f80dd1a59109e2eb8ead05463acc2ba8dbd09b6109a20dc41b0b9336f42bac0d31a5915be1d985d71d5a031422a441b8bae3ab4758842307660314039841b1c4e01640d98f208837106c24fce5108a7036c696442780423a9a20dceb1035201cc2eb8ead08460ecc0628f21039a0ecc2eb891b092e15ba1d9c5d71d5a02bc65083b31d5e0ffc1fe8d2d1d4e3aa406e80d301b60eec0108e9f1b7a394475985430546114c75884270352172420d849f00b2389a229c5d71d5a0ecc7578d2d01ba3a7c1fe8ea907fe3a9c0108eb30546109406d8e510a86034c6de8073018a12847138059027206947d544278bae3ab41d98eaf07fe3a9c696804707fa3aa41dd85748837175c756842300e6031477f43b38836175c75680af084e00842e78ea7092e123c69691371c4e3ac406e80d301b63aac4b380591d3e36f4728815d0e321ecc3f681030766027c14e85e50d8e40d474e442788363acc2138eb1092e389c02c81b308a634b22bac0a71945114e2eb8ead084a031406e80d301b63a7c6de8e51054601cc7e1815c884f123c20dc5d71d5a03146968ea901ba034c06d805d08420fe474f8dbd1ca23a9c039815d0e323c341548eb305461c9408185748553037474f805d0bae3ab421080db1ca2034c6de807302ba1c645b28ea50e421f543d98f0d018a114c75882a91d56109c2688f2d1a690aa606e8e9f01b639440698dbd00e62d9475280c519420ef41548e9d053a106c3928e67034a3f440a88e2688a7037474f80d31b7a175c75680db1ca2057439087d50842031429f8452855317fc1a48c4b0552487220dc0390eee01cc2eb8ead015e0a748a9884f0206179471b8eb109ce106a0aec6e9107e399c6fd815d1fa1247e0108ea88baf037c6964575834a3ac42498e2689f34b4c6ba41df8aea338c0ef82151afd077e6bf857503be13e467193390d76175c6bd82f3030625941ab835b04ba0a0a2ebc57503be13e467182cb26721aec9b5891f0f260d6c3c081831ea60d522bac57503bf13cc8998a6b2672077c01f8d7b1b020d3c10789b11afd15d646f85d714d64ce450d8ad912ca2c9c1ad855b0a0243dc49c857494374ce446f8a6b0bae13cc01186d783061b5a27cc4f9171d269e14c82910122269a36bc6d7220d24d633982b7069224d249ccc4d1f012096131829487031f7c1c047a58cf62a5a1f1c6b125750e2e084838b07c51c262db83da8d47)) (q (ReplayFast.packedGroup 6 0xf1633680d7830613f4038807500f201cc03b86fb22061d8c3348c85190e319421e83c512f2035c06c8cdc87a3085444e431b9206243c1e88906835b073c893400f91620c640ef81ad001e1c5c5a98ab112622eec98384bb107620e442288030fb21e643d8832b08fe2fdc32d865f0a324b8c57692b115b616ac7a785bb086211ba007c1ad03be22c418c85a1063601543188aa9045e003a18dc31b035a117c458803f0632156c28480e116a1142618d84b70d4a20ec22f88b1007e07641e485088ab72abc31b855a8a13038451f41d994f6038458241ad863206b4458803f15322e1418d845f01c22e320d6c03f171d01f60708b8d0a0a07643398376801f22c401f84b7220a20ec41c88430fca3c043fd800f16ae23ac47680e116a22f5c3b28731224e27f430e81ad1241003e5be88b1096e2bb43098aab220a20e478090b90a12140442187fb16960d740fe88450f621e64420881321e20aa456d81cd039e0b14151807d17ce24b44958785046e0484007830a80fb13f44d38d3900f9156e55d8a8b06ba12dc42c85010a0a441c557451996a60d74497893117e24bf42ad8837108a10c430e87b10726225c06681a91f56357c583432b8c6e11e218cc1df063218444ac928916210c664ac81df065618447f586b5160a0c6457986110b6e0cac3528feb0d662c3427e88450f62210c3fd85190a02151422486c1058a245a195c4b70b6d0c6601f85b712b20c6458686b306561a9441d81df24e10cae25984c5133e0cdc19545b792b22c1a2cec4cf162632da286c72f052109ce3de82728a17403414c44698682300452381d516b509a6018859d04d10806116820104d309a41b043f38066328c61a4389804a2b0a1b0c60511761822139cbdb053100961b0830307121ef42db848706c20fcc1c485b7004a09cc9b6446787061b8a1f9c7bd0c6e486c42a43618bc229b41c485db07e61a544a1867b05e60e0c23a836115c50fce12591910a150eae3238d6e867b247413643118af62082137c87325f108d68eb907283ff3a4474583f91d290196170822a8033177c00c913280570bac3448799101a4c6c18885c508ba04547c740198056496419e8f7f0cf2019423a8019198a42ac1fb913719ba02fc301839d046a21a200cc67900ca11d427f849f0f8213f4015868d24b21bdc0ff802d003205fc2348b19193632a4253839d19de2e0432541ff89fe13f437b868d24b20cf47bf88b50ce207fc301863f197a04c42fd41ff8d1a22d433a86710bda1e0c49940658f8213fc27e802b0dee1a342f09259067a3dfc33c82e1016e07fc0178cbd00ca04c42548a411faa34149174065805a00647ac8ca8805f3314855922e80571bdc34685e124b20cf47bf8679005600bc00e84671aee0fcc36d83c7215a44cc032847505c21efc16a83490a19019689b86f70cf20fb43018cd304de18fc1d5938103ba01922b2c299008a403a1d2c565074918ce4038a1c8647307c19145d7a5b22fca2e4c33301861b8c15a864a8b6b33f4680825319fd16263a787068aa31ab428f8f9b0c7a193a223c6eb015a111c16d86330c961544682457585d64fac1ae924f04a603ea2b7c6ad185d0e2e1e9838a8ac71d0c586455d8af6253a2a9c1df105d047627f811c8a8715ec307821923b114be28283768a4f1ef434586eb0c4e1b846c38bdb0c961f1c54444f989f24e921c0c219060a09241c0879489cf07fc82744db8c1a48b205dc803043202ea24fc90504d912764f391d482a3054450a4173837605ca24dc5950f4112563358494817b02cc05e408b81c6022a24ac6650b11122626386d509fe19e482e4453954a2ef2228c2f91591113e011842990da0efe1358669077e233a213cb2b16dd108605b8ac2883b0f6c6a5441b85c6097a1f5c2db10490f7670786ad1c2d0d1610c82cb09320d121e4c78f0c1d0ef637592ab07060cd6179833487772a6c666802287671a149bd43af90ea18a21d2c5630aa6193a1bcc8e3141a27e410f8a24864b27845338ad7042a2cba04fc379013d0bd60c184fd10d64dbc36e86ed0cd200d436f876311d231cc81e849d0c950b462939106855f0a541a6819a81ef412c07b42a983a223f44f2425184c60dbc1aa41d988be08a20eac2370005069e43a8b37192505de048829482bb22846ab41459fa224f2081c2511ada0a42070c4fd0dad033e2ef89e2819744f4405879705fe1964228409f932a268410a8986806f1a0420e40039a5a0abc0818dfb1d4e0e9401b8e5100060762045c55d1a0900de01b80e1013e040c6fd81771b7a20fc38e8f0d0e72022c1548ea88117032c0458eab013e10a40d4807900ba033c39240e1834e0572065c6470c7a051204fc09f1d5e040c0658dfa813f038401bc037013d03867588003086e25aa067c0c7013f05dc6de408b864a3ab404f8e5105a23a9c17a81031bf6022c24784931d52389c21083f920fe3d0c3c5408b813e39441928ead019e022c75881a90a7e07540708754813f0bd46968163013d03861688ea705ea1edc39a87f501c23aa204fc09f05ea34b401b81631f9d0e9623d8eae855f000c85d415d9d5e040c1578dfa81c3123c1548eb0806f040c6fd80371d5e032e157800302b900de75680cb020637ec01b8d2d074a3aa40708ea7208e488c72881511c4e1e2c862808681c3108407043a5891e) (q (ReplayFast.packedGroup 6 0x176c02fd2fd12750136004804d00be1bec003807100ea01e4039807709fa060c8818c650ec6035c3348c87190a10f433688e91e620eec14681d280bf20ec40c87e5000e01d403c805f21be1b9c869895680bf01d403c90d312a901360268941000d0136003800b8d3a2a9424f80148013001c0048aa51212232c005802311ce017c45b804d1472243a02fc07300ee0272026c0070d8e0024227800b9196002455289090df213fc003807100160134487895d116e1b140878665006a18a454490e5011e3332026c9430017002455289090a6a001c03a8079121a437c40d881f107a1fac7ef90d306350026005804d12120024465404d841e01261a780068017241c005890d00822424024883b0fca001c011807500f209b4179834f21a6089c054890280934abc00340418e8644d486f400b920e001c0058909001e0c6445b82f312860384872890f12060d6c92f400b9196001c483869d096e3bcc47389430029002610c8892800f25140048a51276224b400388d111da026403a807921a61f9c7af88b926d62262003c67905e61a3c00592112762026413680070c0217fc189809b013209b4003800b0c0219e4179868f27620124020841302320eba020c05f0081002e0038041069a23fc04c807900e6002c6ee804d1b62017e0c49132809b01e403983911b9e069c06e8cc88017002c020c07500f2010431c8e3f06760252020c04905e61a3c9d8867900ea01cc0208dab032e0cec5e984128083017c33c82f30d1e48449d8809904da001c138807100660d4c02080bf063a013205fc0751a05017e024817f05ed0126024805f0676068c03a8079031602568258d0880bf01d403c80731c7e062c6e94049813209b4003827105e61a3c33c807100e64844300805f01f200cc0248cc3013209b4003827100e219e4179868f2422180407c8033022202547e98353031a1aaa04ac2f30d1e4ec4026c679242212bc58e86ad0951001e17993b101320254003807300ee0d5c9b68351009a0c7405f818b030a2d3c6d18daf0f06372c39f86ad1b9102fe04c93b104da02fc7cb822b0b1e0d8205fc2f306a202649d8804d063a0cec96283570d1e09b433c807300ee002c6d18db3017e2db466040bf969e01cc00680771b5e104c09a843f135e027a026c2f306ae05fc9b6868f04da19e403c807300ee3ae46e192110f06062c0c38ebd022e39bc0b8804d0626009c05f8963117a087c583417180ee39bc0398dc3202a02fc45e83d1160d045e03b8e050cf20bcc34780791d7248440398dc300e2012c80a8033017e07ec58384d7021221f205fc1711d75026e379864b09ba401204cc099013602fc039863922660634006807900e6132c2f08de507b611ec6ef409ba762026c13593bf0f45026e05f93b101321e240bd81fd022e0a2c9df809a822f0d2c08b93990c6907f603980770676370a08bc679082e104c544868f0d16160205fd3b1013219e40fe80bf0d164e649cd841304d60a2c1a58788817f07f405f93b1013219e4039807704a20a9408b82af0f12372c1a582df082e104c544868f0b010b7e04c8073001a01dc2198bd31b8e36bc29f887d05b3042458342af869a09ac0cb8bd3082d0a9604c93b103fa09443d1828b84822b7442992091685094603a807300ee4efc440826b1b5107f604c8073017e003403c80771b8a18e41a68ddd04a20a2c5e98db112920a940fe8de6854b01e403986cb1bd210e46f1853f12610a2e04c807300f218e403b8dc5069a37740bd93b100e214cc6f3913317b625240c48dcf1b620e444818505120d094631c867900f201cc37592b30d8a06246d881fd90f201e403981350276369c2498de4817f026405f81a38c72063489940bfa76202640d180bf087a026c1208add081a013c10041a3882e09041348add2199026600581a30dd61a2c363808f04ea19e404a809900e201d403c807705ea44cc22384792736416c71c8e35051638f4122838706ce39020d1c00b00ea01e49d889490bc224dc49888ff125a350428287e90fd6207443190df217224fc47682f32229026e1e184188017063c899400980121224005407b84d616ba005c09b0016002427f81eb0dfa0dc41b790d505c219a415786c9011e47fc03d8cdc8137026c455409d826e4a943bf409b918a00243d28971001613fc37e821700ea01dc362822b19220d34641400b91c200240f58af10012245416281eb0dfa01c403a807900e601dc46288ab042a0a040d1877b0cbe0ba43f1835306a223a40bd82b112b6271c2d184de801301c403a807904a20f14237895b0a12221486987e71ebe002415288e111f2078c51d88ab26d6231416f82d909d1002612883c508de238403c807504a20f14237895b21a61fac431897d0a321424442856711f21a1c36681fd06b61f9c22f854903c614a4578807300ea01e486987e90f02002c0048077118a09b409b809b0bca1634411409b813a026c03a8b63023d14a612883c508de01d403c895b21a625f428488850ace23e43f3845f0a9215ec00a89708a3309441e2846f12b61404282923d12f914261e2825108de256c470810909724222237cfc5125a234403c807521a61f9c3ed937310f10f16128896912a200642598fc5160e21f4084908884a30f1427e852900ea01e4136818304a22c0c88189130cd2321c539843d1319) (ReplayFast.packedGroup 6 0x2c0435b854280931d5c02483d91b99002e00584210465089607581a68017002c1194195836604da04ac5e115ba2b0c01280950bb634f421082508207099450740958712178421083410bb6040c1128095217a064e7fd8298812b0d3c2f085db012a064c456801505321bb431f8d8704e5064e0018c01046e2d6a04ac225069e17842ed8aa50006109c00a808f1ae23b240c98195012a42d463687bd08b5089611285db049a0d3c2f0842108d106ae95090b908620d7417587b10f2e1c541c9839525ee3d3c06681a9035509966c68ae084a3008c234424390aa4b8431386ed164508fe093883b0ffa4a2435a8bec81e30dac3d380f0824f08fc12186a51fbe094425f824704ca116422b8a7f0186148409342658d4a08fc7ef8243097e12cc37c81e50b95091e179837f048e297a128c6a10d021a947ef84bb17bd090e11f86a51fbe304a11fc6a5004a12ec02a4007800e41ba0d0c007034108f60038faa844f001c2a04011800e0042052c007014907f60038b3a83ab001c3b541d3800e3eb20dbc007275d06ae0038866834f001c38141a3800e484a0c5c0070c75061600386fe8303001c8c54171800e3eda09bc0071f49047600390188233001c3964117800e1c92087c0070e4d03c6003872a8027001c00940d7800e1e1204acb6902d2274a041c083146e086457d408395f6025427f86f90266035c7ef883b01061b141558d4281af04cc2d08055097e04249b040958f0e083c37c85a1012a2edc59686250db608ac13282890c962b1c1898ccb18d2146c33380f0812b04cc2d08055010620ec7ef84bf0d49020e40185630212359203ac35b074d01ce2d080750456177c4bf8073010601d458d85b9166e21d45dc86eb0d16025406b85c901ba348206bc5b90dd61a2c35685c901ba2c7a04ac07300ea020c43a809507ee007406b86ad20f234a206bcf27091e12c204ac073058a020c03a8bb90dd61a2c2d084b31e4e177c31f864704562c6c43a8b371eda4c042e4832301ba2b441fb91370942039c1e383150c06025407e880b020a1dd43cb8305162e284c77c8ae680e7020c03a85a10bbe01cc57a8a7d12fe08f4509880b05961dd412d407381ae15ec5dc807512fe043c308913d10121f7c039811723764f542a8865f05d617d45af411780e601d44bf80d7021e184489e880b0f2e16841158083067e4be47388b3d05962882039c11709663c9c19d8bb900ea25fc08780830aa201cc1a289850986292a039c0731771045e03a894307ad043e03a810f022e0464356811d2376264208ec07512fe0e2c5dc411980ea045c4bf8bb91e4e0cec1c58990822f2ee42598f270676264426185511579043e03a8a0101ae01c454640e78dd61a2c33c858881af177c58b808300ea2e7c5608345149d033e308821f23b24bda05fc24320bd020e34580830a9502663568cea80eb01d42a8809881373fec2b2407581361bac34585a10f7a4774899844700ea2ec402985c917b602a6047856501cd01d636387bd01520c0c03a40a98d8e16848ee85df0dd61a2c2e48bdb090e023c36081810db6142c2cf83bd00e9026e05486c70b4202741e0809b014e177c06c827301ca27ec375868b0cf22a2403a919107060bcc36d833510ad02a628f80a8813b02741e08525015318f4980409d813a026c06c80e301ca029c139863d0756142c7b6834d1529027634585510731026e22d8d0524d5026636386eb0d163c9c04c863d26021554265846700e9026679386c7177216841ed87bd0996131c03a8f270cf2132c0a28ceb05e60a7204ac23f227a2f9a041c6ad003101d65dc83d303be2fb434580790966020c46a8b0700ea06ac68b8611161a29f4293913281072ee404183d303be2fb43458079096621ec1c587e104321e5c4d18a2081072fb434580791356177c35680cf13b607544c1407980321db203bc6ad1ae501d61e986550d6e195a039c9b3097a0e2a038c23707920864295405f839e0424026874113b9013608484e280931d5c041827b1ce100262968c8c800f001c004883b0d421a0449d85db0092013402a4049800e002441d8048809b001c004883b1379012604c89bd125101060bf85228013012403c80750fca434c0208009071e03844964049809a012445c820f0efa0024039807705020b2c44c404d926e1df4004807300ee22e409b82871115010649f804d00be001c02690df103600241c78023107a1a942598fdf103e1fac03a807900821bbc054405f80f201dc0ef920a809b017c0268ac312dd017e026800700be206c41e8fdf0d4225dc34080be80bf013402f893b0bb624da02fc07900ee490c4a4404d809a001c004838f004a008a026c05f1276013441d8819000e00241c7802300f201dc4b785830706344c2fc405f800e00241c78b21004501360038009071e008c3508681164224ea020c0070d4a12cc038811c8013001c02680950012043c04d4009800e035c04e804d001200fc0208fdf00be25ea06bc009000e1b9c04a804d000e035c7ef897681af2414004409d812a001c004809d009a00240038fdf021e035c02f88e4821f001c0268fdf012a00244bb805f8e1a017a06bc20f0432087c003804d1fbe002445781b7110d02560268095000d02fe2ed893a8133001c33f80988153434c4af409d807e013404dc8f70d0602663508006812b))))) (q (q (q (ReplayFast.packedGroup 6 0x314462e80650cf2021462b8025133a31541fc8c5b0aaa124c621863d18c210bc01a8c4f0546133c099803902be311c1128c40810b123c032c6630cce021425584b3010a317c03284490cf619e439183e5004a023426483db18aa314430c8343024e1f14201408d988619e42678c51026606cc02c8035189e00e40af8c471882356c39c863d18c210c4008408598be019433c8085010e317424b84cf18ae10b402e8035189e19ec33c856907b6311c62a81a9076218f463080110f7615e41f84087806a313c33c8061188203d49e19163187e0a64624827d0a2a0092042cc5102a6051c130406598a2021c621806518ba125c62b805d18b6317c21180850cf2054c4ce8c550fea1eec1a1831d0642314c01a81b50302043c1508c9e810f045401a86bf0c9619ec33c87230b9e178a032c6630cce12cc03281150955021601a808680cb00d40428065010f0344627408598fe02140308c74810b03d404281471969021601a867b0cf2458c9e18cb519320a641a381ed12e5019635f86c3096615b433c8c5f188601943e9875b010a01846208b13006a051c0a187b4810b310c6288d1b0296051c6238c4103520e7a032c53b084619ec22a83ff19c100e633c8084806b00e401a866900ca198c08d832d0746021c09586c30d7e19e4062808d094215642b88b1318b9023603280bd0cca023208dc03506da00e2062c08700ca02f43328497011b18fc94c408780ca00d401c80bd0cc619a4198839d19b1019605e85d5010e019409980bd0cce185c39180390d8619e48f2851d099d019601a80390cf60c8404680651929023601a8321010e04cc01c80bd0ba236fc33c820f05c2167408e81d6810f00e4043867b0cf20b844cc8972810f00d41188039058a19e40438337192a3c94628408793a6260c3b98126806b00e405e85bb058a19ec3328679006a0b74172822b19d2023431f8647004a021c1ce83a30686270c062929907ea030c094813d12e600fc25d83250cf619e44b98fdf1076046c3c787d90fca04ba09ecc89138231ec64b8c9d191e10942a3412f8d8619ec1bc89a509b219ec5268b1526d62afa062c039073a19a415c8350810f02f4012863f19d219ec01a822b0cca198c33c8c95197625cc25d8cb7010e17643e48c50810f00e433d803504563254172808d064a02f41fa848f19721b2c54d8cae807300e401a8c390cf20d0433d822b192a25cc4d4837900121604192835d195d00e661c86630cd219e401c82b505662b8a01cc3070cf600d443a900504563d9c1738b1b1822031468d8133025630fc6248c47188600e40d28d19010d04a633c8129025e0d0c0dc406780ce125c0f4405180a2404a08ec67b06420c9c2498c95197632bc65c86cb064902f633d86790bc5012e282828a804b00942ef804a80ab1ff435e885d0355012e5df804b004a17845de8a3700aa107c57d84770a25012e1288631004a178402582852006139a025c0bd00962e1205eca37017a0a142dd8b85004a178400c82e10f7e026c8cc856e817b00943798679146e0e5c57d80250bc22ef402a841f0de624445dd8213168e110c4dd8883039e013408487410f5a1fdc09e8f7b055239a42a681b106be141c08e404b946e00942f08bbd041e1b6c025838f060e16ec69e823700060cfc099820106ba1bcc14281ef099608cc14e90b901f6217c174879d0616439446781150e6621a405e429d804a1a34183828503de1404253846515fa14142148b06846742ac66283f71182309c3254201846e49cc5bf82330aea2ab40a082c9059e186c077819480972d1c01285e10db60a1452893b117762ee4100804b10e22a241ad82c5249a27f2145c45f16690a1601285e100aa107c5de8a37062229e402a8bbd083e28dc2f48512842708643428233046e0bac1ae8213155a49cc0a082850b65084e1ae82eb0d0a15ec8c38b7f10ba217c432822104261e3c418879d10221ec42e091d501de2a741ca83b9026a069400342898d7a1e5c3fe885d0f361a142bd8369254247541ae8a9d1f7e0f8c142c0ef0c3a186c09a81a684a3178401241ef8c42009202ac8df00490106047809110e20bcc666911500822b2a012cbc300aa00940f78453083e16844588127107611dc3fe41ef978601541288bbd1162049c41d880303de3da458641ef978609440f78bbc84a32a94012c285177a00945e18055177a094400a42859786015445881271076168420f84770107077c3fe405585162ef402a8bc3010600fc1448669077e00fc20f8b4715522bec142935283df27b451b408397860a2c041829d024e20e47808bbd155218c45dd86e710e208bc070835b177e27f45dc4083853a2ef404189bb155221b4332803503de15ac0708b42853b049c41d8bbd09322bea145c243002901ee03d859515950096012801485132ef413dc86d001d099617c8c3680131a4c376827b04a2189c37087cb039246c42f5826509fa060c36f80c300121b045e480d90335002627e80091231099613d86930bd6002c132800f04a2090c34986ed0c4e1b8428087cb06b6077c1ba8d850d42210c3fd8bef096e151422486c1058a226c5c8428781c211e2140cbdb050d09ee140827a850f2bbc122428187063e34679427b80161a741a3890084cb2ba413242738b0e16143b0801284cb28e4128c00b0045090e04a82428467) (ReplayFast.packedGroup 6 0x449c01c409b89961ef48ee8bdb0136027420541f985e6038488a8041007205d45448f750f5a1eac3f28f01256e20a2070c18309fa09ac0708355152607e454d41679cf2348c74687591f9e037c6f0842f1be604cc0b08e1f044a3912064cf931f9e3fec06f8f2304b639e409981671b6e010c0a78161019237cc2548e1f1c8a34140d28535114907be69283fb1a5107a60ff81e91d120fec74741e987fa0ffc74341d782b601b20bec17d004907464b2803880430084286406b804201aa0dfc02110d506e601085308363008491f41ab8042179a0c8c0210321068e010832e83430084889419f804228ba0cec02120b5065601084748303008483b416b80421ca20afc0210b5903e601080f882ab008443b4153804242b20a5c0210c91050e0108676821f3334679401390de004a005c00b01ef04a4007403f8c4e1382005c00b004a03dc5c88133001200fc46c8aeb165e0d7425d930721e2216441688450a0206a421887b115b60334151823d0a0a441c01c403f8266002425d803f107221143cc8b5500122ffc47982eb0d062d143d892b115da0d7442c8a7115b610c415181a9019a22a408740d7819a035a07bc00b004a12ec584800901ee052c13a8143007e21143d888390f323c0441d878f135a21fc6c589b721724bdc5ec8adb053e094c0d0414b801203dc33f86b1007e20ec3c788450f6220e47808143135a21fc6c58995136e42e497b8393105a43c40d4827f059a0b1c21892930479050e004803f10761e3c4d18b5481ef00245bc8d5f13dd0316010910280bf008440b403fa20a05aa005c999007e017c0054085830600e2005c00b17fd017e01284bb00e6441441c8f01007e017c5f7407380422a5a02fc0210df60b844c7923f007300e42f0808500be2e7402f8085145a017c0428073167a00e457a80710bbe2e7a046cceb0049021601c85e117ca2c1400c84b3004a3f144e4808d147d01ce01c81bf0072017c516802500e626cc57a84bd011a03da039c5cd0071017e02f8b0480d309ac1a885770c6a0b0c3fc405f80d200e40398bed00be0214358892b042628fa042c0390bbe2f9a02ac6b100a9017e01c805f0b9a2d42034c0390bc22f92033c0210d89017e03489c9010a0314033805f0286009452584bd0119017e02f8b60828727240128a3f0986023209ec041048103a6175835d0f2103165288038810b00e404286f524a502162d0806900ce017c074803880d3008401c8bed0dd61a2c03989c9010a0e5c3a38c0a80cf019c4e481091249019e1ae894d13ae268c084878d0f1e050478087ad254242e41c98395055a06a421880cd0149017e094806700d2021401280390de6110c0ef89d9096a017a042c5e1007101a655e80951815019e01c85e1149a09d403489df05e6019c46f821505962cfc78840699286008401c82751ead00e601c8bed00122faa01cc02100d204f43638beb010a008c00a886d007230545db86252182165434b8a5b04e212bc4f9403980421b1c5f5814304ea005409e886d181603143638beb00d2021400a813d173a2d8401c823b05d60d7429b8d5f096e472453892b115da216408381d1086206520a1c021027a2fac034808500462abc436814302962e744a98b6118160d7401c822f182a08dc11d84b7034221620a5c095155d050e557813d17d601a4042802315ba2c5209ec02117d609ec042c021027a021413a814a810b050c09e809502a618340424153804221b40a98c0b0ea22faa0a9c13d17d61ac40ef84da828700840a1414b8bca11d209ec021027a050e5f5812710761b1c358886d03be005403387fc827b00845f5812700d221b409e8ba100fa2e6a09ec09517d209a45f5867f04d62ccc438412f80ba1712034c12f17d61b9c034412f97d601a401f81271076200c0f6820f0e862fa2034cbeb001600545f58069133104a6010886c823b0d743c6878f1e021eb40ce90b882370f4c01240f78bc22e72074c5e116c101561448054818b29f418c8b14811b08641c54087842e2d9a042caaf00d302545f2406797ca184455740658f521fc408c81a300b60c2a01cc2eb06ba1a0c2d980fb17b214f438a935c806b03340d480d68043008401c80650eb23fec36180871f9d008601280850072031465a802119660fec7c98cb0804300e40628cb501be01a4012808d086a32c48248035195a325401c808500ae000c12981f5026612cc010867b0cca198c33486790cce308403381e918fa12ac0aa80e90f6a32bc0e48c790c0a0a44653802304ee0f4c56a40c5804a02141fe83ff196602346584069810a12cc01c86c30d7e19e4589806903d1021601c806501be00e4361806f1ff63c8c0218085010f05840cf408580721b0c6878cb680cb008401a86bf0c95008601c8ffb00720084032815b010a331a032c065010b0084351803880cb00e436180f68043021401c867b0cf200942ce863d196a021c659802100ca32c465b848f02c632e4469853f191502f63c590c5107d023601c867b1a0d021631e80390d861afc042808719663314247801d1e5215ca043c025196a19ec1fc8d7c810b32d465b806500a232ca032c021196201861ff802480a30ff4012403980720144621808700c231040a38c5080a300e4012811500a2315433d867909761692028c039096619ec331866700c212b40288c408073)) (q (ReplayFast.packedGroup 6 0x57c0678164813328145138a61142e0f4c1374091988a1ab40488a1903d1024669086ad03de348a03fc64b01ba026203dc6ed0dc21b941c3833280d308ac4238fcf1a2230bc6908a551305012e7c683730bb63e3402585df0081012e094804b03be46c42ef81b500124b0403a404b80d2012c3168f8d20be04a4376807b0c9627ec50c407b8bbe07b41158d2080d3177c7c683830681012e31686ed138a1ef402585db0bbe04a40b68f8d00721ad4162835b017e2f6c5a681d900f5012e2ef816a8083012c195804b008246fc070807f0096010414882db052e46fc02f814d027a02441f685770b0212bc0e2404b80be01fc0208291058a04a40ef835b00ea02540f286b300f5010603f8041070e0e1404a91dd0d261ef4140404180fe04a41ad8041012a017c5db81ff001247742bd813f025603c434280e10072012c28282e903f201a2020c129041e077c03f835b00ea02540d081e5008207fc0688175030600e409580f11096185432840d1834201d40ef835705d2082c8f980d4808301fc02f835b025202540d081e5029a077c020834b01a205dc162807a808301fc0208357029202446c4414d85f61b420a4c09505f208b2068c07f012a47742cb81b903f603440a48ccd1b062bba0a4c62f07ea153a068c09500be1ccc1a08fbd046501fe0688039069a010427e807f033503461358095025213440b6800900ea03440ac407f84d602541a48267069a0aec03f812900be0f2c17a84fd080e023c048891307e606ac1ed81c9131a10f422083cc8083017c0dd80410292160416d82e3012a47743de80c2829306ec02082db05c629fc061838300be0554162835b025205241798a7f04d608245db8aab222a2b2c09e86070b2605fc3358523008a10cc44a843b029a05f20a4c0950012017c03a81a10c1a077c03dcf11027d01060a4805f068e0524020807b151201d404a800902ae329401c802503c608c2020c18700f6476c04a804100ea077c00481e31a2d061e02f83410293061c04a81490465058e1e78024829306ec03d80db0452017c8ed8b6d176218d4179809502c6052401281e307b63b6476d83fd1842015c76b414980f606ec02f80e303e2476c11d814902c6061c1b281ca830f025415d83eb052205dc0c390a684770254119c1e3083908a68ed83850d26091203dc6f9074a019a02fc0730df60b841148701074e10840f1805f0072009400490030bc608c403d807484631c4440487df27ce04aa114cb13099e051421083db03c635a2109c1b1007103464c080d0801300245fe42018012274a0ffc009180107b6004897283cb002438741e3801218620edc00906f507660048a0a836b002446341a180124e120b7c009271d05b6004934a82d700244a3416580122d6a0afc009157105660048b0e827f00245cb412b80122fd2093c009159903de0048ade81e3002460440d580122ce2068c009148d020e0048a8680fb0024504407580123012031c6450071002e179814280130024005400f8572093439e93a6801734c4448800f0bb6002a007c2f3001e16540af86990286117409480630bb6002401c8127001e1654095876f04521da2031c00f0b2a057c0b5800f0b2a0562011c111032d003e0048ac302520024007826d00c601f401180c50df60b8427e803917fe008c34e807524bd01f60048063024e0bcc41c8f0100fa14bc01c896509fa060c1ad911b122501f60078bfe80c700242eb800f18563f7c41d89930105003e07b8129024e20ec40180d1041e1d0c0318009001e035403e8b9881ab034410781271076200c00487430f1e003c06a894b1622301c17f8653008221c43058a8881ab018c068820f001e049c41d88030e8609d417980d5160e2c3429781d881ab049c41d811b02dd0346094800903be034494480d5185a292206ac009162103460078009024e018c8df80d101aa18342688275027e059407881d916190596007807d971e01f45ca413f81c22912078c127108a1ec468a8a0281ab18340708c0681a3003c8df803902561834007812700121684179813d0bae14bc6034063804a07b410786e7024e20ec401856307a605ba007c5a1133204a40ef812906322ac406a8165007204a4007819505e6049c18c806301a2250c297899a81a303540b280390252003c09388450f62210c3fd8745060e1a7c26290ff236e235c0e781ad01a20a84635813f036a140c07841658252003c03185a112ca1d3434f83290b210356094800f024e20ec18c806325121ff435a803915b225944cd8acf06522a9a031c06309fe13f40b2803880c70684004801f0b4209b40b280390306035433682650066018c16b4165801e0bcc09381df0012134411f816d0a5e1d32095c009007213dc11f410f804a123c0458cea80c7002c093883b0fb2043c1688039004a12ec9f28062821f00240f1810f003e091c5d8410f83c600240f0801f021d018e0f281ff160e07340ed81e103c6049c42287b1025600240ef8ba518560bcc8e48395020a0d6c5bb8cf306a2445c66c803902ca018c1bb850119b507fe0e681e503c6049c42287b110861fec183800903be15346358423040207fc4ba8bb307360e54068821283ff07340f2812710861fec0ef8c6b0a0207fa109c2a1036a03c2100c1e503be07346358501220e049c41d87d900724f9c01241ffa20e) (ReplayFast.packedGroup 6 0x3f3c0378f451c16383c057801d017e0fdc706407f8bbe002203ec11b070101ee8348008802f005c00440539a22352c6618ced18da00ec0d286f080670fdc046402f8012177c2f080190dee0f6c03d813300fa01fc46481dd03ce043c690822b0db6067417081c700a600bc0c482950066023415d8ccb09a901fe00481330bc21bdc88483ad04561564690407d801201ec09985e107b6008c00c86f7041e01f4192807f07520eb48e18559056a0b9401980811aaa14144d284ff02963c7a040c48f06ca023203fc0090bc2008c03d820f00fa0c9409983db00321bdc0f588c9021e26946aa8505042501f600486f700fd01ee00485e107b61bdc03d80e700fa39e404f807fa212067416a407d9fa2352a03dcfc5001101e6042835280eb042402680a080e703e4607405f980608dc5ae404187de002201cd1b9001100de17681d4804f08dc2f8401f810a00e200ac2eb0d0e16ca004c023002a04a40ef801f0d6a00dc01380090c22046c0f68f3e804f04a4013403380e20312013c037024e008c013807d002a002407b801f09ea1ac42898082804f00dc00a81d8803f02140118071004e020405380b1016602d400f809b00e62632013c07100ce008c0138073008201d4132805f00f619d403c835306ae00cc15d80b880f701c403d805f04ca00dc01c85570abe066c0cc82d7021a024c1b180330e6603d42258191035e080203dc6710ce6193404c407580e201d4034809880eb009c039807100ce008c01b80750072157c0cd82d71e620444056809280eb009c020807b08290106038807f0081009e0388067004600dc1368075004e024404d8099088a2a1203aca5b06ae0d5433989be804f01c401b826d00be0994013819b03320b5c1b18ca300660d5c031807901ea112c41581c901320804069860101f2124409181ae804f01c4013809b037a3fc2013c03704da01d45d8807100be099404780ab004e0d8c0198733211a01e4300800a804f00dc1368c1d1f820b04013834703da3482047c0c3040606ec491803880eb07745a4405f80f6023c04c4037804604a401b404180d200e201bc0950012017c03a857d006e01c404281db00820d4c33a81df013210142fb405f806e021406a4037806e017c06ac26b00820d5202fc0d5006e03c404a800903b6017c020922902b204fc02a8164806f05d40788095001204ac282803703b6047a01bc505008208bc35c885310e207fc2028613006e4a6c6a0411186ae0d540e4914a81370214038809a807f15ec01f855c81cf13944e640e19c6204d472e40dd8866318a06ac4f50255002e34d800a804b100401240d187ce0092064c3e9004902fe1fc8024817b0f5401240b7897a0092054c3fb0049027625a8024807313ac01c409b89da00e204cc4ef007102462078038811f104401c407f8a2e00e203dc46b007101e6236803880e313f401c406988ca00e2029d04f00bd001e02c8006809704a4583404380462b0a01fc6bb13e1005e01f804b0bbe3f3c26580250de6178406f802300a6005c04c85e1063e290c2f085990de6468c6f086a9004613ec3898cf11a39005e2f0803f0096177c3238f9320923f3c78d801b0086132c1268ffb004a037c00b89271bc205840388079046e2fe40348ab480f312144718e8a80e3370472a8e01017a38aa00bc0230bc21bcc01f804b0bbe191c2528fcf1e36006c26580530032093400b8bf9156600947c98b55046e13c41658b90802f14d47c9803f0096177c252863d0c8e41247e78f1b0036132c00c824d002e009437985e101be0f4c03884091bc212a42908ab51796085c14d8e7302ce3a1a038cf1b00863f3c8248f9301be01c4478907310161dd41bc80c880e304cc11b8071000635747508dfd1bc2058453b82cf1c5223747294053894a014a034c3d313e9014e78d80431ff63f3c06f868d081237840b084ad0952119421b84810a65012e3239049032500fe37984431f9d008e05b80250d161784048838f009604a405f85eb07b6008c8ee803f067e05143de8053090e0a0436d8d4522c60a341fb8ceb0c7a216c461403f817e008c05b85e123ba1a2c2f5809d007e4c04935807b0c7e2ec4054403f817e02dc2f080230d1647742f58069007e078412f4069804602dc34585e123ba17ac047825e807f02fc05b85e10046012c01f801d02222b140cb817b013500fe05f80b70bc2008c8ee868b0bd6106c39d4023816e1a2c2f5804b13c61784048838f02521bb4115826d0c4e46c415b803f126a06fc10693b10982050c428859b069a01a403c86c1200a3d9c0114079816e1a2c2f587c71792008e011812480d3012c05b812904da24d4073868b007e46c431386ed0bc20f6c2f589e3004a02441c7833f00f2097c03f864700d102fe06880b70bc2477489986ed0b8e4dbc1c192cd038605140c4818f109a3db205bc091071e04a43768693016e02540d88041050e00240b786e300ea0794309863f0e92154a05bc129009607fc13680d1048600242bd80bf02b10246048813f0252017c24f4091812202dc3768091036200e4012804b0252033c1e9847908be03545c7845f27ce188c3ee8bb50c6628d206acb070c462c32048c09101a304a41ac40918bc208ac012868b009604a4007849f04da17ac15b8935166226a4313803f07b6039c0488b92819f04fc2f08b90817f))) (q (q (ReplayFast.packedGroup 6 0x16d2012c043060e1b1c09181270166008642990eb04d600140b586710ce619ac6c18020800b15ac42990eb04d6060c3398cfa80030004021812480030bac30e868506ba009402c8001000a025c5a28aad0f3a088c3d7875f05a60e4a012c13b06ba0bac30d861d0d0a1ac401a8f4f153a16f411c85bf022a01cc280806d0f5a1ebc3c788310f860c0497b845d01de00f411184ab0eba12cc0c283b5004901b61ca806d072501ce53a806d249d01be099802880db069406b40358e2a1e7443287af1ee60e5401a839280d715ec175835d0d0a005418680fb03521e6c3cf879d0f1e204c3d7860f0b8a0e4c02e80d680071a8c001406383ae000a004c0090005018607e800280bf081400140538642000a027c14f000501260ad80028083050c0014039862e000a019c0c3000500c618e800280530324001401d827e0472001c07b0005002e08d8bfe800701fc01c801d0066010400e80430072023c09e80291fa208ac3208d4d1a96023431e86470062355c69f800b1a2210bc06682a3092612346aa80210352466408c81f7000500a602080430072023c0148049013e348473d8e791f9e02fc0354049808600e4047814501ce352a014c041008600a46a5808d1a420c7c3238031185e34448cc8291020500a601c808f028a00e400e808f00da020403780ad1e8a006c12591690ab2412c09e819700c203fc024400b803a1254014800a8067125c245813d05e6068a018c039011e00740b9814c8053007415f91910381007601c808f00720074014808300620f040984031805204ec323801d0072054403f819f0106124c021802301ea35146178cd71306292416c8a3d00c500a601c801d092e007401c81510086058a00ec07f003a00a402183db063e352a014c07b003a010c018812b00661b6c6a2802f254e014c014808d243e192a014c071008646cc011807b13f60f0485580dd0c7a04340ae802906c6013c02f808b0312135202fc16916d2273a029c043254e0a3c3238039011a123c1fb808f02aa458c5b480528067010c1ed807b003a010c0188c2f0c8e18fc0bb8023011a00cc0b58d4900720234247800300be162c6aa40338072123c89b83f7078e026c301819517b605ec26a4031849e093406089fb006230cc019401d8072023c03680911fa2010c0118fcf00d6412c9118f4500360074126806f015a02ac0578157090e0fdc03983791cf602fc73c4091812245a401c40918086260c9118081063e38b409a8e5a80e7000c11b8039076e01cc1848a6f02ce040471740739d9a02fc7674061821229ea022cfbd008a08b4018801b015e024403980df004604ac021807f07ee02e40ab83e100c2033c04c40b9827a02e40a18f44819f13fc0af409986b600a6018802900360262030c0611dda3bbc05f8ee880c3018477580a91dcd018603080511dc900b601680290036148c138860480e702bc018807f07ee010c619817d01b2033c039801b0e76036c5c3827104d9036e057803100fe0fdc02180cf0256008c0ab813d01720c745204073815e00c403f83f701ca01ca067c45907b605f2048c031015e024403f83f68123038c06d8073a1ce05f2006c06b028e00340eb809100e6010c067818680e701ac0a3817f001a09e42d88072828f01040998146831f008c524414780d600340eb812b031e051c67a806722aa0634685418f80d600340eb8043030f039c6b340cf816e35e200cc019019d040e00c8a5480ef0064081400980ee002207ec01901f9060e00c858082ff00645484177803227fa0b7c019131505b600c88ce82d7006431a41678bde00220b2c0190bf9058600c89a882bf2e240044159803221d20abc0190e65055600c8bd2829b00647e5414b8032190a0a4c0191199050e19d8008827f1334004413d8d1e002209dc68d001104ae3798008824f00645d74125803228c2091c0191215047e00c8b9482270064515411180322bca087c0191725043600c838c81f300644db40f7803226e2078c01915f103b600c8a0e81c3006457b40d580322eb2069c0191681032600c833e818b006451940c38d5a002205cc6af001102d600c8a768167006454f40b180322a82053c0191531022600c8aa280af00645d940479cd635b473a403b8d222baa006c00900d6015c7098cdf0076488c0a78ded0e3637bc0d28ffb001a0cec85e8e0700ba011c6ff829f0e1237dc129811301921d4a023c009217602b402380ed049e1774619405780760e8466f403b80120f7470880a919be384c02b8dff0076381c2f0831f04a637dc02286db00120f747088cdf1e4602bc0548e1300ae37fc01d8e071ff600341fb85bb0bba044c8078df680770024708806b07ba337c7fd800d007602a470980571bfe016c2ac8bdd20f2053c31f8def003a37b470c81a5018e0ab42ef8019001a44dc1fb8ac5085621d413a8088814300240389132812b0bcc1a981750129026623e833c812b1d940424093813a012a048c0090d5a01aa047c4cb001101ae00491bb00d6488c6a8406b9db2002403585e101cd01ae6a880090266412c6ea808f1cba01b49118fd100de15647078ed91cfa02b4761813b01c220cc76f8151092e124c38e83070d1e3b74770848d0f761d9c1d8842d07e20ce42dd806b0005023e09988c88107131c004402fa266002200cc00900321ab40174081a446) (ReplayFast.packedGroup 6 0x223c6ac8086803f01fc585801d001e007c1ad811b1a2e21c4586401f800204448c388650f620074020899f072a073c025401d8b42000c088807f15ca4a8442f88110cfa2c2a00dc175010a1d9428287eb10c61b4a00bc35d23aa05043c6878f1e021e643d692a121722a741c98395000210c415181b3019a089c03285f30c3d004e17980791ed60252004c1f50025001e10c800916fd000e03f80030002001c594802f14c203542ba80710a0a00360948c24800f04ac00180010c26001c00b8a17018a006c534860d001a015200dc8a70d8e008200bc001021e000c00080091615003e095800d89e6019a003c001000600a40958007001a03c4058860f0f26201c08d888e801b00041ae8009150618440bc821705061eb43d5825d10063c0461d8b0d089a16a2004c35d00020bac30782190aea1e34074927308621e640d482a3019a01943bc861e800f285c0628a050c22087c97c805501d24fac2798539003a2962002c07f16e5000e000807f16ad000630985bb0c2a0004004800316b244dc09586c70146180c303864b0ce60ac40b680308007010c0038003041e002400086150d8e184c0028a28800f010c0018009000218540068006800b00141bc400d8006083c00480010d8e0de430980048007000c2dd8615000200240068d3d0d8e010c0078b750e12046c63b400f808646cc11586130041003601980430089000e001800900dd000e00480010c361874014813b0066003c0248003009e3fec00b801b001a392c7128dbb018e05c200dcdf51c8e38846dc80eb018e06940c5400d8b7616fc0288047001a39241128e22801f010c2dd8d29003e3494126805f0152006c0c08d22801300cc2dd86130082003c0128043005608ac01a8009013e00b400f4009816e002201ac2f300610026309800f0056009401985bb05e600c400485bf005a34da018c12b0276028c0a9864b02b20fda016c02d00a6126c0f9402b808204ac7e785590c950096309800f006616ec43890eb00621e82007c025001e185458686b1008600ac5318a07021200fa015c043004a1854586800f005615ec01a8165011204244f8402b845600ac5864035961a0d1455b40258c2a2c34007804101ee260c4cb8043068a27aa007c615008227442dd800f006a009401c86d8806b01040a24025806600942df80b71a6d00960078615161a010401985bb0c2602dc5298d73158a1a9c47a400f800218541ad8031001e291200fcd1f0b7e3492007c043161a01040958033003e08ac0078025005700cc56980b7021208546fc80631a5100962bd8024801f03dc00789ea803f010400f89d0804b046c0848248803f01040338145016e33dc1ef8d0d03120634096400f89f2265a003c70516e9000600380010c2a2c34309804301c2052418385bb0d8e03b403b8d5d004202d2003c001000e28440bc823705961ebc3b88258800f000430a8613000e0c1c3638b0d0086236c0108a80800f000430a8613000e168418386c7161a223401089f6800f15ec1ae8685046e001c02c805d0ac1001e003823706ba007c185857b001e0bc4177823706ba186c30e8685004a1714407881510261f643d8886107260e5485c82cf0352069c08c81350272073c3f989610a1d009608a813b00660f9425484ad0a0201a453a924f21720694167885d10be045c3f2877104ae1d2c10d9161057a137a00fc57b000e003c17882ef046e0d7430d861d0d0a1e6c3cf87150f3a200c40988650f5e048485c8393072a0b3c0d480d103a6086c05e85aa801f1a1435888310f362dc2003c57b027600cc1ae861b0c3a1a1422e865f000e08dc5b880fb0f3e140440982fd0241001e32f835d0d0a001c187879f006a204c02d812e800f117409d803300b204547ed80728003186c30e86850d620bac000857b000e00cc09d800f06ba01ac02d8237006a2a7408a807300da14043d6883108ba12aa007c13b0066001c000857b0c2a1ac4309800f0b7e00ac400811b143a044a007c57b05d61a1400f85c5102a1c54186835b001d007e11b8112802b1aec2398471046a0c02008c20725ed003e08f8853014d001e00092f90c22087c9aa40018002001c021827505d6058409282ff046e1e4c7f38256800f010c00082eb0c36187434286b1001e016c2de8239002a2a740128f5f104e4bdc10e8011249e268c0d980f308c2001a008c0010d0a187430d800f004a3d7c97b805b0b7a08e400a8a9d0d620bac413845d23aa0d7413f801114ea3efc28084f309a6007a008c1a51fb222a400840258d0a187430d800100b616f411c8015153a0d7417586b10f5e217c1ca8393217206a416680250ffe09fc17f878d0e1603cc09b8f7b08be0292012c1a905d614e401291d50f1a1c2c26980a4804b04d411e401586ba0bac358879b0e2a1e743c7883110ca1ebc97b91d501de42e41ca8393043a06a4166827f036e074c3fe87ef08c614e4287400f86ba0bac15383070d623d3c00a80fb0f361e740d4878f0f5e4bdc1c982cd04fe1ff429c8029113e04cc11e400185d60c1c30a861b0c3a16ec3638613000208dc012835d0aea2dc40a080150f361e7408281cd03521e3c3d792f70726083c10882c5059e010c03d8613001e04ac3258291002e098c030814b1a5d01ee1628ad3117e04ac08b85d30c961d2c00b902f005a09346978d2b069a)) (q (ReplayFast.packedGroup 5 0x4001800714c20014175937516fe094c45940078082000c00e800b02360024003800116ad00263588041003a000451388a305d6005c343937525422dfc459810b020e0a7c42e80a1001213dc22f857f0945001600080048017000403f810e8003003c00c804302520054020801d0026003c005800100222d52005c00f0016008c615400b813a003c0ef8015008204cc00e8013004602845bc849d05d6042c083800b046e1a2422f86b508fe19843eb85850b0e1e640fe4015803a003c0118043002a04a40ef801b1856073c25c8074803702dc0ef804d0fee2fbc0d680a0802b010c00d40138026003c00e818f008600545128041130602dc0218125014213dc02687f7025206b452b40158086227c092800104ea4a845bf885d0f1e475401e8107014209cc22f80248027003c00e8013031e0054020802300862b5c4f78057064a042416583050f263f9c12d40158026063c007801d0086008c56b805704aa2de2009c00f0026010c5214013808600540078b55003a007c0848012803f010400dc00f1399004e00f801d001e0104010835b016e004c18287950fbe006a009c01f003a003c020802106b6004c09489888043000434283b30d9e0b2c42e885f132a1e3c408810906020c1432e927c803f00540008685001e007400f835b00860584069804101f204247b8401f8086003c00e8161002a034c02080f902120c143ca87df016e006e4b081d0802b0004007801d05d608dc459801880230bac1ae8026801f007401480230022042402089d50022010400e8029021200542d0801b0b224b3c402800f003d006e008801d0052042400a82190252077c179800100824b044e589d110e244541ad801a8023008c00e8015043200442d088ef0252077c06592c111e22d6413580210c5605b431f84508053007400a857b0236092200ac01d0052260c08480b700561aec08d907310121f7c00a865f090500ae00e80291306008c524801102120004342857b023602dc43d87dd0fae201c4098f010b5617042e1822101a24c9401b86ce805300440208a1e8023007408d80110d621a24175857b005220c422f80a080530004014885d2542044a014c0bb101e19f2008c11b0af6008c5248219002100960008549151d007e35887fe802b046c241801526490076508801f003a010c03f8b28803f012c02181110b7600740118b2f0d0a0004012804115d600ec1ae801e804b00740118b2f012605bc14980a0803f4a842f8885f0cba144200ec01d00462c4200ec01f003a01044cf807f0222046c05b8025150615ec342800100520df42d340299002202478087df0d9e25b41ad81d0804b) (q (ReplayFast.packedGroup 1 0x7408480b7000a002c00084f700fa013452487f7025206b452c400580060074005800113d202dc05084f700ea073c00640038002300c020801d0016) (ReplayFast.packedGroup 0 0x21807f0046000400189cf0142)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31203 : (runProg 6 (evenMask 217) (s31203,get4 s31203 0) p31203).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h4 h28 h30 h38 h42 h64 h78 h84 h90 h93 h100 h102 h106 h107 h116 h118 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u58 := (R u62 (R u57 (R u42 Z2971 42) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s31203 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3775,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z847 65),(R Z5065 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1842 u4 4) u52 52),(R (R Z5745 u38 38) u102 102),(R (R Z1842 u4 4) u52 52),(R (R Z1842 u4 4) u52 52)⟩,⟨Z2764,Z7103,Z2764,Z2764⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4030,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1097 u30 30),(R Z5202 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R u42 Z2159 42) u58 58),Z6218,(R (R u42 Z2159 42) u58 58),(R (R u42 Z2159 42) u58 58)⟩,⟨(R u57 Z3020 57),(R Z7530 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4428 u38 38) u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5361 u90 90) u100 100),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2401,(R Z6768 u4 4),Z2401,Z2401⟩,Z3318⟩,⟨⟨(R u78 Z632 78),(R (R Z4752 u84 84) u90 90),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u93 Z1591 93),Z5505,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u57 Z2516 57),(R Z6880 u4 4),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3820,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z884,(R Z5094 u84 84),Z884,Z884⟩,⟨(R u7 Z1984 7),Z5834,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2849 u56 56),Z7208,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4166 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1137 7),Z5242,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2233 107),(R Z6410 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7580,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z520,(R Z4494 u100 100),Z520,Z520⟩,⟨Z1375,(R Z5398 u90 90),Z1375,Z1375⟩,⟨(R u107 Z2434 107),(R (R Z6796 u4 4) u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3380⟩,⟨⟨Z705,(R Z4793 u90 90),Z705,Z705⟩,⟨Z1639,Z5628,Z1639,Z1639⟩,⟨Z2560,Z6900,Z2560,Z2560⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3862,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z942,(R (R (R Z5141 u38 38) u84 84) u102 102),Z942,Z942⟩,⟨(R u71 Z2021 71),(R Z5958 u4 4),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u120 Z2914 120),Z7364,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z332 71),Z4237,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),Z5287,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2259,(R Z6719 u4 4),Z2259,Z2259⟩,⟨(R u126 Z3202 126),(R Z7691 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R (R Z4540 u38 38) u102 102),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5437,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2467,(R Z6831 u4 4),Z2467,Z2467⟩,Z3433⟩,⟨⟨(R u71 Z745 71),(R Z4844 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1695 65),(R (R (R Z5659 u38 38) u100 100) u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2634 u52 52),Z6967,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3884,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1046,(R Z5178 u84 84),Z1046,Z1046⟩,⟨(R u57 (R u42 Z2091 42) 57),(R Z6026 u4 4),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R (R u57 Z2948 57) u58 58),Z7456,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4307 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u120 Z1223 120),(R Z5314 u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2323,(R Z6744 u4 4),Z2323,Z2323⟩,⟨(R Z3258 u125 125),(R Z7760 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z589,Z4650,Z589,Z589⟩,⟨Z1563,Z5482,Z1563,Z1563⟩,⟨Z2491,(R Z6853 u4 4),Z2491,Z2491⟩,Z3495⟩,⟨⟨(R u78 Z795 78),Z4882,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5707 u100 100),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7012,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3782,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),(R Z5071 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1894 u38 38),(R (R Z5752 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7124,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4126 u84 84) u90 90),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1103,(R Z5207 u90 90),Z1103,Z1103⟩,⟨(R u107 Z2216 107),Z6294,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u57 Z3033 57),Z7541,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u42 Z456 42),Z4447,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1358,(R (R (R Z5367 u38 38) u90 90) u102 102),Z1358,Z1358⟩,⟨Z2411,(R Z6773 u4 4),Z2411,Z2411⟩,Z3323⟩,⟨⟨(R u78 Z682 78),(R Z4766 u84 84),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1597,(R Z5591 u100 100),Z1597,Z1597⟩,⟨(R u57 Z2524 57),Z6887,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3824,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5098 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),Z5841,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 Z2854 120),Z7219,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4182 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5247 u38 38) u100 100) u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2237 107),Z6478,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u116 Z3106 116),(R Z7590 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4511 u100 100),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1386,(R Z5403 u90 90),Z1386,Z1386⟩,⟨(R u107 Z2439 107),(R Z6802 u4 4),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3386⟩,⟨⟨(R u7 Z714 7),(R (R Z4802 u38 38) u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1655 u94 94),Z5634,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R Z2582 u52 52) u58 58),Z6920,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z964 u84 84),(R (R (R Z5147 u38 38) u84 84) u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2030,(R Z5974 u4 4),Z2030,Z2030⟩,⟨(R u120 Z2924 120),Z7406,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4254 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1187,Z5292,Z1187,Z1187⟩,⟨(R u107 Z2275 107),(R Z6725 u4 4),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3228,Z7708,Z3228,Z3228⟩⟩,⟨⟨Z577,(R (R Z4551 u38 38) u102 102),Z577,Z577⟩,⟨(R u93 Z1484 93),(R Z5446 u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2478 u64 64),(R (R Z6839 u4 4) u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3441⟩,⟨⟨(R u71 Z751 71),(R (R Z4851 u38 38) u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1703 65),(R Z5681 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2642 116),Z6978,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3663⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3915,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1056,(R Z5183 u84 84),Z1056,Z1056⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6082,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z2953 121),Z7493,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z387,(R Z4322 u100 100),Z387,Z387⟩,⟨Z1235,(R Z5320 u90 90),Z1235,Z1235⟩,⟨(R Z2342 u125 125),(R Z6750 u4 4),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R Z3263 u125 125),Z7772,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z593,Z4667,Z593,Z593⟩,⟨Z1578,Z5487,Z1578,Z1578⟩,⟨Z2498,(R Z6859 u4 4),Z2498,Z2498⟩,Z3503⟩,⟨⟨(R u78 Z799 78),Z4889,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1771,(R (R Z5728 u38 38) u102 102),Z1771,Z1771⟩,⟨Z2725,Z7026,Z2725,Z2725⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3787,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z866,(R (R (R (R Z5077 u38 38) u84 84) u90 90) u102 102),Z866,Z866⟩,⟨Z1914,Z5821,Z1914,Z1914⟩,⟨(R u62 Z2790 62),Z7147,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4138 u84 84),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5216,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u107 Z2221 107),Z6354,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u121 Z3055 121),Z7548,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u78 Z477 78),(R (R (R Z4469 u38 38) u100 100) u102 102),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R Z1365 u28 28),(R (R (R Z5372 u38 38) u90 90) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2426 u43 43),(R (R Z6783 u4 4) u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3333⟩,⟨⟨(R u78 Z689 78),Z4776,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1614,(R (R Z5602 u38 38) u102 102),Z1614,Z1614⟩,⟨(R u121 Z2541 121),(R Z6891 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3835,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,(R Z5121 u84 84),Z917,Z917⟩,⟨(R u7 Z1997 7),Z5849,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 Z2859 120),(R Z7252 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4189 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1158 71),(R (R Z5261 u38 38) u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2241 107),(R Z6538 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7594 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z540,(R (R Z4527 u38 38) u102 102),Z540,Z540⟩,⟨Z1391,(R Z5410 u90 90),Z1391,Z1391⟩,⟨(R u107 Z2446 107),(R Z6810 u4 4),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3415⟩,⟨⟨(R u7 Z722 7),Z4812,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1663 1),Z5641,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2589 116),Z6940,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3876,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z969,(R Z5168 u84 84),Z969,Z969⟩,⟨(R (R Z2053 u38 38) u56 56),(R (R Z5990 u4 4) u28 28),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u57 Z2940 57),(R Z7413 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4271 u38 38) u90 90) u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1203,Z5298,Z1203,Z1203⟩,⟨Z2295,(R Z6733 u4 4),Z2295,Z2295⟩,⟨(R Z3234 u64 64),(R Z7736 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z581,Z4623,Z581,Z581⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R Z5456 u38 38) u102 102),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2482,(R (R Z6843 u4 4) u28 28),Z2482,Z2482⟩,Z3447⟩,⟨⟨Z778,(R (R Z4855 u38 38) u102 102),Z778,Z778⟩,⟨(R u42 Z1720 42),(R Z5687 u100 100),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u116 Z2646 116),(R Z6992 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3691⟩⟩,⟨⟨⟨Z194,(R Z3978 u84 84),Z194,Z194⟩,⟨(R u93 Z1067 93),(R Z5189 u84 84),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u42 Z2141 42),Z6118,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u121 Z2961 121),(R Z7512 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4338,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1251 57),(R Z5326 u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2347 u125 125),(R Z6756 u4 4),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u126 Z3294 126),Z7788,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z597,Z4687,Z597,Z597⟩,⟨(R u93 Z1582 93),Z5493,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2503,(R Z6864 u4 4),Z2503,Z2503⟩,Z3510⟩,⟨⟨Z809,Z4899,Z809,Z809⟩,⟨(R Z1791 u43 43),(R (R Z5733 u38 38) u102 102),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2740,Z7078,Z2740,Z2740⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3803,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z879,(R (R Z5084 u84 84) u90 90),Z879,Z879⟩,⟨(R Z1922 u102 102),Z5826,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2839,Z7166,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4147 u38 38) u84 84) u102 102),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5236 u38 38) u102 102),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u107 Z2225 107),Z6382,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u121 Z3059 121),Z7561,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4484 u100 100),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1370,(R Z5393 u90 90),Z1370,Z1370⟩,⟨Z2430,(R Z6789 u4 4),Z2430,Z2430⟩,Z3372⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4782,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5607 u38 38) u102 102),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2548 121),Z6895,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3858,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z932,(R (R Z5130 u84 84) u100 100),Z932,Z932⟩,⟨(R u71 Z2013 71),Z5859,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2877,Z7337,Z2877,Z2877⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4211 u38 38) u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),(R (R Z5266 u38 38) u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u42 Z2255 42),(R Z6558 u28 28),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u62 Z3182 62),(R Z7646 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z553,(R (R Z4532 u38 38) u102 102),Z553,Z553⟩,⟨Z1427,(R Z5417 u90 90),Z1427,Z1427⟩,⟨Z2458,(R Z6821 u4 4),Z2458,Z2458⟩,Z3425⟩,⟨⟨(R u71 Z736 71),Z4834,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1674 1),(R (R (R Z5655 u38 38) u100 100) u102 102),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2611 u118 118),Z6952,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3880,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z995 u4 4) u28 28) u52 52),(R Z5173 u84 84),(R (R (R Z995 u4 4) u28 28) u52 52),(R (R (R Z995 u4 4) u28 28) u52 52)⟩,⟨(R u120 Z2076 120),(R Z6006 u4 4),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z2944 57),(R Z7434 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4289 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1210,Z5303,Z1210,Z1210⟩,⟨Z2318,(R Z6739 u4 4),Z2318,Z2318⟩,⟨Z3254,(R Z7743 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z585,Z4642,Z585,Z585⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5460 u38 38) u102 102),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2487,(R Z6848 u4 4),Z2487,Z2487⟩,Z3471⟩,⟨⟨Z783,Z4877,Z783,Z783⟩,⟨(R Z1735 u38 38),(R Z5692 u100 100),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2665,(R Z6998 u28 28),Z2665,Z2665⟩,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4007 u38 38) u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,(R (R Z5196 u90 90) u100 100),Z1079,Z1079⟩,⟨(R u42 Z2149 42),Z6166,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7523 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4363,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5347 u90 90),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u62 (R u42 Z2360 42) 62),(R Z6761 u4 4),(R u62 (R u42 Z2360 42) 62),(R u62 (R u42 Z2360 42) 62)⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R Z625 u29 29),Z4702,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1586,Z5498,Z1586,Z1586⟩,⟨Z2507,(R Z6874 u4 4),Z2507,Z2507⟩,Z3519⟩,⟨⟨(R u1 Z823 1),(R Z5058 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1819,(R (R Z5738 u38 38) u102 102),Z1819,Z1819⟩,⟨Z2745,Z7091,Z2745,Z2745⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3776,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R Z5066 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1843 u4 4) u52 52),(R (R Z5746 u38 38) u102 102),(R (R Z1843 u4 4) u52 52),(R (R Z1843 u4 4) u52 52)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7106,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z247,Z4042,Z247,Z247⟩,⟨(R Z1098 u30 30),(R Z5203 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R u42 Z2160 42) u58 58),Z6238,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R u57 Z3022 57),Z7534,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z436,Z4439,Z436,Z436⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5362 u90 90) u100 100),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2403,(R (R Z6769 u4 4) u28 28),Z2403,Z2403⟩,Z3319⟩,⟨⟨(R u93 (R u78 Z635 78) 93),(R (R (R Z4757 u38 38) u84 84) u102 102),(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨(R u93 Z1592 93),Z5508,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u57 Z2518 57),Z6884,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3821,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z887,(R Z5095 u84 84),Z887,Z887⟩,⟨(R u7 Z1986 7),Z5837,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2850 u56 56),Z7210,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4169 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1139 7),Z5243,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2234 107),Z6419,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7581,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z522,(R Z4498 u100 100),Z522,Z522⟩,⟨Z1377,(R Z5399 u90 90),Z1377,Z1377⟩,⟨Z2435,(R Z6798 u4 4),Z2435,Z2435⟩,Z3382⟩,⟨⟨(R u7 Z707 7),(R Z4795 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1649,Z5630,Z1649,Z1649⟩,⟨Z2567,Z6905,Z2567,Z2567⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3863,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z943,(R (R (R Z5142 u38 38) u84 84) u102 102),Z943,Z943⟩,⟨(R u71 Z2022 71),(R Z5962 u4 4),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u120 (R u116 Z2921 116) 120),Z7402,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R u71 Z333 71),Z4239,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1175 71),Z5288,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2260,(R (R Z6721 u4 4) u28 28),Z2260,Z2260⟩,⟨(R u126 Z3205 126),(R Z7692 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z573,(R (R Z4546 u38 38) u102 102),Z573,Z573⟩,⟨(R (R Z1444 u84 84) u90 90),Z5438,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2472,(R Z6832 u4 4),Z2472,Z2472⟩,Z3434⟩,⟨⟨(R u71 Z746 71),(R Z4845 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1698 65),(R (R (R Z5661 u38 38) u100 100) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2635 u52 52),(R Z6972 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3654⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3885,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u93 Z1051 93),(R Z5179 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u57 Z2100 57),Z6030,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2949 121),Z7458,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4308 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u120 Z1224 120),(R (R Z5315 u90 90) u100 100),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2330,(R Z6745 u4 4),Z2330,Z2330⟩,⟨(R Z3259 u125 125),(R Z7762 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z590,Z4651,Z590,Z590⟩,⟨Z1572,Z5483,Z1572,Z1572⟩,⟨Z2493,(R Z6856 u4 4),Z2493,Z2493⟩,Z3498⟩,⟨⟨(R u78 Z796 78),Z4883,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u106 106),(R (R Z5725 u38 38) u102 102),(R (R (R Z1764 u100 100) u102 102) u106 106),(R (R (R Z1764 u100 100) u102 102) u106 106)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z7022,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3783,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z856 65),(R Z5072 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1908,Z5817,Z1908,Z1908⟩,⟨(R Z2771 u125 125),(R Z7129 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),(R (R Z4127 u84 84) u90 90),(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨Z1105,(R (R Z5211 u38 38) u102 102),Z1105,Z1105⟩,⟨(R u107 Z2217 107),(R Z6310 u28 28),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u121 Z3045 121),Z7542,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u42 Z460 42),Z4448,(R u42 Z460 42),(R u42 Z460 42)⟩,⟨(R Z1362 u28 28),(R (R (R Z5368 u38 38) u90 90) u102 102),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2415,(R Z6774 u4 4),Z2415,Z2415⟩,Z3325⟩,⟨⟨(R u78 Z683 78),(R Z4768 u90 90),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1598,(R Z5596 u100 100),Z1598,Z1598⟩,⟨(R u57 Z2525 57),Z6888,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3825,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5116 u38 38) u84 84) u102 102),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),Z5842,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 Z2855 120),Z7223,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4183 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),(R Z5251 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2238 107),Z6490,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u116 Z3115 116),(R Z7591 u28 28),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u107 Z529 107),(R (R Z4521 u38 38) u102 102),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1388,(R Z5404 u90 90),Z1388,Z1388⟩,⟨(R u107 Z2440 107),(R Z6806 u4 4),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3388⟩,⟨⟨(R u7 Z716 7),Z4805,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1656 u94 94),Z5636,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6922 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3873,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z966 u84 84),(R Z5165 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2035,(R Z5978 u4 4),Z2035,Z2035⟩,⟨(R u120 (R Z2928 u118 118) 120),Z7407,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4263 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1193,Z5294,Z1193,Z1193⟩,⟨(R u107 Z2278 107),(R Z6726 u4 4),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3231,Z7727,Z3231,Z3231⟩⟩,⟨⟨Z578,(R (R Z4552 u38 38) u102 102),Z578,Z578⟩,⟨(R u93 Z1485 93),(R Z5447 u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2479 u64 64),(R (R Z6840 u4 4) u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3443⟩,⟨⟨Z754,(R (R Z4852 u38 38) u102 102),Z754,Z754⟩,⟨(R u65 Z1704 65),(R Z5682 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2643 116),Z6979,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3670⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z3931 u38 38) u102 102),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u93 Z1058 93),(R Z5185 u84 84),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u121 Z2126 121),Z6086,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2955 121),Z7496,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4325 u38 38) u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),(R Z5321 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2344 u125 125),(R Z6751 u4 4),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u126 Z3291 126),Z7777,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z594,Z4670,Z594,Z594⟩,⟨(R Z1579 u29 29),Z5488,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2499,(R Z6860 u4 4),Z2499,Z2499⟩,Z3505⟩,⟨⟨(R u78 Z800 78),Z4890,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R Z1787 u43 43),(R (R Z5730 u38 38) u102 102),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2731,Z7031,Z2731,Z2731⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3789,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z873,(R (R Z5080 u84 84) u90 90),Z873,Z873⟩,⟨(R Z1919 u102 102),Z5822,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2825,Z7153,Z2825,Z2825⟩⟩,⟨⟨(R Z296 u102 102),(R Z4139 u84 84),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1125 u118 118),Z5218,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u107 Z2222 107),Z6358,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7549,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R (R Z4470 u38 38) u100 100) u102 102),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R Z1366 u28 28),(R Z5390 u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2427 u43 43),(R Z6785 u4 4),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3337⟩,⟨⟨(R u78 Z693 78),Z4777,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5603 u38 38) u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),Z6892,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3837,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z919,(R Z5122 u84 84),Z919,Z919⟩,⟨(R u71 Z2007 71),Z5852,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u120 Z2860 120),Z7283,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4191 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),(R (R Z5262 u38 38) u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2242,(R Z6542 u28 28),Z2242,Z2242⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7596 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z546,(R (R Z4529 u38 38) u102 102),Z546,Z546⟩,⟨Z1392,(R Z5411 u90 90),Z1392,Z1392⟩,⟨Z2451,(R Z6811 u4 4),Z2451,Z2451⟩,Z3417⟩,⟨⟨(R u7 Z723 7),Z4830,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),Z5642,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2590 116),Z6947,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3877,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z971,(R Z5170 u84 84),Z971,Z971⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z5994 u4 4),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u57 Z2941 57),Z7415,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4272 u38 38) u90 90) u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1205 u56 56),Z5299,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2296,(R Z6735 u4 4),Z2296,Z2296⟩,⟨(R Z3235 u64 64),(R Z7737 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z582,Z4625,Z582,Z582⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R Z5457 u38 38) u102 102),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2484,(R (R Z6844 u4 4) u28 28),Z2484,Z2484⟩,Z3449⟩,⟨⟨(R Z779 u14 14),(R (R Z4857 u38 38) u102 102),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u42 Z1726 42),(R Z5688 u100 100),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u116 Z2647 116),(R Z6995 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3692⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3990,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1072,(R Z5192 u84 84),Z1072,Z1072⟩,⟨(R u42 Z2143 42),(R Z6130 u28 28),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u121 Z2962 121),Z7514,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4342,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R (R Z5341 u38 38) u90 90) u102 102),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2348,(R Z6757 u4 4),Z2348,Z2348⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7823,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z598,Z4688,Z598,Z598⟩,⟨(R u93 Z1583 93),Z5494,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2504,(R Z6865 u4 4),Z2504,Z2504⟩,Z3512⟩,⟨⟨Z811,Z4900,Z811,Z811⟩,⟨(R u107 Z1802 107),(R (R Z5734 u38 38) u102 102),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2741,Z7087,Z2741,Z2741⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3805,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z880,(R (R Z5086 u84 84) u90 90),Z880,Z880⟩,⟨Z1923,Z5827,Z1923,Z1923⟩,⟨Z2842,Z7167,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z309 7),(R Z4162 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1129,Z5239,Z1129,Z1129⟩,⟨(R u107 Z2226 107),Z6386,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7565,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4485 u100 100),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1372,(R Z5395 u90 90),Z1372,Z1372⟩,⟨Z2431,(R Z6790 u4 4),Z2431,Z2431⟩,Z3373⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4783,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5625,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2550 121),Z6896,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3859,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z935,(R (R Z5131 u84 84) u100 100),Z935,Z935⟩,⟨(R u71 Z2016 71),Z5862,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z7343 u28 28),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u71 Z329 71),Z4222,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1169 71),(R (R Z5267 u38 38) u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u42 Z2256 42),(R Z6566 u28 28),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u62 Z3191 62),(R Z7647 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z559,(R (R Z4535 u38 38) u102 102),Z559,Z559⟩,⟨Z1430,(R (R Z5432 u38 38) u102 102),Z1430,Z1430⟩,⟨Z2459,(R Z6822 u4 4),Z2459,Z2459⟩,Z3427⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4838 u38 38) u100 100) u102 102),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1689 65),(R (R (R Z5656 u38 38) u100 100) u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,Z6955,Z2613,Z2613⟩,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3881,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z996 u4 4) u28 28) u52 52),(R Z5174 u84 84),(R (R (R Z996 u4 4) u28 28) u52 52),(R (R (R Z996 u4 4) u28 28) u52 52)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z6010 u4 4),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u57 Z2945 57),(R Z7445 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4292 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u120 Z1212 120),Z5308,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2319,(R Z6740 u4 4),Z2319,Z2319⟩,⟨Z3255,(R Z7744 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z586,Z4643,Z586,Z586⟩,⟨Z1553,(R (R Z5462 u38 38) u102 102),Z1553,Z1553⟩,⟨Z2488,(R Z6849 u4 4),Z2488,Z2488⟩,Z3472⟩,⟨⟨(R u78 Z785 78),Z4878,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R Z5696 u100 100),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z7000 u28 28),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4022,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1082,(R (R (R Z5197 u38 38) u90 90) u102 102),Z1082,Z1082⟩,⟨(R u42 Z2151 42),Z6178,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7524 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4421 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R (R (R Z5352 u38 38) u90 90) u100 100) u102 102),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u126 Z2377 126),(R Z6763 u4 4),(R u126 Z2377 126),(R u126 Z2377 126)⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R u93 (R u78 Z628 78) 93),Z4719,(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨Z1588,Z5501,Z1588,Z1588⟩,⟨(R u57 Z2509 57),(R Z6875 u4 4),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3527⟩,⟨⟨(R u65 Z840 65),(R Z5060 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1820,(R (R Z5739 u38 38) u102 102),Z1820,Z1820⟩,⟨Z2757,(R Z7097 u28 28),Z2757,Z2757⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3778,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z851 65),(R Z5068 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R (R Z5748 u38 38) u102 102),Z1871,Z1871⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7108 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R Z268 u14 14),Z4043,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1101 u30 30),(R Z5204 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R u42 Z2161 42) u58 58),Z6246,(R (R u42 Z2161 42) u58 58),(R (R u42 Z2161 42) u58 58)⟩,⟨(R u57 Z3029 57),Z7536,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z440,Z4440,Z440,Z440⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z5365 u38 38) u90 90) u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2404,(R Z6771 u4 4),Z2404,Z2404⟩,Z3321⟩,⟨⟨(R u78 Z679 78),(R Z4760 u84 84),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u93 Z1594 93),(R (R (R Z5587 u38 38) u100 100) u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u57 Z2521 57),Z6885,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3822,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z897,(R Z5096 u84 84),Z897,Z897⟩,⟨(R u7 Z1987 7),Z5838,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 Z2852 120),Z7211,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4170 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),Z5245,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2235 107),Z6434,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7588 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4506 u100 100),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1379,(R Z5401 u90 90),Z1379,Z1379⟩,⟨Z2437,(R Z6799 u4 4),Z2437,Z2437⟩,Z3384⟩,⟨⟨(R u7 Z710 7),(R Z4797 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1653 u94 94),Z5632,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2579,(R Z6907 u28 28),Z2579,Z2579⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3864,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z958,(R (R (R Z5144 u38 38) u84 84) u102 102),Z958,Z958⟩,⟨(R u71 Z2023 71),(R Z5966 u4 4),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u120 (R u116 Z2922 116) 120),Z7403,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨Z334,Z4247,Z334,Z334⟩,⟨Z1182,Z5290,Z1182,Z1182⟩,⟨Z2261,(R Z6723 u4 4),Z2261,Z2261⟩,⟨(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R Z7693 u28 28),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126)⟩⟩,⟨⟨Z574,(R (R Z4547 u38 38) u102 102),Z574,Z574⟩,⟨(R Z1445 u84 84),Z5439,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R Z2475 u64 64),(R Z6834 u4 4),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3437⟩,⟨⟨(R u71 Z748 71),(R Z4847 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1700 65),(R (R (R Z5662 u38 38) u100 100) u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2637 u52 52),Z6976,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3658⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3886,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1053,(R Z5181 u84 84),Z1053,Z1053⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6038,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2951 121),Z7482,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4311 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u120 Z1228 120),(R (R (R Z5316 u38 38) u90 90) u102 102),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2332,(R Z6747 u4 4),Z2332,Z2332⟩,⟨(R Z3260 u125 125),Z7769,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z591,Z4654,Z591,Z591⟩,⟨(R Z1574 u29 29),Z5484,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2495,(R Z6857 u4 4),Z2495,Z2495⟩,Z3500⟩,⟨⟨(R u78 Z797 78),Z4885,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1765,(R (R Z5726 u38 38) u102 102),Z1765,Z1765⟩,⟨Z2719,Z7023,Z2719,Z2719⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3784,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z859,(R (R Z5073 u84 84) u90 90),Z859,Z859⟩,⟨Z1909,Z5818,Z1909,Z1909⟩,⟨(R u62 Z2777 62),(R Z7130 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u78 Z284 78),(R (R Z4128 u84 84) u90 90),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1108,Z5214,Z1108,Z1108⟩,⟨(R u107 Z2219 107),Z6334,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7545,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z461 u14 14),Z4455,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1363 u28 28),(R (R (R Z5369 u38 38) u90 90) u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2417,(R Z6775 u4 4),Z2417,Z2417⟩,Z3326⟩,⟨⟨(R u78 Z685 78),(R Z4772 u100 100),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1604,(R (R Z5600 u38 38) u102 102),Z1604,Z1604⟩,⟨Z2530,Z6889,Z2530,Z2530⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5119 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1995 7),Z5845,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 Z2856 120),(R Z7249 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4184 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),(R Z5256 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2239 107),(R Z6494 u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u116 Z3117 116),(R Z7592 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4523 u38 38) u102 102),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1389,(R Z5406 u90 90),Z1389,Z1389⟩,⟨Z2441,(R (R Z6808 u4 4) u28 28),Z2441,Z2441⟩,Z3390⟩,⟨⟨(R u7 Z719 7),Z4807,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1658 u94 94),Z5638,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2585 u58 58),Z6926,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z967 u84 84),(R Z5166 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2048,(R Z5982 u4 4),Z2048,Z2048⟩,⟨(R u57 Z2938 57),Z7408,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4264 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1196,Z5296,Z1196,Z1196⟩,⟨Z2287,(R Z6731 u4 4),Z2287,Z2287⟩,⟨(R Z3232 u64 64),(R Z7733 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z579,Z4621,Z579,Z579⟩,⟨(R u93 Z1487 93),(R Z5449 u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2480 u64 64),(R (R Z6841 u4 4) u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3445⟩,⟨⟨Z758,(R (R Z4853 u38 38) u102 102),Z758,Z758⟩,⟨Z1706,(R Z5683 u100 100),Z1706,Z1706⟩,⟨(R u116 Z2644 116),(R Z6982 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3689⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3947,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u93 Z1060 93),(R Z5186 u84 84),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u121 Z2128 121),Z6102,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2956 121),Z7498,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4327 u38 38) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1245 57),(R Z5322 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2345 u125 125),(R (R Z6754 u4 4) u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7778,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z595,Z4674,Z595,Z595⟩,⟨(R u93 Z1580 93),Z5490,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2501,(R Z6862 u4 4),Z2501,Z2501⟩,Z3506⟩,⟨⟨Z802,Z4892,Z802,Z802⟩,⟨Z1788,(R (R Z5731 u38 38) u102 102),Z1788,Z1788⟩,⟨Z2735,Z7048,Z2735,Z2735⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3792,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z875,(R (R Z5081 u84 84) u90 90),Z875,Z875⟩,⟨(R Z1920 u102 102),Z5823,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2836,Z7159,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4142 u84 84) u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5220,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u107 Z2223 107),(R Z6362 u28 28),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u121 Z3057 121),Z7557,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z493,(R (R (R Z4472 u38 38) u100 100) u102 102),Z493,Z493⟩,⟨Z1368,(R Z5391 u90 90),Z1368,Z1368⟩,⟨(R u107 Z2428 107),(R Z6786 u4 4),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3339⟩,⟨⟨(R u78 Z696 78),Z4778,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5604 u38 38) u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2544 121),Z6893,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3569⟩⟩,⟨⟨⟨Z35,Z3840,Z35,Z35⟩,⟨Z922,(R Z5123 u84 84),Z922,Z922⟩,⟨(R u71 Z2010 71),Z5855,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2865,Z7301,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z326 71),Z4194,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1163 71),(R (R Z5263 u38 38) u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u42 Z2253 42),(R Z6550 u28 28),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7629,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z547,(R (R Z4530 u38 38) u102 102),Z547,Z547⟩,⟨Z1393,(R Z5413 u90 90),Z1393,Z1393⟩,⟨Z2454,(R Z6813 u4 4),Z2454,Z2454⟩,Z3422⟩,⟨⟨(R u7 Z725 7),Z4831,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1668 1),Z5643,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2596,(R Z6949 u28 28),Z2596,Z2596⟩,Z3632⟩⟩,⟨⟨⟨Z87,Z3878,Z87,Z87⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5171 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z2055 u56 56),(R Z5998 u4 4),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2942 57),Z7419,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4284 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1206 u56 56),Z5301,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2310,(R Z6737 u4 4),Z2310,Z2310⟩,⟨Z3244,(R Z7738 u28 28),Z3244,Z3244⟩⟩,⟨⟨Z583,Z4627,Z583,Z583⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5458 u38 38) u102 102),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2485,(R (R Z6845 u4 4) u28 28),Z2485,Z2485⟩,Z3469⟩,⟨⟨(R Z780 u14 14),(R (R Z4858 u38 38) u102 102),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1728,(R Z5689 u100 100),Z1728,Z1728⟩,⟨(R u116 Z2649 116),(R Z6996 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4002 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,(R Z5193 u90 90),Z1076,Z1076⟩,⟨(R u42 Z2145 42),Z6150,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u121 Z2963 121),Z7517,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4346,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),(R Z5344 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 Z2351 62),(R Z6759 u4 4),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u126 Z3302 126),Z7834,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z599,Z4689,Z599,Z599⟩,⟨Z1584,Z5495,Z1584,Z1584⟩,⟨Z2505,(R Z6866 u4 4),Z2505,Z2505⟩,Z3515⟩,⟨⟨(R u1 Z814 1),Z4903,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u107 Z1808 107),(R (R Z5736 u38 38) u102 102),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2743,Z7088,Z2743,Z2743⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3806,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z881,(R (R Z5087 u84 84) u90 90),Z881,Z881⟩,⟨Z1977,Z5830,Z1977,Z1977⟩,⟨Z2843,(R Z7205 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u7 Z310 7),(R Z4163 u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1132 7),Z5240,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2228 107),Z6398,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3071,(R Z7568 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R Z518 u43 43),(R Z4486 u100 100),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1373,(R Z5396 u90 90),Z1373,Z1373⟩,⟨(R u107 Z2432 107),(R Z6792 u4 4),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3375⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z4787 u90 90) u100 100),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1637,Z5626,Z1637,Z1637⟩,⟨(R u121 Z2551 121),Z6897,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3860,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z938,(R (R Z5136 u84 84) u100 100),Z938,Z938⟩,⟨(R u71 Z2018 71),Z5871,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7347,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u71 Z330 71),Z4227,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1171 71),Z5285,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u42 Z2257 42),Z6586,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z7649 u28 28),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4537 u38 38) u102 102),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1439,Z5435,Z1439,Z1439⟩,⟨Z2461,(R Z6824 u4 4),Z2461,Z2461⟩,Z3428⟩,⟨⟨(R u71 Z740 71),(R Z4842 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1692 65),(R (R (R Z5657 u38 38) u100 100) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2626,(R Z6961 u28 28),Z2626,Z2626⟩,Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3882,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R Z5176 u84 84),Z1023,Z1023⟩,⟨Z2083,(R Z6014 u4 4),Z2083,Z2083⟩,⟨(R u57 Z2946 57),(R Z7448 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4294 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u120 Z1217 120),Z5309,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2320,(R Z6741 u4 4),Z2320,Z2320⟩,⟨Z3256,(R Z7749 u28 28),Z3256,Z3256⟩⟩,⟨⟨Z587,Z4644,Z587,Z587⟩,⟨Z1560,(R (R Z5463 u38 38) u102 102),Z1560,Z1560⟩,⟨Z2489,(R Z6851 u4 4),Z2489,Z2489⟩,Z3488⟩,⟨⟨(R u78 Z787 78),Z4879,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R Z5697 u100 100),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R u116 Z2694 116),Z7003,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4023,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1088,(R Z5200 u90 90),Z1088,Z1088⟩,⟨(R u42 Z2154 42),(R Z6194 u28 28),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3018,(R Z7526 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z424 65),(R Z4422 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1296,(R (R Z5355 u90 90) u100 100),Z1296,Z1296⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6765 u4 4),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u78 Z629 78),Z4731,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1589,Z5502,Z1589,Z1589⟩,⟨(R u57 Z2512 57),(R Z6877 u4 4),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3528⟩,⟨⟨(R u65 Z843 65),(R (R Z5061 u84 84) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1823,(R (R Z5741 u38 38) u102 102),Z1823,Z1823⟩,⟨Z2758,Z7099,Z2758,Z2758⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3780,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),(R Z5069 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1893 u38 38),(R (R Z5749 u38 38) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7123,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z4123 u84 84),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R Z1102 u30 30),(R Z5206 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R u42 Z2162 42) u58 58),Z6270,(R (R u42 Z2162 42) u58 58),(R (R u42 Z2162 42) u58 58)⟩,⟨(R u57 Z3031 57),Z7539,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u42 Z450 42),Z4443,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1341,(R (R (R Z5366 u38 38) u90 90) u102 102),Z1341,Z1341⟩,⟨Z2409,(R Z6772 u4 4),Z2409,Z2409⟩,Z3322⟩,⟨⟨(R u78 Z680 78),(R Z4762 u84 84),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u93 Z1595 93),(R Z5590 u100 100),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u57 Z2522 57),Z6886,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3823,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z909,(R Z5097 u84 84),Z909,Z909⟩,⟨(R u7 Z1990 7),Z5839,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 Z2853 120),(R Z7217 u28 28),(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4172 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),Z5246,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2236 107),(R Z6454 u28 28),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u116 Z3105 116),(R Z7589 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z525,(R Z4510 u100 100),Z525,Z525⟩,⟨Z1384,(R Z5402 u90 90),Z1384,Z1384⟩,⟨(R u107 Z2438 107),(R Z6801 u4 4),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3385⟩,⟨⟨(R u7 Z713 7),(R Z4801 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1654 u94 94),Z5633,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R Z2581 u52 52) u58 58),Z6911,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z961,(R (R (R Z5146 u38 38) u84 84) u102 102),Z961,Z961⟩,⟨Z2024,(R Z5970 u4 4),Z2024,Z2024⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7404,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u7 Z336 7),Z4248,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1184,Z5291,Z1184,Z1184⟩,⟨(R u107 Z2274 107),(R Z6724 u4 4),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3211,(R Z7694 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z575,(R (R Z4548 u38 38) u102 102),Z575,Z575⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R (R Z5443 u38 38) u100 100) u102 102),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2477 u64 64),(R Z6835 u4 4),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3439⟩,⟨⟨(R u71 Z749 71),(R Z4848 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1701 65),(R Z5680 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2640 116),Z6977,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3661⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z3903 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u93 Z1054 93),(R Z5182 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6062 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z2952 121),(R Z7491 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z386,Z4319,Z386,Z386⟩,⟨(R Z1229 u84 84),(R Z5319 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2336,(R Z6749 u4 4),Z2336,Z2336⟩,⟨(R Z3261 u125 125),Z7771,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z592,Z4666,Z592,Z592⟩,⟨(R Z1577 u29 29),Z5486,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2497,(R Z6858 u4 4),Z2497,Z2497⟩,Z3501⟩,⟨⟨(R u78 Z798 78),Z4887,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1768,(R (R Z5727 u38 38) u102 102),Z1768,Z1768⟩,⟨Z2722,Z7024,Z2722,Z2722⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3786,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z864,(R (R Z5075 u84 84) u90 90),Z864,Z864⟩,⟨Z1911,Z5819,Z1911,Z1911⟩,⟨(R u62 Z2781 62),(R Z7132 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4130 u84 84),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1114,Z5215,Z1114,Z1114⟩,⟨(R u107 Z2220 107),Z6350,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u121 Z3048 121),Z7547,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u78 Z467 78),Z4467,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R Z1364 u28 28),(R (R (R Z5371 u38 38) u90 90) u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2423 u43 43),(R Z6776 u4 4),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3331⟩,⟨⟨(R u78 Z687 78),(R (R Z4773 u38 38) u102 102),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1606,(R (R Z5601 u38 38) u102 102),Z1606,Z1606⟩,⟨(R u121 Z2538 121),Z6890,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3833,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5120 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1996 7),Z5848,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 Z2857 120),(R Z7250 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4187 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),(R (R Z5260 u38 38) u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2240 107),(R Z6534 u28 28),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3120,(R Z7593 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4525 u38 38) u102 102),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1390,(R Z5407 u90 90),Z1390,Z1390⟩,⟨(R u107 Z2444 107),(R Z6809 u4 4),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3413⟩,⟨⟨(R u7 Z720 7),Z4809,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1659,Z5639,Z1659,Z1659⟩,⟨(R (R Z2586 u52 52) u58 58),Z6934,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z968 u84 84),(R Z5167 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z2052 u38 38),(R Z5986 u4 4),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z2939 57),Z7410,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4266 u90 90) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1199,Z5297,Z1199,Z1199⟩,⟨(R (R Z2294 u100 100) u106 106),(R Z6732 u4 4),(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨(R Z3233 u64 64),(R Z7734 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z580,Z4622,Z580,Z580⟩,⟨(R u93 Z1490 93),(R Z5452 u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2481,(R (R Z6842 u4 4) u28 28),Z2481,Z2481⟩,Z3446⟩,⟨⟨Z777,(R (R Z4854 u38 38) u102 102),Z777,Z777⟩,⟨Z1712,(R Z5685 u100 100),Z1712,Z1712⟩,⟨(R u116 Z2645 116),Z6986,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3690⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z3955,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u93 Z1064 93),(R Z5188 u84 84),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u42 Z2140 42),Z6110,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u121 Z2957 121),(R Z7502 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4328 u38 38) u102 102),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1250 57),(R Z5323 u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2346 u125 125),(R Z6755 u4 4),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u126 Z3293 126),Z7787,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z596,Z4679,Z596,Z596⟩,⟨(R u93 Z1581 93),Z5492,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2502,(R Z6863 u4 4),Z2502,Z2502⟩,Z3509⟩,⟨⟨Z803,Z4893,Z803,Z803⟩,⟨(R Z1790 u43 43),(R (R Z5732 u38 38) u102 102),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2738,Z7077,Z2738,Z2738⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3801,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z877,(R (R Z5083 u84 84) u90 90),Z877,Z877⟩,⟨(R Z1921 u102 102),Z5824,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2838,Z7163,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4143 u84 84) u100 100),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5221,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u107 Z2224 107),Z6366,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7560,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z514,(R Z4482 u100 100),Z514,Z514⟩,⟨Z1369,(R Z5392 u90 90),Z1369,Z1369⟩,⟨Z2429,(R Z6788 u4 4),Z2429,Z2429⟩,Z3341⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4780,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5606 u38 38) u102 102),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2547 121),Z6894,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z926,(R (R (R (R Z5127 u38 38) u84 84) u100 100) u102 102),Z926,Z926⟩,⟨(R u71 Z2012 71),Z5858,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2866,(R Z7322 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R u71 Z327 71),Z4203,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1165 71),(R (R Z5264 u38 38) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u42 Z2254 42),(R Z6554 u28 28),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u62 Z3181 62),(R Z7633 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z550,(R (R Z4531 u38 38) u102 102),Z550,Z550⟩,⟨Z1426,(R Z5414 u90 90),Z1426,Z1426⟩,⟨Z2455,(R Z6814 u4 4),Z2455,Z2455⟩,Z3424⟩,⟨⟨(R u71 Z733 71),Z4832,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1672 1),Z5648,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2602 116),Z6951,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3642⟩⟩,⟨⟨⟨Z88,Z3879,Z88,Z88⟩,⟨(R (R (R Z994 u4 4) u28 28) u52 52),(R Z5172 u84 84),(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R Z994 u4 4) u28 28) u52 52)⟩,⟨(R u120 Z2064 120),(R Z6002 u4 4),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z2943 57),(R Z7424 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4286 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1207 u56 56),Z5302,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2316,(R (R Z6738 u4 4) u28 28),Z2316,Z2316⟩,⟨Z3246,(R Z7741 u28 28),Z3246,Z3246⟩⟩,⟨⟨Z584,Z4635,Z584,Z584⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5459 u38 38) u102 102),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2486,(R (R Z6847 u4 4) u28 28),Z2486,Z2486⟩,Z3470⟩,⟨⟨(R Z782 u14 14),Z4876,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u42 Z1732 42),(R Z5691 u100 100),(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨Z2658,(R Z6997 u28 28),Z2658,Z2658⟩,Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4006 u38 38) u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,(R Z5195 u90 90),Z1077,Z1077⟩,⟨(R u42 Z2147 42),Z6154,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7522 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),Z4347,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),(R Z5346 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 (R u42 Z2354 42) 62),(R Z6760 u4 4),(R u62 (R u42 Z2354 42) 62),(R u62 (R u42 Z2354 42) 62)⟩,⟨(R u126 Z3303 126),Z7845,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z4691,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1585,Z5497,Z1585,Z1585⟩,⟨Z2506,(R Z6868 u4 4),Z2506,Z2506⟩,Z3517⟩,⟨⟨(R u1 Z817 1),(R (R Z5057 u84 84) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1814 u100 100),(R (R Z5737 u38 38) u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2744,Z7090,Z2744,Z2744⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3808,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z882,(R (R (R Z5091 u38 38) u84 84) u102 102),Z882,Z882⟩,⟨(R u7 Z1981 7),Z5833,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2848 u56 56),Z7207,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4165 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1135 7),Z5241,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2230 107),Z6406,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7578 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4490 u100 100),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1374,(R Z5397 u90 90),Z1374,Z1374⟩,⟨(R u107 Z2433 107),(R Z6793 u4 4),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3376⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R (R Z4788 u38 38) u90 90) u102 102),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1638,Z5627,Z1638,Z1638⟩,⟨Z2556,Z6898,Z2556,Z2556⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z940,(R (R (R Z5140 u38 38) u84 84) u102 102),Z940,Z940⟩,⟨(R u71 Z2019 71),(R Z5954 u4 4),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7356 u28 28),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z331 71),Z4229,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1172 71),Z5286,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u42 Z2258 42),(R Z6713 u4 4),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u126 Z3200 126),(R Z7688 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R Z571 u4 4) u28 28),(R (R Z4539 u38 38) u102 102),(R (R Z571 u4 4) u28 28),(R (R Z571 u4 4) u28 28)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5436,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2463,(R (R Z6829 u4 4) u28 28),Z2463,Z2463⟩,Z3430⟩,⟨⟨(R u71 Z742 71),(R Z4843 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1694 65),(R (R (R Z5658 u38 38) u100 100) u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2632,Z6965,Z2632,Z2632⟩,Z3649⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3883,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1044 u29 29),(R Z5177 u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z6018 u4 4),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u57 Z2947 57),(R Z7449 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4300 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1222,Z5312,Z1222,Z1222⟩,⟨Z2321,(R Z6743 u4 4),Z2321,Z2321⟩,⟨Z3257,(R Z7759 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z588,Z4647,Z588,Z588⟩,⟨Z1562,Z5481,Z1562,Z1562⟩,⟨Z2490,(R Z6852 u4 4),Z2490,Z2490⟩,Z3491⟩,⟨⟨(R u78 Z788 78),Z4881,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5701 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7010,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4025,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1089,(R Z5201 u90 90),Z1089,Z1089⟩,⟨(R (R u42 Z2157 42) u58 58),Z6214,(R (R u42 Z2157 42) u58 58),(R (R u42 Z2157 42) u58 58)⟩,⟨(R u57 Z3019 57),(R Z7527 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4427 u38 38) u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5356 u90 90) u100 100),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6766 u4 4),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3317⟩,⟨⟨(R u93 (R u78 Z631 78) 93),(R Z4751 u84 84),(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨(R u93 Z1590 93),Z5504,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u57 Z2515 57),(R Z6878 u4 4),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3530⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5062 u38 38) u84 84) u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1829,(R (R Z5742 u38 38) u102 102),Z1829,Z1829⟩,⟨Z2761,Z7102,Z2761,Z2761⟩,Z3769⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31203 ok31203)
