import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s25026 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123159530528852) (lf 57349) (lf 57349)) (node (lf 129204227498147) (lf 1026940568519524406) (lf 129204227498147) (lf 129204227498147)) (lf 1761367) (lf 136356019618006)) (node (node (lf 1187979) (lf 1008908581581832220) (lf 1187979) (lf 1187979)) (node (lf 12416606373) (lf 1008923977160769600) (lf 12416606373) (lf 12416606373)) (lf 1810525) (lf 3277079)) (node (node (lf 14564139159) (lf 900825483422728232) (lf 14564139159) (lf 14564139159)) (node (lf 55531042054213) (lf 1035951073959657558) (lf 55531042054213) (lf 55531042054213)) (lf 128108474179749) (lf 3211601)) (node (node (lf 1302679) (lf 8486367059599694495788) (lf 1302679) (lf 1302679)) (node (lf 15772246211) (lf 891813892429758502) (lf 15772246211) (lf 15772246211)) (lf 1126030764498567338) (lf 3473789))) (node (node (node (lf 1597587) (lf 125359359090788) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 1008911882130030650) (lf 26941055082509) (lf 26941055082509)) (lf 9076798002144061571270) (lf 958573)) (node (node (lf 11879587985) (lf 1008916278163341340) (lf 11879587985) (lf 11879587985)) (node (lf 1531963) (lf 9150611986836148224064) (lf 1531963) (lf 1531963)) (lf 6376087631) (lf 3260711)) (node (node (lf 87421711769747) (lf 981901273039798312) (lf 87421711769747) (lf 87421711769747)) (node (lf 14295801989) (lf 1035953273654001764) (lf 14295801989) (lf 14295801989)) (lf 135805726957799) (lf 3359067)) (node (node (lf 15100813457) (lf 8486466138791496826924) (lf 15100813457) (lf 15100813457)) (node (lf 7449747535) (lf 891820483728162884) (lf 7449747535) (lf 7449747535)) (lf 16040911023) (lf 94560953106443))) (node (node (node (lf 13221798021) (lf 900805692213231644) (lf 13221798021) (lf 13221798021)) (node (lf 7449485359) (lf 8634031091878768312378) (lf 7449485359) (lf 7449485359)) (lf 123709622509769) (lf 2105569)) (node (node (lf 46731190509573) (lf 1035951070067343388) (lf 46731190509573) (lf 46731190509573)) (node (lf 12953542831) (lf 8412697192288196706376) (lf 12953542831) (lf 12953542831)) (lf 141302345490593) (lf 3522861)) (node (node (lf 51129505521691) (lf 125359358771240) (lf 51129505521691) (lf 51129505521691)) (node (lf 1035941177416278210) (lf 138001058578458) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 57731273498697) (lf 3408231)) (node (node (lf 1351717) (lf 864793387331960886) (lf 1351717) (lf 1351717)) (lf 22549241928) (lf 974899) (lf 123156845395979))) (node (node (node (lf 9887652997285959254020) (lf 8412490002516081475612) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1369121227842879528) (lf 7822320312737077985344) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 52233044189259) (lf 3260685)) (node (node (lf 117108525670533) (lf 1116987273641295912) (lf 117108525670533) (lf 117108525670533)) (node (lf 1597507) (lf 1008926177526235220) (lf 1597507) (lf 1597507)) (lf 15772475619) (lf 3440961)) (node (node (lf 990879889489084556) (lf 1116987273641377836) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 128106595147973) (lf 7453376395475658784780) (lf 128106595147973) (lf 128106595147973)) (lf 15638241481) (lf 3424627)) (node (node (lf 15436406946) (lf 963880277192015926) (lf 15436406946) (lf 15436406946)) (lf 1744981) (lf 991349) (lf 123157785698362)))) (node (node (node (node (lf 155659) (lf 123159664312331) (lf 155659) (lf 155659)) (node (lf 129205167022243) (lf 125359358771254) (lf 129205167022243) (lf 129205167022243)) (lf 52232641470535) (lf 1693419988264583256)) (node (node (lf 1302667) (lf 7379562406379015110684) (lf 1302667) (lf 1302667)) (node (lf 11946721428) (lf 9150548936441364922432) (lf 11946721428) (lf 11946721428)) (lf 15101305051) (lf 3244315)) (node (node (lf 1777813) (lf 123158187737128) (lf 1777813) (lf 1777813)) (node (lf 13490495683) (lf 9150611998930776129622) (lf 13490495683) (lf 13490495683)) (lf 127558718357668) (lf 3342673)) (node (node (lf 35736342749213) (lf 7896107278036934131756) (lf 35736342749213) (lf 35736342749213)) (node (lf 8634058124478159274122) (lf 999900283486847014) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 7315693613) (lf 3383707))) (node (node (node (lf 2483134469) (lf 128657893974122) (lf 2483134469) (lf 2483134469)) (node (lf 90673421238059478307602444) (lf 9150449853951027707962) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 9076798002144061472918) (lf 1711431637323710524)) (node (node (lf 1812127763) (lf 9150485866255372320796) (lf 1812127763) (lf 1812127763)) (node (lf 11584825526706189451290) (lf 7896161336625625464904) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 123710025195735) (lf 3457321)) (node (node (lf 102815008776339) (lf 1117009263874179112) (lf 102815008776339) (lf 102815008776339)) (node (lf 1630279) (lf 1117021365481701482) (lf 1630279) (lf 1630279)) (lf 131407143526599) (lf 3539291)) (node (node (lf 2885984291) (lf 8486484153190006341676) (lf 2885984291) (lf 2885984291)) (node (lf 7449731143) (lf 1044942872669454404) (lf 7449731143) (lf 7449731143)) (lf 16040927409) (lf 119852807553035))) (node (node (node (lf 1646737) (lf 123155771621404) (lf 1646737) (lf 1646737)) (node (lf 11879702695) (lf 1008926175781404730) (lf 11879702695) (lf 11879702695)) (lf 16711885015) (lf 3195139)) (node (node (lf 1220755) (lf 8634103132980131954716) (lf 1220755) (lf 1220755)) (node (lf 12886425758) (lf 1053965471529648200) (lf 12886425758) (lf 12886425758)) (lf 9445746397716005191840) (lf 3424567)) (node (node (lf 85837127663781805736280084) (lf 1035953265466703912) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1646665) (lf 138001058676774) (lf 1646665) (lf 1646665)) (lf 57731273269289) (lf 3441003)) (node (node (lf 125905692565667) (lf 123157785034806) (lf 125905692565667) (lf 125905692565667)) (lf 5704933443) (lf 13651122103079349665842) (lf 1116987273641295879))) (node (node (node (lf 9731940485) (lf 837755296490635292) (lf 9731940485) (lf 9731940485)) (node (lf 11879686289) (lf 8412616123096857378880) (lf 11879686289) (lf 11879686289)) (lf 12765570287955625000986) (lf 3244303)) (node (node (lf 10256777031044682629126) (lf 15032827944) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 13356277955) (lf 9150566961834990714964) (lf 13356277955) (lf 13356277955)) (lf 15772442787) (lf 3227973)) (node (node (lf 2214846491) (lf 8043618180232095678508) (lf 2214846491) (lf 2214846491)) (node (lf 15638012103) (lf 828753600833699860) (lf 15638012103) (lf 15638012103)) (lf 1925227) (lf 3408249)) (node (node (lf 57727649128487) (lf 1053952271081603126) (lf 57727649128487) (lf 57727649128487)) (lf 48933972254741) (lf 991351) (lf 954868683447631936)))) (node (node (node (node (lf 548899) (lf 123159932780551) (lf 548899) (lf 548899)) (node (lf 8633913990596238000266) (lf 1035953265466703926) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 103367511405016791359471638) (lf 1153058410315186392)) (node (node (lf 1695903) (lf 1008911880116764700) (lf 1695903) (lf 1695903)) (node (lf 1396180759362289702) (lf 8634058116775067467840) (lf 1396180759362289702) (lf 1396180759362289702)) (lf 15101305045) (lf 3522845)) (node (node (lf 14564139169) (lf 1116998268757737512) (lf 14564139169) (lf 14564139169)) (node (lf 15369543875) (lf 1035951074228093018) (lf 15369543875) (lf 15369543875)) (lf 57731273252903) (lf 3490133)) (node (node (lf 15100813471) (lf 8633977040986658373676) (lf 15100813471) (lf 15100813471)) (node (lf 14765605060) (lf 909828291207708714) (lf 14765605060) (lf 14765605060)) (lf 7449960527) (lf 3506559))) (node (node (node (lf 1220741) (lf 1053968763756265483) (lf 1220741) (lf 1220741)) (node (lf 97318390243469) (lf 1008916280176607290) (lf 97318390243469) (lf 97318390243469)) (lf 66526426882133) (lf 17181917404)) (node (node (lf 14161191059) (lf 1008923974744850460) (lf 14161191059) (lf 14161191059)) (node (lf 102816351084699) (lf 8486457146985404858440) (lf 102816351084699) (lf 102816351084699)) (lf 1008928926708973774) (lf 3244331)) (node (node (lf 6862900449933387776138) (lf 1035945568885194792) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 118210990497987) (lf 1130484879725854732) (lf 118210990497987) (lf 118210990497987)) (lf 9076870068535266394310) (lf 3342687)) (node (node (lf 12013838499) (lf 1035951071141085228) (lf 12013838499) (lf 12013838499)) (node (lf 16040714443) (lf 8560262136579375169606) (lf 16040714443) (lf 16040714443)) (lf 140753462165680) (lf 136347495235595))) (node (node (node (lf 221195) (lf 774704901438930972) (lf 221195) (lf 221195)) (node (lf 1433771) (lf 9150566947541339553850) (lf 1433771) (lf 1433771)) (lf 14564368585) (lf 3318163)) (node (node (lf 14295408787) (lf 837764092583575592) (lf 14295408787) (lf 14295408787)) (node (lf 1581121) (lf 9150611991234194735176) (lf 1581121) (lf 1581121)) (lf 1859683) (lf 3391803)) (node (node (lf 88521223397517) (lf 1117021358502264872) (lf 88521223397517) (lf 88521223397517)) (node (lf 48933703852103) (lf 138004682702958) (lf 48933703852103) (lf 48933703852103)) (lf 66527500509225) (lf 3195245)) (node (node (lf 125905692565637) (lf 954868679756480566) (lf 125905692565637) (lf 125905692565637)) (lf 14698586323) (lf 2023603) (lf 15033524278))) (node (node (node (lf 11610988677) (lf 123155771736092) (lf 11610988677) (lf 11610988677)) (node (lf 3959873587) (lf 7896161332227578953792) (lf 3959873587) (lf 3959873587)) (lf 122610379350171) (lf 3178773)) (node (node (lf 117658348609682) (lf 864793387331960872) (lf 117658348609682) (lf 117658348609682)) (node (lf 13624729795) (lf 1117015867118256212) (lf 13624729795) (lf 13624729795)) (lf 59930162520133) (lf 3211591)) (node (node (lf 6375596059) (lf 8633913990591875072044) (lf 6375596059) (lf 6375596059)) (node (lf 1044953874296258756) (lf 828753601236353050) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 61030076604459) (lf 3506553)) (node (node (lf 1400875) (lf 1026937269984591926) (lf 1400875) (lf 1400875)) (lf 102762974726248130400518164) (lf 974951) (lf 1026926277485690944)))) (node (node (node (node (lf 1597573) (lf 1117012562409111563) (lf 1597573) (lf 1597573)) (node (lf 26941055131661) (lf 7379562422871689527354) (lf 26941055131661) (lf 26941055131661)) (lf 119311441649815) (lf 1153058409375531192)) (node (node (lf 10805715085) (lf 9150449837458353291292) (lf 10805715085) (lf 10805715085)) (node (lf 1581241) (lf 1053965470992777280) (lf 1581241) (lf 1581241)) (lf 14832803997) (lf 3277089)) (node (node (lf 32437539397651) (lf 1026930672914726952) (lf 32437539397651) (lf 32437539397651)) (node (lf 13490495621) (lf 8634103167064992415834) (lf 13490495621) (lf 13490495621)) (lf 108203214755541699262988326) (lf 3178841)) (node (node (lf 15100813469) (lf 8486457131592242069548) (lf 15100813469) (lf 15100813469)) (node (lf 14765555852) (lf 909820588586516522) (lf 14765555852) (lf 14765555852)) (lf 16040943847) (lf 1026906486276390940))) (node (node (node (lf 11074117765) (lf 774704900767809564) (lf 11074117765) (lf 11074117765)) (node (lf 96768634421388) (lf 7896161328929044070458) (lf 96768634421388) (lf 96768634421388)) (lf 1549304248486494280) (lf 25636487262)) (node (node (lf 14161240211) (lf 8486484144393913319452) (lf 14161240211) (lf 14161240211)) (node (lf 4094124061) (lf 8486466154184659615816) (lf 4094124061) (lf 4094124061)) (lf 1008928926440472734) (lf 3391789)) (node (node (lf 8043618172539877081226) (lf 1026940568519524392) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 127008023060679) (lf 1130491477332590612) (lf 127008023060679) (lf 127008023060679)) (lf 9076870068535266164902) (lf 3424613)) (node (node (lf 15235080355) (lf 8634103141776224976940) (lf 15235080355) (lf 15235080355)) (lf 184723389923400) (lf 958563) (lf 900814488306286603))) (node (node (node (lf 1269899) (lf 7822194192156302082076) (lf 1269899) (lf 1269899)) (node (lf 1958063) (lf 1117015865373425722) (lf 1958063) (lf 1958063)) (lf 16711950553) (lf 3383707)) (node (node (lf 1220741) (lf 963864884028997672) (lf 1220741) (lf 1220741)) (node (lf 12953526433) (lf 1008923978502946900) (lf 12953526433) (lf 12953526433)) (lf 15504023779) (lf 3522875)) (node (node (lf 88521223348365) (lf 954857684640120876) (lf 88521223348365) (lf 88521223348365)) (node (lf 57729796874309) (lf 828753600296828940) (lf 57729796874309) (lf 57729796874309)) (lf 16712016103) (lf 3342703)) (node (node (lf 56628540153895) (lf 1026926274868150326) (lf 56628540153895) (lf 56628540153895)) (lf 14430134467) (lf 1859795) (lf 900822184887795723))) (node (node (node (lf 385035) (lf 7379535384781250838556) (lf 385035) (lf 385035)) (node (lf 1466531) (lf 8486457142587358347328) (lf 1466531) (lf 1466531)) (lf 9224371956933029675162) (lf 3326229)) (node (node (lf 1319063) (lf 123157785034792) (lf 1319063) (lf 1319063)) (node (lf 15235375299) (lf 1008926177660452950) (lf 15235375299) (lf 15235375299)) (lf 107598678076773038304280612) (lf 3162443)) (node (node (lf 14966595743) (lf 7896071249239915102252) (lf 14966595743) (lf 14966595743)) (node (lf 13893198019) (lf 828753601907441700) (lf 13893198019) (lf 13893198019)) (lf 13355938164155175485482) (lf 3375485)) (node (node (lf 90068884532267569981440010) (lf 1026938369496236086) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 990910679573217476) (lf 7986667575) (lf 963880280748900424))))) (node (node (node (node (node (lf 286725) (lf 1026937269984591883) (lf 286725) (lf 286725)) (node (lf 129205167038635) (lf 1035947767908483126) (lf 129205167038635) (lf 129205167038635)) (lf 52232775721031) (lf 2039929)) (node (node (lf 1302673) (lf 8412553052910864777244) (lf 1302673) (lf 1302673)) (node (lf 12416491669) (lf 8412679173491640680512) (lf 12416491669) (lf 12416491669)) (lf 6241869909) (lf 3326231)) (node (node (lf 1319061) (lf 954868679756480552) (lf 1319061) (lf 1319061)) (node (lf 55531042021381) (lf 1053965472469172310) (lf 55531042021381) (lf 55531042021381)) (lf 127558718603460) (lf 3244369)) (node (node (lf 14966579351) (lf 8633941012189639344172) (lf 14966579351) (lf 14966579351)) (node (lf 15772377291) (lf 909828290939273254) (lf 15772377291) (lf 15772377291)) (lf 1126029114627145898) (lf 3506557))) (node (node (node (lf 1597603) (lf 126458870415371) (lf 1597603) (lf 1597603)) (node (lf 90671650296583557193433100) (lf 8412580091001303466042) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 8191327264458147414166) (lf 893021)) (node (node (lf 1204243) (lf 8412616103305648078876) (lf 1204243) (lf 1204243)) (node (lf 1414163272303001642) (lf 8634112159970596012096) (lf 1414163272303001642) (lf 1414163272303001642)) (lf 6376087583) (lf 3309863)) (node (node (lf 102814874558611) (lf 123159530078248) (lf 102814874558611) (lf 102814874558611)) (node (lf 15369543813) (lf 1053967672163516516) (lf 15369543813) (lf 15369543813)) (lf 131407277777095) (lf 3391835)) (node (node (lf 15101075617) (lf 9150548925446248644652) (lf 15101075617) (lf 15101075617)) (node (lf 5302214727) (lf 7969885260326791331908) (lf 5302214727) (lf 5302214727)) (lf 131407411994831) (lf 3624206347))) (node (node (node (lf 188423) (lf 954848888546983964) (lf 188423) (lf 188423)) (node (lf 3154468903) (lf 9150539925943575281722) (lf 3154468903) (lf 3154468903)) (lf 136904298930391) (lf 2105537)) (node (node (lf 1243008891726479364) (lf 1053965468576858140) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12953542815) (lf 9150566955237920948296) (lf 12953542815) (lf 12953542815)) (lf 123709890961569) (lf 3211569)) (node (node (lf 15944730714125) (lf 126458870415400) (lf 15944730714125) (lf 15944730714125)) (node (lf 1035945575462789314) (lf 1130512368456482842) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 57731273498665) (lf 3457383)) (node (node (lf 55528088969251) (lf 900822184887795766) (lf 55528088969251) (lf 55528088969251)) (lf 1728595) (lf 811091) (lf 1026915279751708683))) (node (node (node (lf 1206980094170578948) (lf 8486276978811053899804) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11879702701) (lf 7896107289032050409536) (lf 11879702701) (lf 11879702701)) (lf 52232909905947) (lf 3326221)) (node (node (lf 14295474325) (lf 109955995058216) (lf 14295474325) (lf 14295474325)) (node (lf 4765294659) (lf 8412697198885266473044) (lf 4765294659) (lf 4765294659)) (lf 15504007363) (lf 3522881)) (node (node (lf 990878240020267148) (lf 7084387488397454164012) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13490512069) (lf 8781559983183671934988) (lf 13490512069) (lf 13490512069)) (lf 136904835899593) (lf 3506547)) (node (node (lf 15436464295) (lf 981894675969933366) (lf 15436464295) (lf 15436464295)) (lf 48933972369477) (lf 958565) (lf 1026922976333217803)))) (node (node (node (node (lf 286731) (lf 123159664746582) (lf 286731) (lf 286731)) (node (lf 6862972516324592599178) (lf 126458870415414) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 52232641470487) (lf 1693419988130267224)) (node (node (lf 1433739) (lf 7822284264148849655836) (lf 1433739) (lf 1433739)) (node (lf 12349374612) (lf 1008926176184057920) (lf 12349374612) (lf 12349374612)) (lf 14832853205) (lf 3375389)) (node (node (lf 14564139157) (lf 1026926274868150312) (lf 14564139157) (lf 14564139157)) (node (lf 117111478853827) (lf 8634112172065223917654) (lf 117111478853827) (lf 117111478853827)) (lf 1892455) (lf 3375445)) (node (node (lf 1297071879269629980) (lf 1008916279237083180) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 13624713357) (lf 1044936279760633894) (lf 13624713357) (lf 13624713357)) (lf 1639370194860933164) (lf 3408255))) (node (node (node (lf 4630618117) (lf 136354475212811) (lf 4630618117) (lf 4630618117)) (node (lf 97318390292645) (lf 7822320309438543102010) (lf 97318390292645) (lf 97318390292645)) (lf 9076798001593970114710) (lf 2105595)) (node (node (lf 10134659219) (lf 1008922875233206300) (lf 10134659219) (lf 10134659219)) (node (lf 1414162721943142426) (lf 8043735289215570313288) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 123710025195727) (lf 3522857)) (node (node (lf 120407194820755) (lf 981902372551442472) (lf 120407194820755) (lf 120407194820755)) (node (lf 56630687899719) (lf 9150621013826612281444) (lf 56630687899719) (lf 56630687899719)) (lf 127008828350631) (lf 3244383)) (node (node (lf 2886000675) (lf 8634058105779951190060) (lf 2886000675) (lf 2886000675)) (node (lf 7449862223) (lf 8560262135479863541828) (lf 7449862223) (lf 7449862223)) (lf 17248936113) (lf 15032713227))) (node (node (node (lf 13422952580) (lf 1026906483658653724) (lf 13422952580) (lf 13422952580)) (node (lf 1450159) (lf 8412697184591615311930) (lf 1450159) (lf 1450159)) (lf 123709622493385) (lf 3227907)) (node (node (lf 14295408787) (lf 9150611967044938924060) (lf 14295408787) (lf 14295408787)) (node (lf 105565599940766) (lf 1117015866312949832) (lf 105565599940766) (lf 105565599940766)) (lf 1153045214564941984) (lf 3473719)) (node (node (lf 85837127663781805736280076) (lf 1053967664244621352) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 44535120453701) (lf 1044926380867649574) (lf 44535120453701) (lf 44535120453701)) (lf 66527500738633) (lf 3457387)) (node (node (lf 15369281699) (lf 1026922976333217846) (lf 15369281699) (lf 15369281699)) (lf 5704933395) (lf 2056439) (lf 1116987273641295883))) (node (node (node (lf 10537279629) (lf 864776894657511452) (lf 10537279629) (lf 10537279629)) (node (lf 12953460881) (lf 8486403099391829803072) (lf 12953460881) (lf 12953460881)) (lf 12765570287955624935450) (lf 3260687)) (node (node (lf 14429642899) (lf 125351036895272) (lf 14429642899) (lf 14429642899)) (node (lf 13624713411) (lf 1026943874570682452) (lf 13624713411) (lf 13624713411)) (lf 1876069) (lf 3260741)) (node (node (lf 2214846487) (lf 1008908582655574060) (lf 2214846487) (lf 2214846487)) (node (lf 14564270277) (lf 828753600967917590) (lf 14564270277) (lf 14564270277)) (lf 61030211084363) (lf 3424633)) (node (node (lf 57727649128485) (lf 1117002666804314166) (lf 57727649128485) (lf 57727649128485)) (lf 102762974726248130400632900) (lf 8121147495) (lf 981890281211904064)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123159932780555) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8633913991695749628042) (lf 1117018059967332406) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 119311441748167) (lf 1153058410315186360)) (node (node (lf 1695919) (lf 8412580074508629049372) (lf 1695919) (lf 1695919)) (node (lf 1396180759362289686) (lf 9150566950839874437184) (lf 1396180759362289686) (lf 1396180759362289686)) (lf 1843421) (lf 3178785)) (node (node (lf 1777849) (lf 954873077803057192) (lf 1777849) (lf 1777849)) (node (lf 125908377182403) (lf 1053965472737607770) (lf 125908377182403) (lf 125908377182403)) (lf 61029808136231) (lf 3539285)) (node (node (lf 123708011454623) (lf 9150485875051465343020) (lf 123708011454623) (lf 123708011454623)) (node (lf 13557596300) (lf 972878685991010346) (lf 13557596300) (lf 13557596300)) (lf 7449960495) (lf 3539327))) (node (node (node (lf 1351813) (lf 1117019159478976523) (lf 1351813) (lf 1351813)) (node (lf 96768634470564) (lf 8412616119798322495546) (lf 96768634470564) (lf 96768634470564)) (lf 66526426882121) (lf 210014640652382)) (node (node (lf 10403111059) (lf 8486466129995403804700) (lf 10403111059) (lf 10403111059)) (node (lf 1126002723126591642) (lf 9150539933640156676168) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 8265145767599913156766) (lf 3309867)) (node (node (lf 8043492070650799079562) (lf 1053959967663112232) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 127007083520195) (lf 1130488178260787212) (lf 127007083520195) (lf 127007083520195)) (lf 9076870068535266394278) (lf 3514795)) (node (node (lf 15235063971) (lf 1053965469650599980) (lf 15235063971) (lf 15235063971)) (node (lf 14966972615) (lf 1044953867785797712) (lf 14966972615) (lf 14966972615)) (lf 15973810352) (lf 94561624227851))) (node (node (node (lf 352267) (lf 6862963500321660567580) (lf 352267) (lf 352267)) (node (lf 16040452267) (lf 1026943872825851962) (lf 16040452267) (lf 16040452267)) (lf 16711885013) (lf 3449251)) (node (node (lf 10537312389) (lf 864785690750451752) (lf 10537312389) (lf 10537312389)) (node (lf 175926223011888) (lf 8634112164368642523208) (lf 175926223011888) (lf 175926223011888)) (lf 6913040483) (lf 3440955)) (node (node (lf 86322065875085) (lf 837764092583657516) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729796874311) (lf 7969660049559096819724) (lf 57729796874311) (lf 57729796874311)) (lf 15638257893) (lf 3244399)) (node (node (lf 15369281669) (lf 963875879145439286) (lf 15369281669) (lf 15369281669)) (lf 14295916739) (lf 2056419) (lf 125351036895239))) (node (node (node (lf 11611119757) (lf 1026906483658768412) (lf 11611119757) (lf 11611119757)) (node (lf 3691405347) (lf 8043735284817523802176) (lf 3691405347) (lf 3691405347)) (lf 122610245066907) (lf 3195157)) (node (node (lf 10805764245) (lf 900822184887795752) (lf 10805764245) (lf 10805764245)) (node (lf 14161600707) (lf 9150611997831264501844) (lf 14161600707) (lf 14161600707)) (lf 59930430971973) (lf 3227975)) (node (node (lf 6375596055) (lf 9150422824656682041388) (lf 6375596055) (lf 6375596055)) (node (lf 1663051) (lf 828755800259641370) (lf 1663051) (lf 1663051)) (lf 13355938164705535475786) (lf 3539321)) (node (node (lf 58827831877675) (lf 1117009263874179126) (lf 58827831877675) (lf 58827831877675)) (lf 119311307530437) (lf 974935) (lf 1035933474257109003)))) (node (node (node (node (lf 1204363) (lf 1117012563684425818) (lf 1204363) (lf 1204363)) (node (lf 59926672416811) (lf 7822284280641524072506) (lf 59926672416811) (lf 59926672416811)) (lf 122609976631495) (lf 2056427)) (node (node (lf 11879456909) (lf 7822320292945868685340) (lf 11879456909) (lf 11879456909)) (node (lf 16711688377) (lf 1117015865776078912) (lf 16711688377) (lf 16711688377)) (lf 1810589) (lf 3326241)) (node (node (lf 50031738724379) (lf 1035937872303685672) (lf 50031738724379) (lf 50031738724379)) (node (lf 125908377215173) (lf 9150612001129799385178) (lf 125908377215173) (lf 125908377215173)) (lf 108203214782563847118569510) (lf 3211609)) (node (node (lf 106113677893777) (lf 9150539918246993887276) (lf 106113677893777) (lf 106113677893777)) (node (lf 5436465227) (lf 7969903260431649685546) (lf 5436465227) (lf 5436465227)) (lf 16040943823) (lf 1035913683047514123))) (node (node (node (lf 13221601413) (lf 85765531172892) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 1008922877246472250) (lf 1433647) (lf 1433647)) (lf 123709622509781) (lf 2105593)) (node (node (lf 7748434236364146507923) (lf 8634058096983858167836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362575917) (lf 8634040106774604464200) (lf 4362575917) (lf 4362575917)) (lf 1004422578034032798) (lf 3440941)) (node (node (lf 1286173) (lf 1035947767908483112) (lf 1286173) (lf 1286173)) (node (lf 127008023044291) (lf 1130491477735243802) (lf 127008023044291) (lf 127008023044291)) (lf 9076870067985174806694) (lf 3457381)) (node (node (lf 12013887651) (lf 9150611975841031946284) (lf 12013887651) (lf 12013887651)) (lf 184723389923400) (lf 958515) (lf 954857684640038923))) (node (node (node (lf 1400971) (lf 7895981168451274506268) (lf 1400971) (lf 1400971)) (node (lf 1450033) (lf 9150611983537613340730) (lf 1450033) (lf 1450033)) (lf 16711885001) (lf 3178765)) (node (node (lf 14295408773) (lf 981879282806915112) (lf 14295408773) (lf 14295408773)) (node (lf 17248559289) (lf 8412679184486756958292) (lf 17248559289) (lf 17248559289)) (lf 15772459235) (lf 3350935)) (node (node (lf 121506572181645) (lf 981879282806997036) (lf 121506572181645) (lf 121506572181645)) (node (lf 57730333745221) (lf 7453232280287582666764) (lf 57730333745221) (lf 57730333745221)) (lf 15638257865) (lf 3482023)) (node (node (lf 88859811084653856798556166) (lf 1035933474257109046) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 14430134419) (lf 1859763) (lf 954865381221548043))) (node (node (node (lf 647179) (lf 7822257242551085383708) (lf 647179) (lf 647179)) (node (lf 1466515) (lf 8634031095177303195712) (lf 1466515) (lf 1466515)) (lf 9224371956933029609626) (lf 3162391)) (node (node (lf 12416458903) (lf 1026922976333217832) (lf 12416458903) (lf 12416458903)) (node (lf 8338874188302428700867) (lf 8412697199984778100822) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 107598678058756990325784612) (lf 3195211)) (node (node (lf 10671579287) (lf 8043645201829859950636) (lf 10671579287) (lf 10671579287)) (node (lf 14698537163) (lf 828755801064947750) (lf 14698537163) (lf 14698537163)) (lf 131407411765419) (lf 3391869)) (node (node (lf 102816082665643) (lf 1035945568885194806) (lf 102816082665643) (lf 102816082665643)) (lf 990910679573217428) (lf 16712130791) (lf 123158724673543))))) (node (node (node (node (node (lf 548869) (lf 1035944469373550603) (lf 548869) (lf 548869)) (node (lf 102816082649251) (lf 1053962166686400566) (lf 102816082649251) (lf 102816082649251)) (lf 52232775720983) (lf 13872496543863466164312)) (node (node (lf 1433745) (lf 8633913981795782049820) (lf 1433745) (lf 1433745)) (node (lf 12349489316) (lf 8486466149786613104704) (lf 12349489316) (lf 12349489316)) (lf 6241869853) (lf 3162395)) (node (node (lf 12416458901) (lf 963875879145439272) (lf 12416458901) (lf 12416458901)) (node (lf 11953868501719538221060) (lf 1117015867252473942) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 127558718603428) (lf 3260753)) (node (node (lf 1826975) (lf 9150449846254446313516) (lf 1826975) (lf 1826975)) (node (lf 129207314800843) (lf 101166210482214) (lf 129207314800843) (lf 129207314800843)) (lf 7315742821) (lf 3539325))) (node (node (node (lf 873787397950750852) (lf 128657893703687) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 90673421238059478307651620) (lf 8486367067296275890234) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 9076798002144061571222) (lf 892989)) (node (node (lf 1543675923) (lf 8486403079600620503068) (lf 1543675923) (lf 1543675923)) (node (lf 1414163272303001626) (lf 9150620994035402981440) (lf 1414163272303001626) (lf 1414163272303001626)) (lf 6376054815) (lf 3326247)) (node (node (lf 120407060603027) (lf 1026937269984591912) (lf 120407060603027) (lf 120407060603027)) (node (lf 125908377182341) (lf 1117018066946818148) (lf 125908377182341) (lf 125908377182341)) (lf 131407277777063) (lf 3440987)) (node (node (lf 8265006124671624773776) (lf 1008926174841880620) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 6375989323) (lf 8560181070686570725444) (lf 6375989323) (lf 6375989323)) (lf 1076488969238724782) (lf 102258474024971))) (node (node (node (lf 319495) (lf 963856087935942684) (lf 319495) (lf 319495)) (node (lf 7449468971) (lf 8486466146488078221370) (lf 7449468971) (lf 7449468971)) (lf 15101272279) (lf 17248821441)) (node (node (lf 10182981046450943836164) (lf 1117015863360159772) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105565599940766) (lf 1026943873765376072) (lf 105565599940766) (lf 105565599940766)) (lf 1153045214564942040) (lf 3359031)) (node (node (lf 18143888187405) (lf 128657893703720) (lf 18143888187405) (lf 18143888187405)) (node (lf 1035945575865450695) (lf 1130514567479771162) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 66527500755017) (lf 3359083)) (node (node (lf 55528357437477) (lf 954865381221548086) (lf 55528357437477) (lf 55528357437477)) (lf 5839167571) (lf 811059) (lf 1026915282369413164))) (node (node (node (lf 1206988890263601156) (lf 8633850931400998748188) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12953460911) (lf 8043681241621995257920) (lf 12953460911) (lf 12953460911)) (lf 52232909840411) (lf 3162383)) (node (node (lf 14295408773) (lf 116553870131240) (lf 14295408773) (lf 14295408773)) (node (lf 5033730115) (lf 8486484175180238897236) (lf 5033730115) (lf 5033730115)) (lf 15504007331) (lf 3547567)) (node (node (lf 990879889489035404) (lf 7379535393577343860780) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 128107668906183) (lf 7969687075554907602964) (lf 128107668906183) (lf 128107668906183)) (lf 16712016073) (lf 3252619)) (node (node (lf 26940786663461) (lf 123158724673590) (lf 26940786663461) (lf 26940786663461)) (lf 51132995625029) (lf 958549) (lf 1035930175722176523)))) (node (node (node (node (lf 548875) (lf 1035945568885194763) (lf 548875) (lf 548875)) (node (lf 8633859947400709554314) (lf 128657893703734) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 52232641372183) (lf 141303956300009)) (node (node (lf 1695883) (lf 7896071240443822080028) (lf 1695883) (lf 1695883)) (node (lf 30239992635415) (lf 8412697187890150195264) (lf 30239992635415) (lf 30239992635415)) (lf 1810651) (lf 3440925)) (node (node (lf 1515681) (lf 1035933474257109032) (lf 1515681) (lf 1515681)) (node (lf 125907571876035) (lf 9150621006130030886998) (lf 125907571876035) (lf 125907571876035)) (lf 61029942616135) (lf 3391829)) (node (node (lf 158331889238044) (lf 8412616112101741101100) (lf 158331889238044) (lf 158331889238044)) (node (lf 14832722061) (lf 1071957877524906022) (lf 14832722061) (lf 14832722061)) (lf 1957999) (lf 3441023))) (node (node (node (lf 4630683653) (lf 1035953265466703883) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292621) (lf 7896107285733515526202) (lf 97318390292621) (lf 97318390292621)) (lf 1777753) (lf 2056413)) (node (node (lf 10403094675) (lf 8412670146501176623132) (lf 10403094675) (lf 10403094675)) (node (lf 12550824107) (lf 1008922878185996360) (lf 12550824107) (lf 12550824107)) (lf 122610245099727) (lf 3162411)) (node (node (lf 120409073901723) (lf 123159664312360) (lf 120409073901723) (lf 120409073901723)) (node (lf 98530627489893313900199942) (lf 9150639028225121796196) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 135805726941383) (lf 3277151)) (node (node (lf 11208532131) (lf 9150566939844758159404) (lf 11208532131) (lf 11208532131)) (node (lf 13893198023) (lf 972886377069412422) (lf 13893198023) (lf 13893198023)) (lf 17248886961) (lf 125351036780555))) (node (node (node (lf 1138699) (lf 1035913683047612444) (lf 1138699) (lf 1138699)) (node (lf 16040468655) (lf 8486484160886587736122) (lf 16040468655) (lf 16040468655)) (lf 136904298930389) (lf 3252619)) (node (node (lf 10537312403) (lf 9150620974244193681436) (lf 10537312403) (lf 10537312403)) (node (lf 12886327454) (lf 8486529204579442917448) (lf 12886327454) (lf 12886327454)) (lf 1153045214564909216) (lf 3522871)) (node (node (lf 85837127663780156267462668) (lf 1117018059967332392) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 48933166964805) (lf 138001058709546) (lf 48933166964805) (lf 48933166964805)) (lf 66527500738601) (lf 3506539)) (node (node (lf 11611185285) (lf 1116994970222805046) (lf 11611185285) (lf 11611185285)) (lf 6107619411) (lf 2023651) (lf 102258474139659))) (node (node (node (lf 11611021453) (lf 900805692213346332) (lf 11611021453) (lf 11611021453)) (node (lf 864788446912544912) (lf 8633977051981774651456) (lf 864788446912544912) (lf 864788446912544912)) (lf 12765561280206010400794) (lf 3293455)) (node (node (lf 14429708439) (lf 126450682740776) (lf 14429708439) (lf 14429708439)) (node (lf 14161584323) (lf 1035951073825439828) (lf 14161584323) (lf 14161584323)) (lf 59930430972003) (lf 3342661)) (node (node (lf 6375612447) (lf 8412553061706957799468) (lf 6375612447) (lf 6375612447)) (node (lf 15638012101) (lf 7453250300183650320406) (lf 15638012101) (lf 15638012101)) (lf 61030211084331) (lf 3449251)) (node (node (lf 10920940892388331929636) (lf 981901273039798326) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 102762974726248130400632852) (lf 8121147479) (lf 123158187737099)))) (node (node (node (node (lf 1204357) (lf 1026940568519524363) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 1117019159478976566) (lf 1417261) (lf 1417261)) (lf 122610110881991) (lf 1153058410315055288)) (node (node (lf 927837191354318986) (lf 8486367050803601473564) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 11437512780695877238806) (lf 1026943873228505152) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 15101304989) (lf 3211553)) (node (node (lf 972878685320429716) (lf 963880277192015912) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 14295834821) (lf 1117015867520909402) (lf 14295834821) (lf 14295834821)) (lf 108203214782563847118798918) (lf 3359063)) (node (node (lf 10805813393) (lf 8043735273822407524396) (lf 10805813393) (lf 10805813393)) (node (lf 14765605004) (lf 999900283755282474) (lf 14765605004) (lf 14765605004)) (lf 7449927759) (lf 864776894657298443))) (node (node (node (lf 1613957) (lf 1117019160754192486) (lf 1613957) (lf 1613957)) (node (lf 96768634470540) (lf 8633977048683239768122) (lf 96768634470540) (lf 96768634470540)) (lf 66526426865737) (lf 25636552814)) (node (node (lf 12013723795) (lf 1008926173768138780) (lf 12013723795) (lf 12013723795)) (node (lf 4362575931) (lf 1008923977697640520) (lf 4362575931) (lf 4362575931)) (lf 1008928926708973726) (lf 3326251)) (node (node (lf 8043618172539944263818) (lf 1117010363385823272) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 118211393167559) (lf 1130491476795719692) (lf 118211393167559) (lf 118211393167559)) (lf 8781695141208057757862) (lf 3375461)) (node (node (lf 11476983971) (lf 1117015864433901612) (lf 11476983971) (lf 11476983971)) (lf 16040714439) (lf 17181819056) (lf 837764092583575563))) (node (node (node (lf 614411) (lf 7084324429206577840156) (lf 614411) (lf 614411)) (node (lf 1433767) (lf 1035951072080609338) (lf 1433767) (lf 1433767)) (lf 136904298930377) (lf 3514795)) (node (node (lf 1286293) (lf 900814488306286632) (lf 1286293) (lf 1286293)) (node (lf 175926223011872) (lf 9150620998433449492552) (lf 175926223011872) (lf 175926223011872)) (lf 7181475939) (lf 3473723)) (node (node (lf 121506572230805) (lf 864785690750533676) (lf 121506572230805) (lf 121506572230805)) (node (lf 57730333745223) (lf 7969687071156861091852) (lf 57730333745223) (lf 57730333745223)) (lf 136904835916005) (lf 3285391)) (node (node (lf 1026915284114751620) (lf 981890277923356726) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 14295916691) (lf 2056403) (lf 125351036895243))) (node (node (node (lf 6346382602072256233604) (lf 1116978477548355612) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3691405331) (lf 1008922877649125440) (lf 3691405331) (lf 3691405331)) (lf 122610245001371) (lf 3227925)) (node (node (lf 1237141) (lf 954865381221548072) (lf 1237141) (lf 1237141)) (node (lf 15235342531) (lf 9150621005030519259220) (lf 15235342531) (lf 15235342531)) (lf 57731139018789) (lf 3260743)) (node (node (lf 10805829787) (lf 7379562415175108132908) (lf 10805829787) (lf 10805829787)) (node (lf 12175256455500754599946) (lf 828753601639006240) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 13355938164705535475754) (lf 3187075)) (node (node (lf 90067113590792198824411146) (lf 981902372551442486) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 119311307415701) (lf 974903) (lf 1116998268757737483)))) (node (node (node (node (lf 1335435) (lf 125359358771207) (lf 1335435) (lf 1335435)) (node (lf 59926403964965) (lf 7896071256936496496698) (lf 59926403964965) (lf 59926403964965)) (lf 118211661586583) (lf 2056411)) (node (node (lf 1319057) (lf 7896107269240841109532) (lf 1319057) (lf 1319057)) (node (lf 2039993) (lf 8486529200181396406336) (lf 2039993) (lf 2039993)) (lf 1826911) (lf 3211559)) (node (node (lf 85231410240267290920763402) (lf 1053952271081603112) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125907571875973) (lf 9150621008329054142554) (lf 125907571875973) (lf 125907571875973)) (lf 131407277777123) (lf 3227993)) (node (node (lf 123708011454621) (lf 8043744281021662281772) (lf 123708011454621) (lf 123708011454621)) (node (lf 5436465223) (lf 972885284000301124) (lf 5436465223) (lf 5436465223)) (lf 16040943791) (lf 1116978477548142599))) (node (node (node (lf 11074183301) (lf 837755296490520604) (lf 11074183301) (lf 11074183301)) (node (lf 3288719403) (lf 8412670162993851039802) (lf 3288719403) (lf 3288719403)) (lf 136903762043093) (lf 17249018081)) (node (node (lf 1220629) (lf 9150566931048665137180) (lf 1220629) (lf 1220629)) (node (lf 4362575901) (lf 9150548940839411433544) (lf 4362575901) (lf 4362575901)) (lf 123710025212065) (lf 3457325)) (node (node (lf 18143888236565) (lf 1053962166686400552) (lf 18143888236565) (lf 18143888236565)) (node (lf 127008023109831) (lf 1130494776270176282) (lf 127008023109831) (lf 127008023109831)) (lf 1908841) (lf 3539301)) (node (node (lf 15235113123) (lf 9150620983040286703660) (lf 15235113123) (lf 15235113123)) (lf 22549241934) (lf 974947) (lf 981879282806915083))) (node (node (node (lf 1663115) (lf 8043555121041219354652) (lf 1663115) (lf 1663115)) (node (lf 35737416622121) (lf 9150620990736868098106) (lf 35737416622121) (lf 35737416622121)) (lf 9150593986187843240136) (lf 3195149)) (node (node (lf 1745045) (lf 123156845396008) (lf 1745045) (lf 1745045)) (node (lf 12953460897) (lf 8486466160781729382484) (lf 12953460897) (lf 12953460897)) (lf 15369789635) (lf 3375425)) (node (node (lf 720662262378037388) (lf 123156845477932) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 57730333810761) (lf 7453250294686092181516) (lf 57730333810761) (lf 57730333810761)) (lf 136904835915977) (lf 3359091)) (node (node (lf 11678310562) (lf 1116998268757737526) (lf 11678310562) (lf 11678310562)) (lf 14698569923) (lf 1728691) (lf 123157785034759))) (node (node (node (lf 647199) (lf 7896044218846057807900) (lf 647199) (lf 647199)) (node (lf 12550824099) (lf 9150539929242110165056) (lf 12550824099) (lf 12550824099)) (lf 9224362949183415074970) (lf 3211543)) (node (node (lf 1515671) (lf 1053944574500093992) (lf 1515671) (lf 1515671)) (node (lf 1613893) (lf 8486484176279750525014) (lf 1613893) (lf 1613893)) (lf 107598678076771388835266596) (lf 3244363)) (node (node (lf 1302683) (lf 1008911881190506540) (lf 1302683) (lf 1302683)) (node (lf 15772278987) (lf 828759099599880230) (lf 15772278987) (lf 15772278987)) (lf 1126030764498763978) (lf 3416479)) (node (node (lf 129204361732267) (lf 1117010363385823286) (lf 129204361732267) (lf 129204361732267)) (lf 990909030104334484) (lf 16712130775) (lf 1035937872303685643))))) (node (node (node (node (node (lf 548871) (lf 1117009263874179083) (lf 548871) (lf 548871)) (node (lf 129205167055019) (lf 1117012562409111606) (lf 129205167055019) (lf 129205167055019)) (lf 48934106488855) (lf 1693419988264583272)) (node (node (lf 1695889) (lf 9150422815860589019164) (lf 1695889) (lf 1695889)) (node (lf 12349489300) (lf 8634040102376557953088) (lf 12349489300) (lf 12349489300)) (lf 6241820701) (lf 3195163)) (node (node (lf 1515669) (lf 981890277923356712) (lf 1515669) (lf 1515669)) (node (lf 11953940565910847266820) (lf 8486529212276024311894) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 125909249589412) (lf 3293521)) (node (node (lf 1318945) (lf 7822320301741961707564) (lf 1318945) (lf 1318945)) (node (lf 129207314768067) (lf 972878685722574886) (lf 129207314768067) (lf 129207314768067)) (lf 7315742765) (lf 3359103))) (node (node (node (lf 1409392645) (lf 128657893703691) (lf 1409392645) (lf 1409392645)) (node (lf 90673421238057828838834188) (lf 8633941019886220738618) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 9076770979996205891734) (lf 761917)) (node (node (lf 1812111379) (lf 8633977032190565351452) (lf 1812111379) (lf 1812111379)) (node (lf 1414163272302936090) (lf 9150639008433912496192) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 12913148743045081579550) (lf 3424553)) (node (node (lf 120409073885339) (lf 1035944469373550632) (lf 120409073885339) (lf 120409073885339)) (node (lf 8412670170696942895236) (lf 1117019166458445926) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 135805324288199) (lf 3490139)) (node (node (lf 2617548835) (lf 8412697176895033917484) (lf 2617548835) (lf 2617548835)) (node (lf 6375989319) (lf 972885277557784644) (lf 6375989319) (lf 6375989319)) (lf 17248936169) (lf 116553870016523))) (node (node (node (lf 581639) (lf 981870486713860124) (lf 581639) (lf 581639)) (node (lf 11879702699) (lf 9150548933142830039098) (lf 11879702699) (lf 11879702699)) (lf 14564384969) (lf 3187075)) (node (node (lf 10537312403) (lf 8486529180390187106332) (lf 10537312403) (lf 10537312403)) (node (lf 12886425774) (lf 1035951073020133448) (lf 12886425774) (lf 12886425774)) (lf 1013431976714764448) (lf 3408183)) (node (node (lf 85837127537679366701088780) (lf 136354475212840) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1035945575865442498) (lf 1130534358689366042) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 66527500754985) (lf 3391851)) (node (node (lf 11611185315) (lf 981886979388424246) (lf 11611185315) (lf 11611185315)) (lf 6107603027) (lf 679987) (lf 1035922479140667403))) (node (node (node (lf 1206988891270258698) (lf 9150359765465805717532) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 12953460909) (lf 1008916280579260480) (lf 12953460909) (lf 12953460909)) (lf 12765570287955625001034) (lf 3211535)) (node (node (lf 1237015) (lf 119852807667752) (lf 1237015) (lf 1237015)) (node (lf 5033746499) (lf 8634058127770183745620) (lf 5033746499) (lf 5033746499)) (lf 15772442819) (lf 3178821)) (node (node (lf 1302559) (lf 7822257251347178405932) (lf 1302559) (lf 1302559)) (node (lf 14564270279) (lf 7969714097152671875092) (lf 14564270279) (lf 14564270279)) (lf 1117020816129425608) (lf 3375481)) (node (node (lf 57727112241189) (lf 1026930672914726966) (lf 57727112241189) (lf 57727112241189)) (lf 51133264076869) (lf 2023543) (lf 1116994970222805003)))) (node (node (node (node (lf 548883) (lf 1117010363385823243) (lf 548883) (lf 548883)) (node (lf 8633913991695816810634) (lf 136354475212854) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 103367511432038939215151174) (lf 136904835801273)) (node (node (lf 1433759) (lf 8043645193033766928412) (lf 1433759) (lf 1433759)) (node (lf 1396146124410372118) (lf 8486484164185122619456) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 14832853149) (lf 3490077)) (node (node (lf 1777825) (lf 1053947873035026472) (lf 1777825) (lf 1777825)) (node (lf 14295802051) (lf 1026943874973335642) (lf 14295802051) (lf 14295802051)) (lf 61029942616103) (lf 3424597)) (node (node (lf 10805829789) (lf 8486403088396713525292) (lf 10805829789) (lf 10805829789)) (node (lf 14832672909) (lf 7969885243834116915238) (lf 14832672909) (lf 14832672909)) (lf 7449960551) (lf 3473791))) (node (node (node (lf 1155205) (lf 1117018059967332363) (lf 1155205) (lf 1155205)) (node (lf 95119232770189) (lf 8043681238323460374586) (lf 95119232770189) (lf 95119232770189)) (lf 48934106603593) (lf 2105565)) (node (node (lf 12013707411) (lf 9150539909450900865052) (lf 12013707411) (lf 12013707411)) (node (lf 12550758555) (lf 8412670170690432434248) (lf 12550758555) (lf 12550758555)) (lf 122610245099679) (lf 3195179)) (node (node (lf 120409073868947) (lf 1026938369496236072) (lf 120409073868947) (lf 120409073868947)) (node (lf 98531217785703672605851654) (lf 9150639029324633423974) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 135805189808295) (lf 3318163)) (node (node (lf 11476967587) (lf 1026943871886327852) (lf 11476967587) (lf 11476967587)) (node (lf 14966972619) (lf 1044943972181082182) (lf 14966972619) (lf 14966972619)) (lf 17181819112) (lf 126450682626059))) (node (node (node (lf 106507) (lf 1116978477548240924) (lf 106507) (lf 106507)) (node (lf 11745452199) (lf 8634058113476532584506) (lf 11745452199) (lf 11745452199)) (lf 15101272277) (lf 3260675)) (node (node (lf 117108525670547) (lf 9150638988642703196188) (lf 117108525670547) (lf 117108525670547)) (node (lf 12483674270) (lf 8634103157169387765832) (lf 12483674270) (lf 12483674270)) (lf 1153045214430691488) (lf 3359035)) (node (node (lf 88521223397525) (lf 1117019159478976552) (lf 88521223397525) (lf 88521223397525)) (node (lf 57729259987013) (lf 138003608961118) (lf 57729259987013) (lf 57729259987013)) (lf 57731139051561) (lf 3539307)) (node (node (lf 15369347237) (lf 900825483422728246) (lf 15369347237) (lf 15369347237)) (lf 14430150867) (lf 2023635) (lf 15032827915))) (node (node (node (lf 10537246853) (lf 981870486713974812) (lf 10537246853) (lf 10537246853)) (node (lf 1466419) (lf 9150485886046581620800) (lf 1466419) (lf 1466419)) (lf 12765570287405265141786) (lf 3326223)) (node (node (lf 118208171532435) (lf 136347495350312) (lf 118208171532435) (lf 118208171532435)) (node (lf 15235326147) (lf 1053965472334954580) (lf 15235326147) (lf 15235326147)) (lf 57731139264581) (lf 3162439)) (node (node (lf 2080595991) (lf 8486340038001930223660) (lf 2080595991) (lf 2080595991)) (node (lf 15638143177) (lf 7969714100451206758426) (lf 15638143177) (lf 15638143177)) (lf 59930565173291) (lf 3473785)) (node (node (lf 1333122667058085924) (lf 123159530078262) (lf 1333122667058085924) (lf 1333122667058085924)) (lf 102762974726246480931749908) (lf 8121147447) (lf 1026926274868150283)))) (node (node (node (node (lf 1335429) (lf 1035947767908483083) (lf 1335429) (lf 1335429)) (node (lf 26941055131685) (lf 1117021358502264886) (lf 26941055131685) (lf 26941055131685)) (lf 122610110881943) (lf 1121531562716496056)) (node (node (lf 1187981) (lf 8633941003393546321948) (lf 1187981) (lf 1187981)) (node (lf 1396180759362191382) (lf 1035951072483262528) (lf 1396180759362191382) (lf 1396180759362191382)) (lf 1810645) (lf 3244321)) (node (node (lf 1269787) (lf 123158724673576) (lf 1269787) (lf 1269787)) (node (lf 15369576645) (lf 8486529214475047567450) (lf 15369576645) (lf 15369576645)) (lf 108203214782563847118798886) (lf 3424599)) (node (node (lf 12953329821) (lf 1008922876306948140) (lf 12953329821) (lf 12953329821)) (node (lf 120959836651660) (lf 7453376411968333201450) (lf 120959836651660) (lf 120959836651660)) (lf 13503516619794991923246) (lf 123155771523083))) (node (node (node (lf 10000375941) (lf 1117021358502264843) (lf 10000375941) (lf 10000375941)) (node (lf 95119165653132) (lf 9150485882748046737466) (lf 95119165653132) (lf 95119165653132)) (lf 1549287205854937160) (lf 25636552798)) (node (node (lf 12013756563) (lf 8412697168098940895260) (lf 12013756563) (lf 12013756563)) (node (lf 4094124077) (lf 8412679177889687191624) (lf 4094124077) (lf 4094124077)) (lf 1008928926708908190) (lf 3375405)) (node (node (lf 8043618171440365453450) (lf 123159932780584) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127007486189767) (lf 1130488178797658132) (lf 127007486189767) (lf 127007486189767)) (lf 9076843046387410583718) (lf 3391845)) (node (node (lf 12013854883) (lf 8486529189186280128556) (lf 12013854883) (lf 12013854883)) (lf 16040845519) (lf 17181769904) (lf 864785695783780396))) (node (node (node (lf 1155211) (lf 7379472334386467536924) (lf 1155211) (lf 1155211)) (node (lf 16040452263) (lf 1053965470590124090) (lf 16040452263) (lf 16040452263)) (lf 15101272265) (lf 3547567)) (node (node (lf 14295474325) (lf 954857684640038952) (lf 14295474325) (lf 14295474325)) (node (lf 12953526449) (lf 9150639012831959007304) (lf 12953526449) (lf 12953526449)) (lf 7181492323) (lf 3506491)) (node (node (lf 121506572230797) (lf 900814488306368556) (lf 121506572230797) (lf 121506572230797)) (node (lf 48933703852101) (lf 7969714092754625363980) (lf 48933703852101) (lf 48933703852101)) (lf 128108608659657) (lf 3309935)) (node (node (lf 1368103) (lf 123158187737142) (lf 1368103) (lf 1368103)) (lf 14698602707) (lf 2056371) (lf 126450682740747))) (node (node (node (lf 253963) (lf 7084387479601361141788) (lf 253963) (lf 253963)) (node (lf 1532083) (lf 8412670166292385923136) (lf 1532083) (lf 1532083)) (lf 9224371956933029675210) (lf 3277077)) (node (node (lf 12416376981) (lf 981886979388424232) (lf 12416376981) (lf 12416376981)) (node (lf 14161633475) (lf 9150639019429028773972) (lf 14161633475) (lf 14161633475)) (lf 107598678076773038304280644) (lf 3342663)) (node (node (lf 1319071) (lf 7822284272944942678060) (lf 1319071) (lf 1319071)) (node (lf 12175328513094792527882) (lf 7453250305681208459296) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 13355929156955920744490) (lf 3219847)) (node (node (lf 90068884478223274941366282) (lf 123159664312374) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 121510330671253) (lf 7986798647) (lf 963880277192015879)))) (node (node (node (node (lf 1335443) (lf 125359358771211) (lf 1335443) (lf 1335443)) (node (lf 59926403964941) (lf 8043645209526441345082) (lf 59926403964941) (lf 59926403964941)) (lf 122609976533143) (lf 2056379)) (node (node (lf 1450129) (lf 8043681221830785957916) (lf 1450129) (lf 1450129)) (node (lf 16711688377) (lf 8634103152771341254720) (lf 16711688377) (lf 16711688377)) (lf 6376087639) (lf 3227943)) (node (node (lf 85232590831888008332066826) (lf 1117002666804314152) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15369674949) (lf 9150639022727563657306) (lf 15369674949) (lf 15369674949)) (lf 128108608643271) (lf 3277145)) (node (node (lf 12953329809) (lf 1008923975818592300) (lf 12953329809) (lf 12953329809)) (node (lf 6376005711) (lf 1071965575314260038) (lf 6376005711) (lf 6376005711)) (lf 16040911055) (lf 1116978477548142603))) (node (node (node (lf 13221666949) (lf 864776894657396764) (lf 13221666949) (lf 13221666949)) (node (lf 3288719399) (lf 8486457139288823463994) (lf 3288719399) (lf 3288719399)) (lf 14564384981) (lf 17249018049)) (node (node (lf 46731190509587) (lf 1026943870812586012) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094009373) (lf 1008926176720928840) (lf 4094009373) (lf 4094009373)) (lf 141302345490649) (lf 3506477)) (node (node (lf 18143888236557) (lf 1117012562409111592) (lf 18143888236557) (lf 18143888236557)) (node (lf 963883583378350274) (lf 1130496975293464602) (lf 963883583378350274) (lf 963883583378350274)) (lf 66527500755045) (lf 3359079)) (node (node (lf 8338730055520019054755) (lf 9150638997438796218412) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 184723389923400) (lf 974931) (lf 123156845395975))) (node (node (node (lf 1155085) (lf 1008900885000323100) (lf 1155085) (lf 1155085)) (node (lf 35737416605737) (lf 9150639005135377612858) (lf 35737416605737) (lf 35737416605737)) (lf 1794139) (lf 3244301)) (node (node (lf 10537312389) (lf 1026915279751708712) (lf 10537312389) (lf 10537312389)) (node (lf 1153027619828400288) (lf 9150548947436481200212) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 15369789603) (lf 3408193)) (node (node (lf 990879889489084564) (lf 1026915279751790636) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 119310502125765) (lf 8560054939110678544396) (lf 119310502125765) (lf 119310502125765)) (lf 16712016101) (lf 3391859)) (node (node (lf 126455515504802) (lf 954873077803057206) (lf 126455515504802) (lf 126455515504802)) (lf 14698569875) (lf 1126035161941164210) (lf 123157785034763))) (node (node (node (lf 9961593105864873558022) (lf 8043618171436002656284) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 12550824083) (lf 8043744292016778559552) (lf 12550824083) (lf 12550824083)) (lf 9224371956382669815962) (lf 3227927)) (node (node (lf 1777815) (lf 1116994970222805032) (lf 1777815) (lf 1777815)) (node (lf 55531042021443) (lf 1026943874704900182) (lf 55531042021443) (lf 55531042021443)) (lf 107598678076773038304034852) (lf 3178833)) (node (node (lf 14966579355) (lf 8412580083304722071596) (lf 14966579355) (lf 14966579355)) (node (lf 14698504387) (lf 882806693175001126) (lf 14698504387) (lf 14698504387)) (lf 1126030764498763946) (lf 3441021)) (node (node (lf 102815948431523) (lf 123159932780598) (lf 102815948431523) (lf 102815948431523)) (lf 990910679573102740) (lf 16577781975) (lf 123159530078215))))))
set_option maxRecDepth 524288 in
private def p25026 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12e41eb847c85af31e430f82c718ca0b5c315824b0c3e0b3c017818518c20b740258b4d16a233242e985cb0a66333c29d462b8d0a315a16bcb4118ae092c30f82cf030a0b5c16e862d0c3a18ac30d8161169e22ec598810909922c4a5a7c61f059e06145a74b4d8496187c16780910c5a335c65f4b4185ae2d0431682dd0d0a0b5c125861f059e0614163862b169a132c133861d199607cc4d246858496187c167818505ae2d3a33dc7750d09191e323867a99b70e6c1dc4cd9835a075266bc36307213356076842699a70ce4213466b8066012a03fc66b00fd334622b84ce999f0da40254b4f88ca2d3a33bc0c30eaa19da666c05700ba0e52665c61d0c3e2922164c5e105913326316861d0c56186c2658b130b1e2c4237dc7770df5331e1348094998b092c1674c6380fe318c0744cc38c3a186c1c4c05d071133061248094997f174c2e5861b197d1d1e3a3877d0f1618ca65fc24d0b4a16a429b4cbd8c3e016c30d82530426008c30e83b1071119be337807e99770c4428346658cca01fa328c65103b531961338c649973038c1fe475f8efa1d7c2e44c798c3e092c59d4649802601fc63c86488d671cbc3594cb7849a1692374c7650dd11bde36d86f68ccf199c03f4cb5849a16ba651c05b194532ce04d826c99630c345f341f580a607d264ecc2d03da1aa43b74c2d8bc23272353cc2d0d4d32be15a82d29947186c30f8ca2995b05cc62882a519571e2c368c77d0da132a638486db0cc5321602b809b04623212653c76b0dc132960e08288994706d412782129943181c64fc6290ed21df43bd46a98eb61aa232ac6550e21316e1248c5a993b17a43034c9b85320a1264cc78b0e471df43914c978cfe1ac262ac58d0b611b3e59b86cf0f12315264ac2590b691dae3b6876a8cdb19b403f4c6f817a0a1a386c77d0e19315e6378c56990f03541434c578bae0a1c3508b4098930b4c62486ce841f016430d861f041d2cee0be82ce841f0844107801f011e315a59cc53f17b505660ac82de966f09c415241598132056259ac3c717bd2cce04b8c868d4302b43504b31966a2cdc598813d16652cde0a2813f166d2cd659c8b3b02862cd2357c1f700fe31e435746ad8eea1ab2637c61f18dd1a7e3b2869e99271e2436746c381220b3a130c6af0d86098232ec7770cb92f7e2e4862917be1d72648c7870c6d323e2f08c510f0f18a45ef8786991b1cd432cc6590f0e18da634c4f90b9231a439a4c85807201d234ec053008a06ac64281f70d3a1ddc3574c8b833a0b7a644c0451909321e02b802f00e919a6334807e8de71d943794c858356076a361c7770d8519fe3b2867e98c719fc3b2866882b3015c0ac8c6299071dd433d4c81808631ca16bc61f05ae0b1a63fc2d1058d1a1e3bb86868ddf1dd43774c7d80fe1994323c64718f71bfc1dc4c798eee199a16ec1770c3e092c16e82ca826b016409a4c77859e092c16f4c75810609b2639c07f0cca191c638c69303191a860be8c568d031a043aa86a098df0a641634c6d8d2a19ce3bb867296a331ac14c8b5098d7187c1634c698f121d72632c61f0c36016c6324bfd80ba2ff2633c78b0d471df43a346518d4601fc328866c98cb0944107464d8cbe193433a80c282730164059813898c700dc03a4c618c3e317e0418085059d317612a8c5b835a077262cc255035a077a62bc61f0c3a2f4602c8138859317a45e842c78592023c16346cd8c3e186c12c85a501220b2a32bc315092e0fe20dcc6570d9906de0db81b90bbd066e24d819a8cab19543b84c558dba0b52629c5eb0a8a1812628c5e90c6d308e61186ce8ca71dac3298c4f8dc20b4a626c25b05a530f60c28c3d0595312e0d980249893196436e4c47835e00e40ea4c458bea18da621c0d51871310616a8293187f1b74362c7890d8930f604984b8987702f461cc277186f0a741434c358aca16ba619c3cf087e30c624c8c2f81ae0fea616c6530dc130a614c8c28985709dc614c0dd050d18262f08608984f123431847618ec21722387c76d0e1d309639387330dad1c863c4872098471e243b34c21814209b260fc6530d920a4a38ac7890e29099613582650129066e0cd806b02c130762e98be49837093c1064c19892e0c7c1c84c17891a0e0c1c84c158bea0a42609c5e5085e0f141f541b1836206bc1594c118566016c0d782510419303e02e83ad05e20e22606c63d0c310ace30f82b298170d042ff833e98131bd4293c7550d01147e1a0851f0a4e177a603c277050930160bc84b6980702340124c018c521ce43b6877e836706c40d985de884717fc21183ad06812ffe1d6833e97fb0ebc1c44bfb8bfa12c25fcc3b701292fde249839497eb17342ec842497e718fc30c4bf18bf6185a5f7c49307312fb604781a497d7027c02544b586da012a214c4290b9e108a258c4b5012212c25f4c62905a61dec3be86de97cf074c0e5802497cb126c3184be388ce2f86314872117bf1e243bc4bdd836a082a5edc5e10c0e13e45ecc7690e6f1df439b4bd78baa2f56249863097a717842f485370a7614f42c68bd18c0e2f3e31a8bcd8ece2f2e3c48786979302e40994bc78bb2173c29b8531178b095c0ee4bc38bc217bc3044bc187a60f540124bbf84e22ef615a82a297770f342334bb9950210cc5334bb793ee10cc4f24bb583b207b2302c5e10c09) (q (ReplayFast.packedGroup 6 0x20363fe8d71100a35fc3d7883300a2015431e880d1b0f342c6c2c8170c3a18c26c1c5db0a0d3606388877a9afb061c264480d8f5e20cc31e8d71100a35fc38788170c3a1ebc41987258c7a18c2387c7af106635f424187250e1e1ebc40688329aff124c411480d982620342fe829d0c2935f617e8301105a157c28185cd0c2135c624b8d79102e0fec1e78d71101a1c9c2f9849f0f2218da6bcc48b07a20fea6a4c38319ed1ebe6bc8769185a35243d7882c9af3352441686a31af220c46bdc5851a25355e30d8d569af3208c32087231a3a35de30d86309ae3014402a83c307a20f3c40b880d1adf127c2374d598b1a18d26a4c8230c8235246ac87690e46208c68e863100a2015430e8d71102e0c7c6b74d7587a20ff26b9c1cf051135c602880550baa18741fe88171adf342c4024d6d8ac2140a6b5c277051135a603983989acf0a641454d65891a01cc09381629abf12342f484db070611dc6af857c9ac70c7c1fe4d599ab2208a6b0c641099d357e2c6849d0c6535763ae874b0aed356e1e783fa9ab335242498d31085a35643fe8435100a0c7c1ff4d599a6210b42498d49009a0c5c1c883ff100a10c44068d590a7a30b26acc3710a06142401983350662136c26f8389004a12a40758bf48f5f15343d74d4b893a31426a4cd491a96205c30e84811aaf35443184d53863e141a6a8c6411045352e6a484850906352a6a4c0bd00a2013c6a986251a9205346a84d498d16324c6a9862500a2014c6a4881700aa1c8423685c705521f9430f88231a3a35126a9c8231aa603543cd82bd05721fcc3f28d558c8a187c5ea4d539a92205c05e85e100a2015402787630ef61c843478d0b029a352a6a8c0d50f35353e10182b29a9b127423c4d4b8f36038c4024d499046351e244861d1a8b19043184d438f1618da6a0c4db0af934fe246838308ed34f62478d3b824e11e269cc4df00491dc638887710c1134de2bb88309a6b17a43048d338bd2196632c87669a6317a43044d2f84a20b2a696c6430c6134ae07083fc9a53137c26e80249a4f1d143b14d2587a211da663c263198d342e2418d0a9a47329c16a4d2181c60a2268ec05100aa120424484911a39347e14c82de9a3b205c68588049a37080c2bf4d198216057a68bc4db0a09327e64f86049a2b06bc1064d1380aa014c6874d118ed61822687c4d50aed34363228630855709c41554d0b878e11b259dc251055e2cea684c48d08f90d7e174835f067d341e1c482eb17dd341632e86f09a0713842be4b63892a05925b0cb630a262d82680c4ad07ae11da67fc17b016604c267ec473169d133622b84c7899a18bc2634cfb816e09dc0984cf997e630340d244b5813e00d425a4cf787ae12242548476829f02b40ba814f026133d60ea8279050d1e26174841f0f1133ce015806499e304c409a80b908ed33be0c284b8966313a45984ced8a5214b42ef4ceb88be12ea17ac05702c50bce17a82f30bbd33a6249839099cf10140744ce5878e119a671c39f0cc9338638483be99bf16b43184cdd8b5618c266bcc3f05a531c66418c709997136c28147838f0619f2664c4970c6132fe12582cc995b0b0c04a4c81830a2faa63cc4e10b053196171832c98c3166c04a46a58db61a9260dc50b06812ffe177832697f308fc287859697d709645fc4bdd89b6160a3c4c3b3067d1e160c284ba8f071974031401381d2149c009478199261d8a3bfc1b303a91df61f480c48ef309dc1594777876a0ba41a0477585c60cba162c6650c55098660084fc831706ac11e826103ed047605481690cb6198433d8699023a062c15082d105891db631486e305a90bbe17782ed0bbd1d961d083ba8ec30964166475b86d219aa3acc1711901194602286508eaf05bc6564423884610923aac39f077d1a76121869c89f7178c27d44fd8bc613f208ec05102390196027806483ef014c0fb411f80a2047a197c047065d0186027806086ef01541bb432d808e0cb20edc04503b503a602180e886eb01541ba4063809e018a033c04f00cd0fc62f283f087df17941f743ed8bca0fb20fcc05303f1181e2f086068c17178430543eb8bca0faa27fc5e309fd13de2f184f689f3178c27c47398eda1d8238bc76d0e2d1b263b686c88e671db439c471d8efa1de235cc77d0d71192e3b2864a8df31d9438e46758eca19d2332c7750cc91b963ba86f88dc71b9437146d98dca1b62360c6e50d811aae37286aa8d231b9434847278e661c9a388c7330e211a3e399868e8e971d6c3a547438eb61d0a39dc75b0e75193e3c4864e8e8b1e243a2473f8f121cfa36dc6db0eb11cc636d87308e131b6c38446ed8db61bb2397c72f0ead1cb63aa872c8e3f1d5438f46998eaa1a622c5c7770b1518a63c286288ef71e0c31447798ef618a23b1c7790c511d763c086288ea31dfc31445c98ec61722327c75d0b91162e3a8858a8027193c009464b8c96004a5e4c05b183515fe30d857e8427016c109420b80b6082a106c05b04192d4602d8bdc8423016c10844798c3a11e22c1c61b0b0511ee30e847a88fb187423e44778c3a11da03ac05700e9160630d85808afb186c2be4b4f80b22f22099c059026504c602c8130826f016409b447f8c3a11fa16bc37305ad2d361788bfe968300cc5f54b3189ce009235ec75b0d791a163228bd48c571bfc1de42dd896e) (ReplayFast.packedGroup 6 0x61425b4805900a0ad415c888a96af0ad415c888c882310c41e2841096ab2d545ab8b6e9cf312441fd4473817211ca5f5c09717d539de0d781d49ceb0f4423c4e7382fe052a738c5df05de39be27280249cdb190c2da4e6b85ca0dd2734c2b3059d380e2918e02979306d45e44e1d875e3872733c63b053a184a732c4e7070215f26a2c4951a89398e10182329cc300ec03a4e5f8936059272ec49707f9079624183c707d5069e0d381e49cb711d40994e5982d620c272bc1f50d6636325aac145027a2d5272ac2d51ca71b84728c76b1859393e33f80e89c9b05cc20680e89c9712341ca464d828a1934724c14500c5391e3208bd49c8b140c721c5d907f938e618f8e389c83169c3184e3f8c82132a71ec49b07f938ee11080649c7313642814e378222059271ac1f3177d19460d586509913090c6444e318c8238c2719cd33185938c62498105099d07960f2823e9b77120c6dd4e2f8c0a193c3b346558caa1812716c6f50de6149c334800901d138ae26a858509f138a626c85049c4f17642e684268a73190c6f845358a72173429a4e25892e356a711c5c70b82103a6b1c4971ac538862f486329c3f0e0c2be4e1d88ea12da70dc4991971386617383749c2f122c3184dd38b12374a682cd0500c538561e283ea9c2718746134e11988a383e1698e0d8dc61e4a705c22b04d938266c182849c0f136429b423f847e1942620c16f18813816171834d06591bf61cd8375060a1ba437e4e03876a0d02700c087010a1692239c47317a106de0db81dc9bff2f9403a466d808605cc3364dfd87b237ee17c85de9bf30204175803f00493406246837b1a0137de04b804a9beb07dc35a86db0b2d37ce3ae874b0ae537c630f86309bdf0c0427bc4d509ed1d1e3a385729bdb0e0c1cb4dd789b2375a6f5c62f06fa0e526f4c27b01a20a226f3c07304693796186831d0049378e2c482bb038a097c1144de1889e35e263cc05d00b631e26efc58f0a2d37765bd8b830ae22e326edc5fb1bb318fc3094dd78aae140a6eac5050bb60a126e9c1c509fd374605e83ec999b177414344438886365a388c493199917262e4871107d5373e24d83949b9b046c59b4dcb8e3a1da43054dc9888e10926d3cda70c5136b602b805b1b59371e22583f89b8b015c02c849901c6058a6e1c4910876356a6e0cd110ea10236046808900ba01646cf84b908f536fe26a84f89b7b022c04482ce9b770f1c1f64db981ce0a4a28ec51d0bbd36de24e8c449b6b11246d9c63b1b2d36c63a586d49b5f1d2c2ba4dad839e08da693cd270ae91e1e3c386349b57015c02d82670469364615b8d909b4b17bc6d24da98da21b1a60fcc1f0f19369e36c8b369b4b0a4c3048da383721dca6d0cb4105bd367e02e80591b3b0f5c23e4d9b856a17bc1388c409b3303540ae4d978bfa18526c0cd8107d5327e2f08c9e96af050c5ab4d958b0e364e2c7871d0f16361a6c8c58703e61d8c64982a2837706ec0de85de9b1f177c0de82b29b1b014c11e866c9b0f17c431a4d5782ee0252050c0a11aa305e404a4d3b876a0d1269bc247045634760d7820a9a272f643034c9985760b52634c3d71a7530be24a843b079e30ba631c4d509f92ffe0208bfe852f3264234428f851e170414b4c3988ca0dd243dc24b04d91df6016877c9067016c12880949063010c631482d808200921d4c06d04690cbe1d4850d065d1ff61d687fc904712842c886328cb319645e14817893601cc0b2480d88b23032402c87b057a286a3f9c4d309f11f9639f87348faf134c63447c788b2125426447af853a321a3cdc299034619142dc470f892a06646b046bf892218c22ddc4911a19113631d861285530f5c23c414b815a04c20a3c04f00a21ebc4198d510f361134154874f0d22052c15e82bf05721fcc3e387e50c7e0a6c13b8287017a051c0c385b984ce0b7a0a5c2a902961d32154c2a90c4a16ea154c2a902973634226868f009e35443cd80510296061c39388231a3a3582154c44d055220142f285b90b761dea2dcc2a9100a16e441146578ba230da2dcc6250dae11346a8879b0f5e20cc028804f0b721ca4348814d017a30e43f28b370fad16e63d788330c7a014402a8d1d1b0d0aa63d7883308a60aa424b8d8f1aae20b2154c44d0b761dec35f86d700aa014c2dc82a91a6d16ee6a8879b0f5e20cc15e82bf057236443f987c70fca20c414d82771a260a140e7882c889b35443cd87af1066121c24288051046205c22683d10cae1c3a154cd9100a2013c02985e30bca16ec41688050552136c3f28277101a07040e782270f8d20363d7883305121414283856307ea20326c8cd510f361ebc419804d057a0afc15c87f30f8e1f9414d827704060a1c14282c3056600f40e380ad004a04cc27383870b0535466c6870f0f5e20cc2b28823092a1ebc419863d1b1a35443084d8f8e1e1ebc419831b0ac60fe42ec85029aaf16146ab88309b1b1ebc41984591045362e1e886569b0b09441664d7f856a0a9a387c7af106618ec38747fd85e20d02387cd7f101a1c3c40283f90baa18c2387c70f0ff935462e58630901b3614402831f105a20341fb82fd0f5e20cc6a886310c36172c41886110b0a1354689853d09ee1ccc3a44d858ffa208c6bf87af106618f4387cd8500a201543878d0a9b1318ec6bb480d901a208a6b8c63b0c61))) (q (q (ReplayFast.packedGroup 6 0xa225e7cbcf0c113a0624183c70512141c05e8ea499630edc2594c5395320be614c8c8683eb0be42b0827719722fcc74c81f51ada14140918cb08af30dcc1c842f985f211863218f1285f3310c17c857915e2265c5778ae114ea2ab42f08f5d0b0e0aec2a98aed08c23a022bccc430af22ca454c89b30bd23abc558c2bb1a2225143708f588af3310c2bc8abf162a3d742a98f3d162115e624185e509363dac2f48f5d0a7a154c2bc8a67152e10d4688878d1e8115e62f483c7090617947b48587131626c421a8c530ed23a9c2bc8f6715613da624185e51eda10d47b4898a9edb17a42418c9f1a220aec3c68f4113613dae4da8a9b0b0e0aec7ae87630aa62f2c7a08b269ed30aec7354f5d84ee3d740918bf319723a64281850506222f9a7b3c37305fa0e427b2c72108d12fce06f81d305110a7e22d829f17e536166c282b29ec717c455c4d1982223462798c1ad0a6d3bf608b8f3083eb15847ae8efd04fa09fc6f241a98352192c35881f49ec306bc7a34ed986723b627afc1170aa63d767ae8c110a093d3e24e8632924f249c2a2854712253a6626f84dd1e9d2ac62e385c11d31249e5588551124d3a2624d806f1d113d762ed84df17413d6e2418b149eb3097c1694f57962a0f1c5784f5593de10d44f24f5389062a2a7a8c3af097108160df8205012930667a98f5118313d4e56c8af108662ab27a8c431086a2ad26e0c33f0a6932e602c801d17413066565842f16090be618f82f8980717846e042f989320be41e88cb885f3126460c82f91aa609dc0e581d301c6304460183fc9e9f3d34012812317413d3613e827f00490bd602c82f49e97065404b81649e9317bc2f689d29e8f091c1064f45818a31b40c64f43853e18627a0c58f1b0d3cfe24c80d708a20ffa707ce0f0c693bf62818efd0a113cf62c78545059111862a28c2d1cd61d9c5e584610c653cee29b8533076b0ed419f42f98bb20be279cc11708d93cc60c3815e97e3116c5f842f9892e0c7c1fe85db09be0be45d08389015a02447988132919323242c488649e6f127c5824f35962a12144624f33892e01bc19083989e63125c02e8d2b004a0bac1cc815307f92e86159825104190d6e2a5890086ab0d741ad835517413cbe24f8afe9e5b0bf41fe4f2b85fa344a776cbd90c093a062a28e811dd93ca626c85530a053c9e2ff85de9e4b16142c388609e17161478543b1876216ca791c2d51c1a3112790c041007a0ff278fc25f17d13c762c78eed18ce361a78dcae1090a22aa78cc6530c0d3b0e2c6825b0b69108676184209a27161468984f69e2f162438e48b5890e22d2277c4ef17bd3c562418b12916b120c45a4f138c3e2f92782c7330dc115e626b83c70bca1c8c351875f1a163c142bc46338b1e17c43194f11878e3602787c1c517b51dee15d877a9e1b153449b4f0583e23c12785c58712fd3b5665a8ed49e130ec42d74f0789261312782c11704de0aca781c56508b61862780c73f0ecd2ce626985eb167134e62848505064634e265accb50b6d3bfe7078ebc996f32dc2db4efd8bb630426c0c5e51b013bee17e805f07313be621a8bc29b8f152c6e34ef78ab616ba76dc5eb1db53bd62c685b49de7096c2d94e878b1a3af26fdc48f1d0d0bde17b8dfa9de318ec2af85ae9ddf10c457f4ee98126021c7744eed89ae163c2b94eeb8a7a35642d74ee984da3b7a773c25b04653b965ec860a9dc7156c29a4ee189b2154c2824edf876216d276ec3df025e11e276dc53f0c0d3b662ff85309daf00d41b84ed587621692458c43111613b4e0be81329da313542c28ecf980213e26f9c4d50b0a37ca601c2f70172300c1c44ecd8bf614ea4a4c5510a8a2522765c11b11453b262f9849f192134ae24b83211a551d263a4873309ed053e0a784c89d8f10cc5814ec5862e2d0a761c5d90a613b061ec80249a1f16146874ebf85fa2d0a75ec5f50c693aee2f786069d73063c04a4ea789ae17ac3af8ea69d6f30946854be197c2342a75ac2f905d6140a759c1bd035e1412728ce510f193ac61ed80249d5f10d45644ead862e375a755c17b016604ca754c2fd0a0d3a9e3b486069d0317a474087489bfb37f41c44ea585fa0fba751c02504fe3a861ed85de9d3f224c2a6883e9d3b161454a457989ae163c2bc4c138602304a74dc5650b6d3a6632a83ea9d2f01041cc4e958e961e3c31a4e939a462f0a748c32303a2141a747c17501293a361338e6c9d130c8c1cc4e6b8e3a1da46164e4984a616ca6aec5e31ab938ee12985b09c3b32ac31a4d5d8b0a13546ae4dff8bd237026f7c61f1bfd19662fa86588dfb0b9437e44118bda10425f5c05717d537b60148e3a9b8f16146f74d6f891a37b23e3c1990f8d35a61e68d6e999f19042db4cbd8922371a651c48f1d1131a61cd8e6a98c705fc70e4b4782fe396a5a2c0271c912d0e24d8d688b73190c2dc4b3f8b0a318a59ec48f18d1172e04f8cce8a27014430d861d00aa2d146078b4300a62cfc6518b3d197a2d1c2e985cb0a253a2e30e861f02fa04d2239c17f08e5110e31e84429bef00bc6fb4cfd82fe33f25a8c24f16a13a26093847a9d0f049c23c85dd05653a161db82530129144e289853b028d0d7e1d9841506bd3a0e028805507860f4423688129d031dac3034e7f888e10a273ec543038a16243f942498492078a73dc3b716df) (ReplayFast.packedGroup 6 0xa0c188806b00ae04820adc5011f3e056c1444faf97ce3e847d74cb38b6e32d46594faf819a0a1a7d6cfa91a813eae12f82229f53160c2ce820a9f4f14142ed84dd09be0a247d2c0cd00493e8e74c8fa184f209ec0124dff8bc237fa7cfc5a70d9a18c2753c5011d31337e2f08ea6979f17a45e7418f99be1412090c025012a063c090815e9f3b0ad431b8cab054d3e6e18980d71f3337a4144827900493e5e15a8e929f2b038c1454f9389322f0401280cf07f53e460b28163031e2f42710c49d1c413e3e0e782389f1b01cc6e74f8781aa0a2a70ec2b51c3a0a9a7bdca9b14ea10d45334f658332131a50ac5f114292b6656c849f15c13d5e364878c9ea302bc05885de8ef717a43bd4eb9893238dc1fd4195832a3ae278fc49b072d3c361388eeb83b23052763c94703b22c9a728c1cf0a0d38867288e20995b0b046564ea58bd20f9e2f18d1307ce39aa1bccbf71a0e0de45fe4e7194c210cc5384e6f86023002711c5ff0a6536fe0f883730aed363e0428083059915ce26a8572997317a43b4878b1dd618125e4c3c7078a29fa59ec4571ac10ef665483bc95bf3d943b1482181a607d632081f48ef717cc2fa89fc83eb12546f841bd9c1a18d20d9c0870975066e1e383cd15bd034e0fa8c4303662c940cd80d3037a30cc57f41bd886636fa069c19b197206cc0fa882118862c945758eef09062c3c09383d71a12034c3bd419b84ee06cc0fa8cb9037a066c58784811646310c59280e3051230442f486090ece2f2c7a08b21167a2bfc1e785ff1a5639c259ecbcb0bd2127c31b41bd84ee06cc0fa8cb915d6120c587812705662f245d081bd18862c942f48b230c121d9c5e58f410c6e18d4590849d0b1a34f46518b3d0b9e363c5e9855b169932e613b8cb89ba312641fd4dbf9e7e2b1265cc1b303ea2c8c4d7858718862c942f082f9152a250438bc2bb1e3d066e0cd8716836709dc0d94c5393de120c4ff4ab18c86099416f45798bfe177c271c4e31cdd12b618a8390836706cc2f484ad0af226cc62980e309322ac42168d5b07fe3b1c18a8ac88337066c7a8471799723d422bcc1b3095a038c2c284d50bd20a240e08bdb0a9a152c24c85790ed2182421683ff062a245a2bcc1b3095a038c2c284d50bd20a240e08bdb0a9a3044093811709321cdc3918b3f05fa0ff41e78937125a15e46b444ad85f212b44d9858915de06cc2f18a9905761c5c2188b031972251478a854d1cd51c5e4d98a9905762bbc6ff8ea51e2912b617c8c870e2e12b426a8585036617a406a828903822f6c2a5854d1efe245c484892311ba0aec2418431125a323c19c849d01fa39fa38bc4d50b0a06cc2f480d5051207046088bdb024e3c32256c46109361c5c0d985850bd2178c30487690e6e1c343918dbf01aa0a240e08c11167e045c17e84ad1246120c6ff82bb11b912b62568a749b7f16142a68f691ef6265c0e08483078e37441444717836636fc2f487169a67127c69947178e2e26926dfc5e9024e123c15981f11ead32362f78ec8989f0c3c1fe477b833632e238bcf69126d081601181d48367310c10280e3051230440938b150382126459484d51f123e1c5828f370be606cc21683ff05fa323427e41b39886118454d820501c60a2460881271886070408b8b1516523e247c3877b0c4e2c142f983cd1e6e126426a89b50bc607d44a381b304be173c2ec8c4f0e661c5c39c8dbf167e39f4711853d05fa2c9c19483990a6e01bc66c4f8781c60a240e0849909aa0f3c1fe82fd008213f439a8bcb1e822c9c2ff8e708ef7081424c80e318862ca44da8f891e6e1dec2308a9a9efb171c2344f698b0a07147be4ec989aa16147644ee59dca13e27abc6090ed21d9c3518bcb1a1e31441b9849d08f532e60938f571679066e65c812718222e841598bc903353d5e2578d849ea30f447a84f0f8b0a3dea0d9c1c10c3e0ff417e8041167e075439a81b31796179c31b477b8bc60aec3bd87510e4e1ccc2348b3f07863cb2764c54d1e1d12b62bc8d0a847f0b3412c82550a69081611f8c4303ea2c920cdc127056606f41618b3d095a066c102459386720dc211fc46118862ca426a89b51f123e1c2f18a9b05763da47ad8b151eae1c743c58f41141e0aec38e878b0d8e20ac2fa8c451d7a2f7c4118be91d92128c2c9827304ea097c11f8831051d3da662189b515360aec13b8f89024e0acc0f88947038a097c7b482d29f171ae436f4f2787b2138c7934f898b1216144df4f8798862bc27c2cca90771363e13b8d8f056617645e485329f07153447247498e923db25ecc1c517b2182a72bc23d1cad3e0613b8e989eff14fc2a689429efb15347bdc60517b32f646df4f738e6e1c346df8f7307d93de603f872d094d3dde2f983cd093e0a5e14b86369cbf037c0378e5e81a7123c093837f01a50a7e2b2829e9eeb09fc5d04c67893635c231ccf6d18ce18e27b9c0bd19493dc617e83969edf07041424e718246016430f827701c639c41fe4e959d2a3db626a857481a7034c7a64d8f8c3e363c5d04f51891e049c69e847d030a3d42600cc0109ed034e069806f02c536be3ae84d51b5d3dae0ec85169e7f0c5479f4f698dbe1ae411244b3875e12ca7aeca8d0576269a768c5e31da13cf612b81b69d4b049c7524eaf810e12e23bdc5870ef507d60fa812704ee3a966088e9981aa)) (q (ReplayFast.packedGroup 6 0x12243184df38bc637ca612cc2508d914c62e885db0a6141be02b805b046911362fd844ca0db1de46de506b80ba016c2c15069827e06321fac3f5064d1de602d80590ef1419e2e882849c87125c18f8e431aa5419644084871475418e01083dd203b342480e8476a0c33bb427b502d8a9640b282fc22d04960acc0be8094a0bb29242428880a0b722442428a8a89570dec2558476a0b3016c02e8bdca0af230c2428b12837b06f47d95055980e3f1401e90468c9309cc3244441888212a42625053893a34fa828c0a502e603a2827c6ef0dcd34166828ff698031614600504d8bde0932050c0a10b5d0b8e01682e2a09717d415c8786a09313842bf5047840608240ea4f6b8bee3daa822c1e3049216c2626cc4d04653b9e15a8bbf05a607c47735043856a2fa2820c1c51c5540fe20a8b4ca07b342473984769dd30adc774503b83fe0aca81cc2bb05a540de0e08bdaa06b09e41424e29839e38a2819c497063e0fe2050c3b7014140c61c18ca29b4717bc2a390311b4630b2818c1d91fc128964c08aa303e6289270bc61d1c2d40be22783fe9e8b02940b58f44a05b371c21a8eeca05709c41514c6389c2318a814c0ad016211e2813c5991a0540961298212a04731245df4b67892e0ffa5b2c5e5090e1c725a9cb5316ca04fc5b35021815203a20ddc1bb041533c60be82af19e1407e22f8132a03b05fc098501b830e191480cc491202f113c26750158dda198a127c63d099d06d60da824f03b9404e1a883b8852b010c0228294a02314fc28c4257870634220f1c25703c5403e2438c02a01b0374145500b9f4200940648286a01318742478d70a00f0af416a500589c214ca3c7c7430f1d400e22b8f64a00312147ffc2b90e3911a661284689b5f178c6d74fdd88623f746984c1f8bea307c6224ffd82a604ca7fdc173080a3ef2702c3a71c093fe61ce84071c093fde1d182e706593fd60598b4685c70b8c1a68ff387d20c127f8c4db0afd39d62458e748a37076428d4fef89c2346a7f5c26f0c9d3f8613882909fbf161439b86a30fe63c6c0e081f104653f763b4870d1c293f6e2c682c89f630c6c6eb45ab8b5608e27b6c48f1fbd3c7e0398f1e8ae716142b94f1b8b0a3db2256c497095922d645a8f1a9d3718ec74d44f78b0a13da5f5c18517d51f1e31e87c6998712246614c4182d231023acc0510eb138b60218e2c9eab05ac7de4c4b8066312a78bc5e31e2d3c462f1871c9a47113c73c424d9a46181a050c24d014132de65b85ae9b9f015c02e83969a5f016402e847c8d4313741898502831f120c78840b99eaa283a01dc03b0d4202e47d881cf0472126c0c782371b9e3f740488d2e9f6302e40e78f808393137c0e4850497a305d45e84faf9e6e2c520c7c61b09b6063a7d3ce010b693e8e11b823904c6084a7cfc1d31f5d04860b28161019a04827cdc59d1fae16d2774c1f3044939c67388431086a298a661c4a9055102e605c86410d4200ec5f78bf706223ba46618be49d4f07c408b82a6842f085c169406b8936038c17a806b1c6e00ec0b283251f36072c7d781111f253a861ea8be69c6f0c4c1e983fc98c716642bf4bf38bfe3a8205cc49b007602e41cc412180b2009205cc0b90d42126c01d8121072a3fac7e58fe082430c8c188849b007614041ca805d1f4502e624d803b17e6048405c83988243136c77085530b323ec42bf8b511fb102e65f9849b007604841ca83230c36136c01d805d1f4238dc753850517ce03340b18c63017202cc21186010bbd2fce24d803b04ee3f9c5f98f9f1e523b842cc81cb1f8635027cfc2771f4e00ec350849b1fce3f6c7cf4fa780b2016c1594f9f84ee2fcc26d8be7004a3e9c1048f9f0afd3fb670085b29fd70ec47f04fe981aa05927e1c05d1f8538de06a8e37190d3f9e09180cd02c53f9606a816281170204045826c9fbb3f747f0cfe11fc7137418885029fc301741c48fdf1a732f9c69c4fdf819a04940b14fdd8b5a18c46618fdb86220e627ecc5351c462d326e0ce231b813f2e0498fca9faf091c126857e9fab186c5f24fd383e60a8a7e8c1d9151d3f3e0208502924f249c21a8ac70a8e245a63ac08f18e93f363688cb29f97021c1364fc98056018a350c64305f300ec17c8631032e1a827e3c1af04211a860b086a102c90be60cb82f89f8b09dc14342f988c2123c01d82f901aa09ec0ae817d17a13f0e17580249f8328c421a8a3a9f7f248c0ec8aec9f7b0294074403b80763ee6321849b0c62175c17c406b87fa17641e983d517ce141a01dc03b058e01ac30f8d450a0601cc26d80d280d70b1c13b806b058e187c6a2803b00ae034c26d85071f72048c0ab86310b4e39945f34fab85763eaa7dcc2c704ee3ee47ddc1771b093ee601d82c70c3e351406984db0a0e09dc5f98fb90b4e363c6f74fb983962fcc02b849b1cca3e940af4fb785763d6250ac637188a2852061c0c30ce61c020d9c0830365118e368875f08c60a922d2c2590b493ed61d983409b9717846e54fb3856a0b527d8c4db1a82160c0d78fa89f5b0ad459b4cb3856e2cda0adc37f0721048626e802307023eb2035c1cf1d3100ee163861f1a8a0e2c01d8ee100d608bc06985991a8101ae1c5861f1a8a2f7403980d280770e2c163861f1a8a01cc06984db1a82166c2ce858304ee056c2828cb30c5e321c06982090076) (ReplayFast.packedGroup 6 0x3af289bc435131544d60198cf4a2670e8463e5131858e44be7a68d848c9b0294013864c826f04dc24690051f4144b6184815aa257190424985b7072a026c73041d18ac207440e48de4a253080c7f851278ba2176c2994e61872a39841c84f899f1226ec2c38b2ca24b08040df5123a06617646a9512188a242ca88fc4511b1530fe61f82d499af335c7864da9966e36a47864c018bc6300288ec17f0269446e2cc8ef6a233027433551178bd6151c3034c95914a151c42042cb8596092c64a41d183a2140a88ac1fd0b0144462c28e6a86b744441ad511383e2318a888c54d0aa229a21adc35b1215074669481d10a1111a6243811b078e11a459b4f7d823612147be414f8876053c6e142a58b820a92780c5eb1e01443e5e58d8688470f5c211510d94ea121c448510b8ada07da881caeb0b0a2bba834d1031a613a7674e8a988847108c23b506389523c1a211c3d7055233fc21146818ba2109a0a7ccc30952053a078cb37054611c43408c88816b02d40784137816e04da207c3cd093e103a065c0cb01b60092810c16920d1377e2f88dde99a717fc669500586fe418a774c5871dd138661d18e1898cb0e746324c47845e311a702c5592009313e24b8c4e895712242554d25880638120bdc48b1a4904e60bd81389d4b161475245c98bca172275cc3af16dd28566288a149d2b161474a46398b0a18e2668c0d71d710a9615a82a482b712340ad4c35892633423a4c5850e91252631d8c34891f123c6f8452b8a962522209c3ad0ffa2d34209852b0a3e3702259c475096511c60b7902082ab05fc056815508e1442623a8bfca20f0c5c1c84f078c823c1a652cca509fd356e06e8d5a8a37152428d45f98a9e17e419584d303b214626edc64304d619de2b085b68abb15746ed407f8cee01fa28dc5f90656146a1fcc26f0ebd0c2e18583f89863113c6184adf890a046c56f44218bfe0ce42104e6b8bc239aa7b5c4d31ed5441615f8750a207329c7d951018c82124c26550ff863e3ca287ec4d30a8214525f8c55d17e143ee2c285891305377e26b8ddea1f3178c2f28aae842713842728212a1ef136c01d90f5862e35b2050c0a10b6d1abe02986ae87eb00fc1fa50f3841206fa878c55f0a0943be2408d7084ab06d4159825521db05f416650eb850a174430a4c3f987e0a42874c2710ebd439e0e08c9aa02b0f5c69f43bb873a0eea6acc02b060a405403145bd89a216f46ac857ea1cb42842ec82569b2f11246cb50e39662160a7f4c6431aed39be7378fe8a13f05ac0c64e6f891e125473d4d6f8b0a39ba292c4db2142423c6b781af007208bc84f41e38a4a078a870c3170a113df6628878b0da21c8c7be82a4a1bf437c42a82b510a5437e15d82b710ed437615f82bd12f942e61d790b8a1b70bcc19f50d9873212341c48392a1af158468b50d58ac21412869c2991f8931b60c68c6d0ef930e61d28c389d83020404481a4816302c47604db18aea36c41514e519a5239426c1c0ad02650d0e179834287ef073c1fb8d83051143461ef83dd17cd433e3208d7699a7111c66950a98b060e2c11b4eeda152152c77642118046082c10882531cc9433600f801503a9432e15c8c02a193080c11b50c783a635aa6d7c5851b5d42de06f90b6a18b16647f750c38c86099c2db4c618b3a3182860cfa1051142fe1908e5ca17b18bc1cc50bb8672381a85cc2eb071142de0e68d6aa16b124426744cd834213327ccc2bd056a21fa44fc487113d354602e83af1aa112ce0bf84b28ca3090c32843cf879e40ca6adc43f1ab50fde189832507ee3e62066c27b019a35ca859c31516cd19d62c68ff0818b19d406250b18526101462250af83e609c415b82a29a9b32cc08b8d4d1a6942b62a6892c9de7163477982d2a1573edc49150a98a9613fa853c2bb1e2d4296101858285b70b6c16650a3804a13a410490a18706160a072c1cd01ca0a2284fc075010a305c106509d918a121c578509b804a2f041878e3c9eb73d6c57850998c5e0e426abc2591aad3ff60568ffca12f0df4681447188e204ca416c2811059382e1238e0a8cd3090433450958c8216ba848c39d02d60d442039091001a420a848c3512121424e0b582c4a12305ac2038e2c8eeb0e741a58774a11f136c283436185d20d82812c57b204914be24684788a5714ac29785dea11705b48454e2d9c5a0cb2632c34b18c9408e15a902281e30604078508d87360b941bb508b873e31f2844c09f012920b6177882c9beb09146fa508786c62eb2328c0530ca1421623a8c0ea023096c352c53d0b65148635281da8a3b148428e436186c2380a780cedb1e02134c808501389360e4266dc39d202515c666d85710e021bec1bb4b0d961a153449850058bf616648025083906238b4840c00f065941fe12481b518c541f60be82b29b1306442634bfb896e023404a4131816e04c23c2c59d0b61184631d861b0c6216bc6c486110bfa166c5fd84890f092fee31d861b0c623624308848d17f541ee15e82b510f13d8e2f98f62a0f30aec15e88569b1341e42468d88975b00d4025435986b22eb283cc459089212c283bc01700460c9a392c4930e492cf624a81991679202e06a82f490032004218880a98470f1421883ec96ab2f0c6118bbe8d7f190435f4b5396aa2d4a83ac497063e373a712c43f01ba3892839c61d20e3)))) (q (q (ReplayFast.packedGroup 6 0x86c216842301e23f0460c8ac511422ab42438cc30b0a2b2466286d90da21e4c6a54cc5a0562cdc0f881170236439455f4cc38bc23ffc647849d231903c621685c90eb203c46618cc51ce23c1c831849d1efa2992662c42d192e1cae13885ef05aa395479181bd1b361b3c61f86df0a7e15341d584050eae046c36884a720561cac644c69f1911330e2168aaf14d210c455b8c9704e217bc72a8f23037a366c61f853d0a1e12742c680e703ae2fd456640f1885a226c4518889086203c464bc18718ab190489a40f184e217bc16a8e551b3630fc36f853f0a9a1b4407847598c82172450c8759030e44d24f1c6410bc239ac38e8be90a7a1e2c12d8c551d791d663598f228847086c21685b90b92270c43689df13ca10c421189e31efa1ace24e8f06843716e42e48cc50bde1acc30487690ece1b4438686c51a6a2f3c1d58a3104e22cdc8158da5052a0a44028816f015206ac121821b192e3a4c3ac813d028239646118aac992f17bc30487690bc222248868a6121963c5c277910b192e11c2359ccc50bde17246988d35179e1da43b38773093a0eac36886c50dc6467c1388b372056369414a829102de06ac121821b19863a4c3ac82d3028236348658f170d66442a661c1170bc22224530811b090e29942778cc314c5086e69887730dc634d45e783ab0ed22abc4518a6916ca0b4c2b6821b0d5d467e2e48a191d26061c88051358926133a662c9c3139e34d4834849d030e44044f24c8b833a322c6628185220116e61638197832e035414c8d670b7244d28cec2b71e2d352e6a5918d84e217bc36387690f163f841498c2d1db618d40eb80e70a7a4634563519b8a9a245a3acc271178619643ac8bcc9b3301cc6cc5199893a44028cbcde11595464e5e58c93188a12748c98b36a32b3c8c367849d2327045c73a4da7823612146d350f9836a3f626bcc0731af133de13885f515a22acc87c83c709062f7c38e876309aa1e2c6498ad7205607c42de4423885a02e44f08489198612a467b842319fe0bc4214465184e217a45e68bc31d261da43b3865902da1b4436283ab2056194414847599d261da41d58da50da22cdc81582450eb146462c6849d2299463e0cb9180a317186c5ea51778b1a45da79cc49b1e713b2e7658ac0913f227c8c5889aa31b16345fa518b890e121455551898a8e2b3278dc1f31e35461e39a87451e3546165e083fa9bf737ec55f507b817642fc01243fd87fa45841ea83d3039a071c01245c9a0f6172450c500da01a0a1c0e681c70bba313c8054bed810a2fb284dc44f034935e624c8d7907f60f547c84c31893201cc0b1812305ea42dc6b581c7213511ce0f9902281af126461880d7089e0664264847302bd420e0998d83219a35aa355c1c51cfa097c39e86ab2105460e5988d1a9a2317b42188d10a0f341e444482bf12e9172615a82b9111113ce24388a089df17b41e28271230613bc27684f30b91460e2f683c5193e18143b4870d21d213c470a4d819b0216fc601518181aa205a8bfcfc1146d45f61b990269e7301cc78f816306e63ce28bdce6122f301d400c8bfc932316242c28990913f120c44f517783e215fa360c6c11c5545d603982368d831b0439e4fd3856e3f4a871c2710bde1ce2613c54d0a7e246a2d3c4db0706160c70f820900d23ac461383230b4e332a851c321214501a612b812f1a7e0e0c15790e30b0232040348e4a806f00dc01c8d6a85bb0edc16e5173824e095a8b8c0dd1ad5428e12b812f214545be2168d791ce134f685b8d3c8ceb07c433a4dfb81ba35e269ecdfb1a7a07fc7584fa5855e04d27d1c0df1f492f46039823722ba098c134849b102e058c5d88f8d06fa0dec5e88d6b1f452f4600f81ff17a145b632185b68d0317743404c8b8c8a322a8b0d161051134860718d210bba38f256fc2b915bd11a615c8468a2d7122486751698b1e3a526bac48b1ae9459e3718fb6a2c702a48b15165873a0cb28b1c45f023d45862ee83fc842f0aec10b8bbea2bf17bc650515d80e608e2329c65317853cf62438f3c89df13bc6c04ccd81c6333471e515b890e3f728acc6410b6931be6378dba9c5f0f147175157892213127b9c5851ee5453670f85d91a7d3cf62188e149bc303746f045df84120aca0ddc5df056206ea614cf3d22ae30a413d85dd229a03746b38299092e0ff402080251c6e33d28a7d14f22b22cac2a78ad4a2b315242a18ad0a29f247c4a68541129d3cf68ab8c2904f617748a680dd1ace07348a745318bb617442eb85dd0a6e3cf42985157853230ac6de5155808233d28a9c2b70572215a8a8c57d0b06094c0dd486992a60afc434514f989e00928a6c2791851391618f84971c89420e2a18bb49eaf12641ff41ad89be06b42824e8f933e10c44cb4bb38062012a5d8c0591d1d1b063608ee886b33d5c622434f869e0d625d5cbab17620d2c5d94e2d9112046c532400da1060034716514b82363dda654c5e30bca2bca032c39b077232a4032514997820ff2539c3cd14e5451e30e85df1d630f7c8a34cd399a60f64758514787ba00928a2c4311259450e15e876ca283133c0bc84c49ac3040c6b041f78356090c0fb513f89d208042bf513d840608d2650c5e1194144ee0978e8587be02ea5facbf51c45016e02d8e84a27310142384d5782fa33ea16fc2df033e355a5e6cbc3179a) (q (ReplayFast.packedGroup 6 0x15344c880f1104217a42f088d512262b2442084871a224412749c40b18053a165e6858d05a6096c5628e498c8216c2471c6030a9615340788c970c3e0d6c48988e3123a2f0c2c287690cb221046a289169bf723ac2a889e6956316447bc453389c614ca19ec53d0c0637ec62e833d20da2ac4078819f1b1e19aa558c5510a9639220cfc299058632b40cf8ab09c93250422288569bf737ec1638e45980e38b60838d6a9c0f43b41594dfb9ace326c06c833a90db180c078855110da22946fd82b50ca10cf62cf833d0a6937ee471854b11d50cee836853d0a620cec7d04df5839e14226e1c997090626920cac06d072905960ca81649b4b136470382e91e750ec687a831709ba0ec26cdc31f0a0536362c38c029a972f046a54d89981e0dc221fc4dd087d35f68a289229a97032c69144cb892202441db91572136132a366c6cd1c8d091e10682471c9134f6836853d1bca348669485029a1b2a042188a74916322c445543b1872643647e583b099ef01d46428fec815702ac14448459fba2112662c89b0aa2210a661d0d91e120e4a65ccb4122d9325e29e90c2991741b429e89438d420c7c7228503087f137c06543cf887e0f3a2a2c5510a8a250a628c4910c82066480b4c3f85760af44304c278c3e391a60fc641212a3b548954bf592fe0adc5114bd39566398256bc5890ea12b4622b8856953b3dfc5684963953a151c485489fa1be227c15c82bf12c5008e011801903a92b46568894095ab3cbc5874ad18a8e2c82295c52b184e14ac8c489189593262455d89151ed22ada452c8a511e52b0e22781a321692afe1e8848b20792ad68bc912a9567020c7574aab857a21f2537c8490a9a22fa398c4b909760254320845703421cc2524c37f0049133629e8641099a167c2d7479b8f36248c2a68aea8f373bbc21890ac899b41b429e864108ae13342d78d890f3528de020803f1ad527ae216885693bf113c42b4965892e0f4c5e080cb06420ffa492c4b902fe11f247dc5510a962502454c86d1152153455b8431155d22a648a8431122522962a588fa913f0af486f489d8906292243cd19b158921b62a8854b086a249242bc64120da14f442b44cf9842133a42bcf07014231523cdc5a101291e360c280948eb30374890475784be32ba39cc645034630d2398c489099d1cae242914a8d6b121c24188b6824b049474246b38b1a2f3a34ec487117d1a3e75e8ec305a5196615e8b6487b30f642bc44f3870e4292277c277193513b671584c585fa0704690447984ee42dc6a78123230510ee0e08f808293049c13b8d3d030a361206bc0f113d6035c21d81491595075e3218e1282932b4451b81d711520524561861d0b75052615c848502362cdc36b868f02923ddc55e41499b8602f40a441d791522acc0eb82b904e2178c2fa811b078e2cdc36986d70e721c9c26984d508f2342a21dc0f108762b2a23ccad522fa2b5a21dc0d70532322a06bc0f101ae2b2a211c3831f190aa60e6802481af03c45688641084629bc51b82b50bc627ac06b88a91b4e0aa456191971565108e2c2918b15ad0aa624382b50bc617d48a18c910437061c8cc40d78c8203c45378a3713d612546bb8ad701ae2b442c282b519ee075e6a38ac2829f190465c40f181e230a40a741bd892210ec262414f843603c432185b903ae0aa40a781bd158a2ab42118e13157d108e15c85e1078e046c6d38b370da61dac87184ed1859053e216814f22fd0aa6216814f1141075e10d85ef01e216e469887690ece1b4436284230d3a09c432c82b9179e36941488b37205604640eb8ac50552102e2798aac855306ac1d581730bde1784865919d0b0a07dc6fa86b109a619fc874840b01d1075e69887690da20ae481581f1166e046c08b82710ece1b142f7829103ae19645e783ab1b4a05cc24e8bcb0bc21acc2778489055211ec23c8b4d0786173c2ec90e917a6134c26a85bd15a513be15c85ef0bc2227c55590cb233a13bc2c281f7094e1cc435a46b39d9618742448d0c8d3b16e4078821b084634c43b48a331456121c26489650f3628c2264c2bf1e2d108e6988769114621e45e7858d1d1a1b448a98857166e40ac0f98f17022e07c445390e5113d052680d8148843703c42dc89e71852279443689df090e17a44e18643037a432c2c2918b13d106f6216814f83463152078c5b90b9203c410d814f037a28c42168ac51142108c24e8f7d1bf5108e138842d0bde108c59b86d30db21b443648793231a42c455a4423822e046c73a8abe837b17246988a310ed21d9c3689193166e228408d8abe829f086c2e486410922108c2168759037a2224783849d1efa29940a780dd22dd06f6138842d092219042f786b3037a1cac0c384c9093a38cc31b853f0a9a1e2c3c686d10d9240ac59b82910282278c78b85850d3906f6138842d0bde06f40c384c9093a38cc31b8c1f0a7e15343c5878d0eae1b44364818d20560a446448696837b09c421685ef1caa3c8c0de8d9b187e14f429f849d0b1a039c20281d7114a2fd444e46b3992e1b3c8ca8eca884719042e48d311a6a1da43b3849d0da21acc8c98b371c5a34d424e84910c82108a359c4910b922864211ce93089e35f210dc9c3139e279410d842d0846325c7d944238dba2f2c3598c50843734d4834849d030e2794227864109221322078c5b90b92) (ReplayFast.packedGroup 6 0x301c083828884d71e6c29e826b04b62f3c2c685b284d729bc13582b9057a23c2135c79b0bd218243b986e301e209ac1698e9d0a6908fe08980f120da08fc0e8c1d1039e064c0648288847f14f40788113192e08fc47d8a9c84cb073406c8d6a847f111c29e8339121a099411f490d8a622f1c0e382890253041c14240ef84fe0f6c0778129017523ee3208cb691cb0ce407681851cfd22964528bf491473bbc575426b85a644320c9c5db04f209ec092cde51ad9044e0c9826b01e241b429e849b062e03f687a8e89220e176c69480c7190e044c1b880fd024a303a0c9c19304d603c459e8a9c84d714f40c98c1f04d5063e61f818f112521e64b1853f0a9a243241cc8a3107e0aec41c486390f2218c15d889490f30af415f898090db04bc7ba45b984fe44ea2a5c9af0b0e2c8a135c26b032603c429e8a9d07630ec487084cd807233da135c19301e241b429e8a9d053237540e981cb10f234f20a5cd5702fa052c143419381e2064c59e80f1099a14f4135842d095909ae266819301e217a413586090ee61b8c3b38bcb0ed21b440698fb10c6a23942c6854b20220b4a266c4cd1d5a03c2266c19301e22cf40c980f1099a10b429e879b06723b5c29880d5190e0a2407e8cd910d913360788193167a13340c980d30b72189c29e8bcf1a621da43b986d10dc63bcc472c8f111ca275c8578a98899b064c2668b3d01e1037e142828b01be3e82471cfa305111dc67d18fa1050d06060c28181085116e60cb81928a8b151415d82b512a515164e082b712a9133613580f11d5a064c06984cd0a9623c415b85448a970aec15a88e2899b03c4756853511ca161c2c48b2284d73ee40c942658bfe0ce466a41c98a9627ba0c9c4cd090203c40c9831516660e620c9c0f11d5a13340c980f104ca10b422b86270a7a443432981c884cb03c42dc854d0ee107262a581c8832730a426680f10c8641b429e8ef70b6e384c2cf826b04ca064c45a44cd81e23ab426648d5857a232615d885e8e631cc44bb465397861d9c5e5865304b63a1c2d94731943642bc53d44cd91aa133446488fb1d3e1cc44f18a6e8e630aec61f854d1071133629e84cd199e235426680f10eb225fc078853d0bd214d42d9858d0c6a1e4c37188e51d3a3edc2c489408a6b14f44978dff191e1634216879b093a1082266c8d512fe03c48368fcb18ea244c13b8d852106447c4c384cd0a6a092c398497f857e0af4451854d12fd263687d8f0b153d244e48988d5113e03c43ac898798ea3f2c12d80f10a6a1e6c6ff8d310ee61b8c16990fb152924ce01e8024925f17842f4878692272b4407848f191e215345114535a0da14f419c809f211233042d0853491933c9446448fb9076153443948e591ba15344d748d598522352471c8d10a9a25b246ac2990a7a03c43218ef70b3e16dc1358e13196a41b404a81930b1a23540c08c5b10da2f3a46ccf31178d2356836853d050a0a2c298833311a703647d04193a256064c6838ab5220121b629e842d0f3617fc19c8e270a6d21162ff90ba8ee314f425688570d3b1a7457545b98a7a215c25688df124515164bf854d11a512b618a84ad1b1636220e4cf8313e103c60788603108a0722205c603104200ec2dc41c981e2072429e8c1f01e207242a2877119162b1c2f585470816235464a886d124e0afc6c6454581e207242a2860310890726836853d0a56073c0e485050a12176c26e8d73007e032401245458a8a03c429e8c1e8a8b03c42a248798042402a436c0f1123a151c5694845807614aa3b8c0f10a550cee55185871301053e0718c3081e3053c29e8e3906761dc43018c2701e11dc619d88788ca302b46c2433b8676053c29e8e38891f25fc54f90af14450d6e54a865114a50cee0a789df11f5063e15f897e829f053c29e8e29091e053c301818f085a0cec42b8c18831f053c247818f0c0600ec2858cc50bd218243b986e306b641e42a888a286b70d6c2a88a611eb2261a1adc90311ca194447a8c271245063e247814f0c060cec0c789eb1831063e0a7848f06763ca417e86030076063c31390790aa2228c422418f8a7a063c320886c831f053c247833b0bd23ca417e86030076063c30485510ed2102c749870d1c2a26242c38aba86773b840e58f29008241b419d835b058d063e836814f0c063b840e58f2905fa00ec46f818f04ee1dc41adc61f1dc23ca402084d90bfe0d6a0c7c603029e00ec46f8f2905fa063c3b8c5e90ee2236246fc487109123666c08e1511b2161c499418f831e23a2454cc1102fa08fa451c2bf057a234a436c6b30b5d152e243887082573ac40958d08891f053c770853d19710d6e1778ea2831f41b40a785ff1dc23ca402082fd0c0600ec26c81cb0676451c45a89450bde063c19e8c030b0e237219ec2b9056e20e20c7c8d1107a23dc2c382bf031d053e19e88a9067a17a4301853d029e152c1ad8ab701e2279c64b8a690c121dcc69a86e3093e2b147428ac10c820af424788a286b70cf40a7854b0aa2325c285835b125e21b430f8d35093e250449c864120e1152e471814f8bd2180c29e854b029e03c455789e7131a2b3c2c388df1146034c5e6858d2129237e15f900e914b0ad415d896c829f15442a58dfb029e187c7238940829f2294368814f1281229646f894b215e2292420c1f316a9152e19e86030a96))) (q (q (ReplayFast.packedGroup 6 0xcec50e897886771c340f286d11c2a3cf4240885510ee3534447428d8bde39c407886050ede1d0c3b4883f0fe20a344bc858708210a362f780f10c0a1d9c38a876f0e860fdc243833b193e41e41468862867703c42c3833b051a25d23f8c5ef1ce218143b4870d1a8e1fc44b28a71150a121c1f68cdf017a09bc6b94965839e1dbc3a187690e1a17bc1fb848713c522360e8888c92a70c9444ac44f1127037473c85d50d7d22363208561199e32d4045cc7501163f2c844483f907e354c44a488989aa1cdc3af8e2b04de3dba1e9c88915060f4c53b806b01e217bc21886050ed20c9436888931a8e2a3461388f11b9a288a444c5ef01e2344c192888905fa37dc5f748898bde1354078858517b60704303876907a60c942f08889051209bc3af8d470fe122262f784d501e216145ed81c10c0e1da41e9832508ae13542f08d470fe21d7c1378e3105091fc65e4895287a70c94035844f01ba12441fd83ff1bc217bc17e83d301ba03c468987f113220c844b283b1131a063c65043b1838e4302192c3b1177201ac2f780f10c0a1dbc3b387430e2a2234192910d11122a044488ca10b0e21544bb897522b60a3417e8f29067522262f783b101e22ee4302888d0ede1d0c44481cf1dc22a146a9890494c30bf45694889911a073c03585ef076203c45dc86050ed20c9488687670e2a1dbc3a1870d1dc222241fb89e3a2b61ede61182fd017a141c2ed8d7287ef298453c80e112050c9606e87b7064a03c41fb89e28f6f416c18f8d74864b0c942c387b7192b0c7c21f8c311d4239721fbc891064b0fdc6d681cf192a35cc71b83251f41223607885ef07622ee46df86050ed21cdc4468a631506371c538488d80d636fc07883b10bde2ee454a910d111936fe2f783b100d636a607880dd1baa2ee46d48dbe9bab416c6ba82fd1a262a526dfc0f11d3a278a6d4c0dd152a343631284d51a263b9417e81c1092e45821d8cd0d00d607442b08ead076107466d681d09a1b01ac2f780f10bc2181c3b48759221a343474e871c9a1b17bc30387690e6e34345418955020f38ac13b81c1020d34363ac8a95221a34342f7888d8c0e1da43b385e114de29d2445c1d91e012226444888d11160a3444a4da784fa07fc6c6c2b320fa360a50ed0af143934e67f18d3880d701ac6c5cc27058d13b624a844f1eae3d2c5d640cd967a00ea035c06b09da180c01d406b89da03c42f7806b1a1a18143b485e114ea2a041e28ead152e135c8748a2101aa034c6d681cf019a35cc2ed82791bca141a276c06b01e217bc68686050ed21a8c39b85e114ea2a0454a8e9d078a135427b8e2b21d20bf40e08a21159e2082035c06b1e7e2ee2035c06b01e217bc30287690e6e2a5427684f6898b3c3c2628d12997303c42f786070ed2309c65c4d8981a628ea068d075224640cc18f80d116cd36062b090e099ef19043474313862633da5ecc58717b13336762803a95a3073c21f4313999a37141898ad09aa707646ef4d3d9f6e217a070c4d703b20cac28c40cf81c2033c6944d119e26457401d85ad21c1341e5a18fc31f1933de7ca80e322aa3332671c0d3091d33567a08a8e998b1d844604cc19e82218a512d01306e615cc687858f144932e6368873099531614654428d878a17bc1464ca99e1e13548308ab583820bf4567497f857a0aec42c4411956a25fa146c4d719be0cac28c828d0821214615e82bb10a110fe6a99075087e390a4b7cc2712dd21f6613887c992b37a456985070bb603924c0c5dd130111e63bc8478991f0ad46d4452b8a56453a207c5f3081d21162ab8844958719145614c8b8c361a120bec17d1f49316e2469004989f17846544c3187a6313a60fc5f32161104e17884128ea3178c3a84571873615c2601c61f1d452fd61209132979b015c82f4bc782da338a5abc48d20792b0656089b487ef36b41fb4ad39b5a3942568cf9f01bd2b3e8ba8dbf1e3d2b263208df0958344dc4cb4a7394e60afc15b888495570ae44284a7392e20ae4432495596ae2aac539486b90d60afc4aa4891a1ba224255ac979057e2232537c4d514dd2abe44882b9144129ce5ab8a1c94df0f147f58f7293f327e44c182b7144d27e615d82b512e127de4fb8983057e225a4fbc2bb057a21924f5c2bd056a22124f1cc9f22be2eda327c2fd09ed0f962f084d51a260f9432749df8c3a367c1eb857889ff07041418f2d09fd27062ee8c4f1301264644984851519261e78a8aee930309e406590bf1f4125fe5388b651119258e543889722b629ea4a9ca7314e12346078915e867b0cf441e82bf11a124be17e8f38922722fc15f89ae91e323c444182bd1445243606988a491f722fc15e8a9491e30ad415c889281a303441e98be68ec3163c5e644a5894a19a22f6c5d30c6112b647889ee88a30ae46d341138bda17bc4fc40f18a7a03c40898451095909ae13b826a86170374144423f82fa1d820dbc5dd0ba206dc893412188a20fec228830b0195044e078823f02262d0c18c830900e6126c8368fa11d32071c3b8810d024123c621889f6847f044c29e823f010a020c86182cc847f044c29e823f21861e6e048809305991a96096818508f514d6096847c84d7331c115907c847f044c078906d03a203c45688a9d047e044c64b826b0a6a16343cd8bce8a6b1a9413b8c9720da331c83e8e0b020f) (ReplayFast.packedGroup 6 0x1d9c5e587371c5640b40e08c071ad603dc0858c451e82127421488a106722302208ce2501e2440c71285ef0c0e1dcc371876717961da4351840108220af48af869d090a35ec3ff892305a6395475e8c4504ba05b455844119c4a22aa205c5ef0c0e1da4368849b00e60f4c09483f701aa10440b143e78ada3af2094c5850a5902c6163812907ce02c403580f10bde3894613910d081632842c3897c881717bc3038767179607721f3c603025203f624d80d505ea00ec18b856101f904a6058806b1c4a04a41f3840b113e26342f780f10c0e32843b487670da2123c65c848707ca09c443b440b984e0f9e09480b100d638942f7910d131a03c44488ca0825301ac1e980b1104217bc07886070ed21b443518ce31a26102c17e8447144a156c2c940b180d6389407883e7016236b40e7856f07c603640648ad306223e841428317020a042c62a81cf0bde180c8868f7b0c0a1da438683f91dc204a21f1c1cf05120f8c2ed8cba87f302f406c80c914c20fc21f1c1cf1b5a0a2486085db1d2104a650d89031b4629e2058cd8b01e201ac1f38e25221a17bc07885e10c0e1da43b38bcb0e1e2a542f786070ece1b145e587690e6e389488685e10b0a344c715871d05fa0c0c17f81c101620f8c5578e2d111102c6712910d0b0a04a41fc83c70fd602c429a43f989aa0fe47b94535911e3ffc50f40b18e6e38ac0e0861f04ee09946b58da71ee6032405883c70af23352094c7371c56070468083d7091a367c29a8c5b073201c48608fa1025114d624687371c5607043518215054209dc7b985c707960a540d48373072e11dc29a806d17f6331c0fd82328e1f1cdc71287e914ee1614715871d0382201430f827704ca35ac0648f4114f20f642bc802507ae369a1f3c24501aa0f9a296c6070ed21a8c39b852c87cf17bc5e881cf07cd14b626a8d13156a38aa254c445092631548318f07034245ec1bc43e78c0e1da454a87371d7e13da1e9c4450e1d0c2e22284a91ec9077644f8cc10c3e1de413b85ff1e523b8426c82ef0082072c60140e1932e38d46c440d18b0a0f9a035c06b01c203c406881dd06161e641e9852c8f3303c403580e101a217bc30387671796066406a8b631bee36dc801430b848a0c2c296c5ef098b181c3b986e30ece2f2c67b430b857a0ad4185843110f90c2e6138804848b06648c041dd81a210b444940d1885a17bc07886070ee61b8c0ee824501a23a3c7db8d7c83bb0774451830b0bde077445184d50b0a2f6c0e08d1305fa20043018c190c0e1dcc37187690d461b445678ee711620af432c915f147622d41328d6b189a03240ff912d0049077621685ef01ba42cc5b38f2b03b90f4e15e82bb12fe10c442d430b9d1e32346be424595a2180c0e88c1881c3362c18585ef00d603c430387690da2131429680e107a6227c122906510823eb47cb814110bd09162f786070ed232842c389970b0e267c4b583c504890f4e078806b0616131429680e107a61e643dbc4870bde181c3b986e31a7a237a3ccc52d01e203842f785ad8c0e1dcc37190ab132d0f4e078806b0616131429680e10bde181c3b4870d07a632842c389970b5a07044cf85ef1942161c303876f0d521da43868e1505fa3ca446e89b10ec307640f745ad8ef235ac05e80d901920fc46948ea887a7235403540e18bde181c3b986e30ede1d0c3b4870d0da2073c773856f20ca03841e981cf1dc21d8452243d3839e0f4a070c1cf147207447708a2b11ea038451f456f839e36b41328d6b019234e45698311004a07fc6d382330b5a384a296c52d0add1cc60a088588adf15bc34e873111be121c646885e8e63248c64689968adf17bc078856f187e0cec650456f8bde181c3b387690bc21614853915f057a25fc537885a8a5b03c4296856f0bde181c3b986e30ed21b4434e90651e1e16be0e08ee68adf17bc07886070ed215bc4788ca122062bfc1e28a53048b17bc2f082448adf17bc30387670ed217842c2915f100a29bc4aa452d84ca1de42f780f11c8a07040e38f0f15fe17bc303876717963114699849d161e12347588edd149211da276c5db04f609e4283831106460092262c0f100d6131406982c6898b03542f786070ed21a8c40b8ca9030e3e5c1fb8a53039e2f421fbc073093642dc7c08fe707e7071c68343d595d6120c58743d38f6e3852122cb550ade43a20d4cd7b0ae6343c12281a886172254185435b81ba13b2185c0dd061610fc83a8497063e072c0e991488677161c4d7430b81e201ac06e833b06b60f4c18580f10bde181c3b986e3135e3d644a0430b81ba125c1ad8c3107a60fcc5b383fb064217741ea830b038e009402c80570f323b045a943f381ba0d6c1e985ef0c0e037461884970ee61b8c3b486d107ee0b4c12d906f07fa2604806832107e604041d8907b0823045c7d68a5287ef037461884970ef230ac13b826507fa04041d883f320f600940978aff1a662c3a1e9c5ef0b0a4184787915f05fa0704240916086b717bc68688fa867717bc03580f1098a044448680d30bde03c430387730dc61d841ad83259f6e26ba088cdc501ba30c44c08c87029e205c0888d78851b37dc25a823883bb2bfc2198ac480d717bc4a9832507a6223473880f10c0a1da4368864100d60a347948ee10aa616bc17e81cb039e16840ee8da50b9e174429688a90e62)) (q (ReplayFast.packedGroup 6 0x275c3e882bd056a21c44e480d5102e14b41328f811f8a03ec2f581c719a6282a080c60b0ed21cdc4eb8a09057a0ad4715887108762722068c0d101cd0386712811101c1039e428886a81c301ac07082bd10e103867a487591b510346069854480d717bc06880f10c0e1dcc371876717960384073806b0c82309c4fc868e81a304142f780f10c0e1dbc3a187690202041c03580e101ce19042548c27111a243c5438963144e29b417e80d117de3ca46428aa30b6a163428d40e181ce01ac07085ef01e2181c3b986e313663edc4a24107a0ea041a068ca7b0bde17845438963078a0bf406890e8820f037464a4105820e0406073806b028227dc0828101023105062f7811901e2181c3b986e301ce01ac0a089b91f6e252a0a0c1190bde03c430387690da203540828199092a057c08b8fad16c6017c35c80e700d620840d441058232039c03581f7164627dc2f780f10c0e1dcc37187670d8a1da4368827303ba041482b845f14ae09c47d68bbf1fc20b541498c41028202a4432811f042e3edc3448b39191104164fb85ef020909ce4fb85ef01e2181c3b4873703ba3c44240905704e62bbc32c88c284e7037461583d109fe35aa0fbc0e700d6046406980d50bde03c430387730dc61da4368849b1366295c7d68efd193107762c489b2820b03c408241a992e2378c47e411980d62a7c073898d130603840d489f7112e17bc08c8a7b090e058a0d4c06b0bde039c4c1811914f6124c078882103320354513815f022e06a42418a9106162a1c21886051f9a1da20d4c06b01ce27e4468411981ba38942279121150e2d9c4878a6d05fa07142198eec820b181c3b5875081cf01ac2f780f1020a039c0e78ad107c615bc05e80c901b22b4c17e83170232181c3b487730da21c343718ee7110a290451a8487086a0fc208ccad101e2225c53d8a6d090e10d432a83f8820317bc07884c481cf362c082821500d6038408089eb01ce230c0ee85ef01e2181c3b986e30ece1b143b4870d0da22bbc52b82711f5a2efc7f0829305aa310408c81f7027a1ac46118e4e81cf17bc07886070ee61b8c3b386c50ed21b4406e8c31092e20a452b83fd130209c47d68ee706420a4c08b81c701ce2f0483d410181c201ac0828101118606a40eec48715dd06a615e85ef01e2181c3b986e30ece1b145e58827104a2c8c577894502c606a406080bf03ba3af4622900705a609041d581891cb219bc14786db03b2165a0eec825104e0af42f780f10c0e1dcc371876717961da42f083c522b60bfc278875f04e6192c75e8c4505a60eac25241a995de2c8c4128827057a17bc07886070ee61b8c3b38bcb0ed21c346118ebd188a401c1698241075606243378f790dee1b6c1e38dbb0b2e0fbc692888a82c703c4735410184ca1de42f7806b01e2181c24b80dd1c4a30ac8b88c31038e2f0401283fb020216e45818d331625041603585ef01e2041430387690da2035424d8073102e058c0c381171f5a06a4312904c8353044440b819915de06a46b28a5683530f8c3b487230e6e1dac078898716260f1c4978b230ea2329415a827714ad041630180e10332033459e807317de205c62a8f8d05d60fd2070c06b153103462688506816303541f1406b8bde02c407886070ece2f2c3b486d100d603441e780e1020a06a444f84a903ba265c42f896b07ce19620eec5ef0c0e1da436885871c6a41948af41a981a2041e30180fc820b038403580d1079e17bc05880f10c0e1dcc37187690e1a1b443018ccd020e07441f18dad039e03640648ee715a60c447d082850216041462a8fc120ca0fe2083c3cf0bde181c3b986e30ede1d0c3b486d1039e3b9c7708a3f1aa623d2070c0d10bde02c407886070ee61b8c3b38bcb0ed21c8c03584010c06038408384a9035209dc3db81dd1942161c3e087bf11ba217c1698e551d7a311412e81890ad616442c78f7913623d7c68541a98c06038425483cf0bde03c42d641078c0603442b780e19042073c68840d1816201ac2f780f101a2041c07084a9113e38940d4833b194106a62f786070ed21b443b3869d20ca09c47d68e3507ca1cc482640e180d602c406881070bde03c4303876717961da436880e10b0a161c1f3896c81c3035403583d3093602c406881070bde03c430387690da2038420585ef0c0e1d9c36287690d461cdc2f084d51a2638ac17e830305fe0704144826f07220a541f2875f06e6328485383cb056a06a2205ca531c6a26ba070c06b07a630cc05880d10bde03c430387690da20382083c0f1081612a4083833b8b0a0cea083ce25020e30fc34e915e820f17bc30387690e6e041a205c3d301a503466c580d101e201ac058840b0bde181c3b986e30ece2f2c3b486d10e6e389424785350822161452983e787ce2efa208c5ef0c0e1da439b86d10ee61b8c712848f082114d6078880522063282247c69d20ca16bc71544118bde181c3b4865922be0fb615a888081a3362c078806b0162102c2f786070ee61b8c3b38bcb0ed21c8c386840104ee104406886250c46161445f881f103a25041698e551d7a311412e816d0ad616442c78f7916420f1c6858117027a36141f688e5086a2b12068c41104ca09dc3bc8e250c3e17bc07886070ed21cdc32c848f22be1a7445a8e2b01a20f5c0e08cc50af203246b5448f91f617bc30387690cb2) (ReplayFast.packedGroup 6 0x224486e88c89053080c2de43378b3e0cdc771482785324152412c3011049112e43c82bd109904062258100887709dc21d48059f8a415413b8d8c8ffb1fcc88787348c9f156c861451d84fa14722f6c58d0db21e4c75e45af83e22ef2047c08f04a218a22d3c64f1ae9083e82c820e8ae3150c7b5451d89d243ca050c71101410ec600b83b081130054044413784ee04da220c6410881132e2ad85ae86a7139c1a9442b89ce10aa17ac0870995059617a816482931de40a4420f8c36169a0ddc20f037509ae172857082571de41354089811204aa0cfc779033d04de02c813689db026c5e644318bc210c471744df9cfa25646d1896689bb257c6d1896c8913016402e847a8883122422040cf8bb2033c71e43ff8bda1412160c2c11cd1036e248809f175a012c22780db07fd133e08d82a687cb080c85443238c823f5c267431186e60c8a0aac1551b5a13b418843238b1a3502188c32300d6055484783111a2e136c1448dad07ca44943cc427b8f320a220aac15501aa3e1c14c906d1ad60a2403585d704f50bbe86a803a85db176c26e84df11c50846473893d11b642bc47b4155a0da084413b8c9b1ad6301c13b861f0c0601ac26d908f1a2e0f9406480f701b2042c8798fc30f32350417782ed05d21474300842902aa3902108c211064700c418b82991c110846035908f062e0bf426d889f087e1ff461687690ece1dcc368870d17961b8c40282110646209c21a89cf13861d5c4ab4827985a1dcc37183230ed21c3403584db03ca0b242c68e1f13aa256c3ab89c6864727444ac875713890846836843f113e01ac26d908f05fa0c5c3fe8c2d0ed21b443868767179620141088323104e20a421a82c90b1a15fc70f81f120563a045174829913e01ac26d8827185a1dcc37187690e1a1b440f282c90b1a15fc70f81f1205625a47db8a1e904f30b43b986e30ed21b4403582c90b1a15fc0f8902b14363d644b348058bd201ac31a858d0afe387c0f8882720560a9c402883a904f23d447988f7104b10d40f248058236239a3ffcfb712bd1ff629e8d1701e11fc629e83f88fd716642ad90948fd3158428447e5936616144d747d1a0b22f9c84747b79b9e2cc2112c2bb044a3e2c7db4799819203640124781a30e38aa3bbc277056641f48414771840e02523a8c55b0b651b3e15a86ce8e7f21a415b8aaa8e630764526470f84c616d2385c1c50a190b7e14c82de871f099c01881cf0ac23e3c1c7850883c3078462c90348def072c09246c383c20f940d640fd81fa121424389208d8335f44a341259a52049235acbc11a451ac608d8c8e879743341e5464b8c96226415c8a288d13080c6c6427b8512126c2ee85d10bb609ec278915100de0e0c7c843238bb63e84191850684c3178c13043ef87de2bd232ac9bf180226ea325c2bd056a221a319c2771ad6353c0a990c88b2701d404d85928c5331842bf460b8c1641aa28bc4d30a2d16e62dc8487090a2652305c5d91a5d119e2338bbb078e2b6a2f5cfad0b5a2efa2dcc859090621722d7c59909c23b622d6c1f1022e43922c9ce0122b11446319858f1fbe1e2a1a7c511130a14441a7457d811e083483e43cf89b606fc1e74579856a1c7431486df0db23b9a0aac18502aa36122b9cd151c0d15ae6768d028a8b1ff43bb857c8a5b14b429ac2b7057628a2296c973056a261228acaf70b1e2bd21aac4d30a2a1f9427c42fb8b9e173417d421189ce08442154353840e10aa1a7c2bd10cd0d361a78355069a2ea41a88ba4869f2eac1a78ba706a62e8a1a6c357069a2eba0d4c1a915d21214457451b8b122baa1fdc45307f618bc30a4511857e0aec44c44f184ee3e8410884f08a1b178c76744ff9f5215f2278c5db1f4210ae1c0858286cb10941b2842a898b037c0e381cd0ee112b615b8781196512962808566891f17fc271853a840b0104102443b98220b0c84144118c3613841eccbf307b20092205cc07059d0fe62cc902721f2318a1fac4df0a0d0f9e5a68d3b1a810f960da81e31fe10566642815887c70f8c2878511173d0f8e5c0850d17190f3e8478fc317b900c6321829900610f2e73b833b8afe160402e8b3084e70a6c8338dd8806309cc01843278a02081610283268617131c24481b2845708ac7b04031980e0a2c0188c5f009509ce88c8da0842f17642e788d883ef2c2424f8b1a83bb1cfc38541a9890e120c45e414184de439a094c0930d8504662f18d6e820b046c62b40a18c823c1c62a855b014104062488d6107fd03f64238483108503ee39b86a309ee3d9c2b940d18d6a2b8c24288ac817b2124242893680d7362c0358a0d1b16034405e806b0c06041c07e81c881c321c424289fe81a302f4313806b01e2034407d8a091d4a02f403580e10392034c4eb80f112b2271447481c504be1b0207dc0f100d602f40688a0912ba2f6447440d181a203840e48a090bd204a2070ce2501ba44845db40d18902182c068876901ba1cdc50487d109ee0bf41fe40d18c161da435187370c46072450484d51dca2ad427b40bd80d603c430180e1020e02f4068810101723ab450585eb01f63282080c06b01e2038405e80d11b9603ee2c3895c817b041c30183e3017a032406c8ad305fa0c5c05c860b0ed21c341f889ee81c3038403580f122222822070c06b01e2180c31280d101c2040450484ad0172))))) (q (q (q (ReplayFast.packedGroup 6 0x29d20fecc611d19048e00b812300e6126c090806b0c363e3402e837d070207f41318cdd227e09b47d18bd083fb3e341c0837d00ba01cc24d915d1bce07f4136c1c71f4605920dbc53d0a56062e27083f882470484035801709d6048c095c2771d3201bc82383cb0b3a381a093c3810612404a091c121058d031e24d80c680df126c0378e9681c307f46f340a3a2e6176405140c79cbe031c0704121802e04062758196818f048c063815e81cf190c60e40e19cca15fc10480248147186c24d83831c3e40c409386a505b9023e2c4870a802f005c080806b09d614f4836808f09c21fc405184e10b3216cc7eb8e6518c6186c095913f0241028e03584e10b321fc470f80e6811f153429f853d020213ac43c844b11da194c21688571efd005e080806b0c360c6400b8e47011e142c27090c518c607c408080e101462aba090c55b0b6606dc69b827a81c330b43b986e30ece2f2c3b486d10bd20404035856901c218d40908c4505a62efc16a816d075609042cb86db0fbe1f743374121985a1da436889ff10e2133c4e440e1820201ac4eb883f1441023e04786250bd2181c3b386c517961da4391810100d6186c00b8e47063203840c580a309da20a481b40e1820201ac30d8e470c0613ac2b3812b01c2028e15e83ec811f17a430387730dc61d9c3628bcb0ed21c8c39b810100d6186c00b8e47063209b40c5808f188a3af4169868f05aa12741d5858d04b60904317816d227e41bc1638277040613b46a788291a3641f42c081c1039a045c7558b4f0b9a2cc41b984fb024237240518ad91a160c0c17f8af91022204c3248430811f17a430387690e460b1c035861b1c8e09dc3bc82031a9e1a242dc879b1b1e2dbc83e81171d562d3c2ce808f1c6616042e6912106e6372456c8d0b13fd062e080806b0c36391c4eb827903162a5a13cc06b0c36391c13b87790406353c34485b90f36363c5b7907d022e3aac5a7859d011e38cc2c085cd22420dcc6e48ad91a162a2a136c603020201ac00b84eb0ace04ac16340e18ece1c543b4870d020203841368a96825709dc27685b90f3604ac2ce85b284db1d9c362818b8202214a070c10113aa273c412840f1c4a274200bc319020201ac275801701c21664073d11b1cca18bc13c82c681c30c64080806b09d617a430387690ede1cdc3a180e10c4a039c41c8863113e1fcc2b887790eee08240e0858d1ad639943cc40e18c1617a430387730dc61d9c3628bcb0ed21b4418c810100d615a4275826d01c21a3c75e82d30c5e16341918e6504f226c40c5896a84f31de43bb82090f3235ac73b8c471d2d062e5df8fe11e1a062a070c60b0fc9005e18c810100d61d7c63181b5002e09e441d850b020201ac2b48c2d0ed21d9c3b98bcb0dc603841698c451d7a090416a83ab02da165c36d83230f7e1f043374323a14e097c05e40e181c23c5c4ae4279820220ec136c10120b639ac2c4897c802f318c81384e10b3231e430d84930c82309c7cd85b5041630841368323002e007c13c8e3f0826123c0d9475f8202182c41d860b0fca180c2f486070ed21cdc3af87730dc61d9c5e584eb0ace3bcc75e475f820220f44be460b8202362a18cc10100d612341c1860b204e209c8b58c1706321d7c080806b0bd2181c3b38bcb0d0a1f92413c10100d61234305882700d22142429ca211e1a2422428c101058d209e413810100d617a4303876717961a1241ec9091cfa2a5a413c10100d60e0c2758603204e159c89587e592ba17a430387690e6e23a473e8a0a8bdb17ac2f68e1e89db080c73190c90856015c0388f4d0f3613b23afc75f1c661764829473f8706123404683d71a02367469f817f072a01b45fd8c6122291a1675e91911889103e4ed89d3065610cc20745b98406381a26fc567212913268518c16820304040788c8b006213ac321911b153910ee64d88d31acd050618a8140867b01c411c40fb8b1a03ea108c493219d05063228bd7197904060f68100820b1b9463d4101828230b43b486d10bc613ac0eb843b107a040408284df1ffe13243f24105985a1da482e84c912d504062758141087620f40eb80310c8630b43b486d10e6e17a42f18685067a0ae408290011ffe2d94108873f0b720c54080473f9d92374c57382fd020104162c28589020a26aa19ec493185a1dbc3a18769104e29cc15f833d0e7e354c07d884112dd10ee0eb82770876326a41ec1d7028230b43b486d10bd220f442684df233a217a26fd05709be42bc070484d8e7200c241ec88510a63b2441e48418b1a3bda413cc2d0ed21b442f48827090a3c5c735858512e1209e4b48a4f1d9208423afd0a1108208047584141828207b67ed8e8c828307b430d8643199200c488d8c8b185a41b43af82bf12ba209c0a08996904f30b464581d703da190c018911b0ebe0afc15c84eb10991d7e3b4873710be212473e88c080d30e0c85285d900d1137e4d2848510bd07b6645861b185a1da43218d2d0062120478b911b03da36ac13388551d1907b6616876903ae186c696849712ba41b439b84eb03da235c4cc882709bd07b6428814190b2096c1e38c2d0ede1aa43b485e90bc626c446e84d303b21d7c0a081ec90b3190c73688558b360b7a428c4eb1352236c6d1884d92d2209e41387769083387c69f858d1c4120fe61687690da20b248bb902a9077) (q (ReplayFast.packedGroup 6 0xd5c5bf8361171a09041d08349013a2dd404b8b59009e1e245b5804321250ffe5b481c917050b3e5c2826d170e0d5c5bf803506a22e0417482ce858b2e141cf804f05890fce0a28c711ea90b3e041808501023d3416743d581fe2daa184cb4502122da2136c09716b202745ba810901fe2da43268b6a839304ec09f8b71015a396a0d6cb4516d104060d68bc48147028c08083d500d6072413690091535028e1ff80a3096a07cc1f9902304be0c2408083d500d6251a184c0a307fe0fcc25a81f32046097c0e49009061112d608083d500d607244c3900916510ffe0e480a3042a0f54069810100d60ffc8048a5887ab186c05182150392120425a843f09e60f540918d711eb513ce0e4861b18ce43da25ac3f3096a13cc1f981010146189c13683ff07aa17d4184825f204619d470744f389e6048c7ad861b21dd13ce1f984b5896a0bbe1c1862705de16348a68581093a07c46228cab205512d61f981010146288447c8fb71c1a1a121f9c3f314160724629861d090235c429b8a0f024628221f9c0a318a60fcc30e848111d2097c6b88a0f222e329c81c43f38202275a1f7c7571e0a39f217ccead006104060e484f302020f5432182f90391083e18b8c1d1ad9040608081c88147028c0e4918f014612041078dc282930a6c2ae803081470fbc25a80a30246072403986271eb62a6c507814914b209c47b684fd039a0fca0a4cf5b0292072227ed17522ba07c412d8c490545028e0e480b1164a2a541ea806b0392028c504868514a61e2c36885ea896b0fbc4da81c91b8610fc4b5897d096a127427e895c8a6f3ab401d44fd80d634fc2ec85ec896b0fbc4da85e90392370c21f896b12fa18dc3c586d112ba17ac035443f8146034a1ffc89d14750fbe0e484811ae20df62eb87ae8393072434e801706fa4272177c5f50c4e18d43c586d1205616b459b41c985de0722107c61d1a5907260e488b5221a0df484e806b09b617b4107906486fb22d430e90ee85df22d430e84811a590bb62e982ed039e1412176c62d05da0bbc280822f07310bbe2e98507062e0a32176c5d3039e141c25a8232854b158c0184229892240ba10fce7b1d72160210ecb27043a309c52e421d906a253c10f81c1043a23341ff89bd038a2cac17682ee843b08741ff89bc843b087c0e0894f0d1e2a9415a8757038a1b7c36e8b2b0da22f2c21f8af516ca08742c38d7f05462cbc08d85c1163a0df431a421f929e1a3c55282b50d5e23341ff89bd0eae097c36f86dd0d721b445e58ee9165e14dc59382290b122cac26d821f044607c47f890a10b1a2c74707811b0549087e1ff89bd0d1e2a9435788cd129e097c3ab86df0dba2f2c36886b91dd22cbc29b8b27045216245958623056a1c3402f821f17de35fc15182fd063e050c2e383ee84531a3c55282b50d721cdc32c822915ea017c5f782fd063e13f459546af8d5e0ffe1ff8b268d9b061c8c046af929e1a3c55289bd0eae097c36f86b91dd22cbc30d8d45164d0ffe32083ff0d1e1b321ffc5b5184e190434783ff01220b2a1ffc835198e061441a8cc702ee44020fdc1fb04690e3e3218031039e0e3c2b083fe819f1584067468f909a2c9a343c4db21ea00c20cec031033a191461a428b8b72096423c406f80de318a086d1190206043414545af84ee381a125c2770495047e5f58e6e81531a5434386970cfe02a4238811f0802117c25844d1806201aa224c44909a10fee06e85af07f5103e2fd840e87cb136c1f2908e86b317d41ac82908d13073c0aa461380620b1c48a861315721a3c55b85430d1200c43fc8277180e3f140e0803d0d5e0acc83e80ad0e162aec5988d8f0c511c2e2c785850ff91abe3478ab70d12184c7b18ab903e241548b48aba8d1f1a24018868f039e301c163468f8062298c48a86131572262415d825f13c2335c516827704aa24540188a631312097c3448613157227846c781d910f62df2344c03114c6184c7b189151572278414e8abd00d6368c2a38607145a0b243b9858d0dc63edc4c4912908f2005c55b46138c2616342cc8617157a192607882c88c2700c448a8a630c26262415d825f0c2e00c45318abd00d6138416986e10ed61fc461646138062184c0358abd0c2f17ec2ac8e668c2713848248d03036a2d347ec8ecd157a00c4531853d185a1da436889e100d641247f781f1177e28b22d7c5dd186d14c645888c486670ccc2984247824201aa037c1af0b5e01bc73b90f50ac2136c123460b963a281c0ec893e8b5f16bc0378e768b5f16bc01d45bd8836147a105c1af041634dc3c28fc68b5f18ec6218fd51f8d15c62c285e318023b443ae82fd03821d2c5674555a2d6283a13cc3c504f114fe6a785db214914de2e285af0b79148e26d90f489e718741fc44e7838a23ba07dc6410926333c2da853d01f513462fe8616899f148c69d448f922e116e22c8c5487770d2c1dd43a799061bbc20683a721023932112c25f0449092e1258e068897020c67d44318afa04cc5d044138ab614da207c5550c250fe624d8d2c8487452c52d41ab8356090c35740cf8636033c28143ed9bee0e4a1c0c4d71a4d0df62c6832389b6387a18cc4e709e61a22184c923090624da181c45b00610bfe31d85650c250bd6268857e85bb190417a85b484f734fc70f90a104ae2acc0bf805a84f3178c3eb426d9ea6) (ReplayFast.packedGroup 6 0xe6c1de8062813b043c5ba4097970a000c5b48027073a025c5bf834b0009025e000836b175902060018b69080210648288b6a80fb013c0018b69000202940b988311f7a08ec33e8bb10cba2d145ba4067880610341ea8b8680cb16dc5a0850480c30004843806106ce2d34674406180062da45bf802d170a2e1c1f4835700c22dac052806716ea131c0b583b318da04f45b8817f00c9019e033806116d62dfc5c28b8706ae000c5b483e9169a2aa42028b89097a0e42033c36910ae2e2a030c0f916fe2e145c3835700062da41f4802d098e0ecc0c18061092a057c032c4bb08be11d437e8b8280c3131c5ba8b7f170a2e1c1ab800316d20fa4030889b06d22e2c6068843115e15340788ccb115901860018b69027a2dc42498ff50721000e081810918aa000a015c001210d00a61b18b808007040c0018b7f02122e1c5c2802b06922dd41b180f517022dac203839d02d600a437f8cda80531bbc641832d001e03a2003c3a70dfe1d52001c109170e2e14015834900062e240818b7502fa05b41cf84050052129c22f800716e2191c89c4007815a3b4c09d8153000e2d62001c00302fa2e14015834900c201945b880ad02fe2d1c082813280cb2e14015834900ce100423880650d05019e0338b8520422d64015834900fa1c0c1dc83a117d62e3203ecb8502122e1c3798ff917020ecc6774067970a00ac1a4869b00cb1c241e0406182d604ec0c686950cba3f245ac815301522dc2025cc81171901262af8ef10c2218ec1db840f196d0106000804a805700045d9400382062dd2000c2cf00022e2404e8b7502da2e141cf82c507721c1434c818d00562da404e8b750006020c09d813f00cd00ae5c28001171202745ba839f058a009c0a280059f0a018a001c001000a17742978005000604ec225400380060122014c72d0e0a0efa003cf851f91000e0008b8902da06340008b89170a0e7c1628ce10d350006003809d16ea0014041809716b2000c0008b7f012e2d640038005005602745ba807d1f92196c33d80b51aae06cc5b5916316e1001e09d800116fe02741628b85012e2d647e486630e121d9408f8b8c80030014015809d16ea01f45c2809f012e2df45ac804f00022e1c1af8b81008e0e74003802902122da40ae80270082018432d8665048239bc5c64029813a2dd404b8b5900022e1c003802b000a020c04280b51aae2dac5b8811d0611001e00280830276000e09f8cfb16e1000604b8b59013e2df4002802b013a2dd403e82c5170a020c014813b027e001c5b88b83008204c41cd806505420ac400080031cae2dea014c005005602745ba807d170a063434d8709010200a41748cdb1701020604e8b75000a00ac03e818d0d2a197404b806316b101f60b580b516d500a604b8b59000a17442ee8081169200a40138b7916d202bc6254007828a001a020c0050bb617442ee8085042a08640d6402b80fa2dfc20080050106027c04b809d00562df45ac8b751702107c5b5816b07e62da4020865f0cc219fc34c8471213e2dc409d8cfa80833f24679813b027e08645b88b7b055e39ca015c07d16fe025c5ac802b170a100463286f10df6197402041ad83762dea03ec07d04da2e1a03ec42d000a17442ee8081006a06b421382e900f906b604e8b75012e2d6401a8401000a0b14040841f170203d45b48145004e34145c182eb00fb3d3462f400783922da2002c007058a2e140418097013a2d645ba800516fe01f409d8145027e2da45b881c91b0604165c1845f07360414634407d812e2d645c2800516fe02745ba82c51f92198433186990e120ee403e818c800b00145c0809f000e021c5a482e906c63ed419f85bd083633b42d94005970a0e7404e8b75012e2d641368b87000e0b1466d87030e021bcc37d865d168a2da40208005065a101c0bec0f516d5010604b8b59013a2dd45a28b690106018c020813b027e117c033cd8316e101060418b4500c638641ff40079712001c5c0809716b201240278047170a0e7c1628041178e31ea020c041170a0e7c162809f16fa08f45bd82210e061c0437986fb0cba019c5c182e71fee30e41ba840d16e2117c5b582af0271019e042857b1bda2de40d78d15204a085415781ad00cd01065c6817d009e011c5c282c50482422c0244007859e2e245c2839f000e198c3848220800f2e24003804117060bc4040809f013a2df45ba8241047a2e345bd857b181e37b45a2848d16f22da481481af126506b609f8b7080832e141cf82210e021bec32e804102fb027c5be4041970a2d24120823d171a2dec04b8b591bda2de40d7817d16fe010404e8341035a2dd20becc691f92117c232813b02fa2dc21a0c08701020ba41b180250682302c2948f50800f001c167c09716b1088616283bf1709001e5c28b89073e0b14027800716d6010c0b98c7c800f001c024c09d16e9001e0278b8517120e7c1628085059e10041ae86e5178e0004003809f16fa01245c1806506ee085411082190ad22de468a8b7a809301245a6435d858a31ec5c242cf971205b40278b85073e0b1463e8187058a01243fb87fb0832131a162cb85010e2d241a4826d170e0d5c1a8835d16fe2e045c5809f012e0274174836116fa2d645ba833f171a090425a8b89059e05b428f82c5083a010c5b544b5970a09b45c3809f16fa0d445c0835d1716))) (q (q (ReplayFast.packedGroup 6 0xcc002c0210036007c8054003888e03ac1ed8005084a000c19a8ccb004231744228d6d196e176c31782830176442488340058b9a140a001c0eb1c4e140a000c0010056003c5c38b85000200145c1800316d22dfc01682e506ae0fa418286e70dd61b9438f908d0ad200441b48b8b01e210e2008c00507d9003e007809c80030004007802680032e040078b7516d60004203810f170d00065b5800517062e040008ff7001e2dd40878b8706a22e12000c00316d202940028b8305ce0e8c00086f10dea1bec29383771c9a11c45c48b7100b2320459d8ddc801f00bc0078b85000a2e0c1d2800316d20d240088b8100522dfc01682e507721c0c1b386e91fe62e1a014c02900230d240028b8305ce003c5c283a507721c0c00886f322c90046033800f800a2e0c007839b1709003e0088b59001e2e1c5c28b89030e000c5b4804300822e04023809f16fd011e0078b87170a00045c4801116b2015c6408b8d030e010c0208b81000a2e0c173804717160db40174047865e1bcc04b40418002015c6408b8d030a00145c183b300820254419823b16f61d94383826b0e5e2dfc2cb82e906c6306a021cb8700060d241ab835116fe2e043c48114801f2e24007802f802200ba020c00500022fac0c288331bb900be6fb8b588023000c0318b68801f003c5c080051706000c5b4834906d6115c0088401082e3fdc0548b6a8023003c1b78b7f000a2e0c5c2834917022e2c0088b7102fe0eec38187010de61bec3ba8c6907c6117c6584011a0da2e140018b69000200443b2804a802304f4053802d0185003e1b3841507660cfc00c8040801b249425840078ab21132002c00316d200bc5ba800500c62d62002cb85001a2e241cf8005002218aa002c00517020204003400d800a2e040038367207d00160178b75170a000c5b4800516fe00345b88051014e05a409e80470086018402e8001001d011e1ce8047005a01fa006c04300c22e140028b7f06960e740178b75071a001c02e8001169205fc04a823b0c6212fc2598401082e2dac0b5800c80872e140028b7f06960e745c483b90e061bcc0214061970a00145bf834b073a00bc5ba800316d20ebc1bd8b8900c205b40c683b9027604f437f8b71074e3aac5b540a998123d52030c0070d2600440308b8101030d9c5a64061800a2dfc34b86f31712010e0338c64805f043c0034011880200145bf80070dde320c6328b81082a02045c44005800e000c5b4838b16b200140a2809c800f001c5ac80a9008604ec0088b71005e2e240b8800316d2029c5c3877d0ce2320c7fd8b6b18da009a021c0af000e2d640178b8900222dc45c3800316d20e2c5b38b8516fe0d5c1f48043086e10e420084050c0601845b5853101f204f45ba404380062da4053871b0e3219cc641877d1ff604f402140af800e2d640178b89170e000c5b48b8108060e2c5c28b7f18ca413c171402f800e2d641c58b7f170a2e1c0018b69005e2e0404fc09f05c5010e0138b6a805f001c5ac802f00e201cc0018b69170e0e2c5bf83e9005a2e141ab8b67015e00445b880a705e202cc5bc80430efa226c33c83690dda2e2c27a830680872dfc5c38b8506ae01440018b69027a2dd40bc80f916d6010c0b780b506d2172c7018b7d17ea2e3205ac00316d204f45ba8b79170e2dfc1f48b6700022e2c2848cf909ea2bcc51e80f10236305c57140b3800e2d64017807300062da41c6801116e200045a48c850c621d6c5c580b3027a2dd46a884c1192e2fb2059c00716b200bc039838b16fe00040598b75199e430c5f68d50805f000c5b48b87000e2d641c58b7f07d200b45c2835700222dc40538001005e01d409d877d0cf21bb418384eb19ea000c0038b5907162dfc0008b6900222dc40538b85005e01d409d8b870efa00b41ab83e90cf21bb418282e100ba037a059c00316d22e1c0088b71014e05a463640af80063f1203ec01504fe353c03a4011800601f45c4847502fe004409d8fc5026900465c28b87000e2d6403e8b89075e11d41c58b7f06ae000c5b483e9005a05fc000805d012a02bc5b580a50efa19c433c86ad0dde1bb47fc8b81210a0c1400880b3223a05447a28b74816715a411d82a1040e07e45bd40af800e2d6403e8b8908ea04e405983af07162dfc0bf800100ba02545c28b87005e02bc884820719020cea057c35700062da41f4802d05c20bc41828b81013f1ba404bc70319b501f65c2800716b22e1c03e809702a22dd404f80a987162dfa04fc16d031a1a6c38483570ea9025e03e800716b22e1c24e800316d20e2c5bf8b6707d23c1c455407d800e2d645c28b87073e000c5b4813b07162dfc01683e906ae0ee438186e90df20c1c00b8438800f000c5b4800716ea018e0a28004800f001c01583ad00be2e1c0018b69170a00140a18b7102ea03e45b58063171211d45f784b680c70e7c202807c800f2e1c5c08b8506a22e040018b69170a001409d814316e203e45b58063012e001c5c4409788ea0ebc6024063800e2e2423a84c1168e12f40108d7717f9009e07c8b74801f08ec3c64005970a000c5b4802700c62e1c0028b7f06ae0fa47e48d590cbe003c06240058056018c5c38b8500062da40138b8106a20e74002406380062da401380630802043c5ba80ff16d61e0c7aa4063970a000c5b48027012e2e041b38b4d1706) (ReplayFast.packedGroup 6 0x5ee0ce802c82f3351c40c4175991600b6415829b029207843d58147005a1f3a0b8c303028905be101853f047e16020b5c277051505a630d856b068d057e2488ac9058d05762698543011d056e0da82490465051614d814482a714045ff41458c7e18642b2803082872c241218b1a827f068480c400580d6213409f8603100230640358247114605540e98004827f30a403541398e7201aa09ac1cf050904c615a876c823f1a9c5da40638b0e018a015c5f5005504060f18100823b41ac314411589063392087d0751285007600e83b08113007c04441058b46425a07fc62f05bd03e60e986f681eb02c42b740eb87a612a2074c4550061037e22c824e804f0adc01340cd86fa319a062c917018a116431e80cd053a43aa066c0cd01be03a42af80c481d3031405a8585123a186c3928916819b033429e80df818a245c14e880c819b070448b80c5019a185c48d40cd807202d40188901019a1fcc39e86e31f66309c47940cd818a061c24740c5922e247c0918039016b02d45198c27158902ee13b86410175030e13b863b017716e42ce870e816b0a8406b8617006229a44f3863b056a24645668f0d19ae06e412d87931dea361a059c2bd049902be7638a0e8157046c6128d7e8153154c0c540a783e6020204fc26303f5020663f8a21013e2964040812114a5020604f8a5902aa074c63f8a2101021f84002c2990009029614c8000813f31fc510814914aa0a6c47c89c9013b07840164081810228c204dc63f06063d0a04bc63b0ab21664702907f0b61023614e83fa81030d2403fc031058d01d626a826080af0c6c2ab8cca8097163c6a9878f1d7901267e785048073015c8808039053a012201cc0cd00ae440424982110c8200e47708d470c62174c17685072172012a01cc0572202124c10886411a8e18c41bc82ed190a00e42db406383e6089202bc4930c8237c40d18191059500d62f88e0e801b018c01a800d1c26190421f848d011a01fc84c838306fe015c012807517ce0fd203ac63b0c8601ac1a7909906e61904051839900ea02142d781f1164a3574594407f806a123401b839880c700d406e8d74806b00347098641091a0234321863b05fa00d41e8831f061e0c8418a8f4d0992015c03184e322e201ac12a8573012609646e0853d15362ca459284f7128e26d48b3873c80c712347098641011a00d4190830f001a0f4418f83150992190c31d856700c605ec1bd85a50b6645c473b824a80c700d4709848d0c820c84006843f0c86018c6ad8bd280af007c4364035946e015c01a4063891a02341bd808119dd015e006836d064e391201ace130c82028c006843f091a0234321863b166600d41ca838300fe3b7469c8c4f00ae03c41a78f890eba1cec0318e4480ff1234046807f010312bc1c1837f221244ba03fc43f156628dc03a8e4b06f633ba033c27704a9018e7c48c4f01460bf40e08063129a26ec38b8aa080c72cfc59440618e2e251a02bce130c76313c32080a305fa003421f864300d60d3c7c486550eba2c9459489470e76410201cc5010aa60e6401c859280970e54730809b1f4d011e1068f471c750036709864100c6015c246808d1c9601b4352804700ce01cc038806119fa00346638233025e18746b882770096073c4ef8c810b6644b42b340678126018c32185ae80c7015c2468641011a392c0388061025e011c352806d03fe08b4117805b004a16cc0ad912d0519018668485dd20763ac202bc37b008e017402b8185198d015e02b837f008e11d402e806103620aa2030c239046601c40ff802480af011c1bf847500ba00540c28e130c8644c2023c48d0912011c2468ca308f611dc2ee853919e2015c1318e0680af123423d847707ba122472580711dba012a023c48d1dba0dec1bf8047025a331c02581cd0679012e01282af038e08ca023c48d04ee0dfc76e82b303fe099401240438aaa281a016c1d9000100a61e18d3e803727bc0168fbf003600a414d804183c20002019c2a504e500b60148149003700a430b8aed00822bac00d8997006600b2020c01b132e073c01490f10b9a157c7334033805227bc62c8fbf053a0002014c02915d6048c578402995e2006c3448996804f135c2c78010803700bc53a802715d6006c0908af08037009c5758923005e29d40a4829b00622bb417f8543003600a44f74027805e29d432180330abe27bc0a48fbf208a009a002c0050ded00ce019802f05f229d2019c92315e227bc0178a7515da151c88b876f0e86354c3438aee805f27bc15d82d1005e2bc403585ef1246097c019858915d6136c87a8aad0aa23c62019c92304be00bc57885e10576028c5f4402f805e248c4f785f500561634778402f9246097c15d80a315d6178c2c48be8805b248c285802d15e227bc03580171b4618cc51d402d94ea18ec01682bd056a22ac7898a3a805b18ec5768a7513de17dc2f180a3005e2fa43c3857904b6163c0168a3a805f27bc53a84eb220635dc246849b09da2b8445586b1147500b67318aee80570aec12f8e0e8053248c2e685fb1f7e43d428d85651696028c013871714e9009e14d8000803717ec31d8565208900462c381f304e236c2001c0030fd243541b1831d06d6176c713906d015634a2001d06d00220c340018be6802341b400180331a41000e18b8002801f0a6400240038006)) (q (ReplayFast.packedGroup 6 0x24334415b80123de20a6c0090cd9051e0048830828b002433741378012199a099c0390acd04361ec84d903a903a662c815a81bf150c1aa40b783ae0e22055c5f903ba304a046c459088618f4875810d0cd60c2c06f407b811a037432b40798ab6060a03bc015001d01be31d8f0280d3153c2a0893a80ab0764029c29d0081014614c8040809f0a6c0a48040809b2c844a081d91411011e15d815c805b0afc0ae400b80de0872004c0510f460144026804f0f161da436f80ab005a011c5e1842d1d7a31142c6849d0012014c89487a11932061c26380510f5500260278769005a2f0c36380ab0ad2002c004807b00ee01e42cb87530cfe1a7c0ed8ce7051d014e016804f0ed23b6c3d64051805a011c027876900a217bc30385510a9a2f0c0559117028e1384026878b0dbe3af47db858d1a3615fc3dc87c3036a1fac42280571d1d0146016804f0ed2445c0a380ab02f61fac3e7404d809e1da4016804d185a14f402a805100a6011c01685e91c3a163402786df195e096c72487ce80ab01440298047005a17a470e804f0ed21b1c0558569001601ec03c8fe1204605d4616404d8102013c3c587cd188a127475e858d0ed200b46168069009a01543f1404d8a7a02ac26d8d411fe2012475a8eb3009901a6016801700721f8a026c04f0ed200b45e1842d009a3e4c3ed8ef90fb2400c04040558a9a1e92027c05500d245c407480b70d72011c027805303821f0415d822304be1eaa074c0550156124486740b780d201548b880ab00d2080c13b907d00aa071c0748fc5016e126423c8d7704b20b6a05bc06900aa071c13b8133004203940168689016d04ce0748fc50156080c13b907d01ca353c02691830266096416d8e1681d309dc055804d01c60c6406540698da200b40348689026e05e2034c0e90da205e435c8047009e01a43da8de30f4903a635c8047005a013c0298155038201a43da8fab0f4901a63688068816f00b402681231a96207a02ac02d01d2015409b8689100501a60c6804680ab03a4391805100aa342c0a680b700d2205409bc123005901a6055804d070601a40e381cd1c263ac412b8d3f02fe05f462d8cff026e05a439f8ab304f612e46308145188e16020b4c0ab1a7e0e0c03c805500a6352425584bf098205a45fb8c4717362db45cb8b9921222dda05bc05500a21c8c685802d016e048c40a40b781560134034838302fa06448508201016e177475880d9051102de1c1848d04ae40745ab80b7051106462ec85db16ae0a220bec423015505360748689005903a639180ab00a201540a684db01d207040be8d0b03221ef419190a104a6003468e419180aa01443918d0b03821b4435c8047009e014c15d822304be06420bec6b9008e013c02987bb0576088c12f87a6829b1ae4023804f029a05f43dd8de30f4d05f60a687230da21ae4023805100aa013c685817d1bc60646023805100a61ea40068d7f0f4905f602a80510e46342c368804700a61ef46bf800d0f69053639186d1008e014402a80531006342c40a800d1afe1f8a055c02d008e0b440354047805a011c0be80ab01e2053475d87d4815702ac016812102fa011c055802d185a14f40c18147222e1eb20c1c6432236062a0bec17d008e00b488b81471e520c5c0bd417d80721eaa0bdc02d0bd200b430391170a7a03c40c58146829b02ac090802c808f02ac02387690da200b409087d5029a207c61387e282f31f540a687e2808f05e4016815503a6072c3448031009e014c3218ddb0ac237bc29180f1008e2d7a0bcc769005a1a2436886b902f200e40404179805a00c40aa81c102f205343d94179809e014c15b822304b6190c33b414d80a2014c15540ab8fda19040558795092a00b46bb806a81d3055401640ab81561fbc01c87ec815704ec00b802d830605e40288055032205ec409848501d2006c016868d0d161b243908d6908d611b47418809093a16fc2e385fd087a05f2016c17b03060644074801b1026121401687ed02f2014402a805308a605340408d7f01563ddc36983c30b7e171c40486c91f3a17f424e817d884a36e43e7414d82f205ec0c8802d0fda014402782bd0306204c242814c81d3204c242802d0fda0af40bc805100aa013c1f08d0b01d21ca4348814d987605320bdc1790c7a05f40bd8bd4832305f43cb817902f61c920c1c17902fa05ec2468d7082f320ac0bc864103061ca436c8191184e1f9a0c1c17d0f3e121402880551a1611ac2368807093a0f340de880e82fb05f402a805103421adc39081ad103206740be81ad1032068435b872100aa01446858807185e060a0d6c17d0306068435b8745007220bc6bd916b106d06860be81a10f96060c01687f5009e00e44178de30f6106860d0861f1a8a060a0d0c17d0fce064436a86d70e961c9c0d08819016220bc6bd8423106d06860c1817d005a014402a8d0b02be201a0cecd69101d064601687f5031b01440298d7e830720ac0bec02d18860b1a0bacbf90a1e07a42904145809e01540298b5d01260edc1d98213028e2d840ef8b5a81d3014402a80530fda204c040801b1d6e35fa016c02d02ea03a40a2417b9d16144a0bac02d02ea00e4417417582ea20dc0168d7b0e9e1d3436c817b02fa1f9c403861f0b7505ee0bd879f00a2014c15c82a682fb00b4322805100aa1c9c68590731031) (ReplayFast.packedGroup 6 0xaf414c8a92814b011c0198135116d011e30b804702e222e415e8a8e808f05c4052804f0066189c0a4888f116e011c2a1885d10de012c06188ba829305c4052804f00660af40e48a8d0a86275402580c31521029648382bd108d013e7cc80a5057223dc50f816914a2013c0a48731138d05a605282b90066005c52540a59f3200cc44788b7014a04d600b88bc814b211c027814910de015e0ec88b88067015c7cc80a50d12073c09a82b9111e00cc45e4135943e00cc52840a5814a217415c8968814b0adc15f887e80af015c09a885d032222ec15d8687111d015e09a8191057e0af44d5897b0062256c0e489ad02aa3174052816900ae375c422899505fa456c4ce40a591b6076405241c9857e0af44bd8603029207540b44135832209dc34481cf026a0f9445d8b1f057a0a6c5484191839206440ed82bd01360e3c54941db8322076a0e4c191039205a40ea81db813622f20eac2bf057a26b446d897b009e07644ad41c983920afc15e89ad029225ea0e4c85d117a0aec0a4888e832315a40c5c27702aa1a240e981cb0862003c035416993520afc45c414d84b6069a0a2c4e9003e08240c890a11da502ee00b804500d6186c7238a94808b01ac05d8045028a096c29e85b300d6005c05d8045028a096c29e8599199e2c820a2c145057a17bc1698e111c1e163429e80170392062c24e86e10ed62f0c21684210dba2f2c00b90950d0a2b520a2c017118e13843f887eb117d011605d801700d617bc30382c91c661da43b387730b1a1b14371804505a630fc47882bd1fde231a022c6d1008a212c12f8861118e318c0f890c5177e220a022c241075615a4803816d0b2e1b6c3978145029a011414740bb82d202ec12d864103aa3bd416440bb82d2005c03585ef03aa181c3b986e305a630fc05d88f083ab005c29e8547109642542c682bd0a7a17bc707825b199d05a600b81d5002e17bc30387730dc61d9c362876f0e860b242ca8e33103a22fc15e900705a606240b4867f12820764775828f0b8a09d4726851883ab151c4a041c9918e2c8415e853d10ae10b432941bd84ee0acc133823520fa00347fe90d2837709dc159907d1ad608dc0068ffc836b187c7238946834306d482440e991462c92050c4570141035e06e83fc816b035c05a829d011902d605a861701ad02d605a8ac6818b178c2c48716816b00c40ee80b50f163d0205ac6a301d206f40e480d7013602d426981a10c4a172406285430376163c2ba8fdf03e2092a0ddc8a7057a29b20d0c0d7013602d42f181bd0342142c38e858503b503a606b81bb01d212743e389e481d3035c0e481dd0b1e142c062809b016a150c26980e903aa18942f887470a220b5c63341dd81ae142c0de81db818a01544f441d5818a06ec0de89e909ae07240d080d7013602d42a18570837b031430d850b01ae18ec0de81d917aa27920e4c0d7013607240d0850b01ae02d4062804700aa255a0e4c0310a16035c0628055139d06f602980d6834306ec01881a1058d06ee062850b00aa035a0d6c4d304e217c40ec85431e1a0d6436386cb21d21d0c20485188343120406b8df10c7a279206bc0d709a206b40d080d683671dc408e40e184c603820d6c031035a00e453341ad81ae0314344803900ca14f461687730dc606b2032c6890062062c03241ad9f6e262a06bcacb184e035a0d3c6411de9035e06b80391595068609180b4832309f42ef418d886a006a021c043142d060e242871c80c301842f28553007238e400d40618aa600e40c180611c72028a0c1ce291652161c4da4061807201842a98e29007226d208fc039128d043e12f811f1f6d0196032862f0072026c2f48155030606340c886090ee61b8c7db85e90c121dbc35481c1021e07bc0cec95d03b226c20c8c15503a6072c836842d03222b044938e531f6d064635080cb23090636032862f007203140c68433086a24b46ad801a831b026c01d8839030600e432988e8830700e44848039013601ac66584db05fa060c4e78a6b222e368c3b48a190e1a00346cd8a6500263dec0f2418382aa070401c8551185a1dbc354817f952e1d844eb410f8a8e15444c7406580ca043a0bec25f0069019626d8064821f00e404d806b153600e408783e10146179404d803b00d60d3c10e817d12a23654470417d813605f44b089bf13261524025417d84be2fa404d80390b0e2ca2087c06b0136043c00989f30a2a24a4015899a813705f42af809a82fb05f407a8c75197d05f62af863b0b6d05ce85e85b481eb03d41c782c6801305cc004417b824205ec583412182421614585861b1c8e2c02090c17d0f162c040908c6b02fd05f6090817d00d608744fd8c45093a2c040c187c71165060e4fd8b011a8e2bf42f18451184e29120bec9fb02fa04842f1861b160235146a388b3002e2bf4228821d018629120bfc121150a351435f88b30cb22b720bec17d134205ec583858902422a1449889fb038a3edc01586df044a16340f8817f0a9e2524309417f8e6e26840bd8b07038a162482084f905ea2c2a0bec21d02f62c1c4d0817d161a394a0bec93102423edc542412182e208740bd8121160d05ee01c8b008027006c0bd801314f905ee0bd8a79120601544e8417b8c2e29f400d8013807229dc3208247002e12546bb40098012004a0bcc00918e505d600481a682d3)))) (q (q (ReplayFast.packedGroup 6 0xd4836868909a205540e984f1016a10d4301803b01520194252852518de001a024cc2d0ece2f2c3b786a90ed21c3401a868902aa41b4268861b03a6072c14081c109b600c405a804f000e00bc009843503ca0bf42818049015200e40bf40498c062424099810d1a662412017c03509a241b461687671796013c00387730dc61da4391870d0d12180c05a8049007600e405e818d11ba00bc42488e9078e36ec803813d1d7a0c44236404f82aa43446af4049985a1dcc37180350d1205542688603038200ec054803900ca129429280071f6e30b43b386c51796067464e825d12ba01066228ebd182a0eac24f84a3051e09d40a34035824600a2019cf210efd00a60198031005201fc035877904ee05ac8b880e50b7202ec0e3835301961ad45044029806a00c4301806b036e30b43b986e3008200a405d40418ffe23aa01ac0310066276405d835b152900ce018806b0c36180c05a81b7006600d46a28a94806b00c405a806b0c0606dc01a80410bde181c3b986e3006600a40354041808200c430180b500d606dc01980d5006a41340c388168083010415d80310c0602d403581b70066035401a85ef0c0e1d9c5e588a50f8a35ac75e90cd040a16344d784950332397c3db80c6808300c430180b500d606dc019816b00fd00d6019806b13e223ac61684350ee61b8c5e78fb7006a16344af82b508f2272a01ac7d3027634d45e782d505a605b41d5824102f100ce0358569017621cc3e989d913e223ac24382bd185a10d46ff87730dc600cc0c48d35179e0b4c7db83ab0482162c09b4033817617a443980b313b100a630d8d45064a250200ec49d0052001a00bc0070c5e136c0248d1720b23f8c1c18323214206bc758802504ae34fc044812f00b6065427f400f82020682005c1611d4e08d2003c00b019a001a005c00f0016001c035803321ee280401a8a4b002e2c5c6d18938802f002c019800f00d6007410a800721ee00d400b8c2d0a7a280452582711eba318c2cc8d0309c207c45a882a3026a3f6201ac00f0066001c005806b21ee07d4587401d8016003c035861b000e00d46a28033003a2c3a01ac0330016003c035800721ee269a00bc7730dc6003c00b40338246002a007c00f000e00ec013c643041d0076344800a8023099c29c8203227a0b0c0ab82770581003e0cb80068017206c003800b14a2003c58d90f7007200ec05880cf0a6e2c7c87a89ad15d2028c10e858703e6163c07385350bca0e02007c00b14a2001c24d8a07001e2a4c00889ad00e6007436781171fc9007600380110d9a26b2008c00b14a2003c5498a07002242bc5df8b1f03e2318c10e86ab127d004636886df1f6e24fa007c00b14a2281c003849b0c863fa458f84d5231e26b415b8027002208742c68ef70061002e003800f163600741fb89ad08c22a4c13b893f140e3a64355800a803b001c1fb8820801f43dc058882080130c0405a400780120a74004800717e20024003829f0012003c4ea890700aa2a3a007c009000e00cc74d894904b616340078eff1405003e01980348013003c58a800f009e2c6c45e80070066124c3ac8ae900121e2c24984570142433c783821d1e9e2c7a004cb650b0a433c58f4007816a003c003893f009e2c6c2a78031152622f4019800915d203740208f35003a08a44d682fd1f6e3c146e9404180122ba449f80c5135a007606e881b1862270400e80e51a962c52004c93f0a9e121c08c8b1f0c36391c58a4007816a013c14e8009085a01042178057000e2bec2218b0e80af24ac2218936800f0a740038db30242014c0ec89f480830a7403d804080130a7403d80090083001c49089ed00aa2b92004c29d00f602d40198079001203f431d800700d2046449e918b126d002614e800910de001c02b8040801302d403c829d006200cc243808d012e002431d8d9714fe02ac0038a8e801317d4243854f06023c8c80386df0dc21cdc38686c918260fc41f580bf0182170c2e383c909f60a4c14a81c30011025e24380b500f2153c0198119140a186c39289fe811b061c046845b13fd023603c8033090e02d42a7829d023236d405a8301053a023422c8af9162602ac04b8b10811b00c45ce8d8f175901e614e804f011a2c3a027c00f013600e458a40478ac2360487a8ead062e3f8c26d84cd217a330a00bc9391496269c3ab8a8c801f011c00b804f001e280452580bb1b4600c4321807910822c5a007c15503a641b40a080f9001e030a027c017009e011c2f088f711b6239c49c8271007202f46c8893d09b643d40524141814a1342061c52300d5013e0278689008e00cc00b8a01149624e405d8da300622c5c03c858d026a40ac0f880c32092058c0a080d0826b09c42f486d30db21dac36487931a62181c622842d183e14f424e842115f501e65008da3162e01e432440c383e216342b690491631013e3448017161d011e00b8047184e2c3a023c18b009e00c402380a5806200e403280a90a7a24dc4ff815503821a2401980a51516097c4d240a5985a1dcc3718c9d05a63f42027c523026a011e05d8a00806700cc02780a5057a030c5468047026b0a644024047818600cc49c8b19014a0af45468a01008e2c6c078804b162e00c415f864f134d030e05282bd057e011c0278017135a2a4c01880c3180e3174000864f0c15030e00b8047014a) (q (ReplayFast.packedGroup 6 0x36032813b01460c7c292802707a2358c311800d21fe2afc0b883731e39019609d800d00aa028c3ac80b50276189c0b580e70a9e032c1779193004e1cd406e85a680bb00c40738121022603d415e80d11f6e1b7c5b281070035014e1b8834d01690106029802700ca2b4402a8041184e00a40068759016a05e40dd814f0a9e070409d80991da1014e0328041005210ac036816f07ee014c0a2805d00e20e2c012808d015a01f2036c2690751019602080290ef209dc0dd907d039e0154032823500da024c013879b012a096433580790b65024e0208065046a01b413b907d056600340dd81cf07ee2d3c7558117184e1de40038c63043e047463085cd0b020dcc2d9856706ca05840a0846f0e4e1e4450a4065805206ec11880528083080c020822b1c8901066138029012602d41018027055e09440f880651b32003409d8007059a03d40b38055013e13542c285e30242044c07380cb057a060c2a785f517d236bc363878b0a1a208c0ba82410081024e03282af1b32309c10182ad03e2024a04fc5f122d101e629e855b00f205c2049c1d1001a04ec014802700aa024c29e85b30b1a36bc04cc121057a044a049c00d004e187c03c81710ab616dc2d9862f0b1a167c3a486391d2a0bf40b085e71bfa0e4203cc70b0b1e17c40e08e9503e206ea032c02902ee32fc0328029058d0196014806502ee09dc1668fbb02a2027a032c06502ee00a40d28099046a0abc1568fba80cb19040328df0805300c413386430052009c03c809302ee347a049cdab03f901e601480271fd236ac13386430b6a021c07f4029871e015432182670b6e14f432781710b6a16347ef874100520edc03c910102e217c4057851680f300a404882670c8616d4049838f00aa16dc29e858d05b2102c0e0878103e206f409440298c9e099c32185b50ad21692013c029004e057c0784027804e001c6a380f080171d8c5f4876d1926096c0c380730015009e0788079004e00e40a44027805203f403c80cd057603e424185e50e3a1b7c7db802680f301e461380c680f301e4122810082f709c42fa82b50e3a1d8c64886c71926128c250829103562efa03cc11b18ae391a002c00500f10156002805482f300140da4043800a010a030c00500c1047e002811e815f00140574171800a08720b6c00509cd05ae0028a5882d300143254163800a0d3a0b0c0051f5d055e00281a882ab001428a4149800a3e220a3c0050a59050e0028534828300140cd413d800a3cda09dc0051e6904e6002879c826f00143e44135800a27f2099c005148d04960028b04824700145144121800a2a6a08cc005109d044e00288c4821b00144334101800a233a07ec005154d03e60028af681e3001459440eb800a2772074c00513e5039e002894681cb00144cd40d1800a26d2067c0051309033600289be8197001450740c7800a297a061c00512e5030600289cc817f001452140bd800a258205dc005113102ce00288868163001447f40ab800a268a052c0051269027600288e0812f0014488406b800a23ba028c00510e901360028928808b00144574029800a21345944027800a2542008c3d1000d00160028689000a00a41228011004e01140918b210102368c504400580d601440088029000a186c0228123012e272c02687730dc61d5c1fc89d8812f01440148027000a186c09180971a8a2c8204bc06b00a2004401480450246445c6d187730dc63edc0cb8a2280d701440088027008a048c26e89b680a302740024011800a02740088029000a04ac2308028802300a4002801102d5013601380450246445c5084049804203e4011402f801a2012014c0ab024600a4013804d1412014405d402984220012013c0a5024600a400286030eb2009c01780e91a621da439180490d66340a024c0a306e60e0c0038ad508cd00be052812300521fac0024027800a132c017400580d60014344802f004e025a002c02f0eb2048c05880b3000a02f405f802f0e72063a002c0bd000a02cc05880bf01e2048c735804901a102fe051812301e2244c73540bd800a02cc09180eb0a950126220802e800b0014078812300d6044c3028767179602f40eb8ad5009102f60918139005102ce07881ed00d502c60cb806a815700bc3448046814b3ab401740a1a02a001a04bc047005d0116091802f012e0284485894111d62cf402240a1812e01ac04ec4db21ea00ba04bc02f00ee025c0aa81d3039641b40924097805e048c39c8940811b125c6e79148811313141418fa30b5644fa034c477000d015e73a800680ab015c02a8aa1006225340348299142601e419c8b250062111c14c86450346060463b4069942601a40fb800700aa2a8402b8a5b18522bcc2348197119501e604e821c80af2c9402a8d5515410156592805511960b44613805714b50156592813b00d20b4402a8c2714b501a630e8e471649019625e84c31e0d016e6a3800680af12548678aa1048a2cb44a689bb04be11cc509405580aa17d45094055800e232c242815f15e60f1c08d8055093a0a5a02ac2a1000e232c2428143088a3c1a029c24b0469013e4e9804f00a6185c0bd4053920a07642858053009f2a24035861b1c8e2a02024cc45141100d62468006805f00d40248107005d012626880350a7a0192017c02f009200c405a85e9002610d430287690e1a) (ReplayFast.packedGroup 6 0x15e47d681c7039a006200fc021002500262f2801300b6028c00e8027003e0bf4004802b00822d0c0b4402b80b604845f4825b006a0e441b98df31e3a16343a88170803f009c2f2801300b6028c00e80210e3a01d460086c70dbe007a010c0410125007e07381e703d632bc07585f51fc1004e01580210072313c02a8c270c82124c0098037003a001c6bb8d4500fa00b4241801f009900b6013803900aa124c78b87630eba1b7c3a286bd005a02c4657814d1e3500b60e28de31df601d2003cc27007201540068f170ec61e2c649800d0e2e02c408c806b1b6e001a015c021002600dc05e802f0072015426a8c270186027409b80e5189e00742fa82710056003408681312086412c6488bdf0312114412e8591078a056a015cd4500962cd403e402181a2039c00980210146007438b85e5189e03a4015806102a900860518013003a00b4072803b0042313a01dc04d003a1c5a016c0a3002600dc00e85e50e3a1d8c36f8721005a409c1b980f9022a0344073813d0eae003c040402d81a205c4051801d006e008402a815d01cd008687b852300b9004e009805500720482009c0970026033c01b801d038a0084091803b004e135401681f300be018c00680b502ba011c6d7800902e218bc4204063806e00ec013802d00be033c010812303e6025c0e28013003a126c023804b8906016c0514047804e357403a83731ee100ee0108013003a186c01d8d45024100ee09180cf012e00dc00680bb007605740b8403ba04e0dcc07c811b00d100de0b1803f028d00b626a80cf012e0714009801d0042048c0f982270d761adc39987451cfa2cfc2bb8f1b02e20bf400483730b1a426477b4021984e048200fc0e5017e004c0e280c500c6028c8678026800f09c42568fd308a2045c0038026803b007c02a8585004e011c30d801d09362f9403980e11bd603540b2401d806e006c01d8037005a007c02a8585004e188c3128009003a02e460c81130bea012c3948793188a127405083c7023601c4010401d804e032c311862500961c4c3c981e507d60074622404b84e206e436c8c152056444c0574047806e011a01dc01f00aa1614013861b1c8e007c02a858900760342016c01f00aa16140138211005a011e00f80550b120342016c01f00aa1614013861b005a391c01dc041010100b600f80550b0a009c01b802d0226186c24d8be500e6038440581271bd602240b2402d805a007c02a81250b0a009c310872b01f2010c8138171035a039a01bc01f00aa1614017c211004d00b600f80550b0a009c30d802d1c8e010426581710be20204010c171003e01542698585004e039c01080ca805b007c02a8585004e132c0b885f109a6162400780c3017a0274010c2710c4218940ec8f0d06b21b1c24e84630141007e01c802f003e008401880f5001e00b40548171015a048406880cb04be01e4040402f803e000c01d401f803e00b60138587007203d40684021862e011c2b08df4803f00e4291845d1832007c29180390062019c054817107ce00840578b8e8043148c01c80ff0249007e291807e8033045c00c80fd0132009200ac0350729003e01f82770ef2187c00f800f0bfe3c9c025859909961384631803117e64154104820708221e6401b8289011620b40b9400f803e0084343802d003e0084613800f0382011c0b8811f002a048408780ca801f136c007827721ae35ac603908f019203dc08585450852061480f8d84805b309c0684021803e00bc010805502e20034016811902ba0432016cc2701a201540b8800d005a039a010c29902c5007e613802704ee1de4006861f1c4a034c0b180211e4e012c02a8c4f0292135400f8d6b00ce02343cc84e5037e07c4693858d1c4614f4600800900350236069801f00ce35ac30f877904ee008479385ff0672104c2728798803f187c3bc82770042012c79385ff219a007c0468c4a803f09dc608801f0afa407a025cf271dc213645f98be68043034c0b18e2502e20374001816302e2037408f801502c60374013858f0096008206ec027001a313c0a48d9281a709dc30f8031008e34b401a84ef18220b0c866901e80eb01d401340cd810e2eb2063c64318ed007e00f827d036206bc83e901e816b0034130409f8b7e350a034c5e500d1024e09082b5010101a62418be0807f309c23083f701a60fdc87b812a8033027c06680fc802f024c034401582e214ac05a811e801f003c00c8015218e00fc3e8400f802e158400780311b1d008604d8163017a05f4075400f84ee008482c8cad001d00862cd80f11a81003e26d800f20b2008406380ef01ba06ca077c08d056606bc1038025012a03340c280fa818f023482c908f0a3a0f3c7e18207012a037406380fa8043416401040ad8136047a010c0ad0042007c898879901dd005e01a80171be1001e01a80f9000d02d62a480b48203153c05a40ff865602d2003c47b000d03f623e800681f711fc00340f98706001a078c385000d03760968006819b0e1c00340c7895e001a056c12f000d027e1ee800681330f7c00340938916001a046c3d7000d01f630e800680f30ad466b40038ac2000a007c00f0d8500ee04d803a80e345f42364065828607cc153400d801a01940388ac3058d01c6613800c80db009c05a81710072190426f8055196e16342d490fd01f61d02032c1571a8e))) (q (q (ReplayFast.packedGroup 5 0x12003c0010eb2036c00084970c82113c8a0813f0eb20844388800b000e000c16e9159012a16840b885f100d9002e01f8003058d001e00580070002005c62880d0802f001c08880008017001c01f805500060004712801702e2002c027813307de029200bc001000e038c10a83131b8a126419489c11d32433400b85cf0baa176410b8e410a763ccc66c40178382015410a800118a200fc24c80031a56386c6688dd11cee138c17e838b1a32160c08b8027167e1cd4649806502d5002e000875901fd001e001800b02c6003402a85e30002389400b8149000e033c0558be90be6096c3c381a701a1001e00580170292009c02a84d50006058c0008759001a178c00c80e7000e025a00cc101011d005e001816300021d6400680551c4a006c00c801702e203fc73e80a4802f01542c485e300023894813801706e603e409e8f17013e2f8a00dc7330006058c00680550bc62b5c00cc0010eb2389405580ff02e2034400bc6410002125c0018e250b32409c27081051f36456407c8c75184233ac71f401385fa035a007c0010022125c2f1805701fa127407c8c910b0a009a005c00300130104163400581f2004400b400398520006009800b0002039c0048031005241b4142819300aa09bc001877b000a003c21d4005803a05c4002854301d204d405e816d04f1003e2ad83328003004c0048031005241b402480010396074c80540018026002c004802901a2317400080af000600243218c5d00620cdc677855b001e00a48368049032e067c0a5820b18c6009c05b80a717262dcc5ca8b9108ca03ec1b38216801f0024018802920da01243218c5d0006028c06580d10d8201dc0028be70ab60cdc627819f041605ac63182711b22009a001c0090062000c0048031088e00a40078dbd0032359c64d843b06621a0407680f3018d00660048029001e36f403b8023003217742eb85d11895006600480310052065c321828702b203642238019012206041b18329067205c42f880090052008c0e08055003a006c1e5858d01be039a00dc009016e0e4a00cc00900520a1c0078103018d004e14c800880172134004c013008203d462780090246002c00681690166007438e878b0dbe03048038c4504360202005c0130012010412280808013004c02080f50012002c0b48c4f003a015410a8019003603a42288044803700341e3801b01d601443b6821b15bd006e006827108a217d405d813917be13540bd401981961144089400b802603d462782450242028c00e849b056a002a004c01301ea015402d801b0bca004c02d80a3003a002400f8763192604845f4825b20de15a401a804301f2) (ReplayFast.packedGroup 3 0x30dc3bc829d050a00c40048e07035e1e6482a80070bf6183400280cd00050026042866a800f09dc5a08284800b000430685b5000218342fd85fd099e169476f82fa800716942da40018002041c00180090016001c001805502c603442c480011c4a1dec0038005027a002c00680550bc63242002c003001600340008759092e0154712807d0022001402081630ef245c403381c1004643340198f21004a17343008e77028a16bc013879b04b23b4429e8dc0800b01542f1800b001a000c0b48007000a009c2c2875d0e7613540008759092e3894073877b0032040400784f700b2004c06840058002001c0018e25187a)) (q (ReplayFast.packedGroup 2 0x1e6218000800b000414e8001000611240008277050a3f1401e80030062019c3bc80050bf60d14043866a800b187c179834321b60ed404886510a65000e00080030c1e04247e240038002026c0008277053a0a1461b807b00621de430f80091c0e06bc6238799000618540a982f70c5e0e5a001c00104ee) (ReplayFast.packedGroup 1 0x20a74000806f00620b1c00080310ef209dc0018005000e0a741428fc51bee19ac03d80c90212020c69c80531b0a407c83b8df90029))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25026 : (runProg 6 (evenMask 217) (s25026,get4 s25026 0) p25026).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h8 h28 h31 h48 h63 h64 h68 h76 h84 h90 h91 h94 h95 h102 h104 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s25026 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4564 u48 48),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1056,(R Z5482 u91 91),Z1056,Z1056⟩,Z2189,(R (R Z3069 u91 91) u127 127)⟩,⟨⟨(R u71 Z318 71),(R Z4972 u48 48),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u90 Z1316 90),(R Z5618 u48 48),(R u90 Z1316 90),(R u90 Z1316 90)⟩,Z2348,Z3427⟩,⟨⟨(R u76 Z582 76),(R Z5115 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1726,(R Z5797 u48 48),Z1726,Z1726⟩,Z2602,Z3690⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z5242,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u102 Z1903 102),(R Z7590 u28 28),(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R Z2769 u118 118),Z3877⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4652 u48 48),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1088,(R Z5514 u48 48),Z1088,Z1088⟩,Z2236,(R u62 Z3188 62)⟩,⟨⟨(R u71 Z368 71),(R Z4995 u48 48),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1447,Z5641,Z1447,Z1447⟩,(R u63 Z2415 63),Z3503⟩,⟨⟨Z626,(R Z5149 u84 84),Z626,Z626⟩,⟨(R u102 Z1756 102),(R Z5838 u48 48),(R u102 Z1756 102),(R u102 Z1756 102)⟩,Z2644,Z3733⟩,⟨⟨(R u76 Z802 76),Z5280,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u7 Z1987 7),(R Z7798 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u120 Z2858 120),(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4909 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1139 7),Z5547,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2273,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨Z458,(R Z5037 u48 48),Z458,Z458⟩,⟨(R u95 Z1581 95),Z5681,(R u95 Z1581 95),(R u95 Z1581 95)⟩,Z2490,Z3534⟩,⟨⟨Z656,(R (R Z5172 u48 48) u84 84),Z656,Z656⟩,⟨(R Z1814 u67 67),(R Z6256 u28 28),(R Z1814 u67 67),(R Z1814 u67 67)⟩,Z2669,Z3786⟩,⟨⟨Z864,(R Z5418 u91 91),Z864,Z864⟩,(R (R (R (R Z2056 u8 8) u38 38) u48 48) u56 56),(R u57 Z2941 57),(R Z4227 u48 48)⟩⟩,⟨⟨⟨(R Z268 u8 8),Z4931,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R (R Z1205 u8 8) u56 56),Z5588,(R (R Z1205 u8 8) u56 56),(R (R Z1205 u8 8) u56 56)⟩,Z2297,Z3376⟩,⟨⟨Z484,(R Z5071 u84 84),Z484,Z484⟩,⟨Z1659,(R Z5761 u48 48),Z1659,Z1659⟩,(R u121 Z2544 121),Z3616⟩,⟨⟨(R Z702 u94 94),(R Z5220 u91 91),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1847,Z7016,Z1847,Z1847⟩,(R u120 Z2704 120),Z3837⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R Z5445 u91 91),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,Z2136,(R u62 (R u57 Z2966 57) 62),(R Z4396 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4595 u48 48),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1067,(R (R Z5488 u48 48) u91 91),Z1067,Z1067⟩,Z2200,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u71 Z324 71),Z4979,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5623,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,(R u126 Z2377 126),Z3445⟩,⟨⟨(R u76 (R u68 Z587 68) 76),(R (R Z5120 u48 48) u84 84),(R u76 (R u68 Z587 68) 76),(R u76 (R u68 Z587 68) 76)⟩,⟨(R u102 Z1739 102),Z5805,(R u102 Z1739 102),(R u102 Z1739 102)⟩,(R (R Z2612 u118 118) u122 122),Z3696⟩,⟨⟨Z761,Z5249,Z761,Z761⟩,⟨Z1923,(R Z7594 u28 28),Z1923,Z1923⟩,(R u62 Z2790 62),Z3881⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4660 u48 48),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1102,Z5519,Z1102,Z1102⟩,Z2240,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u1 Z398 1),Z5000,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1472 u61 61),Z5663,(R Z1472 u61 61),(R Z1472 u61 61)⟩,Z2428,Z3512⟩,⟨⟨Z637,(R Z5155 u84 84),Z637,Z637⟩,⟨Z1765,(R Z5848 u48 48),Z1765,Z1765⟩,Z2651,Z3741⟩,⟨⟨(R u1 Z817 1),Z5287,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1996 7),(R Z7810 u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u120 Z2911 120),(R Z4159 u84 84)⟩⟩,⟨⟨⟨(R u76 (R u68 Z185 68) 76),(R (R Z4914 u48 48) u84 84),(R u76 (R u68 Z185 68) 76),(R u76 (R u68 Z185 68) 76)⟩,⟨(R u71 Z1161 71),(R Z5559 u48 48),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u76 Z2278 76),Z3319⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z5043,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R (R u95 (R Z1602 u91 91) 95) u127 127),(R Z5689 u48 48),(R (R u95 (R Z1602 u91 91) 95) u127 127),(R (R u95 (R Z1602 u91 91) 95) u127 127)⟩,Z2503,Z3575⟩,⟨⟨Z675,(R Z5178 u84 84),Z675,Z675⟩,⟨Z1818,(R Z6412 u28 28),Z1818,Z1818⟩,Z2676,Z3805⟩,⟨⟨Z897,(R (R Z5424 u48 48) u91 91),Z897,Z897⟩,(R u57 Z2091 57),(R (R u57 Z2948 57) u61 61),Z4245⟩⟩,⟨⟨⟨(R u102 Z286 102),(R Z4952 u91 91),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u120 Z1224 120),Z5592,(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R Z2318 u61 61),Z3385⟩,⟨⟨(R Z515 u12 12),(R (R (R Z5095 u48 48) u84 84) u91 91),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u65 Z1689 65),Z5766,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2551 121),Z3635⟩,⟨⟨(R u7 Z707 7),Z5227,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u68 Z1854 68),(R Z7097 u28 28),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2719,Z3859⟩,⟨⟨Z977,(R Z5450 u91 91),Z977,Z977⟩,Z2151,(R u63 (R u57 Z3019 57) 63),Z4432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4621 u48 48),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1074,(R Z5494 u91 91),Z1074,Z1074⟩,Z2213,(R Z3118 u122 122)⟩,⟨⟨(R u71 Z331 71),(R Z4984 u48 48),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5628,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,(R u126 Z2386 126),Z3458⟩,⟨⟨(R u76 Z591 76),(R Z5125 u84 84),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u102 Z1744 102),(R Z5818 u48 48),(R u102 Z1744 102),(R u102 Z1744 102)⟩,Z2623,Z3713⟩,⟨⟨(R u76 Z791 76),Z5254,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),(R Z7646 u28 28),(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,(R u63 Z2839 63),Z3885⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4695,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1114,(R Z5525 u48 48),Z1114,Z1114⟩,Z2245,(R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126)⟩,⟨⟨(R u65 Z422 65),(R Z5022 u48 48),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1490,Z5667,Z1490,Z1490⟩,(R Z2448 u127 127),Z3521⟩,⟨⟨Z646,(R Z5160 u84 84),Z646,Z646⟩,⟨Z1793,Z6032,Z1793,Z1793⟩,Z2660,Z3757⟩,⟨⟨(R u65 Z845 65),(R Z5293 u48 48),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2019 71),Z7828,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u120 (R Z2926 u118 118) 120),(R Z4183 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4922 u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z5564,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,(R u76 Z2283 76),Z3326⟩,⟨⟨(R u90 Z476 90),(R Z5059 u84 84),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1606,Z5696,Z1606,Z1606⟩,Z2507,Z3591⟩,⟨⟨Z680,(R Z5188 u84 84),Z680,Z680⟩,⟨Z1823,(R Z6568 u28 28),Z1823,Z1823⟩,Z2686,Z3811⟩,⟨⟨Z909,(R Z5433 u91 91),Z909,Z909⟩,(R u121 Z2115 121),(R u121 Z2957 121),(R (R Z4344 u48 48) u91 91)⟩⟩,⟨⟨⟨(R u102 Z292 102),(R (R Z4959 u48 48) u91 91),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u57 Z1248 57),Z5608,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2325,Z3412⟩,⟨⟨(R (R Z545 u67 67) u91 91),(R Z5102 u84 84),(R (R Z545 u67 67) u91 91),(R (R Z545 u67 67) u91 91)⟩,⟨(R u65 Z1698 65),(R Z5772 u48 48),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2566,Z3644⟩,⟨⟨(R u7 Z720 7),Z5231,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1865 u104 104),(R Z7322 u28 28),(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z2735,Z3863⟩,⟨⟨Z1023,(R Z5467 u91 91),Z1023,Z1023⟩,Z2162,(R u63 (R u57 Z3029 57) 63),Z4448⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4643,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1079,Z5509,Z1079,Z1079⟩,Z2224,(R Z3123 u122 122)⟩,⟨⟨(R u71 Z362 71),Z4989,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5634 u48 48),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,(R u126 Z2393 126),Z3472⟩,⟨⟨Z605,(R Z5132 u84 84),Z605,Z605⟩,⟨(R u102 Z1751 102),Z5824,(R u102 Z1751 102),(R u102 Z1751 102)⟩,Z2637,Z3725⟩,⟨⟨(R u76 Z797 76),Z5272,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R Z7673 u104 104),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,(R u120 Z2852 120),Z4100⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4904 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5542,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R (R Z2268 u12 12) u48 48),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z431 65),Z5031,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 Z1510 62),Z5675,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R Z2452 u127 127),Z3528⟩,⟨⟨Z651,(R Z5166 u84 84),Z651,Z651⟩,⟨Z1799,Z6112,Z1799,Z1799⟩,Z2664,Z3778⟩,⟨⟨(R u65 Z853 65),Z5299,(R u65 Z853 65),(R u65 Z853 65)⟩,(R (R (R Z2052 u8 8) u38 38) u48 48),(R u57 Z2935 57),Z4207⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4927,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z5570 u48 48),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,(R u76 Z2287 76),Z3341⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z5064 u84 84),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u95 Z1638 95),(R Z5754 u48 48),(R u95 Z1638 95),(R u95 Z1638 95)⟩,(R u121 Z2535 121),Z3596⟩,⟨⟨Z689,(R Z5212 u91 91),Z689,Z689⟩,⟨Z1830,(R Z6961 u28 28),Z1830,Z1830⟩,(R u120 Z2697 120),Z3825⟩,⟨⟨Z926,(R Z5437 u91 91),Z926,Z926⟩,(R u121 Z2123 121),(R u121 Z2961 121),Z4375⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4967,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5612,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,Z2344,Z3420⟩,⟨⟨(R u76 (R u68 Z577 68) 76),(R (R Z5108 u48 48) u84 84),(R u76 (R u68 Z577 68) 76),(R u76 (R u68 Z577 68) 76)⟩,⟨(R u65 Z1704 65),(R Z5789 u48 48),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2582,Z3661⟩,⟨⟨(R u71 Z740 71),Z5238,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u102 Z1898 102),(R Z7491 u28 28),(R u102 Z1898 102),(R u102 Z1898 102)⟩,(R Z2745 u61 61),Z3873⟩,⟨⟨Z1049,(R Z5475 u91 91),Z1049,Z1049⟩,(R Z2183 u122 122),(R u57 Z3034 57),Z4480⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4567,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1058,(R Z5483 u91 91),Z1058,Z1058⟩,Z2194,Z3071⟩,⟨⟨(R u71 Z320 71),Z4973,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u90 Z1328 90),Z5619,(R u90 Z1328 90),(R u90 Z1328 90)⟩,(R u62 Z2354 62),Z3430⟩,⟨⟨(R u76 (R u68 Z583 68) 76),(R Z5117 u84 84),(R u76 (R u68 Z583 68) 76),(R u76 (R u68 Z583 68) 76)⟩,⟨Z1732,(R Z5798 u48 48),Z1732,Z1732⟩,(R (R Z2607 u118 118) u122 122),Z3691⟩,⟨⟨(R u71 Z749 71),Z5243,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u102 Z1905 102),(R Z7591 u28 28),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R Z2770 u118 118),Z3878⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4655 u48 48),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1097,Z5515,Z1097,Z1097⟩,Z2237,(R u62 Z3191 62)⟩,⟨⟨Z387,Z4996,Z387,Z387⟩,⟨(R (R Z1469 u31 31) u61 61),Z5643,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,(R u63 Z2417 63),Z3505⟩,⟨⟨Z631,(R (R Z5150 u48 48) u84 84),Z631,Z631⟩,⟨(R u102 Z1757 102),(R Z5839 u48 48),(R u102 Z1757 102),(R u102 Z1757 102)⟩,Z2645,Z3735⟩,⟨⟨(R u76 Z803 76),Z5283,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u7 Z1990 7),Z7799,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2863,(R (R Z4131 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4911 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1141 7),Z5549,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2274,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z5038 u48 48),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u95 Z1582 95),Z5685,(R u95 Z1582 95),(R u95 Z1582 95)⟩,Z2493,Z3546⟩,⟨⟨Z657,(R (R Z5173 u48 48) u84 84),Z657,Z657⟩,⟨(R Z1815 u67 67),Z6268,(R Z1815 u67 67),(R Z1815 u67 67)⟩,Z2670,Z3789⟩,⟨⟨Z868,(R Z5419 u91 91),Z868,Z868⟩,Z2083,(R u57 Z2945 57),Z4231⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z4932,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u120 Z1212 120),Z5589,(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2308,Z3380⟩,⟨⟨(R u90 Z485 90),(R (R Z5090 u84 84) u91 91),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u1 Z1663 1),Z5762,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2547 121),Z3619⟩,⟨⟨(R Z703 u94 94),Z5222,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u68 Z1848 68),Z7026,(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2706,Z3840⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R Z5446 u91 91),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,Z2138,(R u62 (R u57 Z2970 57) 62),Z4399⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4596 u48 48),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1070,(R (R Z5489 u48 48) u91 91),Z1070,Z1070⟩,Z2202,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R u71 Z325 71),Z4981,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5625 u48 48),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,(R u126 Z2380 126),Z3451⟩,⟨⟨(R u76 Z588 76),(R Z5121 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1740,Z5807,Z1740,Z1740⟩,Z2613,Z3707⟩,⟨⟨(R (R Z779 u8 8) u12 12),(R Z5251 u48 48),(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,⟨(R u102 Z1957 102),(R Z7595 u28 28),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R (R Z2795 u38 38) u56 56),Z3882⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4667 u48 48),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1103,Z5522,Z1103,Z1103⟩,Z2241,(R u126 Z3195 126)⟩,⟨⟨(R u65 Z415 65),(R Z5014 u48 48),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1473 u31 31) u61 61),Z5664,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,Z2429,Z3515⟩,⟨⟨Z638,(R Z5157 u84 84),Z638,Z638⟩,⟨Z1773,Z5855,Z1773,Z1773⟩,Z2655,Z3753⟩,⟨⟨(R u1 Z823 1),Z5288,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1997 7),Z7813,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u120 Z2913 120),(R (R Z4163 u48 48) u84 84)⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R Z4915 u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z5560,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,Z2279,Z3321⟩,⟨⟨(R u76 Z470 76),Z5045,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R u95 Z1603 95) u127 127),(R Z5691 u48 48),(R (R u95 Z1603 95) u127 127),(R (R u95 Z1603 95) u127 127)⟩,(R Z2504 u104 104),Z3577⟩,⟨⟨Z676,(R Z5179 u84 84),Z676,Z676⟩,⟨Z1819,Z6441,Z1819,Z1819⟩,Z2680,Z3806⟩,⟨⟨(R u90 Z899 90),(R Z5425 u91 91),(R u90 Z899 90),(R u90 Z899 90)⟩,(R u57 Z2093 57),(R u121 Z2954 121),Z4247⟩⟩,⟨⟨⟨(R u102 Z288 102),(R Z4953 u91 91),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u120 Z1228 120),Z5593,(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R Z2319 u61 61),Z3386⟩,⟨⟨(R u76 Z523 76),(R (R Z5096 u84 84) u91 91),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u65 Z1692 65),(R Z5768 u48 48),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2560,Z3637⟩,⟨⟨(R u7 Z710 7),(R Z5228 u48 48),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u68 Z1859 68),(R Z7217 u28 28),(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2722,Z3860⟩,⟨⟨Z983,(R Z5452 u91 91),Z983,Z983⟩,Z2157,(R u57 Z3020 57),Z4440⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4623 u48 48),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1075,(R Z5497 u91 91),Z1075,Z1075⟩,Z2217,(R Z3119 u122 122)⟩,⟨⟨(R u71 Z332 71),Z4985,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5630,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,(R u126 (R u102 Z2388 102) 126),Z3469⟩,⟨⟨(R u76 (R u68 Z592 68) 76),(R Z5128 u84 84),(R u76 (R u68 Z592 68) 76),(R u76 (R u68 Z592 68) 76)⟩,⟨Z1746,(R Z5819 u48 48),Z1746,Z1746⟩,Z2632,Z3715⟩,⟨⟨Z794,Z5256,Z794,Z794⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z7648 u28 28),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,(R u63 Z2840 63),Z3886⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4703,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5526,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,Z2250,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z424 65),Z5024,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1498 u94 94),Z5670,(R Z1498 u94 94),(R Z1498 u94 94)⟩,Z2449,Z3524⟩,⟨⟨Z647,(R Z5161 u84 84),Z647,Z647⟩,⟨Z1794,Z6040,Z1794,Z1794⟩,Z2661,Z3763⟩,⟨⟨(R u65 Z847 65),(R Z5294 u48 48),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2021 71),(R Z7844 u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u120 (R (R Z2927 u104 104) u118 118) 120),(R Z4195 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4923,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5566 u48 48),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u76 Z2284 76),Z3333⟩,⟨⟨(R u76 Z477 76),(R Z5060 u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z5698,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,(R u57 Z2509 57),Z3593⟩,⟨⟨Z683,(R Z5208 u91 91),Z683,Z683⟩,⟨Z1824,Z6897,Z1824,Z1824⟩,(R u120 Z2693 120),Z3821⟩,⟨⟨(R u90 Z910 90),(R Z5434 u91 91),(R u90 Z910 90),(R u90 Z910 90)⟩,(R u121 Z2117 121),(R u121 Z2958 121),(R Z4345 u91 91)⟩⟩,⟨⟨⟨(R u102 Z293 102),(R Z4960 u91 91),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u57 Z1250 57),Z5609,(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2334,Z3413⟩,⟨⟨(R u76 Z573 76),(R Z5103 u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u65 Z1700 65),Z5777,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2572,Z3645⟩,⟨⟨(R u7 Z723 7),Z5233,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1871,(R Z7333 u28 28),Z1871,Z1871⟩,(R Z2740 u61 61),Z3864⟩,⟨⟨Z1032,(R Z5471 u91 91),Z1032,Z1032⟩,Z2164,(R u63 (R u57 Z3030 57) 63),Z4451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4644,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1080,Z5511,Z1080,Z1080⟩,Z2226,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u71 Z363 71),Z4992,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u90 Z1433 90),(R Z5636 u48 48),(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R u126 (R u102 Z2394 102) 126),Z3475⟩,⟨⟨Z609,(R Z5133 u84 84),Z609,Z609⟩,⟨Z1752,Z5826,Z1752,Z1752⟩,Z2638,Z3726⟩,⟨⟨Z798,Z5275,Z798,Z798⟩,⟨(R u7 Z1981 7),Z7674,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u120 Z2854 120),Z4103⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4906 u84 84) u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1129,(R Z5544 u48 48),Z1129,Z1129⟩,Z2269,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨Z436,Z5032,Z436,Z436⟩,⟨(R u62 Z1515 62),Z5676,(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R Z2453 u127 127),Z3530⟩,⟨⟨Z652,(R Z5167 u84 84),Z652,Z652⟩,⟨Z1805,Z6236,Z1805,Z1805⟩,Z2665,Z3780⟩,⟨⟨(R u65 Z854 65),Z5301,(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R (R Z2053 u8 8) u38 38) u56 56),(R u57 Z2937 57),Z4215⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4928,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1182,Z5575,Z1182,Z1182⟩,(R u76 Z2288 76),Z3372⟩,⟨⟨(R u76 Z481 76),(R Z5065 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u95 Z1639 95),Z5755,(R u95 Z1639 95),(R u95 Z1639 95)⟩,(R u121 Z2538 121),Z3613⟩,⟨⟨Z696,(R Z5214 u91 91),Z696,Z696⟩,⟨Z1832,Z6965,Z1832,Z1832⟩,(R u120 Z2698 120),Z3830⟩,⟨⟨Z940,(R Z5438 u91 91),Z940,Z940⟩,(R u121 Z2125 121),(R u121 Z2962 121),Z4383⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4969,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5613,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,Z2345,Z3422⟩,⟨⟨(R u76 Z578 76),(R Z5109 u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1706,Z5790,Z1706,Z1706⟩,Z2584,Z3663⟩,⟨⟨(R u71 Z742 71),Z5239,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u102 Z1899 102),(R Z7568 u28 28),(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z2761,Z3874⟩,⟨⟨Z1051,(R Z5476 u91 91),Z1051,Z1051⟩,(R Z2185 u122 122),(R u121 Z3046 121),(R Z4485 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4571,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1060,(R Z5484 u91 91),Z1060,Z1060⟩,Z2196,(R Z3092 u64 64)⟩,⟨⟨(R u71 Z321 71),Z4975,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5620,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,(R u62 Z2358 62),Z3441⟩,⟨⟨(R u76 Z584 76),(R Z5118 u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1734 u38 38),(R Z5800 u48 48),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R (R Z2608 u118 118) u122 122),Z3692⟩,⟨⟨(R u95 (R u71 Z751 71) 95),Z5245,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1911,(R (R Z7592 u28 28) u104 104),Z1911,Z1911⟩,(R u62 Z2777 62),Z3879⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4657 u48 48),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1098,Z5516,Z1098,Z1098⟩,Z2238,(R u62 Z3192 62)⟩,⟨⟨(R u1 Z389 1),Z4997,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1470 u31 31) u61 61),Z5645,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,(R u63 Z2420 63),Z3506⟩,⟨⟨Z632,(R Z5151 u84 84),Z632,Z632⟩,⟨Z1758,(R Z5841 u48 48),Z1758,Z1758⟩,Z2646,Z3737⟩,⟨⟨Z808,(R Z5285 u48 48),Z808,Z808⟩,⟨(R u7 Z1992 7),Z7801,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z2877 u127 127),(R Z4135 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4912 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1145 7),Z5554,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u76 Z2275 76),(R u126 Z3306 126)⟩,⟨⟨(R Z462 u12 12),(R Z5040 u48 48),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u95 (R Z1600 u91 91) 95),(R Z5687 u48 48),(R u95 (R Z1600 u91 91) 95),(R u95 (R Z1600 u91 91) 95)⟩,(R Z2501 u104 104),Z3572⟩,⟨⟨Z663,(R (R Z5174 u48 48) u84 84),Z663,Z663⟩,⟨(R Z1816 u67 67),Z6272,(R Z1816 u67 67),(R Z1816 u67 67)⟩,Z2674,Z3801⟩,⟨⟨Z877,(R Z5421 u91 91),Z877,Z877⟩,(R u57 Z2086 57),(R u57 Z2946 57),Z4232⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z4933,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u120 Z1217 120),Z5590,(R u120 Z1217 120),(R u120 Z1217 120)⟩,Z2310,Z3382⟩,⟨⟨(R u90 Z486 90),(R (R Z5092 u84 84) u91 91),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u1 Z1666 1),Z5763,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2548 121),Z3620⟩,⟨⟨(R Z704 u94 94),Z5223,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1852,Z7064,Z1852,Z1852⟩,(R u120 Z2709 120),Z3854⟩,⟨⟨Z971,(R (R Z5447 u48 48) u91 91),Z971,Z971⟩,Z2141,(R u62 (R u57 Z2971 57) 62),Z4403⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4603,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1072,(R (R Z5490 u48 48) u91 91),Z1072,Z1072⟩,Z2207,Z3102⟩,⟨⟨(R u71 Z326 71),Z4982,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1355,Z5626,Z1355,Z1355⟩,(R u126 (R u102 Z2382 102) 126),Z3454⟩,⟨⟨(R u76 (R u68 Z589 68) 76),(R Z5122 u84 84),(R u76 (R u68 Z589 68) 76),(R u76 (R u68 Z589 68) 76)⟩,⟨Z1741,Z5809,Z1741,Z1741⟩,Z2619,Z3708⟩,⟨⟨(R (R (R Z780 u8 8) u12 12) u48 48),Z5252,(R (R (R Z780 u8 8) u12 12) u48 48),(R (R (R Z780 u8 8) u12 12) u48 48)⟩,⟨(R u102 Z1959 102),(R Z7596 u28 28),(R u102 Z1959 102),(R u102 Z1959 102)⟩,Z2825,Z3883⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4675,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1105,Z5523,Z1105,Z1105⟩,Z2242,(R u126 Z3198 126)⟩,⟨⟨(R u65 Z418 65),Z5015,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u95 Z1484 95),(R Z5665 u48 48),(R u95 Z1484 95),(R u95 Z1484 95)⟩,Z2438,Z3517⟩,⟨⟨Z641,(R (R Z5158 u48 48) u84 84),Z641,Z641⟩,⟨Z1787,Z5858,Z1787,Z1787⟩,Z2656,Z3754⟩,⟨⟨(R u65 Z840 65),Z5290,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2016 71),(R Z7823 u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u120 Z2922 120),(R Z4167 u84 84)⟩⟩,⟨⟨⟨Z194,(R Z4916 u84 84),Z194,Z194⟩,⟨(R u71 Z1165 71),Z5561,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2280,Z3322⟩,⟨⟨(R u90 Z472 90),Z5049,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R u95 (R Z1604 u91 91) 95) u127 127),Z5693,(R (R u95 (R Z1604 u91 91) 95) u127 127),(R (R u95 (R Z1604 u91 91) 95) u127 127)⟩,(R Z2505 u104 104),Z3579⟩,⟨⟨Z677,(R Z5181 u84 84),Z677,Z677⟩,⟨Z1820,(R Z6456 u28 28),Z1820,Z1820⟩,Z2681,Z3808⟩,⟨⟨(R u90 Z907 90),(R Z5429 u91 91),(R u90 Z907 90),(R u90 Z907 90)⟩,(R u57 Z2095 57),(R u121 Z2955 121),(R Z4315 u91 91)⟩⟩,⟨⟨⟨(R u102 Z289 102),(R Z4954 u91 91),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1229 u84 84),Z5594,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R Z2320 u61 61),Z3388⟩,⟨⟨(R u76 Z526 76),(R (R Z5097 u84 84) u91 91),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u65 Z1694 65),(R Z5769 u48 48),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2561,Z3641⟩,⟨⟨(R u7 Z714 7),Z5229,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u68 Z1860 68),Z7232,(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z2723,Z3861⟩,⟨⟨(R Z992 u28 28),(R Z5465 u91 91),(R Z992 u28 28),(R Z992 u28 28)⟩,Z2159,(R u57 Z3021 57),(R Z4443 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4627,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1076,(R Z5501 u91 91),Z1076,Z1076⟩,Z2220,(R Z3120 u122 122)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4986,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1365 u28 28),(R Z5632 u48 48),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u126 Z2390 126),Z3470⟩,⟨⟨(R u76 Z595 76),(R Z5129 u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u102 Z1749 102),(R Z5821 u48 48),(R u102 Z1749 102),(R u102 Z1749 102)⟩,Z2634,Z3716⟩,⟨⟨(R u76 Z795 76),Z5269,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),(R Z7649 u28 28),(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,(R u63 Z2842 63),Z4071⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4704,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5528,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2256,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z427 65),(R Z5029 u48 48),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u62 Z1504 62),(R Z5673 u48 48),(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R Z2450 u127 127),Z3525⟩,⟨⟨Z649,(R Z5163 u84 84),Z649,Z649⟩,⟨Z1796,Z6044,Z1796,Z1796⟩,Z2662,Z3775⟩,⟨⟨(R u65 Z849 65),(R Z5296 u48 48),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u71 Z2022 71),(R u120 (R (R Z2928 u104 104) u118 118) 120),Z4199⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4924,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z5567 u48 48),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,Z2285,Z3337⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R Z5061 u84 84),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z5700,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,(R u57 Z2512 57),Z3594⟩,⟨⟨Z685,(R Z5209 u91 91),Z685,Z685⟩,⟨Z1826,Z6928,Z1826,Z1826⟩,Z2694,Z3823⟩,⟨⟨(R Z913 u84 84),(R Z5435 u91 91),(R Z913 u84 84),(R Z913 u84 84)⟩,(R u121 Z2119 121),(R u121 Z2959 121),(R Z4347 u91 91)⟩⟩,⟨⟨⟨Z294,(R Z4964 u91 91),Z294,Z294⟩,⟨(R u57 Z1251 57),(R Z5610 u48 48),(R u57 Z1251 57),(R u57 Z1251 57)⟩,Z2336,Z3415⟩,⟨⟨(R u76 (R u68 Z574 68) 76),(R Z5105 u84 84),(R u76 (R u68 Z574 68) 76),(R u76 (R u68 Z574 68) 76)⟩,⟨(R u65 Z1701 65),Z5781,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2576,Z3647⟩,⟨⟨(R u71 Z733 71),Z5235,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1893 u38 38),(R Z7413 u28 28),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R Z2741 u61 61),Z3866⟩,⟨⟨Z1044,(R Z5473 u91 91),Z1044,Z1044⟩,Z2177,(R u63 (R u57 Z3031 57) 63),Z4463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4649 u48 48),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1083,Z5512,Z1083,Z1083⟩,Z2230,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z4993,(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5638,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,Z2401,Z3500⟩,⟨⟨Z620,(R Z5134 u84 84),Z620,Z620⟩,⟨Z1754,Z5830,Z1754,Z1754⟩,Z2640,Z3727⟩,⟨⟨Z800,Z5277,Z800,Z800⟩,⟨(R u7 Z1984 7),(R Z7744 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u120 Z2855 120),Z4113⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4907 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1132 7),Z5545,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2271,(R u126 Z3302 126)⟩,⟨⟨Z440,Z5034,Z440,Z440⟩,⟨(R u62 Z1516 62),Z5678,(R u62 Z1516 62),(R u62 Z1516 62)⟩,Z2484,Z3531⟩,⟨⟨Z653,(R Z5168 u84 84),Z653,Z653⟩,⟨Z1808,Z6244,Z1808,Z1808⟩,Z2666,Z3783⟩,⟨⟨(R u65 Z856 65),Z5305,(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R (R (R Z2054 u8 8) u38 38) u48 48) u56 56),(R u57 Z2939 57),Z4223⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4929,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1187,Z5579,Z1187,Z1187⟩,Z2289,Z3373⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R (R Z5066 u48 48) u84 84),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u95 Z1640 95),Z5756,(R u95 Z1640 95),(R u95 Z1640 95)⟩,(R u121 Z2541 121),Z3614⟩,⟨⟨(R Z699 u94 94),(R (R Z5215 u48 48) u91 91),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1835,Z6976,Z1835,Z1835⟩,Z2700,Z3833⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R Z5441 u91 91),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,(R u121 Z2126 121),(R u121 Z2963 121),(R Z4393 u48 48)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4970,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1279 121),Z5615,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2346,Z3424⟩,⟨⟨(R u76 (R u68 Z580 68) 76),(R Z5111 u84 84),(R u76 (R u68 Z580 68) 76),(R u76 (R u68 Z580 68) 76)⟩,⟨Z1712,Z5791,Z1712,Z1712⟩,Z2585,Z3665⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z5240 u48 48),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u102 Z1900 102),(R Z7578 u28 28),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R Z2766 u118 118),Z3875⟩,⟨⟨Z1053,(R Z5479 u91 91),Z1053,Z1053⟩,(R Z2187 u122 122),(R u121 Z3047 121),Z4495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4583,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1064,(R Z5486 u91 91),Z1064,Z1064⟩,Z2198,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u71 Z322 71),Z4977,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5621,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,(R u62 Z2367 62),Z3443⟩,⟨⟨(R u76 (R u68 Z586 68) 76),(R Z5119 u84 84),(R u76 (R u68 Z586 68) 76),(R u76 (R u68 Z586 68) 76)⟩,⟨(R Z1738 u38 38),Z5802,(R Z1738 u38 38),(R Z1738 u38 38)⟩,(R (R Z2611 u118 118) u122 122),Z3694⟩,⟨⟨Z758,Z5248,Z758,Z758⟩,⟨Z1914,(R Z7593 u28 28),Z1914,Z1914⟩,(R u62 Z2781 62),Z3880⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4659 u48 48),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1101,Z5517,Z1101,Z1101⟩,Z2239,(R u62 Z3193 62)⟩,⟨⟨(R u1 Z392 1),Z4998,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1471 u31 31) u61 61),Z5648,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,(R Z2423 u48 48),Z3510⟩,⟨⟨Z635,(R Z5152 u84 84),Z635,Z635⟩,⟨Z1762,(R Z5845 u48 48),Z1762,Z1762⟩,Z2647,Z3739⟩,⟨⟨(R u1 Z814 1),Z5286,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1995 7),(R Z7808 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u120 Z2909 120),(R Z4151 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4913 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1158 71),Z5557,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u76 Z2277 76),Z3318⟩,⟨⟨(R u76 Z467 76),Z5042,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R u95 (R Z1601 u91 91) 95) u127 127),(R Z5688 u48 48),(R (R u95 (R Z1601 u91 91) 95) u127 127),(R (R u95 (R Z1601 u91 91) 95) u127 127)⟩,(R Z2502 u104 104),Z3574⟩,⟨⟨Z674,(R (R Z5176 u48 48) u84 84),Z674,Z674⟩,⟨(R Z1817 u67 67),Z6292,(R Z1817 u67 67),(R Z1817 u67 67)⟩,Z2675,Z3803⟩,⟨⟨(R u90 Z895 90),(R Z5423 u91 91),(R u90 Z895 90),(R u90 Z895 90)⟩,(R u57 Z2089 57),(R u57 Z2947 57),Z4235⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z4935,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u120 Z1223 120),(R Z5591 u48 48),(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R Z2316 u61 61),Z3384⟩,⟨⟨Z493,(R (R Z5094 u84 84) u91 91),Z493,Z493⟩,⟨(R u1 Z1672 1),Z5764,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2550 121),Z3632⟩,⟨⟨Z705,Z5225,Z705,Z705⟩,⟨(R u68 Z1853 68),Z7078,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R Z2716 u84 84),Z3858⟩,⟨⟨Z974,(R Z5448 u91 91),Z974,Z974⟩,Z2147,Z3018,Z4415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4615,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1073,(R (R Z5492 u48 48) u91 91),Z1073,Z1073⟩,Z2210,Z3117⟩,⟨⟨(R u71 Z330 71),Z4983,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1362 u28 28) u31 31),Z5627,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,(R u126 Z2384 126),Z3456⟩,⟨⟨(R u76 (R u68 Z590 68) 76),(R Z5123 u84 84),(R u76 (R u68 Z590 68) 76),(R u76 (R u68 Z590 68) 76)⟩,⟨(R u102 Z1743 102),(R Z5817 u48 48),(R u102 Z1743 102),(R u102 Z1743 102)⟩,Z2620,Z3710⟩,⟨⟨(R u76 Z785 76),Z5253,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u102 Z1968 102),Z7614,(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u63 Z2836 63),Z3884⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4687,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1108,Z5524,Z1108,Z1108⟩,Z2244,(R u126 Z3202 126)⟩,⟨⟨(R u65 Z421 65),Z5019,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u95 Z1487 95),Z5666,(R u95 Z1487 95),(R u95 Z1487 95)⟩,Z2440,Z3519⟩,⟨⟨Z644,(R Z5159 u84 84),Z644,Z644⟩,⟨Z1788,Z5864,Z1788,Z1788⟩,Z2659,Z3756⟩,⟨⟨(R u65 Z843 65),(R Z5292 u48 48),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2018 71),(R Z7825 u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u120 (R (R Z2925 u104 104) u118 118) 120),(R Z4171 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4919 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),Z5562,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u76 Z2281 76),Z3323⟩,⟨⟨Z473,Z5052,Z473,Z473⟩,⟨(R (R u95 (R Z1605 u91 91) 95) u127 127),Z5694,(R (R u95 (R Z1605 u91 91) 95) u127 127),(R (R u95 (R Z1605 u91 91) 95) u127 127)⟩,(R Z2506 u104 104),Z3589⟩,⟨⟨Z679,(R Z5185 u84 84),Z679,Z679⟩,⟨Z1821,(R Z6560 u28 28),Z1821,Z1821⟩,Z2682,Z3809⟩,⟨⟨(R u90 Z908 90),(R Z5431 u91 91),(R u90 Z908 90),(R u90 Z908 90)⟩,(R u121 Z2112 121),(R u121 Z2956 121),(R (R Z4343 u48 48) u91 91)⟩⟩,⟨⟨⟨(R u102 Z291 102),(R Z4958 u91 91),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1235,Z5596,Z1235,Z1235⟩,(R Z2321 u61 61),Z3390⟩,⟨⟨Z532,(R (R Z5100 u84 84) u91 91),Z532,Z532⟩,⟨(R u65 Z1695 65),(R Z5770 u48 48),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2563,Z3642⟩,⟨⟨(R u7 Z716 7),Z5230,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u68 Z1864 68),Z7303,(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z2726,Z3862⟩,⟨⟨(R (R Z994 u4 4) u28 28),(R (R Z5466 u48 48) u91 91),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,Z2161,(R u57 Z3022 57),Z4447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4631,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1077,(R Z5504 u91 91),Z1077,Z1077⟩,Z2222,(R Z3121 u122 122)⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z4987,(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5633 u48 48),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,(R u126 (R u102 Z2391 102) 126),Z3471⟩,⟨⟨Z599,(R (R Z5131 u48 48) u84 84),Z599,Z599⟩,⟨(R u102 Z1750 102),Z5823,(R u102 Z1750 102),(R u102 Z1750 102)⟩,Z2635,Z3719⟩,⟨⟨(R u76 Z796 76),(R Z5270 u48 48),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R u102 Z1975 102) u118 118),Z7667,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,(R Z2848 u56 56),(R Z4095 u48 48)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4715,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5530,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R (R Z2264 u12 12) u48 48),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z430 65),Z5030,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 Z1509 62),Z5674,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R Z2451 u127 127),Z3527⟩,⟨⟨Z650,(R (R Z5165 u48 48) u84 84),Z650,Z650⟩,⟨Z1797,Z6108,Z1797,Z1797⟩,Z2663,Z3776⟩,⟨⟨(R u65 Z851 65),Z5298,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u71 Z2023 71),(R u120 (R (R Z2930 u104 104) u118 118) 120),Z4204⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4925,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5568 u48 48),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u76 Z2286 76),Z3339⟩,⟨⟨(R u76 Z479 76),(R Z5063 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u95 Z1637 95),Z5703,(R u95 Z1637 95),(R u95 Z1637 95)⟩,(R u57 Z2518 57),Z3595⟩,⟨⟨Z687,(R Z5210 u91 91),Z687,Z687⟩,⟨Z1829,Z6942,Z1829,Z1829⟩,Z2695,Z3824⟩,⟨⟨Z917,(R (R Z5436 u48 48) u91 91),Z917,Z917⟩,(R u121 Z2121 121),(R u121 Z2960 121),(R Z4351 u91 91)⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4966,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5611,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,Z2342,Z3417⟩,⟨⟨(R u76 Z575 76),(R Z5107 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u65 Z1703 65),Z5784,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2581,Z3651⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z5237,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R Z1894 u38 38),Z7428,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R Z2744 u61 61),Z3868⟩,⟨⟨Z1046,(R (R Z5474 u48 48) u91 91),Z1046,Z1046⟩,Z2180,(R u57 Z3033 57),Z4477⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4651 u48 48),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1086,Z5513,Z1086,Z1086⟩,Z2233,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z4994,(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u76 Z1439 76),Z5639,(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u63 Z2413 63),Z3501⟩,⟨⟨Z621,(R Z5136 u84 84),Z621,Z621⟩,⟨(R u102 Z1755 102),Z5833,(R u102 Z1755 102),(R u102 Z1755 102)⟩,Z2642,Z3729⟩,⟨⟨(R u76 Z801 76),(R Z5278 u48 48),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u7 Z1986 7),(R Z7753 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u120 Z2857 120),Z4115⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4908 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1135 7),Z5546,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u76 Z2272 76),(R u126 Z3303 126)⟩,⟨⟨Z447,(R Z5036 u48 48),Z447,Z447⟩,⟨(R u62 Z1520 62),(R Z5680 u48 48),(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2486,Z3533⟩,⟨⟨Z654,(R Z5170 u84 84),Z654,Z654⟩,⟨(R Z1813 u67 67),Z6248,(R Z1813 u67 67),(R Z1813 u67 67)⟩,Z2668,Z3784⟩,⟨⟨Z859,Z5308,Z859,Z859⟩,(R (R (R Z2055 u8 8) u48 48) u56 56),(R u57 Z2940 57),(R Z4225 u48 48)⟩⟩,⟨⟨⟨Z247,(R Z4930 u48 48),Z247,Z247⟩,⟨Z1193,Z5582,Z1193,Z1193⟩,Z2295,Z3375⟩,⟨⟨(R u90 Z483 90),(R Z5067 u84 84),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R Z1658 u94 94),Z5759,(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R u121 Z2542 121),Z3615⟩,⟨⟨(R Z701 u94 94),(R Z5216 u91 91),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1846,Z6980,Z1846,Z1846⟩,(R u120 Z2703 120),Z3835⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5444 u91 91),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R u121 Z2128 121),(R (R u121 Z2964 121) u122 122),(R Z4395 u48 48)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u8 8),Z4971,(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R u121 Z1280 121),Z5617,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2347,Z3425⟩,⟨⟨(R u76 (R u68 Z581 68) 76),(R Z5113 u84 84),(R u76 (R u68 Z581 68) 76),(R u76 (R u68 Z581 68) 76)⟩,⟨Z1720,(R Z5796 u48 48),Z1720,Z1720⟩,Z2586,Z3689⟩,⟨⟨(R u71 Z746 71),Z5241,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u102 Z1902 102),(R Z7589 u28 28),(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R Z2767 u118 118),Z3876⟩,⟨⟨Z1054,(R (R Z5481 u48 48) u91 91),Z1054,Z1054⟩,(R Z2188 u122 122),(R u121 Z3058 121),(R Z4561 u48 48)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25026 ok25026)
