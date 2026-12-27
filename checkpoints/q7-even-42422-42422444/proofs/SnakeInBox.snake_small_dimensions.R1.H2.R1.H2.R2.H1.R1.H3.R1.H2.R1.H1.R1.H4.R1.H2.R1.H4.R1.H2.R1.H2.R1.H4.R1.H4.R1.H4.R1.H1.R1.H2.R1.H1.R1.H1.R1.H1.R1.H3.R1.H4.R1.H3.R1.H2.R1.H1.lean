import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s42870 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260711) (lf 90117) (lf 90117)) (node (lf 12819095703) (lf 102263642062906) (lf 12819095703) (lf 12819095703)) (node (lf 1405189058732654632) (lf 8855401020266358947884) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 14966939803) (lf 1103472078725873686) (lf 14966939803) (lf 14966939803))) (node (node (lf 352267) (lf 3342687) (lf 352267) (lf 352267)) (node (lf 1368103) (lf 131950455947364) (lf 1368103) (lf 1368103)) (node (lf 15235326147) (lf 918839889314283584) (lf 15235326147) (lf 15235326147)) (node (lf 131407143526599) (lf 5903633718300100444168) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10805715081) (lf 954848888546885643) (lf 10805715081) (lf 10805715081)) (node (lf 8633859947400709554314) (lf 8633913981795782049820) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 42336231399437) (lf 918839883811356736) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960527) (lf 7969759128750899150860) (lf 7449960527) (lf 7449960527))) (node (node (lf 10805764233) (lf 100067638829108) (lf 10805764233) (lf 10805764233)) (node (lf 132503030849705) (lf 837761897721184296) (lf 132503030849705) (lf 132503030849705)) (node (lf 46734814781461) (lf 1053959967663226966) (lf 46734814781461) (lf 46734814781461)) (node (lf 991351) (lf 8191237162221244547104) (lf 991351) (lf 991351)))) (node (node (node (lf 1138823) (lf 3375413) (lf 1138823) (lf 1138823)) (node (lf 123708011454623) (lf 105562176946240) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362575931) (lf 1035927981933772852) (lf 4362575931) (lf 4362575931)) (node (lf 14832738461) (lf 1103478676735262756) (lf 14832738461) (lf 14832738461))) (node (node (lf 112709673787525) (lf 3506539) (lf 112709673787525) (lf 112709673787525)) (node (lf 8486322024707362447494) (lf 128651921129578) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 117111747289221) (lf 116560447176788) (lf 117111747289221) (lf 117111747289221)) (node (lf 6913040425) (lf 7453277314084833198088) (lf 6913040425) (lf 6913040425))) (node (node (lf 10403111059) (lf 85770967646236) (lf 10403111059) (lf 10403111059)) (node (lf 97318390292645) (lf 8265096193911231774748) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 1053947873035321408) (lf 130305886822541) (lf 130305886822541)) (node (lf 7583965233) (lf 8781343814799604269076) (lf 7583965233) (lf 7583965233))) (node (node (lf 10671595675) (lf 98965107015732) (lf 10671595675) (lf 10671595675)) (node (lf 8855301943827497287824) (lf 8486466136592473571368) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 52232775721031) (lf 128650914381924) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293443) (lf 7969849213937586257956) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409392645) (lf 3244351) (lf 1409392645) (lf 1409392645)) (node (lf 6644129827) (lf 116554944118795) (lf 6644129827) (lf 6644129827)) (node (lf 106115691405487) (lf 8633941016587685855284) (lf 106115691405487) (lf 106115691405487)) (node (lf 1585320401457315872) (lf 1103486374122078256) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 647185) (lf 3391869) (lf 647185) (lf 647185)) (node (lf 335909) (lf 7084324429206577840156) (lf 335909) (lf 335909)) (node (lf 1035945575395639430) (lf 126456051990630) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925227) (lf 6124985642184786214924) (lf 1925227) (lf 1925227))) (node (node (lf 99516339626131) (lf 1035920282600914984) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228259887) (lf 8634112140179386712092) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 1008918474770874444) (lf 7449862223) (lf 7449862223)) (node (lf 811091) (lf 7305793441184017317910) (lf 811091) (lf 811091))) (node (node (lf 10478020867438799962124) (lf 105565331185728) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1482805) (lf 8264952087519248678956) (lf 1482805) (lf 1482805)) (node (lf 122609976533143) (lf 1103492968507588616) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244303) (lf 7453367404769078444074) (lf 3244303) (lf 3244303)))) (node (node (node (lf 73735) (lf 3391821) (lf 73735) (lf 73735)) (node (lf 55528894308389) (lf 117656804851798) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738356162593) (lf 8634040095779488186420) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181475939) (lf 1103496271203270726) (lf 7181475939) (lf 7181475939))) (node (node (lf 783713206245867654) (lf 9060515851) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 1400875) (lf 810733701544968220) (lf 1400875) (lf 1400875)) (node (lf 565257) (lf 963872581550260282) (lf 565257) (lf 565257)) (node (lf 1071986469458493610) (lf 7453178237092054122508) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10256777031044682629126) (lf 954857688062918700) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16040452263) (lf 810740298614734888) (lf 16040452263) (lf 16040452263)) (node (lf 131956429430928) (lf 8634085149367948017748) (lf 131956429430928) (lf 131956429430928)) (node (lf 991349) (lf 7453250302382673575962) (lf 991349) (lf 991349))) (node (node (lf 2214846487) (lf 131953610285168) (lf 2214846487) (lf 2214846487)) (node (lf 100617327796375) (lf 7896071249239915102252) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288981) (lf 1103503963892465676) (lf 6510288981) (lf 6510288981)) (node (lf 3375389) (lf 7674728344649111994430) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 155659) (lf 3195179) (lf 155659) (lf 155659)) (node (lf 1318945) (lf 963875882433953856) (lf 1318945) (lf 1318945)) (node (lf 11584834534455804051482) (lf 1053936877919043628) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 122060556288154) (lf 1103496267982045206) (lf 122060556288154) (lf 122060556288154))) (node (node (lf 1400971) (lf 3473761) (lf 1400971) (lf 1400971)) (node (lf 10847144907794660253702) (lf 9060679780) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14161633475) (lf 105565330899008) (lf 14161633475) (lf 14161633475)) (node (lf 135805726941351) (lf 6272613635771236352008) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14027071633) (lf 1008892087498440732) (lf 14027071633) (lf 14027071633)) (node (lf 1417261) (lf 7822284264148849655836) (lf 1417261) (lf 1417261)) (node (lf 1495237412451287052) (lf 8265096213702441074752) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507192090799) (lf 7231979437793722482700) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14563942549) (lf 864790093561856052) (lf 14563942549) (lf 14563942549)) (node (lf 132503030833321) (lf 8265006128515753967656) (lf 132503030833321) (lf 132503030833321)) (node (lf 102762974708232082422267924) (lf 1053959968602800214) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2007261) (lf 8781623044573571514400) (lf 2007261) (lf 2007261)))) (node (node (node (lf 1204363) (lf 3178809) (lf 1204363) (lf 1204363)) (node (lf 106113677893777) (lf 112156897542155) (lf 106113677893777) (lf 106113677893777)) (node (lf 4362575925) (lf 7084387492795500675124) (lf 4362575925) (lf 4362575925)) (node (lf 12913153249393488019486) (lf 1103496268921569316) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 95118293049477) (lf 3342703) (lf 95118293049477) (lf 95118293049477)) (node (lf 2751782949) (lf 6641584557038233780252) (lf 2751782949) (lf 2751782949)) (node (lf 116561454579844) (lf 116560447340628) (lf 116561454579844) (lf 116561454579844)) (node (lf 8121016361) (lf 7305793433487435923464) (lf 8121016361) (lf 8121016361))) (node (node (lf 14161240211) (lf 810740300963545128) (lf 14161240211) (lf 14161240211)) (node (lf 97318390243469) (lf 954848890963263516) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132620) (lf 1035933475465379904) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507191877809) (lf 7674566191972782178324) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10671579283) (lf 1035926879670681652) (lf 10671579283) (lf 10671579283)) (node (lf 3557187619) (lf 1008898683561574440) (lf 3557187619) (lf 3557187619)) (node (lf 103367511432038939215151174) (lf 1080992561483350122) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3383707) (lf 7453340380972290916390) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9463472261) (lf 3408193) (lf 9463472261) (lf 9463472261)) (node (lf 15235063971) (lf 1053958868151468043) (lf 15235063971) (lf 15235063971)) (node (lf 105015911309487) (lf 8265060178308352278580) (lf 105015911309487) (lf 105015911309487)) (node (lf 123710025179345) (lf 1103500667773452336) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 647199) (lf 3506557) (lf 647199) (lf 647199)) (node (lf 3288670217) (lf 774704904525938716) (lf 3288670217) (lf 3288670217)) (node (lf 4765294601) (lf 8265006138411358617658) (lf 4765294601) (lf 4765294601)) (node (lf 1630363545428901930) (lf 7231790286609372577804) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 12147990677) (lf 1080956278874701864) (lf 12147990677) (lf 12147990677)) (node (lf 7449468971) (lf 6641602578033813061672) (lf 7449468971) (lf 7449468971)) (node (lf 7583965261) (lf 112158239916108) (lf 7583965261) (lf 7583965261)) (node (lf 2023669) (lf 8191246163922941165590) (lf 2023669) (lf 2023669))) (node (node (lf 88521223397517) (lf 116560447463508) (lf 88521223397517) (lf 88521223397517)) (node (lf 4094074917) (lf 864791195556511788) (lf 4094074917) (lf 4094074917)) (node (lf 8191327264458147414166) (lf 1103512759717183496) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3227925) (lf 8191264189316566958122) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1122439) (lf 3539277) (lf 1122439) (lf 1122439)) (node (lf 95119098552483) (lf 123154631262304) (lf 95119098552483) (lf 95119098552483)) (node (lf 106115691323553) (lf 8634085131775761973300) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007331) (lf 1103500669920936016) (lf 15504007331) (lf 15504007331))) (node (node (lf 3288473613) (lf 774704907143184412) (lf 3288473613) (lf 3288473613)) (node (lf 90067113590792198824411146) (lf 837769596718497820) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 729097) (lf 8634085135074296856634) (lf 729097) (lf 729097)) (node (lf 15906726093) (lf 7231844329804901122060) (lf 15906726093) (lf 15906726093))) (node (node (lf 12282159251) (lf 1008900880973791243) (lf 12282159251) (lf 12282159251)) (node (lf 62125695672361) (lf 810740299956912168) (lf 62125695672361) (lf 62125695672361)) (node (lf 5704933395) (lf 1053958868151599188) (lf 5704933395) (lf 5704933395)) (node (lf 2007253) (lf 7969930273233320935450) (lf 2007253) (lf 2007253))) (node (node (lf 4228112411) (lf 864793387331960843) (lf 4228112411) (lf 4228112411)) (node (lf 855784546461073558) (lf 8855301941074556616748) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123709622509781) (lf 1103469879568367636) (lf 123709622509781) (lf 123709622509781)) (node (lf 3522845) (lf 8191246185913173721150) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 548883) (lf 3457325) (lf 548883) (lf 548883)) (node (lf 10625612834976808796176) (lf 105559827677195) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 105015911276699) (lf 1053936878858616876) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810645) (lf 1103472079396962336) (lf 1810645) (lf 1810645))) (node (node (lf 42333143932933) (lf 3424613) (lf 42333143932933) (lf 42333143932933)) (node (lf 100617059377319) (lf 1080990363466727526) (lf 100617059377319) (lf 100617059377319)) (node (lf 5704818755) (lf 105565331062848) (lf 5704818755) (lf 5704818755)) (node (lf 1108016365720846502) (lf 6125057697579801018376) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1543675923) (lf 85771235917852) (lf 1543675923) (lf 1543675923)) (node (lf 24741897609229) (lf 8486367050803601473564) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323595) (lf 963875880085143616) (lf 130306155323595) (lf 130306155323595)) (node (lf 1080995317913796782) (lf 7453376395475658784780) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 972865490509791368) (lf 918833289358835764) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 106114751733905) (lf 864783495485456424) (lf 106114751733905) (lf 106114751733905)) (node (lf 121510599237781) (lf 1080987063388242016) (lf 121510599237781) (lf 121510599237781)) (node (lf 210014640652382) (lf 7674611236765148987428) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 1597587) (lf 3309881) (lf 1597587) (lf 1597587)) (node (lf 15100813457) (lf 1080976068271767563) (lf 15100813457) (lf 15100813457)) (node (lf 4094074909) (lf 8633913994989921583156) (lf 4094074909) (lf 4094074909)) (node (lf 14967038111) (lf 1103489671985922086) (lf 14967038111) (lf 14967038111))) (node (node (lf 6346382602072256233604) (lf 3359091) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26940786663433) (lf 7822176177757792567324) (lf 26940786663433) (lf 26940786663433)) (node (lf 5839118407) (lf 117659958968406) (lf 5839118407) (lf 5839118407)) (node (lf 7584129065) (lf 7969885227341442498568) (lf 7584129065) (lf 7584129065))) (node (node (lf 46732801122323) (lf 864783496760524840) (lf 46732801122323) (lf 46732801122323)) (node (lf 792728653582860428) (lf 8855401011470265925660) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465223) (lf 8265096220299510841420) (lf 5436465223) (lf 5436465223)) (node (lf 1085498367919390896) (lf 7453232284685629177876) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1286173) (lf 1080962875676033076) (lf 1286173) (lf 1286173)) (node (lf 12148170915) (lf 92367030616104) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881991) (lf 1103469878763061256) (lf 122610110881991) (lf 122610110881991)) (node (lf 3260681) (lf 8191246172719034187814) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10000375941) (lf 3211591) (lf 10000375941) (lf 10000375941)) (node (lf 12013887651) (lf 1008923973335646294) (lf 12013887651) (lf 12013887651)) (node (lf 864796144299327646) (lf 918833288083767348) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 123709622460577) (lf 1103500668712976446) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1187975) (lf 3408255) (lf 1187975) (lf 1187975)) (node (lf 97318121824393) (lf 774704905868115996) (lf 97318121824393) (lf 97318121824393)) (node (lf 729159) (lf 864793391090106426) (lf 729159) (lf 729159)) (node (lf 131407546245291) (lf 7969660049559096819724) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 14295670933) (lf 100067101212683) (lf 14295670933) (lf 14295670933)) (node (lf 11879702699) (lf 774711502937882664) (lf 11879702699) (lf 11879702699)) (node (lf 132506252353741) (lf 1080976068808933452) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023651) (lf 6272613645666841002010) (lf 2023651) (lf 2023651))) (node (node (lf 121506840682637) (lf 123157517262944) (lf 121506840682637) (lf 121506840682637)) (node (lf 93091568025196665124454420) (lf 1035927981396901932) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798001593970114710) (lf 1103469879031496716) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3277079) (lf 7674728336952530599984) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1122313) (lf 3473749) (lf 1122313) (lf 1122313)) (node (lf 95119098552453) (lf 1053965467436007520) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115624206496) (lf 1080962874132430900) (lf 106115624206496) (lf 106115624206496)) (node (lf 6778806341) (lf 5460866824533992112136) (lf 6778806341) (lf 6778806341))) (node (node (lf 5435957257) (lf 100066028216348) (lf 5435957257) (lf 5435957257)) (node (lf 102816082665643) (lf 963870386285101084) (lf 102816082665643) (lf 102816082665643)) (node (lf 13758980291) (lf 1080966172667314234) (lf 13758980291) (lf 13758980291)) (node (lf 15906480301) (lf 7969732107153134878732) (lf 15906480301) (lf 15906480301))) (node (node (lf 14429905047) (lf 1035922479140667399) (lf 14429905047) (lf 14429905047)) (node (lf 91882494649641645491191848) (lf 1008906383364194344) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14295916691) (lf 1035944470581657684) (lf 14295916691) (lf 14295916691)) (node (lf 8121147479) (lf 7453232291282698944544) (lf 8121147479) (lf 8121147479))) (node (node (lf 6375858207) (lf 1008908580441292858) (lf 6375858207) (lf 6375858207)) (node (lf 1107989974220062870) (lf 8633995055385167888428) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123159866687700) (lf 1103486372243030036) (lf 123159866687700) (lf 123159866687700)) (node (lf 3277089) (lf 7969885260326791331908) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1138821) (lf 3211569) (lf 1138821) (lf 1138821)) (node (lf 106113677910173) (lf 1053947874981527616) (lf 106113677910173) (lf 106113677910173)) (node (lf 104466155454618) (lf 954863188640956468) (lf 104466155454618) (lf 104466155454618)) (node (lf 15101305037) (lf 1103490771094913056) (lf 15101305037) (lf 15101305037))) (node (node (lf 81000834017446539126980612) (lf 3359083) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 127005875364007) (lf 126453166309478) (lf 127005875364007) (lf 127005875364007)) (node (lf 6778691653) (lf 1053954475205410892) (lf 6778691653) (lf 6778691653)) (node (lf 9076870067985174806694) (lf 8191102041038283653128) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10134659219) (lf 1053928081825431563) (lf 10134659219) (lf 10134659219)) (node (lf 11068316686594672508964) (lf 918820092602056732) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 121510062301381) (lf 1008911876358930496) (lf 121510062301381) (lf 121510062301381)) (node (lf 1974385) (lf 8191327223218675843084) (lf 1974385) (lf 1974385))) (node (node (lf 118757994430600) (lf 963869285632622644) (lf 118757994430600) (lf 118757994430600)) (node (lf 7084346957107568115856) (lf 954855486690852904) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 9002984002601856041108) (lf 1080987063925211232) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3162371) (lf 7453277329477995986980) (lf 3162371) (lf 3162371)))) (node (node (node (lf 872488965) (lf 3473723) (lf 872488965) (lf 872488965)) (node (lf 1335331) (lf 1008922873824018516) (lf 1335331) (lf 1335331)) (node (lf 4362592315) (lf 7822284277342989189172) (lf 4362592315) (lf 4362592315)) (node (lf 53332690018337) (lf 1103512761730449446) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 7527046286980775231620) (lf 3449251) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 2751782921) (lf 756690507358601244) (lf 2751782921) (lf 2751782921)) (node (lf 127008023044291) (lf 126456051843172) (lf 127008023044291) (lf 127008023044291)) (node (lf 991345) (lf 5534689831825006821388) (lf 991345) (lf 991345))) (node (node (lf 10182836931262867980292) (lf 92368037249064) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1062946280693858444) (lf 1035913683048103964) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6375989323) (lf 954875279242330188) (lf 6375989323) (lf 6375989323)) (node (lf 958563) (lf 8191291198819703324692) (lf 958563) (lf 958563))) (node (node (lf 18143888187405) (lf 98965107179572) (lf 18143888187405) (lf 18143888187405)) (node (lf 12282388627) (lf 1080956277599633448) (lf 12282388627) (lf 12282388627)) (node (lf 119311441649815) (lf 1103478674856214536) (lf 119311441649815) (lf 119311441649815)) (node (lf 3244301) (lf 7231979454286396899370) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221666949) (lf 3342663) (lf 13221666949) (lf 13221666949)) (node (lf 55528357404707) (lf 117657073123414) (lf 55528357404707) (lf 55528357404707)) (node (lf 1581121) (lf 8634031088580233429044) (lf 1581121) (lf 1581121)) (node (lf 1013431976446263456) (lf 1103496271069052996) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1433739) (lf 3539327) (lf 1433739) (lf 1433739)) (node (lf 792726454291169416) (lf 7527082315773431414812) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 663621) (lf 954865382295502906) (lf 663621) (lf 663621)) (node (lf 131407411765419) (lf 6125012663782550487052) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 117110136283269) (lf 864785690750451719) (lf 117110136283269) (lf 117110136283269)) (node (lf 11745452199) (lf 7527082322370501181480) (lf 11745452199) (lf 11745452199)) (node (lf 131956429430988) (lf 8634040113371674230868) (lf 131956429430988) (lf 131956429430988)) (node (lf 1859763) (lf 7453223280784909303834) (lf 1859763) (lf 1859763))) (node (node (lf 990878240020267148) (lf 126456052113510) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1098977826827436180) (lf 837764095402262572) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526426882133) (lf 1103489670241091596) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244315) (lf 7969930285327948841008) (lf 3244315) (lf 3244315)))) (node (node (node (lf 756683911430455428) (lf 3408215) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 774711505958748292) (lf 126450683117579) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5033746499) (lf 1080962874669400116) (lf 5033746499) (lf 5033746499)) (node (lf 7449927751) (lf 7305541231908302716936) (lf 7449927751) (lf 7449927751))) (node (node (lf 9731940489) (lf 864776899422322716) (lf 9731940489) (lf 9731940489)) (node (lf 102816082649251) (lf 7084387479601361141788) (lf 102816082649251) (lf 102816082649251)) (node (lf 1053954476615417994) (lf 1053944575440011322) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7584211047) (lf 7231889365801174908940) (lf 7584211047) (lf 7584211047))) (node (node (lf 7896026205551422750854) (lf 1080958477897957420) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 97318524526761) (lf 100066833399848) (lf 97318524526761) (lf 97318524526761)) (node (lf 1728707) (lf 8634085150467459645526) (lf 1728707) (lf 1728707)) (node (lf 16577781975) (lf 7969849211738563002400) (lf 16577781975) (lf 16577781975))) (node (node (lf 14966595743) (lf 1035930178205564986) (lf 14966595743) (lf 14966595743)) (node (lf 8120606761) (lf 8634031084182186917932) (lf 8120606761) (lf 8120606761)) (node (lf 14832787659) (lf 1103500665894404116) (lf 14832787659) (lf 14832787659)) (node (lf 3227941) (lf 8191327254005001420868) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 155653) (lf 3309863) (lf 155653) (lf 155653)) (node (lf 14966579351) (lf 102263910498362) (lf 14966579351) (lf 14966579351)) (node (lf 1531963) (lf 963864886311043116) (lf 1531963) (lf 1531963)) (node (lf 14161633435) (lf 1103478675795738646) (lf 14161633435) (lf 14161633435))) (node (node (lf 614411) (lf 3375457) (lf 614411) (lf 614411)) (node (lf 10846892702916925472774) (lf 131948912345099) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13624729795) (lf 954868686333313088) (lf 13624729795) (lf 13624729795)) (node (lf 131407143526567) (lf 8191029983444245594120) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 11879456905) (lf 954848892238331932) (lf 11879456905) (lf 11879456905)) (node (lf 8633913991695816810634) (lf 8855274910680699322396) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 44535388872717) (lf 8633995066380284166208) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960495) (lf 7010555458514021908492) (lf 7449960495) (lf 7449960495))) (node (node (lf 14563942551) (lf 100067638861876) (lf 14563942551) (lf 14563942551)) (node (lf 132504104607919) (lf 7527136365566029725736) (lf 132504104607919) (lf 132504104607919)) (node (lf 48933972254741) (lf 1080981565830103126) (lf 48933972254741) (lf 48933972254741)) (node (lf 991321) (lf 8781532972581023940640) (lf 991321) (lf 991321)))) (node (node (node (lf 1204359) (lf 3424565) (lf 1204359) (lf 1204359)) (node (lf 10805813393) (lf 105562445381696) (lf 10805813393) (lf 10805813393)) (node (lf 4094124085) (lf 1053942380443287604) (lf 4094124085) (lf 4094124085)) (node (lf 1826911) (lf 1103486373316771876) (lf 1826911) (lf 1826911))) (node (node (lf 95118293082253) (lf 3539307) (lf 95118293082253) (lf 95118293082253)) (node (lf 8486322024707295297670) (lf 128652189565034) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 116561924366530) (lf 1035944474742407252) (lf 116561924366530) (lf 116561924366530)) (node (lf 8121098343) (lf 7231979435594699227144) (lf 8121098343) (lf 8121098343))) (node (node (lf 12013723795) (lf 85771236081692) (lf 12013723795) (lf 12013723795)) (node (lf 97318390292621) (lf 954848889621086236) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132676) (lf 1080969471202197568) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1657386792661942320) (lf 6272613642368306118676) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 102814874558611) (lf 98962757812235) (lf 102814874558611) (lf 102814874558611)) (node (lf 8855301943827363070096) (lf 8855401018067335692328) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 52232775720983) (lf 131949449314404) (lf 52232775720983) (lf 52232775720983)) (node (lf 3318163) (lf 7674728330355460833316) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 3277119) (lf 2483134469) (lf 2483134469)) (node (lf 11208532131) (lf 116557561495636) (lf 11208532131) (lf 11208532131)) (node (lf 106115691405471) (lf 8855301945472603127860) (lf 106115691405471) (lf 106115691405471)) (node (lf 1585320401457250336) (lf 1103489672657010736) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 253963) (lf 3416479) (lf 253963) (lf 253963)) (node (lf 2751766537) (lf 7527046286976412385308) (lf 2751766537) (lf 2751766537)) (node (lf 5436399685) (lf 128655075246186) (lf 5436399685) (lf 5436399685)) (node (lf 61030076604459) (lf 6272559594774731063308) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 117108525670547) (lf 1053934681110429736) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449485359) (lf 1035913684256079900) (lf 7449485359) (lf 7449485359)) (node (lf 1712209) (lf 1035940071327170636) (lf 1712209) (lf 1712209)) (node (lf 811059) (lf 7674728322658879438870) (lf 811059) (lf 811059))) (node (node (lf 10478020865789331144716) (lf 105565330604043) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 3557187621) (lf 810742497637990444) (lf 3557187621) (lf 3557187621)) (node (lf 135804653068439) (lf 1103496267042521096) (lf 135804653068439) (lf 135804653068439)) (node (lf 3260687) (lf 7674728333653995716650) (lf 3260687) (lf 3260687)))) (node (node (node (lf 188423) (lf 3440973) (lf 188423) (lf 188423)) (node (lf 55528894341157) (lf 117657073287254) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362575905) (lf 8855401024664405458996) (lf 4362575905) (lf 4362575905)) (node (lf 7181492323) (lf 1103500669249847366) (lf 7181492323) (lf 7181492323))) (node (node (lf 1187857) (lf 128651921014795) (lf 1187857) (lf 1187857)) (node (lf 58827026571307) (lf 8486313007608072929308) (lf 58827026571307) (lf 58827026571307)) (node (lf 729169) (lf 8855401027962940342330) (lf 729169) (lf 729169)) (node (lf 1062978719843958954) (lf 8781343810401557757964) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1252047976952643590) (lf 954857684640038923) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 16040583343) (lf 8486313014205142695976) (lf 16040583343) (lf 16040583343)) (node (lf 1728595) (lf 8855446078252865290324) (lf 1728595) (lf 1728595)) (node (lf 958565) (lf 7674611231267590848538) (lf 958565) (lf 958565))) (node (node (lf 4228128799) (lf 12214919288) (lf 4228128799) (lf 4228128799)) (node (lf 105015642742935) (lf 864785693166534700) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769429) (lf 1103512759985618956) (lf 66526963769429) (lf 66526963769429)) (node (lf 3391773) (lf 7969876249829001691198) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 286731) (lf 3244331) (lf 286731) (lf 286731)) (node (lf 53328528793629) (lf 963875882702389312) (lf 53328528793629) (lf 53328528793629)) (node (lf 11584834534455803985946) (lf 1080958476085919788) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 120960373571738) (lf 1103500666028621846) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 1663115) (lf 3490145) (lf 1663115) (lf 1663115)) (node (lf 10847144907794593103878) (lf 8053882891) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15235375299) (lf 1035933479626129472) (lf 15235375299) (lf 15235375299)) (node (lf 131407143297191) (lf 7305631303900850290696) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14027202705) (lf 1008892087766876188) (lf 14027202705) (lf 14027202705)) (node (lf 26941055131685) (lf 7896071240443822080028) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495239061920055308) (lf 954868680830386240) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132507192058031) (lf 7453340366678639755276) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14563844233) (lf 864790088797028363) (lf 14563844233) (lf 14563844233)) (node (lf 106114751766673) (lf 864783494143279144) (lf 106114751766673) (lf 106114751766673)) (node (lf 12544308434414017740820) (lf 1080981566367072342) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1941725) (lf 7453232293481722200100) (lf 1941725) (lf 1941725)))) (node (node (node (lf 1335435) (lf 3211577) (lf 1335435) (lf 1335435)) (node (lf 123705863938193) (lf 112159514984524) (lf 123705863938193) (lf 123705863938193)) (node (lf 4362575917) (lf 7822257255745224917044) (lf 4362575917) (lf 4362575917)) (node (lf 15101321431) (lf 1103500666968145956) (lf 15101321431) (lf 15101321431))) (node (node (lf 112710479093893) (lf 3408241) (lf 112710479093893) (lf 112710479093893)) (node (lf 22542605918217) (lf 819747501627473948) (lf 22542605918217) (lf 22542605918217)) (node (lf 954875284410613892) (lf 117659958804566) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 843817) (lf 7674728314962298044424) (lf 843817) (lf 843817))) (node (node (lf 7748434236364146507923) (lf 810740301231980584) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 130304007577765) (lf 963856088875843612) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854107422429315212) (lf 1053947873974894656) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057660081) (lf 8191075026037589147668) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12550660251) (lf 1053941277911760948) (lf 12550660251) (lf 12550660251)) (node (lf 3557187603) (lf 1035920280117870632) (lf 3557187603) (lf 3557187603)) (node (lf 103367511432038939215151126) (lf 1103458883646619656) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178761) (lf 7674728331454972461094) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000343173) (lf 3440961) (lf 10000343173) (lf 10000343173)) (node (lf 11476983971) (lf 1080980468130512980) (lf 11476983971) (lf 11476983971)) (node (lf 105015911309471) (lf 918833286741590068) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025179297) (lf 1103503966308384816) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 647215) (lf 3539325) (lf 647215) (lf 647215)) (node (lf 335881) (lf 8486276978811053899804) (lf 335881) (lf 335881)) (node (lf 5973352519) (lf 864793389747929146) (lf 5973352519) (lf 5973352519)) (node (lf 1630361895557480490) (lf 7305577262904345001996) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14295474325) (lf 92368037412904) (lf 14295474325) (lf 14295474325)) (node (lf 4228243495) (lf 8264916056523206393896) (lf 4228243495) (lf 4228243495)) (node (lf 62128917192781) (lf 8634112166567665778764) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007267) (lf 7969930271034297679894) (lf 2007267) (lf 2007267))) (node (node (lf 86322065875085) (lf 116560447496276) (lf 86322065875085) (lf 86322065875085)) (node (lf 4094074901) (lf 918834391085056044) (lf 4094074901) (lf 4094074901)) (node (lf 9076798002144061571222) (lf 666609718516678668) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162391) (lf 7231979457584931782704) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1237127) (lf 3375445) (lf 1237127) (lf 1237127)) (node (lf 99517145063587) (lf 1035951068658057312) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115624206496) (lf 1008905280631341108) (lf 106115624206496) (lf 106115624206496)) (node (lf 15772442819) (lf 1103512764549021776) (lf 15772442819) (lf 15772442819))) (node (node (lf 5435957261) (lf 810733703893778460) (lf 5435957261) (lf 5435957261)) (node (lf 90068884478223274941366282) (lf 864791194482769948) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 1008908579166224442) (lf 1663051) (lf 1663051)) (node (lf 15906726061) (lf 7453205258689818394636) (lf 15906726061) (lf 15906726061))) (node (node (lf 14429642899) (lf 1008900883859898412) (lf 14429642899) (lf 14429642899)) (node (lf 62126769446957) (lf 864791195288076328) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430150867) (lf 1080980466318475348) (lf 14430150867) (lf 14430150867)) (node (lf 2007221) (lf 8191327230915257237530) (lf 2007221) (lf 2007221))) (node (node (lf 6375596059) (lf 864793392365174842) (lf 6375596059) (lf 6375596059)) (node (lf 1107989974220161190) (lf 864785694508711980) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14564384981) (lf 1103472078591655956) (lf 14564384981) (lf 14564384981)) (node (lf 3178785) (lf 7969930293024530235454) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 548899) (lf 3506477) (lf 548899) (lf 548899)) (node (lf 10625756950164884652048) (lf 105562445217856) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 105015911211163) (lf 1080958476622889004) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810637) (lf 1103478676466827296) (lf 1810637) (lf 1810637))) (node (node (lf 42334217805837) (lf 3457381) (lf 42334217805837) (lf 42334217805837)) (node (lf 127005338443943) (lf 1080990363735162982) (lf 127005338443943) (lf 127005338443943)) (node (lf 46734412128323) (lf 954875283403079756) (lf 46734412128323) (lf 46734412128323)) (node (lf 1071983720075411622) (lf 7453223270889304653832) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1812111379) (lf 1035913685262712860) (lf 1812111379) (lf 1812111379)) (node (lf 33538124898317) (lf 8633941003393546321948) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912724082829) (lf 8634040102376557953088) (lf 114912724082829) (lf 114912724082829)) (node (lf 131957436268718) (lf 7674755338759085572108) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 118757994446996) (lf 954862086109429812) (lf 118757994446996) (lf 118757994446996)) (node (lf 132504104607913) (lf 918826691014000680) (lf 132504104607913) (lf 132504104607913)) (node (lf 119311307415701) (lf 123153356193888) (lf 119311307415701) (lf 119311307415701)) (node (lf 210014640652350) (lf 7969759141945038684196) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 1597603) (lf 3359035) (lf 1597603) (lf 1597603)) (node (lf 15101075617) (lf 112159515148364) (lf 15101075617) (lf 15101075617)) (node (lf 4094009373) (lf 8855274923874838855732) (lf 4094009373) (lf 4094009373)) (node (lf 123160269340830) (lf 1103490771497566246) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 7526974222789667537028) (lf 3424627) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288670247) (lf 7895963154052764991516) (lf 3288670247) (lf 3288670247)) (node (lf 6912860231) (lf 123157516943456) (lf 6912860231) (lf 6912860231)) (node (lf 991333) (lf 8191246156226359771144) (lf 991333) (lf 991333))) (node (node (lf 29139004465157) (lf 918826692289069096) (lf 29139004465157) (lf 29139004465157)) (node (lf 1062946280693907620) (lf 963856090218020892) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6376005711) (lf 8486457149184428113996) (lf 6376005711) (lf 6376005711)) (node (lf 132507124760752) (lf 7453250299084138692628) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 18143888236565) (lf 1080962874132037643) (lf 18143888236565) (lf 18143888236565)) (node (lf 12148170899) (lf 8855473075661373751336) (lf 12148170899) (lf 12148170899)) (node (lf 135804653084887) (lf 1103472077786349576) (lf 135804653084887) (lf 135804653084887)) (node (lf 3293449) (lf 7969930279830390702118) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074117765) (lf 3227975) (lf 11074117765) (lf 11074117765)) (node (lf 15235113123) (lf 1008923973604081750) (lf 15235113123) (lf 15235113123)) (node (lf 864796144299262110) (lf 7896161325630509187124) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1013431976714764496) (lf 1103512763341062206) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1302673) (lf 3441023) (lf 1302673) (lf 1302673)) (node (lf 97318121808009) (lf 819754098697338908) (lf 97318121808009) (lf 97318121808009)) (node (lf 5973270537) (lf 918836585276473402) (lf 5973270537) (lf 5973270537)) (node (lf 130307900137643) (lf 8191020978444014092300) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 99516339626117) (lf 100067101990956) (lf 99516339626117) (lf 99516339626117)) (node (lf 11879702695) (lf 819754099502645288) (lf 11879702695) (lf 11879702695)) (node (lf 123709085556881) (lf 8265105231896812109908) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023635) (lf 7010483408616565243930) (lf 2023635) (lf 2023635))) (node (node (lf 720662262378037388) (lf 12214919268) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 99517816152213) (lf 1053942379906416684) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777753) (lf 1103472078054785036) (lf 1777753) (lf 1777753)) (node (lf 3293463) (lf 7969876242132420296752) (lf 3293463) (lf 3293463)))) (node (node (node (lf 9740061023700435124228) (lf 3490133) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 99517145063557) (lf 123154362990688) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953452704) (lf 98964100382772) (lf 12953452704) (lf 12953452704)) (node (lf 6778560549) (lf 5534653800828964536328) (lf 6778560549) (lf 6778560549))) (node (node (lf 3288604689) (lf 100066028249116) (lf 3288604689) (lf 3288604689)) (node (lf 102815948431523) (lf 100066027929628) (lf 102815948431523) (lf 102815948431523)) (node (lf 129206375243971) (lf 102262635266106) (lf 129206375243971) (lf 129206375243971)) (node (lf 1080994218401956012) (lf 7453232280287582666764) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 100615985488019) (lf 1053936877918584843) (lf 100615985488019) (lf 100615985488019)) (node (lf 91882494582086001678942224) (lf 100066833236008) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1761491) (lf 1053958869091172436) (lf 1761491) (lf 1761491)) (node (lf 974951) (lf 7453250305681208459296) (lf 974951) (lf 974951))) (node (node (lf 10805829787) (lf 102263641899066) (lf 10805829787) (lf 10805829787)) (node (lf 9076653868811560468630) (lf 918828890037256236) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967087315) (lf 1103489670777962516) (lf 14967087315) (lf 14967087315)) (node (lf 3293473) (lf 7969903274725300846660) (lf 3293473) (lf 3293473))))) (node (node (node (node (lf 1204357) (lf 3244337) (lf 1204357) (lf 1204357)) (node (lf 123705863954589) (lf 1053947873035026443) (lf 123705863954589) (lf 123705863954589)) (node (lf 104466155389082) (lf 963870387895713844) (lf 104466155389082) (lf 104466155389082)) (node (lf 15101304989) (lf 1103496268653133856) (lf 15101304989) (lf 15101304989))) (node (node (lf 81000834017453136196747268) (lf 3391851) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 6715398561535624495238) (lf 1080992562489983082) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5704818693) (lf 112162400829516) (lf 5704818693) (lf 5704818693)) (node (lf 7584145509) (lf 7231889363602151653384) (lf 7584145509) (lf 7584145509))) (node (node (lf 10403094675) (lf 1053928084040663068) (lf 10403094675) (lf 10403094675)) (node (lf 11068316686594672508940) (lf 8486421093999130017820) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 130306155323589) (lf 8634085138372831739968) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584211025) (lf 6272586620770541846548) (lf 7584211025) (lf 7584211025))) (node (node (lf 1269787) (lf 1008905281637974068) (lf 1269787) (lf 1269787)) (node (lf 8855301943827497320616) (lf 8634031081983163662376) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 9003002017000365523092) (lf 1080990361923141732) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3187075) (lf 7969786163542802956324) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409359877) (lf 3506491) (lf 1409359877) (lf 1409359877)) (node (lf 2617548835) (lf 1008922871206674443) (lf 2617548835) (lf 2617548835)) (node (lf 4362592287) (lf 7896071253637961613364) (lf 4362592287) (lf 4362592287)) (node (lf 53332689952801) (lf 1103478677137915946) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 139275) (lf 3187075) (lf 139275) (lf 139275)) (node (lf 26940786647049) (lf 6641602571436743295004) (lf 26940786647049) (lf 26940786647049)) (node (lf 117661100425350) (lf 128655075131492) (lf 117661100425350) (lf 117661100425350)) (node (lf 8121098281) (lf 5682263784414951669772) (lf 8121098281) (lf 8121098281))) (node (node (lf 10537312403) (lf 92365687947275) (lf 10537312403) (lf 10537312403)) (node (lf 1433647) (lf 1053928081826021404) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 8265105227498765598796) (lf 7449731147) (lf 7449731147)) (node (lf 974947) (lf 7305766419586253045782) (lf 974947) (lf 974947))) (node (node (lf 33537319477261) (lf 98964099989515) (lf 33537319477261) (lf 33537319477261)) (node (lf 12550824099) (lf 7084360466799689891884) (lf 12550824099) (lf 12550824099)) (node (lf 122609976631495) (lf 1103486371437723656) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293453) (lf 7674701312056231444522) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221798021) (lf 3195211) (lf 13221798021) (lf 13221798021)) (node (lf 55528894275619) (lf 1035945571099918422) (lf 55528894275619) (lf 55528894275619)) (node (lf 4362592317) (lf 954862085102796852) (lf 4362592317) (lf 4362592317)) (node (lf 1013430876934635680) (lf 1103500669115629636) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 1302663) (lf 85770966892555) (lf 1302663) (lf 1302663)) (node (lf 92919873962120) (lf 7822230220953321111580) (lf 92919873962120) (lf 92919873962120)) (node (lf 5436383241) (lf 8634031091878768312378) (lf 5436383241) (lf 5436383241)) (node (lf 129207851638955) (lf 6272586616372495335436) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7822230220957683957892) (lf 864785690750451723) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819226795) (lf 7822230227550390878248) (lf 12819226795) (lf 12819226795)) (node (lf 123159329734800) (lf 8855401042256591503444) (lf 123159329734800) (lf 123159329734800)) (node (lf 1728691) (lf 7453232287984164061210) (lf 1728691) (lf 1728691))) (node (node (lf 990879889489035404) (lf 126456052146278) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 134152566636692) (lf 837764096744439852) (lf 134152566636692) (lf 134152566636692)) (node (lf 6510288983) (lf 1103490769752735756) (lf 6510288983) (lf 6510288983)) (node (lf 3277083) (lf 8781623053369664536624) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1138699) (lf 3424599) (lf 1138699) (lf 1138699)) (node (lf 810740302977712260) (lf 126453166162020) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 13356277955) (lf 102266796015674) (lf 13356277955) (lf 13356277955)) (node (lf 7449927719) (lf 7453115184498247565320) (lf 7449927719) (lf 7449927719))) (node (node (lf 10805715085) (lf 864776899690758172) (lf 10805715085) (lf 10805715085)) (node (lf 129205167055019) (lf 7822257242551085383708) (lf 129205167055019) (lf 129205167055019)) (node (lf 1679437) (lf 1080966173204283450) (lf 1679437) (lf 1679437)) (node (lf 7584211023) (lf 7305676342096147333132) (lf 7584211023) (lf 7584211023))) (node (node (lf 10805764245) (lf 94567060668460) (lf 10805764245) (lf 10805764245)) (node (lf 106114751783085) (lf 7084387486198430908456) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728659) (lf 8855446079352376918102) (lf 1728659) (lf 1728659)) (node (lf 16577781943) (lf 7305793446681575456800) (lf 16577781943) (lf 16577781943))) (node (node (lf 10671579287) (lf 1053944574500093963) (lf 10671579287) (lf 10671579287)) (node (lf 8120705065) (lf 954857687056285740) (lf 8120705065) (lf 8120705065)) (node (lf 14832787611) (lf 1103503964429336596) (lf 14832787611) (lf 14832787611)) (node (lf 3162407) (lf 7969930297422576746566) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 286725) (lf 3326247) (lf 286725) (lf 286725)) (node (lf 14966841503) (lf 918839886428602432) (lf 14966841503) (lf 14966841503)) (node (lf 34638576050203) (lf 1008900882584829996) (lf 34638576050203) (lf 34638576050203)) (node (lf 122060556353738) (lf 1103489670912180246) (lf 122060556353738) (lf 122060556353738))) (node (node (lf 1155211) (lf 3408225) (lf 1155211) (lf 1155211)) (node (lf 88859811084653856798556166) (lf 131950724382820) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14161600707) (lf 963875885588070464) (lf 14161600707) (lf 14161600707)) (node (lf 127008828350631) (lf 5903651732698609958920) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 14026940553) (lf 963856091224653852) (lf 14026940553) (lf 14026940553)) (node (lf 8633913990596238000266) (lf 837755300651417628) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1495239061920104516) (lf 918839885153534016) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 110620845065368920025317422) (lf 7453277316283856453644) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14563860617) (lf 837768490630152203) (lf 14563860617) (lf 14563860617)) (node (lf 106114751766697) (lf 7822284270745919422504) (lf 106114751766697) (lf 106114751766697)) (node (lf 12544308436063486623812) (lf 117655798054998) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 25502318652) (lf 8191246169420499304480) (lf 25502318652) (lf 25502318652)))) (node (node (node (lf 1335431) (lf 3506485) (lf 1335431) (lf 1335431)) (node (lf 12953329821) (lf 963882479772155980) (lf 12953329821) (lf 12953329821)) (node (lf 4094124077) (lf 1080963978207559732) (lf 4094124077) (lf 4094124077)) (node (lf 6510338135) (lf 1103489671851704356) (lf 6510338135) (lf 6510338135))) (node (node (lf 112710479126669) (lf 3285391) (lf 112710479126669) (lf 112710479126669)) (node (lf 1384489) (lf 131950456012912) (lf 1384489) (lf 1384489)) (node (lf 954875284410613892) (lf 1053958873251922004) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 925799) (lf 7305766411889671651336) (lf 925799) (lf 925799))) (node (node (lf 14161207443) (lf 774711497837576203) (lf 14161207443) (lf 14161207443)) (node (lf 95119232770189) (lf 8634031075386093895708) (lf 95119232770189) (lf 95119232770189)) (node (lf 8117504253868195217548) (lf 105561170149440) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192107217) (lf 7010483405318030360596) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10537361555) (lf 98965375451188) (lf 10537361555) (lf 10537361555)) (node (lf 1466419) (lf 963862687287787560) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 1053968764695822438) (lf 48934106488855) (lf 48934106488855)) (node (lf 3416479) (lf 7453277330577507614758) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630618117) (lf 3309887) (lf 4630618117) (lf 4630618117)) (node (lf 11476967587) (lf 1035944471588290644) (lf 11476967587) (lf 11476967587)) (node (lf 106115691372719) (lf 864790092555223092) (lf 106115691372719) (lf 106115691372719)) (node (lf 1585320401054597152) (lf 1103490772168654896) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 385035) (lf 3441021) (lf 385035) (lf 385035)) (node (lf 3288670217) (lf 7822194192156302082076) (lf 3288670217) (lf 3288670217)) (node (lf 5973270597) (lf 131953610129520) (lf 5973270597) (lf 5973270597)) (node (lf 1630363545429098570) (lf 6493920523659648335884) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 117110136283283) (lf 1080956277062172679) (lf 117110136283283) (lf 117110136283283)) (node (lf 3154468903) (lf 1053928082765594652) (lf 3154468903) (lf 3154468903)) (node (lf 6510223439) (lf 1053954470105088076) (lf 6510223439) (lf 6510223439)) (node (lf 679987) (lf 7969876227838769135638) (lf 679987) (lf 679987))) (node (node (lf 10478020867438799912972) (lf 105565331218496) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 3557187605) (lf 8633886968994110799916) (lf 3557187605) (lf 3557187605)) (node (lf 135804116066455) (lf 1103500665089097736) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293455) (lf 8191246174918057443370) (lf 3293455) (lf 3293455)))) (node (node (node (lf 319495) (lf 3457357) (lf 319495) (lf 319495)) (node (lf 55528894275589) (lf 123154362826848) (lf 55528894275589) (lf 55528894275589)) (node (lf 4362477601) (lf 963869284357554228) (lf 4362477601) (lf 4362477601)) (node (lf 15772475619) (lf 1103503967784779846) (lf 15772475619) (lf 15772475619))) (node (node (lf 1140957193) (lf 756690508633669660) (lf 1140957193) (lf 1140957193)) (node (lf 58826892337187) (lf 8633886960198017777692) (lf 58826892337187) (lf 58826892337187)) (node (lf 5973352457) (lf 963872582892437562) (lf 5973352457) (lf 5973352457)) (node (lf 1071985919098699946) (lf 6272613637970259607564) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1252047977422446598) (lf 954857688331354156) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 1450033) (lf 8633886966795087544360) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 1008922872817385556) (lf 5839167571) (lf 5839167571)) (node (lf 958549) (lf 7969876230037792391194) (lf 958549) (lf 958549))) (node (node (lf 6375612447) (lf 12214796299) (lf 6375612447) (lf 6375612447)) (node (lf 135802505322663) (lf 8486367059599694495788) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901717) (lf 1103464382010146836) (lf 8120901717) (lf 8120901717)) (node (lf 3440925) (lf 7674737351848366751806) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 548875) (lf 3309867) (lf 548875) (lf 548875)) (node (lf 53328528777233) (lf 1008911878976176192) (lf 53328528777233) (lf 53328528777233)) (node (lf 11584825526706189451290) (lf 94566053871660) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 122059885199514) (lf 1103469879971020826) (lf 122059885199514) (lf 122059885199514))) (node (node (lf 1155085) (lf 3514795) (lf 1155085) (lf 1155085)) (node (lf 100616656707747) (lf 9329115236) (lf 100616656707747) (lf 100616656707747)) (node (lf 8338874188302428700867) (lf 1053947878135644224) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805189808295) (lf 7453205256490795139080) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7674638256168252833928) (lf 85770967482396) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 26941055131661) (lf 8265006121918684200988) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082885) (lf 8634031095177303195712) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407411994799) (lf 7453367388276404027404) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14563942537) (lf 864790093830291508) (lf 14563942537) (lf 14563942537)) (node (lf 132504104607917) (lf 8486367057400671240232) (lf 132504104607917) (lf 132504104607917)) (node (lf 12544308436063486509076) (lf 1035951066443448416) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16376496348) (lf 7010528450110397169700) (lf 16376496348) (lf 16376496348)))) (node (node (node (lf 1597579) (lf 3227961) (lf 1597579) (lf 1597579)) (node (lf 123708011454621) (lf 1053954470104891403) (lf 123708011454621) (lf 123708011454621)) (node (lf 4362575901) (lf 8264979113515059462196) (lf 4362575901) (lf 4362575901)) (node (lf 15101321375) (lf 1103503965503078436) (lf 15101321375) (lf 15101321375))) (node (node (lf 112711552835717) (lf 3457393) (lf 112711552835717) (lf 112711552835717)) (node (lf 2751782949) (lf 6862945485923151052828) (lf 2751782949) (lf 2751782949)) (node (lf 116561924366468) (lf 1035945574254035030) (lf 116561924366468) (lf 116561924366468)) (node (lf 8121098341) (lf 7969876220142187741192) (lf 8121098341) (lf 8121098341))) (node (node (lf 1220629) (lf 100066833522728) (lf 1220629) (lf 1220629)) (node (lf 130304007577741) (lf 8486466129995403804700) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898083468) (lf 1080969471739166784) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507124990160) (lf 8781370836397368541204) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 12550627475) (lf 1053941275965161483) (lf 12550627475) (lf 12550627475)) (node (lf 12282405043) (lf 1053934678895788072) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215052822) (lf 1103463281693196296) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3211529) (lf 7969876236634862157862) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074084997) (lf 3522881) (lf 11074084997) (lf 11074084997)) (node (lf 12013854883) (lf 116557293224020) (lf 12013854883) (lf 12013854883)) (node (lf 7084410014100092207262) (lf 8486421107193269551156) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 123710025113761) (lf 1071953476190060592) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 81605370723245044590002182) (lf 3359103) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318121824421) (lf 8633850931400998748188) (lf 97318121824421) (lf 97318121824421)) (node (lf 663623) (lf 8633941019886220738618) (lf 663623) (lf 663623)) (node (lf 131407546245347) (lf 7453151215494289850380) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 12147925125) (lf 92368305848360) (lf 12147925125) (lf 12147925125)) (node (lf 7449468967) (lf 774711501595705384) (lf 7449468967) (lf 7449468967)) (node (lf 7584096337) (lf 1035940072535146572) (lf 7584096337) (lf 7584096337)) (node (lf 2007251) (lf 8191327228716233981974) (lf 2007251) (lf 2007251))) (node (node (lf 88521223348365) (lf 117659959091286) (lf 88521223348365) (lf 88521223348365)) (node (lf 3557072917) (lf 954863188104085548) (lf 3557072917) (lf 3557072917)) (node (lf 9076770979996205891734) (lf 1103463281961631756) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3211543) (lf 7969849220534656024624) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1368199) (lf 3391829) (lf 1368199) (lf 1368199)) (node (lf 99517413499043) (lf 1035951068926492768) (lf 99517413499043) (lf 99517413499043)) (node (lf 12953567408) (lf 1035926877187637300) (lf 12953567408) (lf 12953567408)) (node (lf 15772442787) (lf 1103503968992739416) (lf 15772442787) (lf 15772442787))) (node (node (lf 2214731785) (lf 810733698323546123) (lf 2214731785) (lf 2214731785)) (node (lf 90068884532267569981440010) (lf 918834390011314204) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291179273090748661770) (lf 1035930175722520634) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177933) (lf 6272631652368769122316) (lf 16175177933) (lf 16175177933))) (node (node (lf 12282224791) (lf 94564711235595) (lf 12282224791) (lf 12282224791)) (node (lf 62126769446953) (lf 954863187835650088) (lf 62126769446953) (lf 62126769446953)) (node (lf 1745107) (lf 116556286427220) (lf 1745107) (lf 1745107)) (node (lf 2023543) (lf 6272631663363885400096) (lf 2023543) (lf 2023543))) (node (node (lf 4228112407) (lf 918836587893719098) (lf 4228112407) (lf 4228112407)) (node (lf 1107989974220161174) (lf 918828888695078956) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101272279) (lf 1103473178103300116) (lf 15101272279) (lf 15101272279)) (node (lf 3211553) (lf 8191327250706466537534) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522861) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10625756967207516225552) (lf 1035933476472012864) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 102816351084699) (lf 864791196093382708) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810589) (lf 1103486373048336416) (lf 1810589) (lf 1810589))) (node (node (lf 80999653353768227677749252) (lf 3506533) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 127005875314855) (lf 126452897874022) (lf 127005875314855) (lf 127005875314855)) (node (lf 5704884293) (lf 112162400665676) (lf 5704884293) (lf 5704884293)) (node (lf 1108012517094375590) (lf 6494001586253917896712) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1812127763) (lf 1035913685531148316) (lf 1812127763) (lf 1812127763)) (node (lf 26941055082509) (lf 8855301932278463594524) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 8855401031261475225664) (lf 112713566560397) (lf 112713566560397)) (node (lf 131957436235950) (lf 8191264172823892541452) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 118757323341960) (lf 954862086377865268) (lf 118757323341960) (lf 118757323341960)) (node (lf 132503030800529) (lf 7896161319033439420456) (lf 132503030800529) (lf 132503030800529)) (node (lf 9003002018649834406084) (lf 1035951067651424352) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 210014640521278) (lf 8191120070829955956772) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123708011454609) (lf 963886877550231636) (lf 123708011454609) (lf 123708011454609)) (node (lf 1564735) (lf 837768494790950964) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 1103496269055787046) (lf 1843297) (lf 1843297))) (node (node (lf 7527046280383705464964) (lf 3506547) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 2751782921) (lf 756690506016423964) (lf 2751782921) (lf 2751782921)) (node (lf 6912925767) (lf 1053965470321688672) (lf 6912925767) (lf 6912925767)) (node (lf 8120999977) (lf 7969930263337716285448) (lf 8120999977) (lf 8120999977))) (node (node (lf 46731190509573) (lf 954855489308098600) (lf 46731190509573) (lf 46731190509573)) (node (lf 1062946280693907596) (lf 1008892085149630492) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449747535) (lf 8634031101774372962380) (lf 7449747535) (lf 7449747535)) (node (lf 132506990543024) (lf 7969759133148945661972) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 18143888236557) (lf 1080962875944468532) (lf 18143888236557) (lf 18143888236557)) (node (lf 12550856883) (lf 1035920281325846568) (lf 12550856883) (lf 12550856883)) (node (lf 122610110881943) (lf 1103473177297993736) (lf 122610110881943) (lf 122610110881943)) (node (lf 3178765) (lf 8191327237512327004198) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221601413) (lf 3260743) (lf 13221601413) (lf 13221601413)) (node (lf 8338730055520019054755) (lf 117656804687958) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 864796144030826654) (lf 8265096207105371308084) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1013431976714764448) (lf 1103490773510832196) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 1433745) (lf 3473791) (lf 1433745) (lf 1433745)) (node (lf 792726454291169416) (lf 6862999529118679597084) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 581641) (lf 918836586618650682) (lf 581641) (lf 581641)) (node (lf 131407411962059) (lf 8781316788803793485836) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 117108525670533) (lf 837764092583575563) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819243183) (lf 6862999535715749363752) (lf 12819243183) (lf 12819243183)) (node (lf 132505178579089) (lf 963886875201421396) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023603) (lf 7453205266386399789082) (lf 2023603) (lf 2023603))) (node (node (lf 990879889489084564) (lf 12214632459) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 134152566751396) (lf 100067101835308) (lf 134152566751396) (lf 134152566751396)) (node (lf 53332287348821) (lf 1103478675124649996) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326231) (lf 8781532981377116962864) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11342520453) (lf 3539285) (lf 11342520453) (lf 11342520453)) (node (lf 99517413499013) (lf 123154631426144) (lf 99517413499013) (lf 99517413499013)) (node (lf 4765294659) (lf 1035926878395613236) (lf 4765294659) (lf 4765294659)) (node (lf 13134604253569890156580) (lf 5682227753418909384712) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 5436088337) (lf 837755296490422283) (lf 5436088337) (lf 5436088337)) (node (lf 129204227498147) (lf 1053942378832674844) (lf 129204227498147) (lf 129204227498147)) (node (lf 15772262603) (lf 1035930176930496570) (lf 15772262603) (lf 15772262603)) (node (lf 1957999) (lf 6494019602851450667020) (lf 1957999) (lf 1957999))) (node (node (lf 118209782145171) (lf 1053936880133685292) (lf 118209782145171) (lf 118209782145171)) (node (lf 91882494649641645491159056) (lf 1035927981128466472) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14430134467) (lf 1080980466855444564) (lf 14430134467) (lf 14430134467)) (node (lf 974935) (lf 7969786161343779700768) (lf 974935) (lf 974935))) (node (node (lf 10805829783) (lf 102261292744715) (lf 10805829783) (lf 10805829783)) (node (lf 4362510377) (lf 8265096202707324796972) (lf 4362510377) (lf 4362510377)) (node (lf 14967087307) (lf 1103490770289606676) (lf 14967087307) (lf 14967087307)) (node (lf 3178789) (lf 7969930296323065118788) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335429) (lf 3260721) (lf 1335429) (lf 1335429)) (node (lf 12953329823) (lf 1053947875249963072) (lf 12953329823) (lf 12953329823)) (node (lf 102816283967642) (lf 1008906384169500724) (lf 102816283967642) (lf 102816283967642)) (node (lf 14832804045) (lf 1103500666699710496) (lf 14832804045) (lf 14832804045))) (node (node (lf 86321394720901) (lf 3441003) (lf 86321394720901) (lf 86321394720901)) (node (lf 8486285992611741450374) (lf 1080992560946429963) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 55531042086981) (lf 963886880704348244) (lf 55531042086981) (lf 55531042086981)) (node (lf 8121016421) (lf 7305676339897124077576) (lf 8121016421) (lf 8121016421))) (node (node (lf 12013707411) (lf 1080949679992307723) (lf 12013707411) (lf 12013707411)) (node (lf 11068316684945203691532) (lf 8633995046589074866204) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 114912724033677) (lf 1008911877701107776) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584210993) (lf 7010456383720266088468) (lf 7584210993) (lf 7584210993))) (node (node (lf 10404224882845061103626) (lf 1008905281906409524) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 8855234388183685070992) (lf 954855488033030184) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9003002018649834291348) (lf 126451891093604) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3195139) (lf 7231979450987862016036) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483101701) (lf 3522875) (lf 2483101701) (lf 2483101701)) (node (lf 2885984291) (lf 1008922874092453972) (lf 2885984291) (lf 2885984291)) (node (lf 11732417495893935505438) (lf 8265006135112823734324) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332287299617) (lf 1103489672254357546) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 253969) (lf 3219847) (lf 253969) (lf 253969)) (node (lf 3288670245) (lf 819749700650762268) (lf 3288670245) (lf 3288670245)) (node (lf 126457193447558) (lf 131953610063972) (lf 126457193447558) (lf 126457193447558)) (node (lf 925737) (lf 5903624713299868942348) (lf 925737) (lf 925737))) (node (node (lf 12147925139) (lf 92368305684520) (lf 12147925139) (lf 12147925139)) (node (lf 3288719403) (lf 1080949679992897564) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 963882478497087564) (lf 6375989319) (lf 6375989319)) (node (lf 974931) (lf 7969849206241004863510) (lf 974931) (lf 974931))) (node (node (lf 33537050976269) (lf 98965375615028) (lf 33537050976269) (lf 33537050976269)) (node (lf 12550824083) (lf 7527082324569524437036) (lf 12550824083) (lf 12550824083)) (node (lf 118211661586583) (lf 1103489669972656136) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162383) (lf 7969849217236121141290) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7231862348606289805445) (lf 3342667) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 29140078370853) (lf 1053959967663112203) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592305) (lf 963869283015376948) (lf 4362592305) (lf 4362592305)) (node (lf 1859683) (lf 1103503967650562116) (lf 1859683) (lf 1859683))) (node (node (lf 1433735) (lf 98965106622475) (lf 1433735) (lf 1433735)) (node (lf 96768366002312) (lf 7896017197248293535772) (lf 96768366002312) (lf 96768366002312)) (node (lf 729157) (lf 8855392020763685584954) (lf 729157) (lf 729157)) (node (lf 1071986469458690250) (lf 7010456379322219577356) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1237015) (lf 864785695783780396) (lf 1237015) (lf 1237015)) (node (lf 16040452267) (lf 7896017203845363302440) (lf 16040452267) (lf 16040452267)) (node (lf 131955422757008) (lf 963886876543598676) (lf 131955422757008) (lf 131955422757008)) (node (lf 1108019663920054450) (lf 7231889373497756303386) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1302559) (lf 128655075401834) (lf 1302559) (lf 1302559)) (node (lf 105015642841255) (lf 7527136367765052981292) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526963769431) (lf 1103496267310956556) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293467) (lf 7305793463174249873470) (lf 3293467) (lf 3293467)))) (node (node (node (lf 106507) (lf 3490135) (lf 106507) (lf 106507)) (node (lf 810742502000967812) (lf 128649974808587) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13624713411) (lf 1035930181091246138) (lf 13624713411) (lf 13624713411)) (node (lf 6912794663) (lf 8781280757807751200776) (lf 6912794663) (lf 6912794663))) (node (node (lf 11879456909) (lf 918820095219302428) (lf 11879456909) (lf 11879456909)) (node (lf 129205167022243) (lf 8264979100320919928860) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388921925) (lf 7822338327135587500096) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449960551) (lf 7453250294686092181516) (lf 7449960551) (lf 7449960551))) (node (node (lf 10134659209) (lf 94566053412875) (lf 10134659209) (lf 10134659209)) (node (lf 132503030849709) (lf 7896044225443127574568) (lf 132503030849709) (lf 132503030849709)) (node (lf 1744981) (lf 1008923972329013334) (lf 1744981) (lf 1744981)) (node (lf 16577650871) (lf 7674728328156437577760) (lf 16577650871) (lf 16577650871))) (node (node (lf 12819095707) (lf 1053944576715079738) (lf 12819095707) (lf 12819095707)) (node (lf 171528109326376) (lf 963864884968865836) (lf 171528109326376) (lf 171528109326376)) (node (lf 14832722075) (lf 1103512760522489876) (lf 14832722075) (lf 14832722075)) (node (lf 3211559) (lf 8191327255104513048646) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 548869) (lf 3162411) (lf 548869) (lf 548869)) (node (lf 8191210140627843104918) (lf 954868683447631936) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11584834534455804051498) (lf 1035922479141126188) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 122060556353690) (lf 1103490770423824406) (lf 122060556353690) (lf 122060556353690))) (node (node (lf 1269899) (lf 3440993) (lf 1269899) (lf 1269899)) (node (lf 10847144904496058220550) (lf 8053882887) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15235342531) (lf 1008911881861857344) (lf 15235342531) (lf 15235342531)) (node (lf 135805726941383) (lf 7305604282303086018568) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 11879587985) (lf 963856091493089308) (lf 11879587985) (lf 11879587985)) (node (lf 8633913991695749628042) (lf 7527136358968959959068) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1495239061920104460) (lf 7896161332227578953792) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132507192090855) (lf 7969786150348663422988) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10805747849) (lf 837768496066019380) (lf 10805747849) (lf 10805747849)) (node (lf 97318390276241) (lf 7896071247040891846696) (lf 97318390276241) (lf 97318390276241)) (node (lf 12544308436063486623764) (lf 1035945570093285462) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007277) (lf 8191327234213792120864) (lf 2007277) (lf 2007277)))) (node (node (node (lf 1597575) (lf 3522869) (lf 1597575) (lf 1597575)) (node (lf 15100813469) (lf 1008918476045942860) (lf 15100813469) (lf 15100813469)) (node (lf 4094124061) (lf 100067638706228) (lf 4094124061) (lf 4094124061)) (node (lf 6376054815) (lf 1103490771363348516) (lf 6376054815) (lf 6376054815))) (node (node (lf 112711552868493) (lf 3309935) (lf 112711552868493) (lf 112711552868493)) (node (lf 26940786663461) (lf 131950724448368) (lf 26940786663461) (lf 26940786663461)) (node (lf 112163408068740) (lf 1080980471016194132) (lf 112163408068740) (lf 112163408068740)) (node (lf 991335) (lf 7674701293364533772296) (lf 991335) (lf 991335))) (node (node (lf 12013756563) (lf 774711504212951080) (lf 12013756563) (lf 12013756563)) (node (lf 130303739125901) (lf 8855392004271011168284) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707800064226900869260) (lf 8634112159970596012096) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507192107185) (lf 7453205263087864905748) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12550643867) (lf 1035926879402246196) (lf 12550643867) (lf 12550643867)) (node (lf 3959857203) (lf 8634085125178692206632) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 1080990362460094566) (lf 52232641372183) (lf 52232641372183)) (node (lf 3482023) (lf 7231979452087373643814) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483200005) (lf 3350935) (lf 2483200005) (lf 2483200005)) (node (lf 12013838499) (lf 1053958870097805396) (lf 12013838499) (lf 12013838499)) (node (lf 106115691372703) (lf 7822338320538517733428) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025212113) (lf 1103496269726875696) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 385055) (lf 3473789) (lf 385055) (lf 385055)) (node (lf 401449) (lf 7895981168451274506268) (lf 401449) (lf 401449)) (node (lf 581701) (lf 7822284280641524072506) (lf 581701) (lf 581701)) (node (lf 1630363545429098538) (lf 7010429357724455305228) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10537312389) (lf 1080956277062172683) (lf 10537312389) (lf 10537312389)) (node (lf 4228243499) (lf 1080949680529866780) (lf 4228243499) (lf 4228243499)) (node (lf 6510223437) (lf 1080976068271964236) (lf 6510223437) (lf 6510223437)) (node (lf 13651122103079349665842) (lf 7969885235038023893014) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 88521223397525) (lf 112162400985164) (lf 88521223397525) (lf 88521223397525)) (node (lf 33538661834789) (lf 810742498980167724) (lf 33538661834789) (lf 33538661834789)) (node (lf 9076798002144061571270) (lf 1103503963624030216) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326223) (lf 7674755355251759988778) (lf 3326223) (lf 3326223)))) (node (node (node (lf 581639) (lf 3490125) (lf 581639) (lf 581639)) (node (lf 88253503491431971867082756) (lf 123152013983755) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11806208975238779502624) (lf 1008905279289163828) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 15504007363) (lf 1103512763877933126) (lf 15504007363) (lf 15504007363))) (node (node (lf 2214731789) (lf 774704900767711243) (lf 2214731789) (lf 2214731789)) (node (lf 58827831877675) (lf 810733702887145500) (lf 58827831877675) (lf 58827831877675)) (node (lf 663561) (lf 1008908577824047162) (lf 663561) (lf 663561)) (node (lf 16175177963) (lf 7010483400919983849484) (lf 16175177963) (lf 16175177963))) (node (node (lf 10256777031044682629126) (lf 963864887586111532) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 35737416605737) (lf 8855247895680004816936) (lf 35737416605737) (lf 35737416605737)) (node (lf 5704933443) (lf 1035944469373681748) (lf 5704933443) (lf 5704933443)) (node (lf 958517) (lf 7969885237237047148570) (lf 958517) (lf 958517))) (node (node (lf 2080595991) (lf 12214952056) (lf 2080595991) (lf 2080595991)) (node (lf 135802505322647) (lf 8633941012189639344172) (lf 135802505322647) (lf 135802505322647)) (node (lf 8120967257) (lf 1103466581033435156) (lf 8120967257) (lf 8120967257)) (node (lf 3490077) (lf 7969885257028256448574) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 286739) (lf 3375405) (lf 286739) (lf 286739)) (node (lf 53330676293661) (lf 105562176782400) (lf 53330676293661) (lf 53330676293661)) (node (lf 105015911276715) (lf 1035922480349102124) (lf 105015911276715) (lf 105015911276715)) (node (lf 1843421) (lf 1103489671180615706) (lf 1843421) (lf 1843421))) (node (node (lf 24740957921293) (lf 3375461) (lf 24740957921293) (lf 24740957921293)) (node (lf 127004935774371) (lf 1053968765702455398) (lf 127004935774371) (lf 127004935774371)) (node (lf 1613893) (lf 1080969475899916352) (lf 1613893) (lf 1613893)) (node (lf 1108016365720846534) (lf 8781370829800298774536) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1204243) (lf 85768618082315) (lf 1204243) (lf 1204243)) (node (lf 33538124898341) (lf 864776897073512476) (lf 33538124898341) (lf 33538124898341)) (node (lf 121510062301387) (lf 954868682172563520) (lf 121510062301387) (lf 121510062301387)) (node (lf 131957436268774) (lf 7969876222341210996748) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 87970997764232) (lf 918833285130780683) (lf 87970997764232) (lf 87970997764232)) (node (lf 132503030833297) (lf 8633941009990616088616) (lf 132503030833297) (lf 132503030833297)) (node (lf 117112149942421) (lf 1053965465221365856) (lf 117112149942421) (lf 117112149942421)) (node (lf 7449862207) (lf 7453250307880231714852) (lf 7449862207) (lf 7449862207)))) (node (node (node (lf 1335443) (lf 3277113) (lf 1335443) (lf 1335443)) (node (lf 12953329809) (lf 1053954472319729740) (lf 12953329809) (lf 12953329809)) (node (lf 4094074925) (lf 837768493448773684) (lf 4094074925) (lf 4094074925)) (node (lf 123710025162911) (lf 1103478676869480486) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 112711552966797) (lf 3482023) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288670247) (lf 7084306414808068325404) (lf 3288670247) (lf 3288670247)) (node (lf 1630279) (lf 1080981570527821910) (lf 1630279) (lf 1630279)) (node (lf 925797) (lf 7674737322161552801800) (lf 925797) (lf 925797))) (node (node (lf 46731190509587) (lf 100066833555496) (lf 46731190509587) (lf 46731190509587)) (node (lf 130303739076749) (lf 8634040082585348653084) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465227) (lf 7896161338824648720460) (lf 5436465227) (lf 5436465227)) (node (lf 132507124990128) (lf 7453223277486374420500) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 6862900449933387776138) (lf 1053941278180196404) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12550840499) (lf 1080956277062664232) (lf 12550840499) (lf 12550840499)) (node (lf 119311441748167) (lf 1103464381204840456) (lf 119311441748167) (lf 119311441748167)) (node (lf 3227913) (lf 7969885243834116915238) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221568645) (lf 3547567) (lf 13221568645) (lf 13221568645)) (node (lf 15235080355) (lf 116557561659476) (lf 15235080355) (lf 15235080355)) (node (lf 864796144299327662) (lf 8633995059783214399540) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 123709890961617) (lf 1103489673596534846) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1187979) (lf 3383707) (lf 1187979) (lf 1187979)) (node (lf 92919941079177) (lf 8855211860285916020764) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436399625) (lf 8855301948771138011194) (lf 5436399625) (lf 5436399625)) (node (lf 131407546245323) (lf 7674512144379207122956) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 14295408773) (lf 810742500255236140) (lf 14295408773) (lf 14295408773)) (node (lf 7449600047) (lf 8633850937998068514856) (lf 7449600047) (lf 7449600047)) (node (lf 6510223377) (lf 1053954471044661324) (lf 6510223377) (lf 6510223377)) (node (lf 2007219) (lf 8781623039076013375510) (lf 2007219) (lf 2007219))) (node (node (lf 121506840682645) (lf 123157517230176) (lf 121506840682645) (lf 121506840682645)) (node (lf 33538661720085) (lf 100067101671468) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002144061472918) (lf 1103466580496564236) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3227927) (lf 7305793455477668479024) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1630343) (lf 3424597) (lf 1630343) (lf 1630343)) (node (lf 99517413531813) (lf 1053965465221333003) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953567392) (lf 1053941275965554740) (lf 12953567392) (lf 12953567392)) (node (lf 1053968771877191842) (lf 1103512765085892696) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 3288473609) (lf 810733704162213916) (lf 3288473609) (lf 3288473609)) (node (lf 96218878664867) (lf 954863187030343708) (lf 96218878664867) (lf 96218878664867)) (node (lf 12175328513094792527882) (lf 1053944574500438074) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175177901) (lf 7453223273088327909388) (lf 16175177901) (lf 16175177901))) (node (node (lf 14429708439) (lf 94567328940076) (lf 14429708439) (lf 14429708439)) (node (lf 91880723694654925561987088) (lf 963870387090407464) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14295916739) (lf 8855473099850629562452) (lf 14295916739) (lf 14295916739)) (node (lf 991351) (lf 7453223284083444187168) (lf 991351) (lf 991351))) (node (node (lf 6375596055) (lf 954865381221548043) (lf 6375596055) (lf 6375596055)) (node (lf 1107986125593821334) (lf 8486421102795223040044) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101272277) (lf 1103478675661520916) (lf 15101272277) (lf 15101272277)) (node (lf 3244321) (lf 7674737355146901635140) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1106053) (lf 3178801) (lf 1106053) (lf 1106053)) (node (lf 10805829789) (lf 1035933476740448320) (lf 10805829789) (lf 10805829789)) (node (lf 104466155454634) (lf 918834391621926964) (lf 104466155454634) (lf 104466155454634)) (node (lf 15101305045) (lf 1103489671583268896) (lf 15101305045) (lf 15101305045))) (node (node (lf 81000833945388945089052676) (lf 3539301) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 127005875298467) (lf 126451891093515) (lf 127005875298467) (lf 127005875298467)) (node (lf 6778626117) (lf 1035940076695896140) (lf 6778626117) (lf 6778626117)) (node (lf 1108016365720617126) (lf 7453232278088559411208) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 3422740499) (lf 1053928083772227612) (lf 3422740499) (lf 3422740499)) (node (lf 33538124849165) (lf 864776898415689756) (lf 33538124849165) (lf 33538124849165)) (node (lf 130305886871693) (lf 963875881427320896) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407344877742) (lf 8781559983183671934988) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118757994446984) (lf 963869285364187188) (lf 118757994446984) (lf 118757994446984)) (node (lf 132504104607889) (lf 8265096200508301541416) (lf 132504104607889) (lf 132504104607889)) (node (lf 9003002018649834406036) (lf 1053965466160939104) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 210014103650366) (lf 8781415881189735350308) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 1089541) (lf 3440955) (lf 1089541) (lf 1089541)) (node (lf 8265006124671624773776) (lf 963886877818667092) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35738356244527) (lf 7527136372163099492404) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332690018385) (lf 1103500667102363686) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 7527046286980976582794) (lf 3252619) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 335911) (lf 8486258964412544385052) (lf 335911) (lf 335911)) (node (lf 98531217821735768159698950) (lf 123157517107296) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 827433) (lf 8191327221019652587528) (lf 827433) (lf 827433))) (node (node (lf 46732801187861) (lf 963862688294420520) (lf 46732801187861) (lf 46732801187861)) (node (lf 1062944631225090188) (lf 1008892086491807772) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5302214727) (lf 8855392030659290234956) (lf 5302214727) (lf 5302214727)) (node (lf 974965) (lf 7969876226739257507860) (lf 974965) (lf 974965))) (node (node (lf 15944730714125) (lf 98964099989511) (lf 15944730714125) (lf 15944730714125)) (node (lf 12282388643) (lf 1053934679835361320) (lf 12282388643) (lf 12282388643)) (node (lf 135804250415303) (lf 1103475376321282056) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195149) (lf 7969786166841337839658) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074183301) (lf 3293511) (lf 11074183301) (lf 11074183301)) (node (lf 1351717) (lf 117654455762955) (lf 1351717) (lf 1351717)) (node (lf 860289795624386718) (lf 954862083760619572) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1013431976714698912) (lf 1103492972534120516) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1302667) (lf 3506559) (lf 1302667) (lf 1302667)) (node (lf 96768366002340) (lf 7084360458003596869660) (lf 96768366002340) (lf 96768366002340)) (node (lf 5973352517) (lf 8265096210403906191418) (lf 5973352517) (lf 5973352517)) (node (lf 131407411962027) (lf 5903651734897633214476) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 117110136348821) (lf 837764098019508268) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040468655) (lf 7084360464600666636328) (lf 16040468655) (lf 16040468655)) (node (lf 132506252353681) (lf 8486466160781729382484) (lf 132506252353681) (lf 132506252353681)) (node (lf 1859795) (lf 6272631660065350516762) (lf 1859795) (lf 1859795))) (node (node (lf 990879889489084556) (lf 12214952036) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 134152566751380) (lf 7084387488397454164012) (lf 134152566751380) (lf 134152566751380)) (node (lf 5973401685) (lf 1103486371706159116) (lf 5973401685) (lf 5973401685)) (node (lf 3195163) (lf 7969885249331675054128) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11342585993) (lf 3359063) (lf 11342585993) (lf 11342585993)) (node (lf 810742502202319010) (lf 126452897726564) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 5033730115) (lf 1053941276905127988) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 6272523563778688778248) (lf 1892455) (lf 1892455))) (node (node (lf 5436219409) (lf 837755301926486044) (lf 5436219409) (lf 5436219409)) (node (lf 129205167038635) (lf 100066028093468) (lf 129205167038635) (lf 129205167038635)) (node (lf 15772246211) (lf 8855491099955487916090) (lf 15772246211) (lf 15772246211)) (node (lf 7584211051) (lf 7010528436916257636364) (lf 7584211051) (lf 7584211051))) (node (node (lf 118209782210711) (lf 1080958476085461003) (lf 118209782210711) (lf 118209782210711)) (node (lf 91882494649641645356941328) (lf 1080963977402253352) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 14430134419) (lf 1008923970986836054) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 7231979448788838760480) (lf 7986798679) (lf 7986798679))) (node (node (lf 12819112095) (lf 102263910334522) (lf 12819112095) (lf 12819112095)) (node (lf 8120705077) (lf 954857685714108460) (lf 8120705077) (lf 8120705077)) (node (lf 14967087259) (lf 1103496267847827476) (lf 14967087259) (lf 14967087259)) (node (lf 3195173) (lf 8191291225207982391364) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597573) (lf 3309873) (lf 1597573) (lf 1597573)) (node (lf 15100813471) (lf 105561169854471) (lf 15100813471) (lf 15100813471)) (node (lf 855786745484361882) (lf 100067638542388) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14832803997) (lf 1103512761327796256) (lf 14832803997) (lf 14832803997))) (node (node (lf 95117487743109) (lf 3457387) (lf 95117487743109) (lf 95117487743109)) (node (lf 8486322021408760414342) (lf 1080992562758418538) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 117111747289283) (lf 1008922876978135124) (lf 117111747289283) (lf 117111747289283)) (node (lf 843877) (lf 7453250292487068925960) (lf 843877) (lf 843877))) (node (node (lf 14161191059) (lf 1080949681804935196) (lf 14161191059) (lf 14161191059)) (node (lf 11068316686594672459788) (lf 918820093944234012) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 130306155323533) (lf 1035933474257403968) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856716849) (lf 7453178241490100633620) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 102815008792731) (lf 98962757812231) (lf 102815008792731) (lf 102815008792731)) (node (lf 8855301943827497320592) (lf 8265105207707556298792) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1761367) (lf 1080992560946430052) (lf 1761367) (lf 1761367)) (node (lf 3252619) (lf 7453340379872779288612) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630585349) (lf 3162431) (lf 4630585349) (lf 4630585349)) (node (lf 2886000675) (lf 116557293060180) (lf 2886000675) (lf 2886000675)) (node (lf 106115691405495) (lf 864790091213045812) (lf 106115691405495) (lf 106115691405495)) (node (lf 1585320401457315920) (lf 1103490771766001706) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 385041) (lf 3375485) (lf 385041) (lf 385041)) (node (lf 2751766537) (lf 6862963500321660567580) (lf 2751766537) (lf 2751766537)) (node (lf 126458200121478) (lf 12214796388) (lf 126458200121478) (lf 126458200121478)) (node (lf 991273) (lf 6051198665889813790732) (lf 991273) (lf 991273))) (node (node (lf 14295408787) (lf 1035920282332479528) (lf 14295408787) (lf 14295408787)) (node (lf 3288719399) (lf 85769960849436) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 1008918473428697164) (lf 7449731143) (lf 7449731143)) (node (lf 974899) (lf 8191210135125922136086) (lf 974899) (lf 974899))) (node (node (lf 10478020867438799962132) (lf 102266796335162) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 6863008549520194945170) (lf 7822230229749414133804) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804653068487) (lf 1103490769484300296) (lf 135804653068487) (lf 135804653068487)) (node (lf 3211535) (lf 8781505956480817807402) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1105927) (lf 3375437) (lf 1105927) (lf 1105927)) (node (lf 55528357437477) (lf 1080981567373705302) (lf 55528357437477) (lf 55528357437477)) (node (lf 4362592289) (lf 8486466143189543338036) (lf 4362592289) (lf 4362592289)) (node (lf 6913040483) (lf 1103512763743715396) (lf 6913040483) (lf 6913040483))) (node (node (lf 1433759) (lf 123154362793995) (lf 1433759) (lf 1433759)) (node (lf 96768365985928) (lf 8264952078723155656732) (lf 96768365985928) (lf 96768365985928)) (node (lf 5973254153) (lf 954865383637680186) (lf 5973254153) (lf 5973254153)) (node (lf 1071986469458690218) (lf 7305604284502109274124) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1252017190627065862) (lf 918828887084204043) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12819226791) (lf 8264952085320225423400) (lf 12819226791) (lf 12819226791)) (node (lf 1080987069898653840) (lf 1008922871475208276) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2007157) (lf 7305676349792728727578) (lf 2007157) (lf 2007157))) (node (node (lf 2214846491) (lf 131953610252400) (lf 2214846491) (lf 2214846491)) (node (lf 105015642841239) (lf 7822284272944942678060) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120901719) (lf 1103500665357533196) (lf 8120901719) (lf 8120901719)) (node (lf 3326235) (lf 7453367415764194721854) (lf 3326235) (lf 3326235)))) (node (node (node (lf 221195) (lf 3318163) (lf 221195) (lf 221195)) (node (lf 810742502202318980) (lf 128652189450340) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 14161584323) (lf 102266796179514) (lf 14161584323) (lf 14161584323)) (node (lf 61029808136231) (lf 5682272789415183171592) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 14026940557) (lf 954848891969896476) (lf 14026940557) (lf 14026940557)) (node (lf 6862972516324592599178) (lf 837755299309240348) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921869) (lf 8265060184905422045248) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076833871) (lf 7674611223571009454092) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 14563860629) (lf 94567329103916) (lf 14563860629) (lf 14563860629)) (node (lf 106114751783081) (lf 8633913988392851816488) (lf 106114751783081) (lf 106114751783081)) (node (lf 48933972369477) (lf 1035945568885309526) (lf 48933972369477) (lf 48933972369477)) (node (lf 135805122822326) (lf 7969876233336327274528) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 14966579355) (lf 1080966174479351866) (lf 14966579355) (lf 14966579355)) (node (lf 171531867521064) (lf 8634040091381441675308) (lf 171531867521064) (lf 171531867521064)) (node (lf 14967005339) (lf 1103466581167652886) (lf 14967005339) (lf 14967005339)) (node (lf 3227943) (lf 8781623070961850581072) (lf 3227943) (lf 3227943)))))))
set_option maxRecDepth 524288 in
private def p42870 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x442417651898302172a8c3c35d0e2d461615390ac8f871c642b0428b80ca0a2a066c7c3019944062979100a307040c070518182160382877d0ef0131434603080cd00c243428bfc64b0b9945f607080fd020e076a89ad1350429459623c9164a2f70d148575179821645da428c85110b722f442d517781120d440705175871e03828b9c5ed0cb545b6036916ca2e3154439a516f83d201fc887516d86a603828b5c02501c145a601c8098a2cf03f439a47c78f8e03328b2c6c309dd210e06687c3114a210c21e51638f7a03328b0c0cd0f7a22ec40b846506e942c68588284a2bf03bc401515d80c20aac01e8072a2b7101421e51598f5e206a8abc34522ab0ae4401515381da0ac419f8802a2a311841ba514f8292076a860c34b10070184870887f10060a0c00780052181438603087b30fa643828a6c8a510851efe00a80cd0f7e1e72406c87f1019452e1ab8716a293091419a4859908e2162877d0ef0199451e1ab872ca28b03f41cc481f903e08428a1c0d3073145063d787b885d3101417450a180da428289fc35508a544f604082e8a27707f41f9513991a220d64618834a26f018407681e10422057c89ad0d70fdd44ce1af8452a263174c32a512f80d2012c08180788f77203443f87ba8f83021407e83290f8144b6119865aa257082423747a1901a005443f87a0a2530d4c14d512782f611ba892c6f50d3142861a990a0a2471bd434847c58f8a0332890c87d111a235a436c8c310d9447e21183a70811411e07f8734900f201c823836ea23b0a541f5511b845a11c288cc5510e61445e3ba86250f29429e8538472a22b05f41f75113844a076a853c0fb214d20ce1d384090f531ea441948cd919e233484851118e6a1c4a887c11502cd44360c082dca2170d9416e50eb81f243aa884c0cd0f7e2022883c8bb100d441611f867f0515440e45b87fe903f1fbc3d7c8b70f5d059e03180cd103e059a880c0f7019943fe467883286e7202486e83728f6f22f43db50fda1560dca80cc7470f0a406445850fba1ee1e5287cc761212243de3c290191199231646287848f83014c058479f819a1f043cf87ff051143d613482d6a1c70204032823f21c60bac3fe88bd101143ce1168472a1e3019487150ef8f7a22ec3da50ed81d20c541b950eb810a012405850e995962b8c1318b38a1cf080403580e0a1cb1f040664853916e214a871c23f05091f3e03190d28f37018c07782c5019a1ef43e0879b0f3e1eac3e790e180e6000c0af50df8f6e437645e8818a1b7022c07050d9903e033286bc8b70f9d207e3e788b70f811e8e3d1881ea14f02140e690a68f9722ec3e550d580c600f407690a980e6033485487aaa1a70334868c7c10f3e1f3c0af47db914a1f6a867c22508e5433622b81f708e5432e08a815ea193079c0af50c788ca0dba3fdc8bb0ff51f5e45e87d68f7f22f43df50c58f361fac10950c380ca0abc232828304221fec45d87ea8fa31f444528800a183057c03990bf8f9622ec3d550bd81c6038285dc10901c109fe044827ea173018c0af50b78f46200a85ac6c511372344461889aa1670d5407e80e0a163200c06687a30f8909fe1ad830284ef09dc00e827ea15f08fc14150ad86de42ae0668817215322ec3de50a780a202c2852c0d508ad428e036835f2143090c14d48ad80da0d7c121829c8f4f1e9c4564451809e4082227c45101be113a84fc23308e542761b18716a1370934127875ca0b7188482d50998ed21e3284bc2090c81425603b8196a12705c41f750918ede1e52847c14920f71dac83d508d821208da43bc8770f531ea445fc8bf0f09422e842863ea1131ddc25a85a8a0f70eb41eb48c18f0a190c83d88c0a10f1904842c8850f4b1e944608784a10741f43205081a07e00d2443c6410eca1594443886f0b0d41fe1028632a0fb21b483dc8c3110941e611190778296075283ac7690ad617ac30f814b0b2d41ce2a1872ca0e31da41d7815107ad41be309878c916722cc3a3506d8aaa1cc23f2c7e510df22e4437506b820e0e62834c5a910d6419e4678876a0cb106420d83bb0601208e45c8822a0c70e5c1c180e0a0c300bc018866ea0bf1884052822b03ad4176129835d0601416e11480a503ad41661ad82fea0af0d6418050558dd2184c27a8522a0a71d942eb85650b09414612382450839413e20c841d011209141ad8300a09b17042dd812a87ab1dac1ea504ba0963ad42668eb0a097138c2688eaea0930dcc3fd90479176205a41fc8bb107d12ee03784bd0ef212ea822c8a50fa1410e1d783d4a0831e1444888b9118940fe12382490eb940f603784bca07701bc25d50398e5a1cd481bc35701c140d630c8528a0671864296503181a2036c11b502f8de21e32816c64d0ac140ae06f8236a05301a408182d300f1409e083839ea04b04f413680348b9f0d5c38a45c98b9e1d4c2e446478c8e1e32811c06f08f612f2810c069020a01e280fc06909794076378874d203718843c65019919e22fa368c6d106ba0c0a80bc24b05fd405618c90138f0a204445788c6a02318643c6500f8eb61d4c14a83eea01b1a2c8034d7b919e23326b1d00d1ac617646bd500d8bba178c6ad4be9885a10cc5f44acf962a10ac567500b8ade15c401a50098842101a803c24b06b20a8a802cd170bb63472801c36b063140062a4854d1a81) (q (ReplayFast.packedGroup 6 0x20e2937c137038549b6434926b902a0c72934c08300fa499e2a48506a4cb0e342395263881a1f8687f87e0a4c30bdc36f525f917e0e9c87f840ca4bb0bdc20b525b875e105a92cc38d0e61495e1d3840ca4ab09141805251810601f492852538106020492352518a96141a927c20908e1493610781c0a49722148958640a493155c07052478cc21b2a922c6eb0f19215e032885710a642dc872924380160a12920c08501f6038291fc6130c1548f602a80b2a3eb04248fa4f0386860d3c78150bb83f242ea04ac04100c6039c04a815f24771f2c3da40958372025291cc34108c210f291bc76b04f548d633286dca467186c0ed52319e2e19fc788522fa45e3a340728eeaa45f03b40738e7aa45b0124059522b83f604840d752298de214aa913c6650e251fb604a87ed0425489623081e3103d488e2b9860f0c561812910c1790b6a066290fc11b03e6071c0d7521d84ee09e41d883d685d70c2c11e82eaa437168c0b051998cda466290cc6810d0e1d7290bc61d2131485630f878ca427121c242875c85db02041a3840505d9484630c8522a197432c3e88282a41f0aa411d8282a41b0ad48bd520b822242e2904c469240f07dc229520583ee038209cc3ad07a9044e0898138a407450404b52018dd21b8a8ffc01900f147f61528078a31701ac8c551fb8e561e328fcc65f0ce947de0728039059601ca8fac64d046d47ce30e878ca3e3114c22a83b5083947be3778336a3db110c07051eb86561b8c3ac824907ae09ea8f4c355040a46028f3c7150e26479633286e2a3c71bb43c651e1823205e28efc03b00e54776100806b2335476e33b903ca3b3084c04b87ed8f6e1fb28ebc04d00f104e602383cd0271475623f84a8a3a71ea420351d188f640ea8e7c33f0cf61c7438251cd8cca1a528e5d0c923931f4414451c78dce1b8a8e2c5c1097d0dce1b9917aa3870e9c20351c18a06025a8dfc61d0b2d46f62e0903aa37711ec2d8903aa37311ec25251b78066129a81fd03f04f1412619f867b0e3a412414251b58b4e05828d9c3630e2946c6102919aa35f1eec04a51ad8b8213028d5d03f04f946a6426878486e7200441783fc85d70cf41b982eaa34f0d8c22a51a5a08219d28d1c02f02460f5c13e519381f201e28b7c47b094d45a607f851d0169459623d84a8a2c71bac19a480781020c2c11e8806901700e44055153a17e01ca23fc48108fe1d72197c32f0f19202e03990bf21911fe613387f91015454687b8790a20b00e440f50ef911618fa5f4c33f17d1438e85b87b300e54356084855aa1871414858c8671169409624a858487e3440c8bd43e987d21d541f850038f060ffa5f4c0f32185201e19e8806959f007c8c948cf80fa43ba465c06521611e7e032879e9193078486a48c7829a4092174c08105d1230e1a09150917b020c8b248bb869645ba45cc0672209057e0f0815e916f01bc8c048b383c2454a457c07d22d122a61a290e280e7018403946758ec619d2141c0650505026603e8098813701f404d42eb81020baa0cec07f0339025603e809489db020c27644b780ce12da143c065050d0a16032828485130194144416180c605820b1c06302c505960318164812f01f404b43d18ece0f422c4c7650b1116363b2858c8b171d942c545878eca161a277c08309dd16163b28584914f2fa456748a58856400a448c8b9116521ee45c887a911b22e44484861918621823f1c8c30fc520b645b882c8ff322dc3fc47c9916e1f22427c8bb22c51e6645d8798909b213c426483d909e20f2413c84f104d205642788148fd3213c3f4488b911a222a43ec88d10f921ce446887290cf223443347e7911a1f9a44fc8af113d21964578864912722bc449479d919e1e7244cc8cf1131211e42388a89103211c440487f90fe229a418c87f106120be452882e8fe322943f84015917a00523fbc8bd0fed1e164658784916b23243c248b1918e1e123a3c8b50e8d1e764588746802b1e7400a47998f32005240fc0ed00c2207a8d0c40503d20d1c21e517b80ca45ea864c11500c6432283cc61f20f144a60369128a0bb022482e50578112415a82cc08920b1467e0828560a05b042481640b9810a02e205ac08501690f663b583d8a01b01b4806429b80da0a6a27cc08b09f10a8e03682a2853f01b414f429d80da0a72150c06d05410c1e044830685ff022417f430181120c02181c0890605405e0449016860b022418245978ed2165a368c0890da105e603581788167021405940b1810a02c205bc085016d16763b4859c8b331da42cc45958ed216522cdc7690b350f5e3b583d687b71dac1ed41af810e06ba25fc06f097d410e3b59042a33b120c81d500780da401a8cdc36301c1201e40382ea903f207c03951998cd600d28cbc6e90f19204645788109e4f3c9c0da81b31d993c9e77581b71e4d43761a080f308c20dba404d0dd101146563788522a19707a403290caa32700cc13e44bd804600c425e44c180de13028afc2b122bd456e86b8840a20318cc857c5730c15211643f88448fff0d2c03281e922b642bc3ff88b710812176423885ca18b0d8407047bd81e6020c880863d218a1ef20afc11102bd464604381ff2301463e018801b095140163c1900480f301a403c518d823600d2814c04d2051462e0fa80e0a213090c13c4cf799ee2dfc3588cee85db) (ReplayFast.packedGroup 6 0x4f0654693bf8d3e2a629dec9bd026e248a9ddc65f0ec640629dcc08b010e185430453b7916a222c9dac5470c7d24be49789e6a7672a5c9874f238c323c8a9d8c393213d4ebe119846ea75b35ec3c953a78116021401680190dd24e9a9d5c6210a51278637186e50dce1c524ebc6f50f2524be06c80d713ae1ad4356892f13c20e4c22b846ca7531b9c3704f238dda3c8a9d3c4a90a554e960428089071a272a7a8c085010e3d429c5c12d03b14dfe30b85e92559449e43f87c49283449c49e869d1281449e35486b514f53d4e3c287e903853c8e04580850aa214a278dc0891e363d4c0da81b71e453d4e78d808501123b0c0d98ee49ea3186c11681d693b7022c043861113b53cd6413887493b715b430549d1807201ca4a9c95313cd272e37783349307227c41c4953a6fe26fc9c58f5313a223cc21384350f163cd4893898312a6035c01481790116021c4e549538ec2022c04489530f0a20f420682e713ba1b8c33289d70d3a276a78dc0850112021c76d8f5103723c6a79ac9bf1e6a27429c2c89f0d8d4dfe4e88f53137e4dfc9c28f35887227124e5c9cb1e6a15cc2da860c9397022c911861113954e8e94186c693a34e2c4e888f2a743479c370539fa1ee1e4a9c2c78b010a02241c68334a6df10949b749d1a70a3d4c4df80d701b2115c4e8539d91621e9c39149d1a24e109c3b0802901ae05e47738209046622d4445808b010e27442b9860d0c22188c4e5864092931ad4356894892f325e4356896ea73709bc19b538581ae0364226938b11e600a40bc80cf01164e147739223046d4e1606b80d9089a4e2c47989c5270a00a40bc808b02f605fc0a89223139627441078f78a733188c87c4ee7810a021c76ecee71db9260e1d283a707ae260a9bfc6b913c13d4e06b8029271a05e279ac0850112101478081b71e693b9e9bf8f25036e3b9a76ecedd1ea54e5e8148472a72b15842945393805200643b5876902b54e360458087215d4e2e4f3938d2716035c06c8085010e113411293918c2a075a9c5d38b271f0894237538d810a021c3c581d702f607629c5d3850ed64e2630a878c9397272c2f189d0a70f0214043861b044e075a9c2c9c507ee260a9c1d28f11894e0654b85849e3b27fc35689f69dbb3c740dc8edca6ff06cc0da8ec6a6fb0d64125829ca6f70b34884537986a6090c166829ca6ef015405a53758e761d042d4537382e215ac2ca90230b994dc637e87a511a24d629b7c2e723a54db612882530eb94dae3ae825308394da6040833d0f89214629b8479096e214427753678c9618ca9b2c4f926c7184c97b5361869607c4872535f829a0f6a7c0c05126b93dfe7bf86370c7a3e027bfcff90c763dfa9aec0fd064602d29adc1fd082606ba9acc7730f254d5e0839204a6ab041c9a9c1f901c14d461a88301073a1b9c36e534f86a20c849a6c24505fd4d2e2ba85bf090e1d729a1c06b26854d262b99290a68f198433a5345a67a0384043841c89fb13fc27e8ec8a68701bc2e45341821203ec767533f8d160a8a99ec08906b6038299dc61503b14ce608881151d754cde28f80b50dde157a99ac05b006944f611e831122794cce333877b0eb94cc606a8712a65f0e2c378932d814e0cd2404c33d06de202489e532b853a4ca600e8078a64f1c7c1ba532583f604840bc53238b6212fa86cc1e121b20592990c1fd08260d6c226531f8826416298ec6c723e310d417084168747114c20891f087370e8c06a839aa63710fc1da8416a633188405781da96cf2d9c98c8b690d6231ca98cc6bb0d5a2d825b3cc7916ce1ad4638531786aa115a988d31108e54c56231930ca6274c3c312886b1af61e42895c43522554b96119861725c94c468f4865a910f1754443524ba60a1754312930f086a21b4925530f8aca17542c353058aca4c12841c5650baa18948418586a61b1754312930ba22e4c2632093079116235a982c5d5222e161c43788d2a6071254282530182920f5a97fc61f24e94bf60a883d6a5f7185c3c652f98c2e165297bc5730c0d4bd608d81aea5e71bdc3c952f18fca161a3f1c7e311094bbe44f929ea5db0d6c22a52eb9142219c93452e98dce1e32973c48320794b9632d865508e647a423752e38ada1652970c76511614b7e446889ca5bb1d9496dca970b1912b602c84a68947128c00f84aca5b303fc05a52d780aa4b5628a847d09492a5e43988b494f329e454b52d390ca141a968c6110ada165a967c4f524454b360d392cb875e1072964c56d0b35102e21c840aa4e701f40409272a58f0ebc1ec5281815e4a02962c3af07ad4b0e45f88990d914b060b892bf8efa174295ec3ad254d4aee3be83eca5730e4c39752b78ad6166295ac86f0b194ace4378584a563404c18e52af9162227c36552ad8ad6165a955c3ad07b14aa644c880ea54f1df4952c17107d94a8e3b5878ca5430bdc20e529f8dee1b2294ec74f0f194a6e116846ea533184c27a8604a52f185494852959132217a949c77d02e217ac2e55291834e181a53cc6b314f14a3e4378586a51b0e4c239528b86b6114a944c7e90f094a1e1378138a50b05542cd5283913222fa940c1db0a5a08242a18644a4ff15b4302517586fa45d293ec7490f1944c61049130a4f71d343c6422b8456086c07052798412195a93bc15707b149d60a58596a4e70dac18d52719022))) (q (ReplayFast.packedGroup 6 0x27a437583a72a0649c420649ef9462257c3c5808300fa295c928850729c6150c32985490dd627ba52bc86529f127be518895f0f16020c03e92510a12141ca7185430ca617bc52b89ef12c653ec4089272a4cf257c041807d24ce28c447394f4aa0701f4040895b29ce2842a7ac86529e91526518895f0bde1524524550192be13ec3c581a70c0e18243ad8579083a1b4c27c54ff885210bc4ad4a57893a295aa7ec5ef0ca553ce1318a109027263c518895f1026538c928885f10ca35eca7994f90f16069c9a486070c121d6c20c841d086a1b4c88b8a5ca9f353eca7c86eb13f553ee3b38423116153e6a7a94f7884610bc4aa54f58ece22c2a79ca310ece239c45854f180fa02044fa94e712a9239e218842f12321bac47354ef8ece22c4a76c431085e239a409c98f0f16204ca75c2330ca953a621794e784c60c72409ca3112be17bc40983cf14ad1526041807d0a921254283886310de414c2f68a5c94af020c03e8549092a141c431886f20a617b452b4901a9ca25b21e7c5d312be1d9c041807d093a14244318865111a21bc2c685850b020f3c458481392be1e2c03f808300fa020452486eb12c629042178263063a204c3f388670a0e150c32b8209045a070448054e58dd629f2a71c95f010601f40408a6f0dd625a453394e1885e4bae131831d29ae204a518ca3125d6257a9f1c22d27c5537e0d394a4a9b71d9c94152d3a5a622c2514d0130635257e4af876714521bc437686e912da2a0c53e842f250628c60418081253d257e03e80810d5e536c4af86ed0dd22a744bb8a2da4a6098c217926b1145257ea6d807d010228c44af86e704c610bc51694dd863a4aa492954db8dde1bc451854d5876a0faa4d9c20906ca11ca4c7c08300fa53544d986e70dda26b44c789a329b3494c45094d790ce125c28454d593461ab44dd54d38ada4be2a68c243053d533e1f489e2a99b1d6434a50e3a1c60a22a65c75b07dd489601d9224a9930ebc20c50a1859a4282a63d1e10331531607f80b6a9870c2c86e53fd847e4ff2a60c05702b552fe24e9346a97b10c42198bc6a97726f45468923146604dc24e8df2a973185c2cb54b78d5e52baa5ac6af0d4a1ae46ce545181fa0ca41cf504ba8a2412aa59c2d302060e82a28c4d528a152c609b9304a95f1af435c8bb0a95b1f440b254ab84760d2c141522d81f248b2a54cac31592127456254a7848a09e2a52c56d0c0d528e0ff92f4a9431d7423f949f8cd200d2a4ec41d08ad415e1259056a9370d2c3cf549981da01caa4bc6e90cd613cc36e54958c365172a49c03b01de01caa48d4911a12176468e54918baa1774687548f84021152a46c2430545522e17b8332a91301540585487803e40ea528ca511472177451a4a518bc6176452854118cfe5042a42c62103b5520e30e859aa9031d343a485d0a8ff21b44428644a3b301048ec545b8476516a842d0850c8951f6037806b0e9a1da43a485d10be151ee327878ca8f3078407981669de701f40418ef2a8ef07bc8da547589c2139c7f7547389c23952a38c6130a5151be0dc80e7012d47660dc91d8a8db513c75484d91d5d51ae037806d0ef21a52a27c4cd289d51a601180170bde056aa33c3150131519607782b1067e213c0b387ab000601caa31c4d109ba3aa2a30c4e109d23fc2a2fc23f119543c61a290f0a6e71df49b9545d8dde1e32a2dc2a7283551666e284d11b7d515e0f08214a8ab009c00b87690951514e0d39414a8a3139c2748ffa90ab2154429904521ca00240b0544f898e3aaa53bc6a70d6629daa26c7570ea21732a25c76b20355126490820f14411a5e42d87fc8d271a5c3a88692a88f187495654458e8a1cfc2d454438ede1e42a20c4f50db950fe37880af0a5950f6013943ca21f079c887543d8dda1b9c27c543b91164c3c320812d0412063a844c565211150e630992a2a86f009c00b84a8a86b01bc03484cd09ce3acaa19c5650b0950c606d806f00d650c43194eb780de01ac2b585cc9d0701bc03580691d6e3a0c2d28eb2a44f1a549138696a86315cc2e6542f85161f440b0542d81a21584376855aa8571e54a14d0ef11ad509e30a81a703a950961c68278a84701b403583ad07dd508691b8336a83f007414d541d8db21b6c347523983c648e2a0dc33f119550663ab875b04a9505e1839415876a1062a09c61503b550461a6828493ff007c013802d0066402c2cc49fd8116022437a86c313fe27f44fc940f8cca1b92a06c0d50e2d502e84d829aa81311741638374a80f02c480d80b4822b079c08a8160a80b018c0f787c4a41707b490554038aea5006245875ca7ff0344067847d00b200d29fec34505154fee1a9832304960c029fcc1ed02c1449e8938704a7ef1dac81753f5846a4fce2a98656a7e31b5424584f8a7df22c444f86c4a7db13ac36253eb80d601a41198190a7d31df43ae53e78ade129a9f2c1710efa4f829f1c61b0cad4f862b9860525ce17429efc1f726794f76362889b0f2116063a085810ce94f5621993d4a7b71e2c0eb81d500a202d29ecc4f50a554f5e4338894a7ab024c9e9c8b110ca142a9e8c77d0b8d4f3e37880af06694f362f792d0a797015405c51e5811602248f253c98072233a9e3c08501120e141378330a78b10cc3d253c38c9a156a9d4c18708e527fe04580890df21bf44ff93a913f9) (q (ReplayFast.packedGroup 6 0x141c78b8f0510be0acc87f88992092494c48e842f12a1072e03e808101063bf4377905700fe3b8406a83010606007412284131dde072c1ca895b045253fc15542d9813a072403e80830dde239c4c7895f05b21b442a1850710ca53ba16cc07d013a020404181c91dfa1bbc82b807f1dc2263c06a8301060609142098eef03960e5416c895a8da3020c03e8f1500f701f40418f130da23c4437780811dfa263c03d8eef048a084a03dc06f00fa02040418efd00fe3b8403d8f170e6645dc0fe878f1e151b4603e808101063bf43779057131e1b44777824504fa01342678e7a8da312bc779808300fa133c73d806900f648c43498a7880f71bbc03f807d01063b840408efd00f61c9c368835d082603840f9895a924b13e42b6847d0b35072604e808100fa1e2c4c7895f09f6239c1e789250392222404184f914ae00cc00f847d090653dc13e8ef91df63bb449d85430a0e217c33990ff12a325f44fa493b80fa02042618efe911313e4019848925220c120e4c98f079e2494a76898f12be1d9c041807d039222242a192d2911302744c7895f09f62222480c4a70b29222603e80811dfe13e423e84831df2130c77d41c9931e0f3c49290570a92257c27d888906ba13e424181c89113257c27d89548393020c040869314f2536c0e4421386020d741a88732839725b44f441c98cc61b2a04ec98f079e239c0e581c901fe1e2c07d865701f203f406a85491112257c27d808300fa0204109809d12023f247e38f730c7625a45168a66920303542a4905706020c0c12289010555084e0418081279602e400e83011f823a7c26d8fc683931524444895f09f602dc3c581c9123a53da0e4c4fb016a014c02480b703621d9c05d8001018601fc041807d010224ec7e48f611f1e3a7c0e4896d1ee601cc3d887f1042618ec969493b89f602d402880530092007405b905706020d6c1a8895112da24ea4a8c1b100fe020c7ac8f991d263cbc7c58f9f03920ac49128f6e923b069c30441cb931e0f3c473854912be13ec3c58a9d01fe13e4019801f08fa1224303891d12c602e40e5859b131e257c27d80b914ae53dc13e8a1a923b1d9c37780a3123a10c44a84a9d92be13ec4928a7d816a297600f84f894af1e2c51dc1a71463181c3ad841c9437257c3c5807f0102286c5188f571f2a3e440e486571eda18ec533849d147528c65188495148128c613190b092db098412e896c943701fc041807d010214247ae885f10d2069c87f881512fa53c2492c8890a93257c041807d01021524217892492fb01fc040925692c703544aac301006613e2473c3cf131e257c041807d010224044738549124b4bac53e48e7931e0f3c480876700fa02044b1892512aa095c3c2926b11cd255604080831f1e01f477e876712be254427d897d017201444aa497d8106020403f8f6100fa3bf40e58955879a3cca492c963131e0f3c4aa876712022544041807d20ae25f406a83010606007412282ab072a03f47798eef055a27a2155c07f010601f41558ef31dc23bbc7828413054e256c4f482d982020b62155c95f09f601fc04180f901720aac0e58413124925f64c7876712be0f3c480895120ae258c4aa84fb010601f44be8a311436091413e804d00b639ec2708f0c946301fc03e80831dc207fc1a88301004a45da50dc07d01063bbc03f8ee103fe3bcc03d8f05054e27a416c806913de1ccc99e93c312b527be1ae80e092b7020c03e8f0b1e0a3bac238846129e6256a4bed05712be13ec03f8083016e02d400e804900a60144180835b06a22494155cf5b1eb20aac49dc2d913d124960d8808300fa02040e4897d05560b6449d892529ba27a649d826312490aae1558e9305623e62155c2a705563a824becf8b1f523cc47d28f711d2e0aec9124963931e0f3c3b3895f1202254427d807f00fa020427c8033003e11f424584830c02258c76d8f5d1ebe4b642618f6292e7198c957496380fe01f482b8305060203541ad835d016a10647718edf1db21d5433f869914f125563b3895f1202254427d86f292a31bbc541928324a52406217854911cf257c041807d111253644b6488992be020c03e86ef102753645414549953a1bbc4b943cf931e257c3c5807f010228c4409862313d20f3c2a4885f10ca35ec4448901085e239c52b8973034e2544a71854b0c8608240eb8327014602a499b8f6292a3188c3c5862b045a29740eb8775065a1e5421a911a920353d42a4ca3100fe020c4f4895f0ece1e2c03e92510a0e538c2a185490cb6082411688e712321e143f481c0879f204c4c78a1b0dd627a43118a310f16108c21788e712aa27bc4328889034e0f3c4b1856d0c161b4c98d8950879f28c4480895f09f60f3c93394e30a9618fc2f1897ca4cf1e2c116865b03ae03fc9ed49ef94622404375895f010601f428489ef216312744b14a1b931e1d9c858898f24d2257a4f7c08300fa257c284848f1462494493394e293d328c44f4895f0ece020c03e89ef0dd65394458886524a21424a71848f093a1524a698a4893df27bc51889e912be1d9c041807d143649cc48088b110ca494428494e3091e12744b192678bde534a50dca3113d21d9c80949ef946227a43b38a1b0dd6404ca8149e9885253fc3758a1a9027263c40992672a0227bc214842313d127be9339501146201fc04089ef1436) (ReplayFast.packedGroup 6 0x3c325c7c3f9171d43be21884291625432e78688b125de2a02863c499268d42c61fa8b98a0bb497c57f5049a4be2c0280bd25f19f11f9609b858d0fca06fa7fbcc3f085a2b8248bc90d1e1a245a7e4cfc9086210a45844fc995b610b461c4fc798ae31647e0c7631e193ea62188f0c9f4b2b942168c409f3f04dc7cc87e50b193e6610781be91f323e44c4842d11d53e464d08f0d135523e6218842911f13c0e5078f0d14312c9e0d4861301162c9c7b08f0324fa3e3e7ae8f2b0ac23d847ad922b1ede37542b08f910be23e3c1c4807903213e563b3925f198d3e463c6874b1eda4f847c787290d213e3e19c82451ee20c1a7c5c4390932393a7bfcc3f0d6631127b8c35d0e5d3dbe1c6846c9edb092c1ac83069ec745dc0f9846e9ec3007400d830701be06ba7aec0d501a60c1c01781ae9eb7046c0ad4f15841e34b2781c1a90c2614b427884a89ddb22c445f889f21fe3be42058c409bab07cc11b4b278352180c30984f105c2022c2758309035a105420982f30f1a3bb451c803501c63c5408581090a1a04142aa83391dbe095c02b827116ce3d7c7998dd51e0606e45934f039c2e13846d84dd59bae36ac6f08de31baa3c0c0f8806105923d72799c1371e663d6c33086cb113a223424c86749ebf37ec6f88dad1bfa37bc0f8806105920d3c7aec5410e3a43f278ac52d00b2016c0278339020e0e3c1c38b671e223c547ae8f5f164f2ac459486bb164d3d7e0dc8e1b09ce36c27aec1371eb23d6ea578b3c9eb31acc7abc6af168d3cce59d86b316893c566fd8df70c7637a2788cddd1bc218ec6e84eed8e9213ac27d801700d601b4037815b07e6174478885430a1a3bb44e4806f00da01a402f8f331e2a3ce66fd8df11be637b46fa8dad03e201141a5853d01ca233a799cdcd1e2b04dc4784eed9326268477689ab132e1984365862521de2282788d4550a59335e6fd8df71be237b46d6853301d607c41a593c896074acc44e41a98c2613c404683250646145428980ad014e06a45814afb985a1d9c57d87671dfa3c4c57e4c2d985a319c56f8f1518d12c0e045819b05c213ac184878d0ebe26c451c8b031e222bee57d925f19ad3c460cd89b10ebe0b847888f0b1e6604dc92f8afc9e673cac79c80df06760d741ac92f5046e37f46f68deb1bf637dc6f88def1bd2150403281f101ee3cca79ccf2b060e0384017824b03ba07cc0ad8ded1bd237ac6fd8df71be237bc032834b01ea14cc799c46123093c46795846c960730b46338adf1e2231a251cc2f1035603824d8c99b12123bf451c41a9864602340d489b116053cc65948f2f87ee2c22581c2e109d62c0c78b4afb884610c457d4cdd8ece22fc92f8899253e3372581c76701163cac0cd82e109d611b47858f2f0e6a1e14581925f0fd249346634f2f9e16336c5928d0d074e498c9264f2b86b64d6c0fe802301c13ca63b38f1319b53c5e62b8adb1856316478ac7631e23198421392ae93630b8404584eb035a0bcc01a8637948e23fc4c984310ece3c3451f41a98eca0c8c046819b05c213ac4d88637004606b40d4933d08da3c2c7884b03a4be22fc5818899253d3c4e211925e8c6f056c31b4f119dfa497c5808aff1e1b19849574f0b884610c42148af89e0b0fdc59f4eff87ee2d12775cb13199a04dc70fc3a724c6070a58ac3f7151118de9ad876503360b8404584eb0f1a1d3c3a487351c3e18dc0d7922b01b600d412583f31dd62c5421488bf1dfa43fc44c86cb0e8619842068afe962b3bf458a8af9253e227ca7d4efd8eca10c409b8f529dd732341fb8cc28c6f022c31b4edf86ba1c4a70fd35b08d918de17981ab006a08dca3e86371dd639a24d8c32305c213ac4d8802f004606b409081a9024e4cf4183835d06b2387a614cad71852310c2138ee28c6f174c76f86370c7a3dfc2c18f2a9dbf3b7c7fb86391ef93be636587430cc210346174e1f8eca1e3439887491c3d26c61918ef91361102e2058c309ddb178c2ea8c6493634d6c3c687311dfa1d243a7935b0eca0b8404584eb08e226c401a824b05e648ac70fc3f31c3e307c3568c2495ab10b42108ad49dd7387431d8e6c9c3f3bb477549b191d626ac4c489b1041e1bdc70f4ef986463be277ec1f308da08da77cc35d22213bce1fd8b649ddf30c42138ae49ddb2b9c2138c349dd731e463b8ee3a5064a7a76fc5831e7218e479447ed81ce1fb276dc20324410bb60f482ec9db304648d14ea181ce476274fc78728413a5e1a094089d2703dc9934e7b80ca4d8254ec775262529f62f5937294cf03cc8634a2d8696432a50dc2b3209127a619f915e931f1baca45497d8086519a4bbc4d5289d25b626a946092d307ac0ce49638c264f624afc1ef2435256e07591c092ab0d549ab495183f24d9a49dc1ed21710ba61a382e8918703cc46148bd8a6e22f245cc3491171247630a891c91cf1844a6f4041808251ba457c621287d204e30c93a68e4b0d8499f46d1840a469a2a4c61526910f3e0fc91f482bf018c0af42d981ca22ba155c0492325072e36b905c83930d6480b40bb92c629f203dc07b0dce0f3c541898f12be01f404180810dd653844bb409d80a609f203dc3cf131e152403d807d0106204c4af407b91ce02740e4807d0102020c77e86ef20ae3bcc78a898f079e15244af878b0f0e02ec00582d9039601ec2a1872523f6)))) (q (q (ReplayFast.packedGroup 6 0x3be6107908699ef0fd41fb8bb699df0fec5b04cd987ee3432667cae10d6a2aa2666cd0d1e1a342a665cb1719931acc5874cc795ce310e3598ae09863126472d4b579f923f1a593c5130e69017e04584f10c26017c057883b24c62dfc5aa819b034a068420589b112133be4057808b12122d5c3b382e1011613ac122922104e23c4c618490981163be40578b2706a245dc183855312112c9e05782e1067209149108271164e33da4d8c08b09e2184c057926316aa069441d89b119b20ce2618cc430852333c5bd86b119952c9e3b38f129363102c04584f10c2602bc9318b5503422dfc77c883b22ee041c08593190a5a04b44d8848f0ece066c17084eb1862108c8d38b272382333492b4c31998e30c462184290dee333a621c7671e1a3b8c6784c318ece30c496184290d92332444e886f186530c63b38cf3222233424d8c48f03360b847c58c31084626c46219256999b178c95a8836988720dc4378f291867178c2c64c3187ee3332205c08b09e2184c057926308162d525abc33906a245dc11593f296ab07640eb86070af62d5419c824500ae48825aacef9020e085c8bb440b96fe20ec931861309e2066c0d281a1015e0b842058b5706723c5c5aa4b579df202bc1a89177060e042c484c01d12112d56170808b09d609149108271185a2d542108c4316ae1ac461f4b55986630bc3588b548f53531c0cb440b98b23104618876508421ea42054cd9848a0c1c91080d519dd2dfe9318ef9015e184c278808b19b22dfc114821922ee11b27cac42324ad3e2e3b38cf90846405a5bfcef9015e184c98c8b7f03ad336677c835b19b207f410c81d69df3009406e830699df016c2b088ae96ff06940d08cd905de0d445bf922099b30c1c070824507160ce266bc3f713c530ae2148b9ba352119a5bfc057067120ee05784f105c2022c275926316fe066c0d281a11076499c183922106b60d4419c827108da2e6c6158767198e108c78690b11f29331e3b38cd92222331a615cc2b187210847e34b9b98b234341fa8b9a96ff184c80e483b811613c493180af0c260b84275819b034a0684933830724420d6c1a8833900ae09c402d88af0aa211b43c68b7f10763be25bfcb7f1efe30c47c58c6e907720ec211842916f60fe4668483b8eca3c348af92571076222c6778cd6a2bf332c1fb8cf296ff2dfc4cd842324ae457c677c5e125012dfe6778cf90d6a2dfa77ccef91efe10845aa83fb18693be63b28ef8a4cf009412291750671498e30981a7203b4074303525f887233ca616cf0d185a4b0a929c6250baa10e4107930aa0a71264829405f80be47d290dd21b0c0d494681d8698a463150c39852258baa04dc107947f261d488618380dd0069474e1d391d2a4371d3483751f58c26476693d8606a3833c347718da2a34f3c347718d6aa1b30fdc68550cb8ece417609b9382a0930fdc5894fa987ee34427b1cb3f296236127afcb452962362266ec3ef08a9336e46a9116985b1bdc6384c29913e23543c94ae980d2063a54dc42d15a5017e1f9805e951f4614686491787ee368a3f2c3f715410fce61487e51ec23d6c30984eb05c2066c9158f6d1ec6022c7ae8f2b1dbe1e343a7874907e6245c211843115d1245e3b38a8f1e1a417448b813719b92a3e3b39049122e04dc92f8cda922f37ec6f8878f1bf91f96614861309e20b8404584eb0f1a2a6c3f28edf122e0bcc0d686131859245e00b88f90c6e3d6c54747e59536184c3c682f3035a30a4278808b0aa2194c32b87e501a2029c79980348fcb08242e9876703360b8404584eb147201a403788f928d218dc48b87e5026e37d42648dac9537104c309878d0e92105461482e1011613ac9fa8a39002e01ac0368f5b07e63d7c76f8637151e10c44784a8f80da1d2c3a4806f0d321d9c865891715362a3c09b86f91bf93d7e2a88f398466195a614c19b0c260b842758f5f1e723d8c6144f178ec21d9462d4eed8df24d62614cf171dda1d9456a8c291f493bb67e387651dd93d8e7ae85510cae07cc0d7802f00460c1c8bb835d0e613ce60458f5f1eba3cac309878d0e9e3ce47b1846c9ebf184c278808b035a105420982f30f1a3ce4616ca39006a154c05386570a5a041c6164f398e9201ac03683f313013cce2aa838f19d314b4616c05b06712c9e78688b125de364257ecafd086210a4586499b9b2e0fdc68d41a998ce2b7c6348c3d0ec6198421692ae80bf2c9c02f819b05c213ac616899b03512bf657e8cd79b262c861fb8d1895fb1d9c78641a9835226c63b3925f19d1266e211843115f92426254852c83531d9c786925f19cd017e593861305c213ac3c6875f00be31546af8b211f52358202fc2f3082606b459381a909e20b8404584eb09f60c2466b850d00be28e401a80e3021604142aa83391dbe095c02b82711ebe3ccc5b3405f8336005c02f806900da01bc4cd890913623d6c09b8f3899af1d2c3a482f3082610540d68b270352184c278808b09f60c2429691a7147200d49ff805b009e0ce41c783871dbe2d9c66b912926fa1a3c952903a9eb3018c86c4cd799ae04dc7ac8b3499af37346f6806519ad469e0cd801700be01a4036899b121226c47ad813719ad468e1079084a3270fdc6b6518587ee35ca8afd0ff1105446e63786b318ed2c06211843116013be63c288b1107a227c77c51118852) (q (ReplayFast.packedGroup 6 0x1d543a4948f08322a6e2fe878c94df0fdc68f4a399a92178c69f4909921e1d9c95788b50e8221cc2c38137250522461fb8d00878f091c3b382e111c613ac1e387e59f9233348c98fc123090f1e123876705c2017c47184eb0fca3e942148431161e2c2c58387750cc2491c2b2889d112222341e394be91eb0e2439a47e5848e1d9c170805f11c613ac3f28fc111ea17945a28d4f1b1204dc24e856524ad23d67e0876711ea344c54d8b1291eb3f043b38eff026e0fdc6a7849d25b51f9612382f305e20b8402f88e3011613ac47a860f121229bc2e986550ca604243f28a3894df1d9c5378d11161e2a6e2b2905c94df29bc09b8f0494df1d9c1fb8d8511f315949c148f5921e1d9c17088f511f2364c2ea8d84921f34841fb8da091eb1d9c1709283026e23d468893b31a3123d6170928314de066c1fb88f5086a505c65f49099212243a537c3f71a92364c6c292251f3e140c77e4a498a8e4212520c49d2865268e3b289a318d22b946208c61041e17544c249a38eca3c3461f8c6718ba17544d1424789d6017c47182e116ae1d9448c88ed048e183c3c6874d0e921d2c5248f7f148210b46214a4994923e94541842d186e30fc5378c3a95072b645708add14df127492385650bb22c0a524c7650d9231bc6308c4f253e159424e93808d931d9478692c30dea1bf43478c6c848f13ac02f88e305c223b45ab87651232091c2b989b10d9229062fc89fb8d6631ba4d8c765186e30fc61e8ad71882127492385e31e1a2274450886f10ce06f62c681bd0a111b2621692c115a517e696192af1e1a1bd432e866318da1de4347424789d6017c47182e111da2d5c17982f113ea27ec3c485f90bfa091c21a94171361091e27582e116ae27d44768765048e13e439786f5230e284461186c90ede30a2508c3b5266527ee275805f05c2238c5ab88ed1232022c484890f13f613e4013847d147204142f885e50d6625b462584951d5927ee484890f0356017c04584f9004e45d439a49b198462a6c4d849f5986e30fc61d8c41093a491c2b29491160526c63b288f9134526b663786b516c9268e7868ae118ce31744c5c20f130b18948434919890613e2123c3891de6091c7868cee921f181c3ad84189213104c8ec48f5a56a23d46b68fc1151d23e62f185d91af23c346bb48f591ea3d7c6cb48f58ece3c347b18d9291db31cc9598fc118ed238e30a81a9834e476202fc61300be28ec0d448e187ee32a246fc3f5175120ee3b787731b39102e1fa8ab8848f10b466741a98116017c3098a310356102c0d4883b048d237600b8025066a0cdc1c4827a9077005c7ad903100d62ba2123c08b00be184c51881ab035a13c412341a98aa21e343a78749082e06a4035806d01ba33720d4d17511ba06a2123d175035220ec1998335048e144c20b88dd86c61cc241dd175006a02b419a440b871a2c9c19a43f38cc24fba0d4d175265a038202fc1a9015e188402f807f011613c441d926316fe102c4d88b55034a068448441a987e6017c03f81a900fa2374289861301161e343a48f8f1b9d23761f981a900be0b8427588dd11be23843b388e31e1a3b8c54148e38862108c47a48e191da30b4213898491bf01fc03e89ad12323bf452448dd80be06a430988db243613ac170807f00fa2bec0458f5d1ec23d6c6ea8f2b11be238478588dd0ece3c3452048dd9e161d94786890f142223744fa48e19316268c56a8fc091bf01fc03e8b01135a24645248eeb13f62376107813708723c9246dc38d0e6906a60d483f387e647d231bc4e11b5506a68fa8413035a184c27882f300be01f4170808b09d606a4289878d1bc2375c31b88dd006a28e47998edf0f1e378a31bc41305c2022c27594670c6e28e4084810b08e106a68fa81ad0c2613c4179805f05c2022c27588db11ba00d451c80ad0a5a016c19c81070f1a01f47888a6f15fa06a246ec8e111c623e47e048dba3ea06b430984f105e6017c170808b09d651bc31b8035147202b41c58ce88c6f238c46e88df0c6e470446d546fa3ea519e2098f6ea8c3187428692e2a89f061416a543f8d7e1a9c5d54f87841e3e1aa10c25707a150261fc8b76a7ff22349a35285a74e32fa8c6ccf71a5543be04585950b2e11f48c64fa5a1de3e927c8c61d09424a12781c32308d530b66168fc10ec231ca66bc7610ec631ca58ac98119ae27023f2d3ff1f223c0c3f28f0d16294ffe3b0876713714fce0b785c8a7c30d4418353d983fa114a8e9c43923a54f2e214842319a12d6e1fd8b5aa793007c13d53c3844a11c2641c3f719054e9e1fb8c88a6e710a445f53678aea00d29b0c58d0b0a0f342c0530b8ba617549858d88a6af085c07053498aa21cb2777c22303ad2c065808eeea67f1de42e353378932162a993c87311294c4e3bd83eaa61705c42e452ef8e8a161a975c1090ac14ad62188429162d4ace573842d18894a3e957928f11894a962f685c6a53f174c2ec85c718c14a4643783cb0b0d47063b38431026e470495788c50bc64a3e3a0928ea5071d9c7868f05161d4a061fb8d22a4e73bfc589526b841e0712934d2890389499e439858aa4af2a5c2c552218a9a42128d4c7730df21e428d3c20f1181457e22583eca2230b7419082daa1630874237501d8b0a16a4261863ea02f00d41de8f8b8aee1d72794c57702ea4afa789c05b0951) (ReplayFast.packedGroup 6 0x375e30a81a71619346e3b28cdd08562f0c5de8abb1a0712749238615034e076444e8607025a21bc2b1858a99bb4b0c9578f0d0dea197457083c70c2a069c4d8c6990ea6181a2fcc05f05c213ac2fc89b11a0a34ac6228d2517d62bf6330849d248e098c96f86749363017c2fc94bd0eca0b8427589b115fa2f9e6088d4f19fe368257ec1b105c213ac66e8be70c1e2bf25f3c137085a0b8427587651e1a364c5f39131251d337627582e1085a1d947868137041e2f9e6068d490f0a024c3f481c4936306c447645f980be0b844d884eb123217e43b28c83086233745f38d031a4233fe1318cf781264ac266ec43103621d942758f0d15fa2f8c680860f199f024c7758b0c99072eec6208c3f08663c324d8c05f07ee26c2586c607091213e24d8c42d09d6246417085f90eca415c57d8f0d18ce183c4d84afb8eca2c324d8cf0d25864abc1e386f50cba49f434c45f9836218d42f185f9136210c409b8afb1bad2d8e01884f88bf30fdc21687650bf22c365e28c6f189e127456fc093134722d443385088bf30fdc21687650bf218d421683f713452a3e02980b291bb32a4123cc831831017e46e805f11c6091c6678a8f00be238c46e8247199e2b7c7988ada95bf017c47188dd048e333c7e4891909d62abc3b38adf1a1e1e145868d6513561d243a58d6d07e61bd437e868f1ae12c3663483b519512b7e1fb86b31a152b562a18506955f316c50cc6b318ad27ee44a8897104e21cc4d6cadf07a123d61fb8af691bb091c02f88f511ba26b402f88e3048e333c7d28765011613ac50c8d031a36183c51881ab1a4212748ba8ad4935b238c6678fa50eca13ac4d683f71b42353c24e8ad5071233da4d6c76518de31dc627849d15aa0e244d648dd91ea017c4718247199e33fc48c84eb11ba27ec58b8b0d0c1e26ac518874f0e921d2c0d58417161e115435a869d155e2c4414a869493f71d944fd8429116a22c4433889307ee2cfc58f849d19b927ee7718ae691bb017c4718247199e022c5b189fb0c1e28c40cd81ab11ba3dfa5c4c3f917112d8e02f8247011610b44fd860f135628c43a787490e96066c0d58417086a2d8c46ecefd011a0cd446e917496c71d9448c84eb1bc61dbc45f8d7b0f261bd437e83fb0e5e1a3c1c48b6293f7017c4718247199e27ea46fc3f711bd23d602f88e3048e333c47a4cff81aa0df427c8335003e02ca667c38d06660cd40299047016531a63f4884d041e10b420e8417033610d49268467011a0d9419a49fb848e017c47184eb11ea27ec6cb8d1b07ee31a256fc7450b1527ee3b289fb1a3a364c59b8d41085a333a4fdc9fb161a0fdc56f49fb8eca27ec61e8d191dfe33fa4fdc42d07ee27ea775c19b1df927ee3b28c67199e312247ac76500be246447188f51f4a27ec6d08c771a9e2d1409b849d116a21cc2c6930b198527ee7d289fb20922b924fdc76513f631046908d03026e1274619c8b510e630ca4fdc3f713f523d63b2824700be238c27588f51dd62b9c59f8b1f162e12742148ef29dd71d947758d251a0a311477fc49d08623bce45a88b110ce224c66e4eeb8eca10b41078de30f0a04dc42687e91f3207140cd808d08360cd421a8d789bc71d946398c51199f22d4458849d10ce224c2848ccf268d23d6123805f1232238c47a8ee307ee2c3c35a8de3155d3b8e57086b51552378e1c48333066a1cd41388b8381fe02ca47ac76509d623d467781370862375c1f988b50dea0fe4439872f18660e2424e8b829baf178c3b288b5274e21cc2c3930f0ac64b046884cef8d6630fa47ac3f7041e10b42f1876509d633bc107842d210a0fec2a188f516c135e61b284669a2710741da8c1f19df0fcc84286f520e533a6439858c99bb52fc2848ccf84ae023419b4ccda97e4f5c2844c4d98963134652c6fd07e53186245866e951f2a3c62c4b8f87ee2e3a616c38918470b7c916833896ff0fd45c94b599e423cb40da8ed496af066c97b4b2f87ee2c1a593c3f917052c0e1fd8b589357183c3c647e58af606b43034247964e1f9412389ab071a2cbc5818ca4965f1d9c17088e309d63c3421886b316512c9e3f2824713560e34170805f11c613ac5938b5716062bd2430c5d30bb221845974b578fca017c4718247071a26ac27582e1164e2d5c5818cc30ece12742188137116a21cc2f2858c96af2c0c64c4b278ece3c349238431113a2284446886716ae2c0c57647e5848e0e343f28b0319751f96123838d0fca2c0c65047e5848e26ac1c682e100be238c59387e508622c0c57947e58ece13ac3f24b27992a2c0e21f846c9357091c59389ab0d66316a4d5c05f16fe26ac58148618ae64cfa0dec86110da06f25bfc38d05c213ac923889d114222344338b5516af1274a5f850904ae023419c4b558d663142593c24713422c0e1c6873524ca11b408493de960310d42364ad5916a219c28289098a861cd23f2d2c3116a1bd443392590a864c0a1e3cc6f12e631b2123c2e111c613ac12387670fca091c170805f11c613ac1e38fa5085210c45878b07248e127444e88a1111a219ca5f850904ae0984046833907122aba1e3c3c70ae6091c17882e100be246447184eb12122b5457dcfc115f61274580813724e52c063b392da95f7353c574c3f71a0524261e38573048e0bc4170805f1232238c275890915ab174c2e385c927a2))) (q (ReplayFast.packedGroup 6 0x13ac56c890f05c610bc2758b1f10d22cfa171c76509d62b0c56494a905c610a451d4ad990be2b642178ae926362bb44348af295d310bc597886907ee2c3a56cc85f07ee28ee560931b1579243e55d84eb15ca2b9c56c8ae1093a1984434842b15ae1ad4554839325721cd437a85430d8a4a542824869893a1d9445a88c51e1a219c4468509062252fa42fc615147504be02f807d025e21a448c84eb121e10c43b284eb1822217c6a749a38eca12744d14ae389125002487c4310eca26c45718093116a219c284849d19764c6c4874ae399324c6c57449b1826e10c43b28bf11812127445a887317a616342c585d30bb2158c9e88bfe90d31d942758c4f178a10cc42fc0930375124e6a681359162227c172412f825e01f402f8134891704dc218850910c621a443787e90b1649bc2b1819b0c0d04d6218876509d622d4433885f0926122c049813489171d94458889f123213ac1728d4907e61bd427c848b1a9a326c484c77b0d1d124e21884eb17e630343b2849290bf1d9421888b510e6219c3c288270fd204dc275885f0c1e17f420d841d086a0ed44848973192a32cc87c80930a0e18ec0e249098eca242242fc76508621e144138137116a21cc275885f12e626c498d8c951462024c77549b1886204dc3b28785104e22d4439897310ce1fa4275889101263bf428381c50336150c104860725ee195c2b18587133f17642f18d7692e7098c1e8874515f5217e3b2843110be4c6c484cbcf09262f2a42fc4310eca1fe41fb849317c51fe61fb8bdc8927127417142e58cc61bf436242e3916a0fcc43386f520e61412097c12f00be52f43b284eb116a219c6398c51178e12740dec0930a1106ee45a8867026b1254284412f80fa246402f840309d604bc30785fd0836107421a87550eb206ec09a82e3093a124c2198bc10ede0b942f18505037a150c364c8d113ae1cb2249c7650ff23c3209ac76517861dbc21987a526e2234463681350f2506ee20e87590eaa100c48481bb15c60b8a0ddc1b10eca30fc7fb8c670bc6083c689412f80fa246402f840309d61b244b9878d14621d3c0cd8417086a04bc33084350e961d24171849d0ff210cc3b782e50a1214140dd8543092642d43c944938dea1cc423484a31c2d0b963b7885f1af61e4c35a86f525722d22171c765177a10cc62683f3026b1bd4347412f81021d946258bc3133e1dbc21982e305ca024c87d8785116a1e943f4886711a207040e185090a0e1e4c0f280f5026a04bc24985350f7d25ce27589190d92100c4b989b115c71fe451cc433085a2eea3fcc49d0eca22d446283f310ce22341a48509297e024c048823d227a1ad43fc49b192e613ac48c876501162ef42198c4d07e61bd439686930e5e042c27c916d091206ac303497383621d942758c3f18962f0c7fb80930f0a22d43f488670a0e150c4b9819b161925ce92681c124f2319a364c9090f1a26c43a4874b08661b22484c765190610b478692c30f0a22d46258bc30dea205443380930636141c1b2923080fb017c05d807d12122abc4b98b250c2a069c0eb8d73044a33624b9c2e109d6238c5628b23085e3f02484c07d00be0b8451c8767086225cc3b3905705c2246427589089507024c18e4a3989d6017c170807d039525ce5fc8d3519fe35a2484c4311f8225cc9618d67078f1bd434941cb977e10cc7e3407d80be415c170891909d601f447181cb168a238c1e38b1f167e2bf456845f9911a52fa1e3c76515b22aec570849d248e2274450888d10ce52fc284831719b9072e2fc88e300fa1d9402f905705c2246427581cb15ca2b3458e8b3b085e098c24e8785116a205443383190a0a0d9448441cb85c213ac0e583c70bfa18546eb8af31f8210bc55e43c78eca1e343a687490e96181c0d383c71f8210bc34e869515950f1e564842f12e64b0c8928b3883970b841e3861515062b8434e8ae30d261de40e58694878f1e343a687490e96181c0d38ae10d3a1a54571407d8bf2017c5b18a5d01760b840d8815b00fa0f1c51c84310eca2f9a51cc2e109d604dc21887651e1a22d495788730e82162c2c38b130c1e125451c4b138f1a30346a480931b990f1e27589f50eca13aca5e8f0d18e501f682b82e1123213ac1e38b13026e10c43b280bb20ae24642758d0300fa183c2fe8d1b093a375c6198cb49baf0ed421f84189a371a7464c8d4b087e210e3bd94d480fb10c422c84030f1a1d346fa8ded1bf63734303878500ce14f403e819b08261fa40df8df103ca039c1a588429a0730246a280930f0a22d47698dcd0fd2219c3c681c50a0e183c31d8d8e962704dc21882e10eca22d495788730e822bee2f28586878f0f1c4facbc508662bea1e3c9b108660f1a4d8cbc3177a127492388a110ce141435a85430e6a0e4c5a443c78eca4b0c78686f50d260f1a2fcc76500be02ec82b82e1123213ac2fc89f5136234ac6818c4493631d94589842913622d146a78da10c2a069c0ec849d0c0e04b445a856324cd26c678692af25862cfc32e86630dea18540d389b11b392c4e68d8c7693eb17e402f80bb20ae0b8448c84eb1bc627d47718dd716253b8e3b28d039dc610bc5ee8be31a062b02771cf0d255e4b0c587865d0cc61bd430a81a71362347a4facad70c2a069c2a481d7044e27d26f1c5f900be02ec82b82e107ee24642758d1b15ca) (q (ReplayFast.packedGroup 6 0x31d202fc1cb11c601f4309805f09d625842a881a9158a2c9456d8b23085e2d5a4b0c4eb00fa184c47181cb1326258430981a9147f2ca458483f915de37d4558496189d601f430988e30396264c8c284eb11c6072c03e861313260fdc5948d6d1aca32a40d3854910be19841da8d5d05c22584365499398b22b6c62b8c55034e152442f860718a60b843ad924712c3106444f843519b5072e471807d0c26017c0e585510cae022c2758be7132610c44b08a3f04c630cc5238bf11a1928fe2a88657147e2fc468549618aa2195c4b08bf117bd264e2a8865713262fc461c4be7885a2f9c8c28ded07ee35b45abc26316ad2f9e62c8c570cc232d460c41cb89d6017c03e88e31bc6072c2188be69bf7179c6af4be797ce35a43598d7297cf1d9c309808b09d637ec6b68a4d17ce343a6fdc3f90d6632846858b991beb10fc6f8c39308d9072e275805f00fa238c3098de301162efc4c98c5918ae30e478b84330f1a072c3a6874f07e60b8430384170dea06ac220906320da03826f1cde3230a10b43b38df11bea22c444983f71ada098c26e93469beb2fec5fac5e717e937c68c2842d1bda1d9c458889307ee35b46b28263041e4d1c26c90849bdb0fdc5fd4de3885a316462b8c5518b63c5c10783f30bce35e637a88b511161e144268645210e150c3c78d790e6535de8a387349a37452c39a4cdd911621f4439877519b9344e31290fa99bb1594312901c99b30ed456cc77b07dd238e56c807d0c26017c4718cd9035233745738ad1085e098c5a28c338aa213ac5abc66116ae30ca681c765270133664718ad900fa184c02f8cd91a0606a45a24d038c2606a43098cdd15ce2b442178765011613ac4908b1717cf1e343a683f30c0e1bd45f34cdd83522cfa66cc8e315b21d9403e861300be33745a281a70a92181c6c48c1118ee365c3ad87750c4a10bc66c4cdd91c62b6403e861300be13ac66e8d03034e152442f860705c21d6c9238419113e10d446a8d1308523f02689cc6b222e3192681cae715a2098c2148cff8eca33f64588893218d33763b28b3f034e15243038d851b2631cc3ad87750c4a10a466cc419162710d487d48e391c62b6403e805f0c261acc0d48b0f0f1a2c4c57948e387ee2b6435988e315c12ef698d843f177932d610484590e5a1cd437a83570e2e0d9408386c50ef60e644518295109a119c21a94d4986719849a3848f0a5a1cb439a808d0dea0d9436292a9063d2d5e4478899025e1b125a4d34515f702947774ad980fa017c57d8ad91866330c3098b57169234aa5abc4310c262d5c2a886531b421d942f688c51b1221bc8294b57826e10c43b28d97041e23143c2886f0fd24c3c0df8b571b1130ce3598c3299274bbc1e84c838efa05c42e54c339976184c1fb8b491a412fc63c693f517e12ffe24c858c97e31d3c110906301c21cc42208bfe95b3017c03e8afb08621d942758ad918662fc465f4c4d8aa2195a5f8c4eb17e210c43b28c33918a21bc44683f30dea04dc6198263218d30ce24c858d0bc21cb42a88c0497e304dc218876501162fc43c287e91a4a375c21f819b03562a240df9063249d2fc63098431026e1d9404584eb118a1e14458886f0fd2227c1fa82e515122ec46ce8bf1052a1dec2a8873529aa255432b4bf19b264c3c7cc8b571b092b6602f807d15f6022c56c86b3026e10c43b28613274e1e343a68607033606ac3c287e9037e274c1048afda0c611ca56cc6b3076a13ac02f807d15f6184c5a4813708621d943098ad90aa2195c32982090ba623143c2886f0fd216340e2848f011a14b256cc13708621d941fb8d19118a22c41fc886f113e2e2c98782e51a222b6468f4afba23613ac57d8afd17e2307a5ffc35d082d2fc63b28613011613ac35994bd1e1a0fcc17086f5188a28c44dc8be78356418c3974b0d8aa2194a57ecc1f085a1d941f986f515fa4d245864bcd8eb6107a586c6f520e62c3257ec6f515fa4d2460e4b63872a0e040704afb8c2613ac1da8afb16c61acca5e87651e1a0b8498d8c4496274c6c21f8b12977b415ca6a4b63987e2d2698d843f0f1a2c4e82b874929a92bee30984eb15f61acc216876507e61bd439685430aa22c36216876518d6083c2f0908495fb10b43b285e3041e41cc8424afb98e613ac3b2842d1162227c1728c6d0ef626840458afb0aa2195c1fd873516c2255488e4afb8eca31cc63385e3041e22c4843889f07f618941728b6118ba31b456cc171052a1df41f74a3b86ca1cba4d1c50927ae19d2430c093134504be37a872c80fb01f442f805f025e218456d8ac5164613ac5928767085e0fcc37a8b290d6a2ac495c8f2e90c3017c097886117f234d40498c5909d635a43b3842f1433535c45a4861825e01f402f84eb10c228643b3843109d62fec45a88670f0a20546b6826307e61bd469c809305c7141c18f854305c528665df8c4718ae10cc049876307e622d437a886720e6141a430c761143210c43c288b5102a219c430890f2636324c04985070a8628ec650490f8ec210c445a88670f0a205448780930a0e150c86c8a3b84c60fcc18f86f505c5243e1fb8cfc90c30fdc5ef931b17990b8e1b28732825f01f442f891900be04bc48782e3163a2b3459d8585885e098c24e8b450eca22d44628873111a1a7433a8b410e8221842c242e380be01f442f812f121e) (ReplayFast.packedGroup 6 0x15b450c88690ece04cc68e8beb04c6231445a888d11164d1c24784dd09b2165431f86250bd6345a099c4eb0c22239c2b68607143213ec43487670336100c0998c0504c623143dd888d163216523ddc76709d60fcc37a869f0d6e36545d48cb7052a1a4c8ce85b919b104ce3b388c5116a0fcc7e0888d0fce0d249268f99025a04cc2cb859b0ba6123c8d1934701d6098c89e87bb013128e6476805f11ce29742b686110c0e26840e088690ece28e458f8ad104c623144468497268d28e602f856d0c22239c30388ed0cc229744d081c109d628e46828a3f17d528e602f856d0c22239c3038adb11da198452e89a1038213ac51c8c051a8228fe1318093092e268a51cc56d0c22181c0cd8a3e91db017c4738a5d0ada184430389a1038221a43b38c0d11da286469288e7167e1d9c2b686110c0e066c6c988b5041e1f9c7cc812d0b2e28e42e9898491db349459f819b15b635245848d928383066c2758cd7178e22445868a1915ce31cc6228cd718d6231445a88ed041e22343f381bf038204b4188859b1633123c9a34b0d95ce31140cd8adb18a231ac584c093116a1f9c9264ae98ef21d724d0ca5d00be268457488e710d20fdc35986111612286468c4b098ec222fc6bd86a71a3e4e9c35f83b50ef62e2c14a83eb19b210d40b891171a212ba602f88e713422ba41fb8cc895d329744d084eb00be15b430886070336239c43483f70d662ba2577c59525a22bb623e84ac95d31d846808be315af22d404987e710ce070a4d0c05f11ce310c52e805f11ce22442b686110c0e2b5c677861113421acc6338a198aa253f24d0c761116a1f9c2b686110c0e066c3f28769011613ac1078f99025a165c2cd85d3094226846bc83f29343268460f86a7076a28646364ad791221d840cd84eb15b622d43f3886715ae2ba4107924d1f322ac409683f30b2e174c6bc4ae9986e14245dd4adb89f200cc013801f0bde43ba56bcbc11892142604981c38a12070c55dc48f025a166a558cc4b01262f0a52ec6ef00be291e3089098947f1d9c21488b511161f9c462888d041e3e6409685970b36174c24786410c4a28e41e69346947317ac6c24a318ada1da450884f894331deca5049f58c2215b44d8c05b00ae166a4b8c6fd05ca226c9ac49618dde1cb2487c3b5083d22861c48338912328e455d842b15ad21a62148431085e2b02338c6712031218624e8d0290871bf43b987908ff310fc3d0c295108516161e290188a0f1df4a0142e381f602c20e5c3f7171506ee3a4874b0d1d01ee30c8b0c80bf01ec02f86ed0dde1e2c27581cb03760b8c69a8b2517f2024c6b48263085e1d9c45888b5102221943f3831d063e141c17083650a8628c40cd81c10412195c6b0924d08e63432171c1bb00be1bbc37681cb00f60b8c5948f2f08b228fa245c81110ca227c18f85070d8a0d942a186f50e650c3e2d38ed285c70c3c0dd84310ece017c03d84eb1ada122c13182e30dda34e2245c6ef17f50c3e0dd807b061e017a171c09311620fcc40888650dea0b8a187c7870dde50f4376878b0fca1acc218876709d62fdc45f889905ca243c6b38603194106ee02f86ef0dda072c03d8bbf188e2b6c219809318ae1d8c3768c4709d6286209ac2e1248d01ee02f86ed12321bbc27581cb00f604d459d8ae5159a161458e41358dda1bbc3c58765026a27d409b84310376098c18788b5118a21cc41183d10e8a161c3c18d4e861f10c443041bb9362304209ac7651a8a31bc6048093026e10c477e88b1116a066c43287e710e64bdc28381c51b02150c104930f0cae363a03dc4eb037601ec217813510d2017c37786ed03960c3c0dd807b287a1e2c3c38b3f09d610bc3b288b1113e0b9459c87e515d20c4e3018af2861f04d40dd807b00be1bb43c58cce826b01ec0dd805f0dde1bb40e581350f161f943c3943d0dda2c7c275842f16320c3c597860315d90c3e3b28ca5163504d60dd807b00be1bb4a1e878b0f0e13ac09a8263026e10bc3b28f0d116a231417087e710e6208c518897307a2066c3a283a50e7e06fc2c384170412174c21a865521f618e46a04135885e1d943f284eb1162227c1728d491a8632543018890812304dc4fd934680f706ec02f86ef0dda072c03d8091026a0c3c189431799d22252189c05f0dde1e1ca1e86ed0f161f942758403062610a4560860315790c4e24e876507e622c4786870311262194a5f85090a0a099489e80eb235d0c3e0488135037613ac09b8431093a1d9445888b510ca21cc28284e30b1904d602f86ef0dda072c0dd807b287a1e2c3c387e5026a180c5e541358ff22fca048c05f0dde1bb40e581bb00f61e2ca1e87870fca02443018bce812330341fb8be280f701ec37784eb026a0c3c048869f1595024624e86ef0f16100c27581370862122c048849d0eca0fcc4588f0d116a1c0c37e889310e625c4a5f858b04b644f42b385690f410c3e3b286ed0dde2fbc56186fd08620fca09ac7650dde2b246038431026906ee02f86ef0dda072c27589610376291c24e8869062e491c189830f19990c5e24e889d1142223443394bf062e142252bc01d2251291e3768b548377312c570843301261d940dd46038ef6022c6eb931b0c0629749b68a110069264e225933c92c3017c3778bc700be1bbc3598bc291c718943c841cb8f16222452b407d8d3e))))) (q (q (q (ReplayFast.packedGroup 6 0x2c647ad8cc90c463234096889b15624c1437a86fd1e5a127487d873d0b15349e5778d269e5b34f46a6877d0d212c6660481a70832107451f825320ae413c30a8afb1632112c6244b19981218540d38d351e5a2c640d450b58dda14b284cc5750cce2ba218bc49d062e52fa83cc57526653e3e7c78b251951234e46991169f1f343c0d38bfb085635cc3b187a5117e234444c8ca9076a107451f8b5505c2415c1298d711f1e1dec8914b219642319a839c3f718ad41b613983d8a0bb098c60145f98ec617e2824c6ed2035411e99394bea03b224c9a34f2b8ec63cac1f9501981565212798c615034e13c47984ff7a0b6302420c8a3f088611048b54ff38c4643ea7e4c6231f8f4c243ca4a418baa290256bd30d15ae4c1244dcf8f11361e5a7e0cc3f08562f0a7d2c12d04ae0f627cfc05722113cae275836b08561d8c3c28815063e023445288b111264d1c361848f1e5637b256dc26315b530a66148f8f8cc21b1a7b1c429085e2f8a7b0c17b0b993cc67988bc49ebf4dac51f4f5b8c2a22260d388890c113cce6aa87751a253cc60a380ab03b13cb630a81a7181234d410b8b191e593cbe0d39297191a18ca796c6090a2f145c0eb4f2b8a861492792c8b10cc24e12790c623252d35a60d38d689e2301bc07045f98bf22312787c49d18b13c2e90984c09e0b174c2c34eff892a3fd47f984ff1e1d3bce1b0940a9ddf4b6485d81d69af3069c6bc4eeba60a300a771c3af260137b61b5842b2739378e9d6886a9b1f15d43ae4d5390de354a6c0c76f0856421c6bec45f21f5354e6a985869af30ebc6b4d04f2085354e09683d69a9701540ec4d45892a340a69ac41d25da1062693c42b188934862f190869a1b15cc58d4d098c462472674c5430c4618fa66dc2451775333e27f8722999b08949464cc983aa076407d80b4996b2bbc622842b178d30565a983fb182932962f08cb696db0fe45b64c998bce342262acc5518d6178462d4c558bce179462a4c978bca327a5b5c3f707f22daa646c0d71631321e1fb83f9170931be042808b019e4e5262cc5651a052fe6034806b032d2fc65fc85e10bce2fc2627cbc5082d3126012825505f203825fccc490bca2fe2625c1d5264a064a624cd530bbe3592623d03b0d2530ce035806903293026043802b147d2fe62eb8d7c97e3176c6ae4bef80d201b416e4be78c3e052c83c937703b12f7e34a868f05261c4a5e9ca3f03aa076400e822901692f4620c841b01122f125e5c0870112106a5e2c3bb077a00d25e0c087010a07625dfcb7907ea32425ddc35106012d5e23e84f896ab198c37e931d26b12d3e31285dd2852510a5a0c14b22252cee3bd911c965f10fca6a4b25887e4e3a591ccb707ee321a58ec297163740ec34a4b1981be08148324af58dee1b1439d879295cb18540ec924103a92b6e3b388c51162208c40883d1063a02349c54ad7825a2b3610481d494631bcc3c64603887e11ba249cda90d5e3682189c6b90d66367a099c05f0ed21844099856d0c0e478c56d413380be18442b686070336239c099876909d6124c518878d0dde0c4c5728c4f178a335c2198ad686271da4308878d0dde239c1898431085e2b32189c7670c2215b430387690f1a1bbc0cd88e709d60c4c6a78b4515ae3042189c6110ed21e34a1e87e511ce0c4c59d869d1682180c57a43138c2215b4303819b0fca1d9c3b486110f1a50f4377856d09d62c6445a87e710ce0fe41898b4f1bea2f4a58cc7691a8a1a7464c86031a9528c6099911b0ece04cc02f88e71f4a124c308856d0c0e066c5188d4f168a34ac6cb88b50fce3e6409692d10ba6151c8d14a3187ee348434e8c8d1462349a586c38105a9142621782630a112c262178ad095df10a42178bea95771dec334875c956311548324a5d80a203f40584a3f883a10641ad8300947310c42178ac894330fe45b949a18c3e052c2cd449380be122e3b486ed23e50b9627184dd09a23fba0e1c759082d04ce02f876909d615b430888e70c0e066c3c686ef0dda070c0998cd715ce31445e394bd15ad04ce0e1805f0c2204cc3b4878d0dde239c27582e515a22cfc2178fc105c24c6c57b42e58386017c30881330fca0b9424587690c221e3437786ed287a124c3018bd491db151c86144938d3e303a245c05f0266070c30887e50ed21e3437682e508621d9ca1e84eb09161d9c3b484eb0926180c64d4509918a208c44683d1157619d2172c4310ece18443b4878d0dda1bbc6068d490126352427587bb0bde364c2a392d28387017c47382e518860b94275805f0ada1844303819b0ed21e3437786ed0d66070a189c4330a11070e3b08bc31562312c21981c285cb04cc02f88ed0ed218443c686ef287a1bb43f288e70d661d843b484eb159210bc458889f05ca0c4c59c48ed8266017c21887610ed218443c686ed287a1bbc2b6860703361f9427588b10f0a21943f488ed0c061acc5e78509192923b63b4878d0ec210c4458889f05ca1e143f488650dda1bbc4768fc105c24c6c64b848b17a123b66a18509180d122e21888b10cc2024c131848a838722c43c288650fd2070a3ddc6110ada2bba0e0c5ef25c904ce02f88e714ba15b4308860713420704434876709d623b451c813315a2098c46283f30d3e1adc44686f516862ae49a38af7091e0a542ca86930bd64672099c61111ce) (q (ReplayFast.packedGroup 6 0x18540d0860a9e6305dc95f4e9585960b1c15b8e949e5f047408f875c96931dbc5a44c6384464d5a61ec62124512e2630a860491bf237c5c48d1c96bf31ac5af83fb18790bb611f82ec96d7151c5b54c1580d6036c22983e8977f028c0eb4ad78af6181a566cacd15ad2dae24a85e11fe92b5e5df8c26959b2dac60a4589888247b20d4c21b035202ec30d85d3045a196c2a981a7159a075c3a780ab0a3e501a0d4c5890351264e3568c628b130ed405d81a720be107451f8419004a264a123c4eb206906a612390490e9e06a2123c21b048e02ec2e98588848f3b8c56b821b0bca091a6acc5e50bbe3562795c5df1a0d2b5e7718ad717a931263578cc495af330c65a80bb0c36309c1318c9115ae3312288c5110f1930263bc86908b13186c83a814b044e3cac99281d48437086c05d861b181231242c44889834e182a2c4c21b0ed2162482488888b13162410d86f30ed23bae05d88e78c361e32444c0bb0ada069c51f80331dd5162610d8889076a02ec0d388e7083228fc20e905f0b12009499e48898436302483a80bb0c36222483b93251e57052c0c94eef8ee6361a775c61b1b0313e43054d7981aa034c22a4d69981e098c63a4c8da31a31da130c26304c22d42624c75b24e9302605d85ef04352b6e34f8da6959b069c56d8acc8d931dbc3644ab186aa115210dc6b30435145e57d83d4843702ec30d821b0eb61d3c28b878d1562186c0d3860b287a3d4411692970c5a2bf2558c0bb0c361d3c3c690491811145e10d874f0176186c518874f0eb602ec30d8ab1045a1e340d385170c152ac61da875b0176186c0d392970c1618b40458ab101ba3cc2604c3b50eb602ec30d81a7252e182c316808b1562035411393da8a9318ac2a44bfd9826098c63c4bf78d5e304a5e9c6af1ae92b962738db29113089c05d421b843622240d38acd817608b430d8a3f083a075c00e935d08e522260d3841d111234d405d861b034e28fc00e8cc9083210741ad9057006600946048f5b044e3bbc32d84f902fe182c3a983ee911302ec30d862d1111086e56d821a8b13067c646421b8436069c20c8a3f083a0be4566844b1985086e10d81a98dda02ec0d381a9004a28fa10dcae50176186c0d38419083a0b841ad8acd0c5a086c94b891d03aa158c275812d248e227443784990b112d263ba8cb095cb2fec6878d7508560dac57241a98c36069c0d48419083a417c316933c95cb02ec30d81a708321074170835b159a18b410d891d03ae13ac046924725520c6a56dc1a71fed2b5e37b8f2a959b302405d81a7147e417c8b548d38aa6038205dc0bb11a6364c0d38d7918ce0fdc6598dd71a31234e5a4907511a60ed456680bb15ae02ec56688d3076a0ebc5728b490a92188c3ad8615034e182c646938d0ec208944e98adb1e622bf48458c950a9632f25a4c8d30eb63cba469c8d317a62b9256dcbcf085e307a469cae515b6234a56bc5e31941267e5b0928d0d7231c2469c0bb159a267c57281a70c2a3cbc20c8dd70ac610d46bc8ad7169210bc5fb8bfd2522234a5a4d0f90c4a32aa56bcc5715ae3172572cacd01763bac5a48c49034e28fc01291130832112c22484351e5e158c05d8acd133e1d846b48d811ec622d479988730b0e04b45724d818ec22f0c61f8c5d0c4a3602889c0bb159a35a467e499f933e17746aa4eeb876a0ebc67ed3a7183d2b3605d8acd19f902ee77580bb0eb641d47974b01a1f60e4c58045098ec61422877c6af1b3143663ab856f1635430e3bc875d2123199ca4f40bb8d6602ea5e9cadb17a53d7e55d803498931da42b681a717a63d7c3be8c48a0b7069c20c4b49969231227c7c49f0b353d8601982789e5b44842d54f0d886a4a9a231d0f92122235c44584630c812d260d385730a92185420c8a3f0c1618c4224802500662d2427c4eeb8d6633f2624c1a718921522684c6af18f133f667e8d0915b730240d3904f147e107482b8ada99fb02ec3b48cfd1a1215ac3be81a71ebd349e26385a89a132f4c05d4cfd834e02ec69a8c8d11cd31263188d3497a715b47974afb84d609cc01a489b88aa0d8c1af8692817702ec44d8acd876a32fa44dc0bb1b26226c69281a71bae32fa44dcd6d0eca303421587a511a22a240d386150832107451f84350066445c6c285490ae63234305933d15f613e205dc0bb180a3b8c6358263085e365c67f8f8e81773e3c44d80bb159a0ed45ea4acd92fe069c30a8419083a413c51f843520ae2b3456dc1a7083a094c0198419088618542b9860b1892416c27c4acd9dd6300c0968acd261902ee7c78ee301760ed46138adb198502ee44d8f8f1dc602ea56dc2630ec610bc67e40bb834e375c66181a7083a0b8420c84350c2a1d8c05d842f0f4a2b6c78688d10e7e13ac68487948177069c20e9057083210d451f904f0c2a30246938bd3025a089498281d718ca02ec8574d27834e107412984190886416c624489b9dc61d8c0d386151a4e106420e889b086a0b845e38c1115de3c343d284eb11a2182c88b85731805349e30a81a70eb61d541da8f2f252e182c9c686311562037406a8f3109f2246400f8cc9016a075c0c48f6091371d8c7718d270f4a23440d38419083a10d482b889b222e330c6c48b198efa424a44dc1a7083a28fc129801d20ae0b8420c835b086a30243b18f8f1dc6349c462886f0c2a) (ReplayFast.packedGroup 6 0x17c47a483731252269c52f859f01b618cc4e7806f00d601a47ca8f851d3251227caca5f0b3e036c31983730ea6034411b92971f993d26494951514bd21b62cf80db0c66273c510875300de01b44368ffd1f6a29347ca88d71116535c532d2ff1241297e4948a14934f24a44d38a1594c21df44f1492986e624a41fb89810ef629aa494c9c10ef61a9c50a4373aa32299449483731e920fe406d8633139e297c7e2892c94bf1db452f8435286a50aaa8cc9cf0bce3d22a1dcfb113993f16036806905ba0e4c4efc6b913bd3ec606d806b00d2008c52f843f035e089474cc14b031d233632088cd1105297e036806b07d124a65328929134f18944e749298c460dcc7a4875300da01ac0348023002e27341fc83e9126e10fc4948195032e089490f815b0c22181a494c06d14ca1dec52d8f490e921d4c0378069002e00943518a5f07260b54824827d0c2251721b9c9cf14ca265c06d86330c4a269c036806f1f6201a4759806b08b2009415a898112520dcc1f48fc5087e444482c49a7939e29944cb862501b618cc0368069134e135474c49a78cfa269c3bd89809e933d244dc486d80de01b47da8ffd10da3e563b687910cfe3e52436c06b00d2234446b886d28753d265328f48aa2f18945304f4981b618cc4e78a611e92545625a8f95952a1dec4f14f498c4a1164037806d00d601a47a48eb31f62278c15a83e907fe10d421f8829222e28043e587fb11a243248bd88351f29544e31289ccaa2320d4203550f844a065a532c77d14ca278a539c1370b1929ae35389a694cb1de43be89d98d4e27624e7ca6514d601bc03689cf2a1a4fa2532ca730d3a2992a86c06d00d6542e3ac875107dd54261d3879caa0f11a416e55058dde0e34397550381660ce2a80c77b284553fe1b2846ca9fb498417b81c2a4c31bac93053278b3e294452685d514e54636345918ca5ef41ec13d4f99885a3e62959d2b525653a4e1a18e92987b1b9c9934891815e30f2444c615111121a6434889092fb03a44be49638dd2258a971c60f25ed2b5e30a8ad6a3d718449714cd78ece335a42ac32123d5149e03188548a4b149c3c585249d2f0d043e287a31d2d53e60f092d2a9ef20043d88073000a0a12887c07f221d53d62a8870709f153ce0269080a9e31d8c3d254ef84de0f52a76c42d1a0553ae0a894b8a9cb04b40c754e380b21292a70c17907660f5aa5cc5ef2971537e1379042a9bb0d5c9aa54db8bde53aaa6cc37f08d5535e1078640a9ab346c3964d619ab218ac2f285e71ac1534e02a805903a5531e06f8712a9531b7c0e48698a93f0214045852aa923021c045860aa4f325b493c8eaca91f05d481e85cca91746bc914548582d20fbaa3fc17119061d6c95d547d859e0fbaa37c3810e161ccaa33c7530eaa04aa9cecbc5006a04ec0d18577273951963bd8295163503e607c80b49f9b47cc58a4f79831a076a61bcc371a1d3dd67ba8fcd08ca3de260ecb23183950f621c90faa7df18549f754318eb21d441f65429851a0952a0bc16d08a53bbe3b78eeea80f1a243ae540183160b729fac20508a54fbe5c4860b03fe03829f4c77b0d29050e5e28142994b01dc16e4c97992e32929edc61f02962f020a1c61f2016050c01a53d79eda1a44383870b060d4f460fb81d2a75b156c39953ab81a2156a9d3c57509194e760b5812aa72b0ed458c4d8f8efa363a9c5c33706720df418353858a8e4e06312908aa6d74dbc6c4535d83ee34d261bc5d71a2d2dfe5bf8c50964f2c9c61b535784862c629a1c3ad26654cfe17383189e57179479552f78c564bda996c14b27994c9e38386de9f171de47c552db83924c727dbc087011210727cdc08b25b53e4e10284189e0f068c0a081d89e033c047db8f0706223e6a780cf9306160c547804f939de20c347c9440988721022686c7531a194c763498c0923392b5e0d28ad6a6170d4418153098ae64fa2623cc09188d4c0e8808608a5df0d4417f52ed81a6156a8a1c0df2285256e022895aa5cb091418252df85ce405296dc47d00694b4e0888160a387108c8e152b186b60c1a954c75b07ad325e2f38c96a53f1bd436f4f178ece3c5a777c7751ddd4a562a892d8a52350c49a1528f82e22c6495d835f05394a0e1d693e8a4fb0b9c18e5279898e3ac2898c1a10c0d050e8988143034604ac0c181d4842f156c39a4207833e112c10b816d040d49d65ce85e1175149ce5d48547172549be8fa83d6a4cf1dec8d7875c9eb73d6c648526386a61a4292cc8990d8d495e23d91f49db73b6c0c7524f874e4dba61ccba507ea345a5c3c3f9170d2d6e6438b5b18714936687843919bd491e092875ca48303540698452a46330d41738c76a4531df47c552258dc61c2417f521b828200d28fac3b1076600d2899c205226546be1db91aea3e701b406e8c14a2d301548b451ed980a17845fd51d98406065a8e0c573171146be1dc8034a3271c5c399518d86c20a728c2c06528c945ae2a38644a297156c3984b5f99f21bf467a48df91be2d7a8a3c1a1042e075289ec77d0aee0ee43ae51318c3e402c01a81430b2d44967fb8d0ea23b02bc9d5511382e20fa283bc14907b5417e3ad83eaa0934b042f84c9998aa32641fb8ca5994a32a264ccc991a1e178468e4c998bca32627bac45d08be3dd2804c43920113fde5ce83f518b53d6e21c8c7e9e67))) (q (ReplayFast.packedGroup 6 0x5546aa8954f0ba61e243b585e12aae31cc6c981372aaa2cfaaabd54f0f121dac3578c791b3204dc5a39555844e554e3158654aa9f1da4aa755518ed2179435986b91ad5553e5e98d6caa9b1d243a681f903ea172aaa5c225033135be3b48d6f0d461ab46b34d6f8ed235ac34e8d6e83231d243a6816f0b9607e40c853bd825a1e243b4876b17824ef452749538e9e254aaa4c7490e9a01ac03785cc92a73edc4a955458b0604b43b4876b0f0631946ae81372a8a2ccaaa3c38105220b72aa2ca611b0a298c2e987890e961d243b48bf1044e1a7c35786550cb638346c38d8b03fe4924149870b0d212cae09b8b2aaa871d3c1c0839312aa318c6eacdd5083154fea6e872c8b07355c2c18b989aaf2e642f28d570ba62e643b58b69026e2ae409685e11752089ca9f4d578d6e355a8bec78922f955063c38d7718c554fe3c481db05560662a5bc70b0e5d355e2e98b99025a1e243b4876b0bca178427494b718e6364c6d18137167e089c919865b055615442518dbc98bf18bc81c4b998ed22e6435b86bf1ad92e663b48b990d662e72596c7690ed62cb462f81371aad2c2e3b4876b1a0e30ec09b8b0aa15703dc855440d874e0b9c206553d8cca1b7aa9dc2f705fa09e2a9cc387067148563b49214aa6f16c48ce553586be502a797cf2f0069528e91f94a30c094cfe212933eaa670bcc20e51b7803a46daa45d48b006954c627a891c9f2707fc7c9552f8c261812a96c1e703be3a02a95c78b03ad54a62b595278efa05c42e64f2d8aca1dd488b86250baa3cb207cc78b0669012602480f8aa4b014c96c52938ad64a4aa91d37f0c2e17a4a90c0590b2941a6a19856520d1547e37b86c6aa3b0e5414e8c3d8cca30f2908c61f0b3543de2a89210a0bf1c1c91a4e0d8f12075246ac34b05111ce63a9905e8e6f0d7418346c58e6e227c3628af50e7243da39bc8d511621cdc3c94dd1852a0b5a6e7c7650f4906ce0d98e0d0372373a0d9c1b7036637428e6c713239a1c52a6cc105207600b400f80e100f21114a6c551b9756545aa8ccbb116d2098c5a84bb384ba097c6394babaa322ecc5d786a317552ece34e86ad1765546635486b50d76366aa8bd51717621abc5dc55178d7a1adc6d15515951a25fc13189bca89300f4a24551386c61c4aa87c7f110394bee3b492faa9ef0ac4a7b5507805a129aa7fd36d05fd533e24084a6a94b4db482c5449857601caa1dc10b0ab950d6069855ca6af17bc0cc5343835e425e00d9096a64f07fc0d7513587c611aa855c34321563a4a856c23d06162022403cec51d7e201c76150978062129a832c10308e540c60f0913521713ff6040833d061642b27e6c33d06e93f16125835905353ed66c68d670bc636727d8c48309813e5613b91091f0f0eb402b83d69f0b042c16880789ed7003400988ca9e9b1bbc1994c8189ea48fa60bcc8107ee305a7a4c171032d3c961f583ef05ba11141c890e69e330d84a464e9997da46bc58c4e8380b609f2548ca9117e5305614980e097f347d401a813d07ad2fb633384b90d292cd61d69357251d2a463598bec94cb095c09c4a5f8eb61d542e54a518ed64d0a50ac15107b5282614a83e893bf087423549d98cca1a424e6c4250f49272610e844708d5270621a94fe9313262459a49a789ee18124c4c6b3166d26061b082d6926f401c16b492980b63e6a478c7631e4923ae20c874f0836022480d86e90de24192441c1f3035d21b6167824305351f8e0828069040a03823c8c08906b203820afc0412476057a320c1050c92156a2c8c6d91dbd0f1e1c4827c839b1844a5241c7934e298206ec5910fc6071c06e8771139e174c036806b039a0fa421a89cf0ba6189488b88d7111601ac0349097031d0736037806d00d601a4a89818f041219044418d7b13b20f1c3c840dd8fc6071c1b980dd039a54344c041cd80de01b434a8a6a81bb0374036806b07ee21b44e081cd182921b61fc886d125a062494689de90db01bc036950d0d2a1ae4353806d152224fc1c994008b231f8c0e383730b22265a405c66524c11646036806b00d217c41fb83f9141224dc4e683e907de3ec43ad85912a0e063a2c8c5f101b618cc2c847e394c2071c06d863306e6273c06e806d00d61f8c09689e307d20fbc21a875b076a4c142298a4d1f6216462c886068fc7071c2e989cf00da01ac034818f0412545c32088831af6445c21a94ce839b0ed41f741c780d601a40ca80db0c66273c01180170fc6056c43686251d064c9c0358f4d00da3ed40348197056a071c0e68f6b1e320394405486d8046005c3f1815b132e01ac0348a6107ee543c50447e3939e036c319856d0c22181c494886d0fc626e42ee898125fe23ac7d890311f0e26223f1c56d0c22181c4e787e314ca06c406d80d100d601a40cb89e31f6208da3f1c56d0c22181c0cd812d00d601a42ee88f10862065c10481bf0fc61902478c06d1f6a01bc7fe867d0ada184430380db00d6008c97f81af12263364478486d94c215b44cb861110da181a4d3c3f7141124a62b680db0c66184430389cf0c4a265c530886d87ee50ec504437386e624a4818886d0ba62fe2494c86d12521d4c4d385d325fe29424d3c9cf10da24a42f1877d20ea2722494c37310da174c0358069125240c40cb492990da1d4c50a85d325fe4c9a436ca5f0b3e0dcc49489a710da) (q (ReplayFast.packedGroup 6 0x11cc6228997133e17b4635854d0e6a31e24cfce4908ca38721d0cadd038e0e84239812d0f0e1dac3598c3f132e307c0b881930e6a17b4638854d18cd265e70d84651c8d0e860e3812d0ed60e844cb818f15ba05c44cf4add8ed630e24cbc45907f6265c3a4874f0ed60b4456e909318712b763b5899f8d66307a4cbc12d0e921d3c3b4876b16ba2b345ad8b61212605c41a9818f02060aac03c8399009e12641848e051c2e02546ec43a1838e0e844cb876b19dd265e081806908de0d544cf838515ba2d9c3c4812d0ed6265a56ec12d0f121dac0fe899783aa43ac4cb499f88de04b43c4876b133e111c0fe81d5055606cc569499f820611bc1aa806916590e863c481c70742195c09687690332063c2f8817102de2b74558876b0d661afc4cf4add8ed630ea1d0c1c7025a0e8456e8199188716d40c74add8ed62b7461dc46f19dd2b761aa810315ba05c44a990e695bb08141aa810300d21d243a78add21260b44596c0790032038256ec12d032616c4102810300d21d3c98b8fb723622cb24cbc1b318850e860e3812d0ed630ec23783a1132e063a1d0c2050ed604b43c48c9d03aa2b741d081b2993b08140968789264a10fc91581db074303f41d04997840a040c1d0c76b132e26643c3903907412cde31d81e50429264e6d884651b71153e3b4854d166d10de8a082d8838f153c0e387490e9e1e1c3b58735086e362c6328d85193a32c434d89931b0d30c69a28c5a886f071c2a785830f0e1cd421b83cd0e921d34aa7910d031a06047348e490b9a38ac390804d1b46555c618510d879a1e1c39a910d09ce38a48efc4e109ce135472c95691cc14436aa78dc31b7236cc3908da3093213346de95691b7d10de3b584368a9f1ae42a781c70f0e1dac39a86b318e1153e35c83f70a9e071c3c387351adf1acc691454f8a9e071c23681f70e921d3c1178d6f212601b4abb4d6f845e153c0e3846d2af22bc462fc1f70e9651ac070874b0e920d7c1b1869095e31a9c5784c198f1244045b3c08701c12cb63a587490d4e1a3c578c6b31971153e0e387870e6a153a4ddc2330be1153e3a4874f0ed20e8464e822515e2153c4c9c295221a0fba2a7cb2d1ade1a7459543a18ed6264c62e41c793764ef42c181c70742153c1e687490e9e060c0c68c5f16ce0fbc4f18c1896cf041c3a587490e9e1d3403690a116ce4de495392c123621a3a62fcdb31c52380416580f123be044485f816298334ef43b48cbf19521abc09b8cc52a822bda5b3c06f2142255495349bb8b060e842a7818d07420fe41fb8583038e153c1e689bb16ce0b346d98e2901e2477c3d587cb2ae6060c7004b678e921d3c35986b921262d4e65e8393191126ee3a786b316e62e2c23492a68a9f0f347348e2b2052139c6e243a18f121d34a4883a1038e041c3a587490e9e1e1c3b5854f28d61acc35c8c711aee462c4aa83ed183d153e3b586b30d4e31b21d0c76b074210de63c876b0d5e31ca1d0d3bd038e041c1d0954d18bd0e863b58583038e0e841c48393196a08243af84370bda31ac2739084886f1dac0e383a1072631149de89b90f0e1cb4a6e89bb020e060c2f6818d18d6371c6d78dc30a8a153c08881ef12aa550c0b38dbb086e30d21d0c76b07422da435b8c728743041c096874f0ed60e84aa68c1916ce11a462f92a72af10e86083812d0f121d243a7876b0bda2d4c56692a7212607dc1aa823720d60e840368bc122e92d4e3a78469254e2d4aabdc6b316c12d4e3b58b530d6a307a0e3c1c70ed655566328c398d6631720e3c3650412160c3af83cd193a071c61c8d171962555421a8c2a838f0fdc64e83cd0b061da4578955508d2071c6888a0b16161ab4aa08d14aaab1d243a783ed07d6060c1668e2a993b314c5c3813718720fe41128ab298730894aa94b8798720fdc5c34af187ee32746428137044a2bc29a2c49d18a1320e0fb8469156130663a4876b0e9e2b34849806d254e4d14641955496db1da4654876916da1da43b58c18aaf31d3c7db892eaaef1d343c4874f254e1114a4880e0aaab55343b58acd046e05c4080819499071e243a4874f0ed61d345e0822504462b34953909319060d7caaa5575a2b20dd2ab9c11102c555c63b58accaadf0ca413b4c538ed21dac5ca8d5d07f2314aab6c76b009a09ec12282770f0e0aac8148334aad708b432a556980b6555aab3c1810b9a2fc2ab2c7ab00e5558e28e84a2aac304dc628555f8ed631cc09b8b3eaaa71dacaa9555d887243e2595c76b16563172aa4c789043e18bc32a5345aaba1d243a7954921260d7c9a28452aabb1e2410f82050ca9554e63287691aba04dc5994b37966e04dc6b255458ed61da462a91ed04c637ee6b685e11b25194e2f28dfa8b07160caa287830ca555463c4938c98bf1e1c6bb954901c1194eaa884d109c613a426e85d30ca6317caa9555b8ed239646e18e612ab3013c8b25553a77a174c09695532ab64a34aac8192aab71dac3b485d32a921d243a787870e9a0604aa685cb01c20e0439791b107da37c464c55598ed21dac0b88c98aaaf1da48b25553aa921e1c0c88dbd1b7e408c070870b07021cba62fc76900ee36f46e185550945194e32980770aae370a329d3bd2a921e243c3955318be194aaa9c7490ed21d342a884a31b7a554c0c0864d0b95554e3c49552aaab318c07081ff1c19) (ReplayFast.packedGroup 6 0xe4c9d28a0312fe0b9c598951504fa374454c87170dfa3e5a598ca2300422cac946818720f52cae06791fe804300849e049e1876a3eda4bbc0d9011602244f045f381b2489a010cb53086a036406b808b0112021c4ed8b310042182430693b90f161d4c3ab875b0ae61a3c34a949d1f6e479c14a845316b6298c53a8a4f124652c44de402196a62cc45b389db1656036406b8021019e022c04391010c6630643c585f30c2618543bc91e516da157c4bb4b6d81b2035c0448b6d0eb23edc22993a5151a293c5198aa3140625fc24e82e71d352db606c80d70d2a1d741ee889b08ae4e94597897f2a2a2a345278a331546248c21985f89663036406b808b0112021c307860b0ea61d5c3ad8695293a0a545988a8c96cf276c016801909512d765e5892e96a7279c546877b16a62cc25adc01902724e948844b53852a1a543ac83ea96631adc4a64b2f8112021c9654b2ba782021c74380851cf2036406b8b2f16562d4c598845296a72cbc0438e87010a39e406b8089083a0ed444d8b319ea2248c0da82331d152cbe0438e8701123a74010802d00323a945e8840514052cae54680d7011600b400c808714ea2cac880861313b628cc2558a4f093a3aa2595c08701163acc585c62514c62b762b9860c956709bc83b4aab806215e491f899fa64e18124cbc32306aa10740fe80e0906b00d40d68bd090670bdc4c7844d866e105607e80b2838f10543ae415f84de0cca04ed043258a015ca9d405f825a1da43b581c700be0f3404e83f7089a057c419899f16ba20d4653928d11b920d63b48b5d0d5a3282419c7691a0e314c6aa928d0d5a356a2a7c699233a1b720afc44d06ca017c04e83f907ee0f341e581c70b0604b43c4875f026e057c2a78b871a222c2c0ed808d0d5a34541c483a117c1153e2c181c700be0f3404e83f707f2113409b815f0a9e4a344198cab0d5a32ba419c44d0a9e071c946858300be0f3404e83f707f204dc0af883316621ab45954833838e11bc21f844d0a9e0e1494684350b06017c1e583cd013a0fdc1fc813702be0d9409687891782076c706808d033620cc4cb88351c51265e3a4874f059a0b4c7924833980220cc67148358f021c6c3568ce10f2644e488f454f838e11bc21a858300be0f3404e83f707f2113409b815f025a1e243c38b6f156610fc0ed8e0d16fa2d6c0cd911f0ede38a441e883511b21b243c9871b1745057e096878916ce153c0af8aab18862dc22a7cb5d0d661ae45a9444d838e04b4239805f013a0fdc1e6844d0d663442226c4730f0e113461d87351c4238a43908d6e889b1acc644409d80be0f340e3812d0f121da43c3876b132e11342398d171a4a343c5b381371a3a2c5c0ed84990a9e014c56e8e5925ae12a4019809d223a128a56ec4730f0e153439a8d2c8a9f1da46878d2509321e240ed8e291c4a0154aab84cd1c4d11364cb805f079a071c3b4844d1aba343c2a7899f82be2db22a7d28d2a9d11361b2899700be0f341e581c7025a1e243a4813715ba113416682d3031e153caa98d1703b638342378385011a066c992843518062cbc6728833863e49c488f454f825a0b4c0c78199059a1e243a587490e9e1da43b590930b721a542a781db0652014c04e8033095232fc24c91df12ee3aa22a7d55f0d3e2d0a226cadd00be04dc4cb83cd038e04b43c48e29089a02340ed9553162e2d9c946854f168d113602f83cd15ba0a9409b89970796071c0968789106607544cf844c90671d7c0cd844d16ba345c237843f086a20cc672444d889a32fa56ec05f026e0f340e38583025a1e2456e8cb116ce2bdc65b8c4383b62d6c7088e2b1c5218ec71682ab18852d6e3b5956e95bb265c9de805f079a071c096878902be554c5308d1703b611bc22390b282bf04b40b8818f020655b403c82ab1c2238a4700804f1ba63894281815e932f017c0e3812d0f120fd456e899716b604dc4cf81db18ee2e940b882ab031d31de0e3812d00be0fd456e899716b604dc4cf8e0d18ee0f34708845f1c4607f41aa93bd16ba29848be4c77932e071c096878900be0fd456e8b5b026e267c0ed80fd08b24ef43a4874f0f0e30ec8148a61174a063c166816d07d60d5481c945096b71da43b58d5d16ba3fda4cfc12d2aa62d7455c499795ba017c1fa83cd038e265c5ad8583133e04b43c48769187635746c29553174a076c24c805318ee264c2678c9d08ca385c8b28e18993b1da472191651c8931de3a4874f030a51f261dc7490e9e424c0b8818f059e55b25adce2108ca384256ec05f08b20f341e581c7025a1e243b487870ed632c446e8cbf159a2d9c09b8cb715ee076c046844d132e153439a8cc4889b1d7c1b286af198a0e245ea83a1a0260c7a02fc1c70b0604b43b583a1277a319456e8b6718d630ec22c805f08be2d6c5ae844c98771dac1d081c7188a1dac63986af18f24a345964b678f1245ca226c7690ed6316c639849908b226e43c4874d041e2b9c0ed80fd0d5e31e41c093ef228e509c96b844d1c9d2d763a4874f212605c4168818e96b711643c4876b159a05c40c9818f0bda0aac63581db041e2b9a02fcadd0ed21dac62d8c731c3a386c2f68c6b0a8e153424c8c5118f2017c1c48b2d8d6e2da202fc7690ed6316c3c4875f0e9a2f1c65a90871a06188c3a0860509ea13ac63b805f24624aba56ec76b0f0e)))) (q (q (ReplayFast.packedGroup 6 0x2b744bc48fd825e12944b988ef01ae033c11b891511fa240c48d85f91221241e5138a6913e2242c049927c91f7083c5028927150523be097897300422714847887711de11b421a87610f4a234404580870ede43e43c986230dea1cbc3c5860891df04bc4e2897302720064015839304f121de59786bb11ee109447444a5929225ca097c08500520064043812f094a276c9c8815a894b04bc2528227039e280a1e3ca63078e272a252c12f005200644ed815a825f00843b0808b010e21dc10489db094a25cc47d89a5130e23bc48385730c1a188c4a7812f132a34844ce412f8116021c2b9860d0c464e343c589db00421d844c889a90bc625949e288c111a2150c09794429323276c0108761147a289c4da896a929f247c4d4890a91df23bc2188a7491df23bc219894e920f008410489db094a23ec4b989a5130e25e44d78907132a26644c889678aca3512483c9db120e259c4e68a3692cf1d8409b896727662892483c907139b18944d44967826e2a5c9878967136b4a2449549af933a28f45298a27121625ac2b2813725e224aa4d4c761210d269606b80cf274a26a247dc4a50042022c0438233044e4b8c30786090c9623ea4c6c08b0112471a47dc0870116182c2b189db11f623bc4ca89a5133226444c6849d0bb253b247dc01913b600b425583f7140e284c5058a0511f612742ec81371e6d26a611b8987810a021c99d497992f217642f18a5292f328dc2ee8a3c92e7008435986b9150912964a480870116184c30489db010a00b400c902d094925263098f23140524ae2178093026e071248fc9db1206021c2ec85e3120e4b8c4854877810a021c0e988770042247c48888ef0d6a239494689cc923f276c43b80211e362a4c48f892b026e290c35a8935251a0fdc503492b93b600844ca89a513521ad44d7892b0d8625cc946898d1b9e23443b78793086a10e45e58986923f2a4c78d8877004225244d289a90d6a26bc49586c3123e25ce216928d1319247e4ed89950ec2022c0438dcf116a23444399443123e188c56e8998929321dc4b989490042022453f8c3d12824a341fb8a1692e72a4c78d89db00421b0c4b986b3148525ce21887610116021c6e788b5118a2344439882312e615cc3068623288525ce48f8a5912e60fdc4b393a51415247e2b285d90b0d21de4ed8085010e074c01080d910ee25e448f86ad134a244450e8a7e923f021404381d301b226d454f891f143b04dc78d8a930d861c4c5ac49cd87ee23ea4bcc02114961ab4521487792f200843b0808b010e47945958aa30f1621dc37a86090c16188c3ad94431f6e23444e68a4e92f300844bc8a850d4629ea4bcc979004127de010808b011230f437086f50ede27dc3c94a178112285c61e8a1c935300840448c3d134a1a744d44b0b8d7e00824f5c9eb11f6249c78d49eba0f62712493cb2f13d602245388a17124e30f41738a1c94e300849d28a6d12621ad45094927804225bc4ae86b5251a249a536c08501121bbc9cd4a178042284c34e8a1693f30214044939a922b2cbc0108761011602243738c3d0dc224544a086f50d761dbc946939f13ef00844fc869d13ee10e450949f993f210e450b46bb965e10b4219842713d61aec4ab4a69804202245388c3d14d21a745364a93811602140438f2715263d540dc8ee09527022c04280871e4e3c7a53ac42f11d128ae9d280891f6e02ec3ac8c3d12ed24ce0108a2b0d6a24ca531c085011247ba1e3c01900560f1c13d494192820082527cf1d004128ce2108b9a92f31a743568a9292931acc01049158042245434e891090ef25e401046bb80424e949e38877127a1aec5424877929200864ed8020894b12a4292402196ce29d404580870042188c585402180422d9c5018613149e022c04388770ac6159430684a514c5280e06b808b010e4c0a43bca75149e12bc06b88770c6612962d88a33149e29d4067802d003212942ad8b6a90ef1d9404580870c1a4ee43ad857312463edc5318a030baa1dd421388770b512d9e010802d010e4b8c81d4b2b8dd647921f9c76307e52a9e378901a804300849e04a8d811602240438f73080a3d524f0c0850112021c76b84051dc92716597892e901f27844e24021951a2cac0108071101e279a551c08b0112503a4bfc7550eb21a3a407cb2f14060eb414a94ef0d264fa416e82db12fe1bd432e866506ca095c551933f05ce49644074a8d93ce00845958071154e2d9c1c48a8d277e2db614a82dc96cf279c0108b2b00e2006401593c1052a09f416d4b5ba78a23424e5c0850112272a553caa70d5e2a325a9c0d90116021404480871ea20894946952b08e60e1449793a10175278621c89be921f036406b8089010e243c22a841a921f022404389e1121d2cc626a947496570084165894c804300844f34a998eaa5332511cebf0ce63b222f9c6330c1e182a010c021151a2cac5118aa70d362a643bd82950be5288e5468089144630f49df4a2380422cac06c8089010e2a8c5118b31121e280c21c8b53075a53bc4bf82e716b60a5454c87170dfa3efa5adc085010e0fa48478923030205f476e4b53810e02244878a03010a00640158b5304fa0b4c4e54b53810a02245a9838906612d4e044897f2a2a0b9c7c64b3188b2278606c80d713c2114a511caa300422cac06c8019011200ac0438a231bae) (q (ReplayFast.packedGroup 6 0xc2487381fd022606d416c90c91c1d081e274837d004222dc394809b01321d2c3a48389071e1bbc18482071cbe39bc81191d10d2205dc0d94207807203940308021116e07743b4853b040e233c27d84a30ab6396c72786490f1e3972103c74f069e393c72891d10b724aea04cc4e10ed60e241c68acd09ba131c485874b0e921d3c1c486ef013239846df8e630e5255b415581850d1e0fbc9be833681331374010890b0e961da43b5838906fa1bbc04d8dc31b8a1ca445b851302da02648ce85f120761b74324821f006600c400f8637060e081ca72815b1b59144e6e4874b06460ca46db86df1b6619cc2898dc10d862eb435f8da08a27144c48c47b9921607742cf891507120aac1948323071e0df41848e3d1c4a36f472c808105861ca42748e5f1cb60d242dc85b1022639740da92d30a8237cc46481891c2d18de019801f1d3d0b6601c80e503ba1da4251847b2aae13ec81d805b00b20b642cf87b925a61ebc6f582c300e5044e06b874b0e92382c7048e050e52408caab89150d22007402c829b022637920dad0450f6213a404d890b0ed218dc0da8329122a38947028e5b007a0b0c3e480730be203b410f8e168f93057482287b10136242c2748637036a0ca448a8e251cb2396c01e82c30e5216c40398e5f1cba03b43c78e1703ee393a31bd0450f6247da0dac74b0e920e241c7837d0dde0c246ec8ddd1bbe408caab87290d22016c0d98336813307742cf809b036a059404c8636836b13846d74099808a123c04d890b0ed21dac1c4838f071a0c243e687b7036a026424a84971ada321c62b409981320b640738dc31b62087c2ad41b58fa621fc3e687b701ae01bc3c4837d0dde0c2438c84fb0a5a14ac04c82d90e524b9c24180bf0182039c6e486770e0a36c436090bb03e64d920d9cfc504964df40ee8089022606cc2cf85ed0ab613ec3e4955700b236b46e681b51bc91f266ec8dbd1c0a06d616c923b02c906ce3a587690ed647448ce85f1207637cc36e86490062007c183820702b5044e3b481b323a217c46ec8e05043e044a0d9c7490e9e539462f83ec8137242c1c4838f06fa0c2415580790096006400f804f013639646ec8df3116e40ec0b78d571c0a396c0c68113812a385a04dc30906fa0e24485838f00f21bbc155956d066e00743a4874f0ed60e3426e809b0e5a39a48c6818507de2b3204dc079003e006402582ab0e961d2439488b7207a40ec0ee816f0d223f1404d8ddf1bf2553470580951c39026e03c801f2076167c01b801b00960aacab687890e921d3c0c685ed07da076c2ad935b09f6026c6f58dcd1bd2379c1608673036a2ad204dc76b0366044c3dc809b1ba60b041e68aa882271f2486b92d31c02044c6ff490b89b20e2448582ab122224542738dbc922b0154aab4911899a139c6df490b8dde150c39687890e9e1da43b58389071e0df448884a3121614a419b86d928aa11f48bb84a9003a2454183491b8db21d2c3a4874f0ed601bc23d955701c240f400e93d7122b3e4c09949118f121dac6ec84e709c636f472d956d00f20634712804b1c2e0b040ed8df3079a06e4554490b8f121da4251805b0a52241e23e84a8920706aca6448fb885a468a47bc70713b123ce16082cb1d2123be20e81fd082d23a610f865891cb087c32a487b8eb21b5ca4e487794060382424c127035d203e26c8ffa8d770074321c033095112962b58ae886370e4c16f412f82ae187c5e0402193b604bc5978085011212944b9831b0dde29b453883371266095c01086bb0842190c47b431d82922f02010c089128230f40108761118a22341fd893d126a52fc4a1431b825e2cbc25280210ec2035c06788ef0c8621dc18e836506362594548895d12ae23a447d87a5046e25ac42485e3041e468c23389e109fe2a3218dc8ef025e12944b9864310ee0c741b28b2f00421d843d288b111a22044472880f10f6024c18d487b965e23dc48d933f14ca23ca407cb2f145e27b499f82570272271a18dcb2f00421d843d288d111ca1d844588811063e095c18d8b2f0272277417389be8c8705244c3431d91de04bc59780210116021c321880f11f60c7443d88f691f7022c043895710f7183c30484392731203e3b080d901ae022c0438a0725c6183c2298a0b0c12182c462876f0aca176431187530eb621ec2d590f902ba0fb4407431d92e6190c47784a5025e2cbc010876101b2035c04580870f4a22c445a88d1102221943f3860f08a6182430586230eb623ec049831d21f2510c21c86f513fa2b54399431d810a022477b8ef508c20c7247dd55d13d90c7618e8fa50389239637389f68c8704bc0108085011223ec12b8643123e23a478088f316164aac472818b05bd190e4b984a5025e2cbc010876111de1e9444280d7019e08dc04280891206190c5138a0d14d227c404982e71dea11947724643825e12944b988ef00421d843d2888511f6095c48180d7019e08dc04280890c86083c5038a0513d6249c2f180931dea3c0415e818b05be24c2481c02112ca2a444ae896b0bc623f6107916a91f704bc252897311de035c0678237122a23ec4ba8965152217e44b748fb825e12944b988ef01ae033c11b8b2f00421d844588811120e23f447d86438c86150c39a878b0ec2022c0438609215e188c4bc90868c871d843d288850116021c32190850c46) (ReplayFast.packedGroup 6 0x92c20983070dae4c223dec7cb0f7a0f8c0b28eb88f7b403431ec4d51d9513b610286d90be511de20985ff00de081499e80e31b9a11dc76281031ce213b427ed1551d8113b60e483871f8a4df43bd83dd0d0a1d7223bc9ed1742104c2ff8205267a038c1ad80631b9a020c29787c710ba18f476891bb0b623b2427e903b08ee13b401986c1060d18f607180630a5e020c06687f10826022431e87bd042a06c422c935b1eba4c8400d80310cca499a5d0c06325ce40f49918ecd00623b449ad81b10f792e6e2cf94ad0cf62e361a68288932b0a9408291d713292df6034918296cf0f8c8648eb896c3133c2698ecf0c923b425acc10b15d23b3a5abc1e30682213a56ac081068e4392549ca9315aa3b445a5c4e91ce12b565498e7102e22b5476785311d962c2e8e88ae989b63b2256aca931ce20304065817102da2ad4765853d152e3b4a55acdcd23a212fc81d8ec90cee1dec909803f07c23b0415a90e2952706145494aa98306134c7684aa3867e0d1476291791d852a5e3248632952705c46e68181152e3b3c5498ec707be0f9c54f8ecb0a7e27c64f883631da92a7e909903a952f05c4298852f1d9646747664a93952604140cc4a9383323af40b8816d00d63b4422f89ff1d9614dc29e853f1d9a3b4c76a808b01c20d841ae83571d823b0c76282af151b1ffc3008eba93ff536481d91d113fe2a167958c36950711fc99a4a7f80da3734a2480731d7e00dc121803f006a11fc7644a7b88ca3f3253ac1e114e3061475c4a6d87c63b02532ca651da529a6232821494cb169c2d08eb914c70614768424f84863afc12793288cb33b0c75f8ec506620c2c532424f9b9a00cc127824d14c6092c12b8101020a040c76283310cb1299615e8b4c8cb3092c761830b1da23b3c75e863d0066373481d85bf0cb20af45a54a63927a40ea187d1b1061d296612182cf053927c629e89f11da5295e5278ece94a7003c1414a4f899e132c7388a4b831a3b42521d41f00f128fe2638ec8947b0b4452b8078946f06147384a2f92f23b1a513d0c91d75289603287c71196217400984ee942f11642328ec5142e3aec50ec07f0f3d285e1aa8a131d86104c9ec4a138102517a506c1dd03ca07847698eb90c9216d43194a0b81024cf47614a0785121e7c3fd80012ac92816159834d0cfe14fc37a8281095e1a4c53c84d11da206340c28ebd1d7203cc0f0879e93fb14345ab48a981e6079418142a7854e0c2c45449f7804246c24f8c5370a623b34767808b0fc526d62868ec892e71bd41b28973060603dc0798ecf1d7a19344da90d513d71bb439749738e3a19ec159833f13d63aec0ef81e712e527ae4f58ec321e2201442387050d8627b63008ecc93d708140348dcd06b64cf420981010bfe3af40f08eb90b8248ac99285f707ce028ca7f497392e63ae2181c71d0cf60acc19f89e1010201fc0058ec31d76286c142841306b60c244028303108e1b0438249e1867e019446587c521fa08e411f887f06123b0c382931f20b21b042078a3e92df120c037871d0cf61bd41598021067e373499e8ec3047e43c450d8801100a0c2c82288471d7e1c1436089190a1a3b242708e71207625bc25d859f0ae63ae4a79810f02c527762e0919c939b139c73849c793d23ae24dac0f7205a3b3a4d7c8031d7126a61ba84651d7926960c2899d89a23b424ccd029132b0aa475f4991a076261e2e089798f1e3b4a4b7ced520761704769896f12eb1e3c763497383023af24b7ced504020414035933d1d860d2481d85c11da615042dc8ed1203e19dc01080e106be0d547608c471d8a08fc33282b3050a201442387050d863b3448c850d12d713747644965a2fe1742051c0a303b525764ae8ead099e3fd24aec4c309923ad20afc6ef0712057a4abd25f1a49253e644843918f5250e645843918f924f62db85af0eb916fe2dd85bf21350a8649e82a0928338a471285031ba524f6a4682de926b343c58b8137188924ce2e2875c926305dc3be85ca924f1854898491f8d1612fa48dc45f1719242e81d801f1f091f263b5824304f5044608887ce8f7305c42f8463783c205920e5c1cb16c1144e028815a85b301543b492d4840f1da4ab141b580b2056a0d9c7490e9e0fba089cd870d6a2e8204dc09b0cf619f4733409b9c7219e4719409987120e3c48580990136044c72c8e6109aa370c0c8c04f00f1044e1c683890132026cab8874b0e921d3c37787290d1e044c72a84d109aa396c6de82ab030a06441f7411381360e341c495710ed20e3c1be9455094611442a8811283234df49bc833682270644089945883231d3c3b4874d0be24124aa891e9254d044e3a4874f0ed21d3401084e909aa0384731816d209247a41f6409b8ed60e241c6809b02262b3204dc0210136026448587890ed20e3c1be86ef0e5a370c72c91df0946245419b891b0a51044e010809b01321d2c1c4837d0dde1ca445b811306460ca448a87b90dbe38f47128dbd1cbe46741618e570d862eb43598bb682270df401088b70e52026c04c874b0e920e241c786ef0612044c6de9557204647440b8805b00b21a4419b81b30321044e1be8021116e02641c4811323a2467481d8dd91cae0b641038636822713a40ee809b0132242c1c4838f06fa0c242cf8177022606d40b242d989d20df401088b7013602644858389071e))) (q (ReplayFast.packedGroup 6 0x1c7407983751036435c8648ebb0f1e33ba68ac7ab0f9624ea4bccec7195e3af40fc8978980307f41028ebb1da601fc600854105a23b141a1871d01e61194a0287a306e930061028ed30a8207f475d933903ba39c40768c871801341e03f87ce8a4f149c7ac8081001a3b0c25b867726f933be0ff8ed299c71c741ba4ce1a45240ea657c209193b05740c74c8781a6036c1a4834f1d863b1c9ef8201031d300603f90d0952f4744764496f80c20d3433d88cb108f213c00295648beb01bc01080e1267a0cec1af83551d863b04762823f0bea0a140778805108e139c8e78ecf0d8625bc76645bf80f239c2187c24b1d86090c75f802b004a16fc3458c01061e3b2a2dfc24b1d86090c75f859f006600ac01284c11d96169c2d28ed31da246c410285bf12a22a5c0864c7d8d16130263bc20102f1288e0108c531d860cec45b8ecb1446317e26a8e709447092c1688fc51446298a629c33d1d8a042c8b64a6382060b441a9829d00f2013c764801f0b7637340c984c71d961a2c81d86851daa16c449e8ed307ba25d2511c2d108a23e140268ebf14460b045d8878314c52e36083918a966f03c459b4a17899e3b2a108c67d047616ec75e80f503c201a41438801208a08440b290b9142e11942d39339069a3b1476980871daa040c8d84a4b847619f414344b3896628b62668ece842316ec75e80f503c2372c82287f1105e432410883fd08623d4a4b5c009217112ce2dd8ebd03c212cc760823b05520d2c1418a2d10023aec82281650b3e169c76981ff152d12ce2dd8ebd086a131c7648451054a0b44762846b096620fe079834108be095c0f0830906624374170881b102e207486b882d107e1fc486483fd087a08441e48e1e89670a9422f84b319121abc35988c307fe20bc40e44b381e60a9422f81e1052a12cc76181c9080648e48a6881d296a230a259c06706163ff42598be48b77317c2dd82a502020b04420d1d71d7d16ee0c0816318a63b1c01081011d7216ec76981f9031a3b448b68ec518fa058c034810103f2008407083611daa45b47628c531d8e20b440d88290f9607e40f6845d1d260594767859f1063193431945bb82c6314c7638eb90b761c163c78ed48df731dc80f45bb82c616ec3e988310df6093c8c646fb82c6314c76382d11d8a117437d90031da1196651186588b77058c010810100d20d8407081f326721c120b1ca4b12d632740b1837189a23b2a0b1c16303023ae464385d3054a3b0401083712046474476186770b3e210487894ad1d8a07742dd88b682c7321c1528ec1004201a46e68ed50cf632bc0c6804f1da2060475c8b8d09a2200476590452046474423d8779188e167c3ab875902c6043ca504caf9d9213745254c9d89c63b3a643c18d1da2138c76784dd08a23b22420c23f067e0acc010810100d2210414180e110020d8c4178ec718fb11748014c77803e01e262fcecb031a2672629c069020207dc621c02106be03825a5d1c902c926469738ecc92bf138443fd03d08f63b2237dc1ed068211740c68e7101de45541628ec121c221143d1843d06de0dd420183090e32072476180810f361bec76a83610d161c52420c33d03ba07e40fb81f303ea3b4c7638ebb1d7211742029339087a210486b870486e30404034808927be0d7476380e123160d2c0ee81f903e63ae476993390e0a1f4c42287a3216e483c75f824510fe3b14157845d051210f433b84030e2a0bfc38c830906e121fe1698321043a41aa382c95f149517d6010867b23363b5208ac405033903de76a871f0a6a03dc33b833b0b3e17d475c806303da003c76083591d864da443f87050d861e3c76681151da5003e0f68063001643940b39103001e0a2a005c009001650ba2fac4b913211446040823f28b6506c75f82a50562475c738411589720b844b98ed50b3e19dc040833b01aa170431586011d723aec03181e7022a3b14288855b09f23b3c360871f01ee449a288c6770c023aec08a8ec50bea0cec6e68b4b0a223b3a08ac33b06a63b0411f8114969703dc887411585161f4408a49739daa035429a853f0a8214ec7678ecb1da63b342d88ed112e630f4315856092e716c448c94470c561c046b08d970bc235ca2ddc6770b3e3b0411f8eb918863b1c1b1877903de3b4c4b987570b761a624b9ceb903de3b4c06486770b3e08fc7688c431d8e0d5476283631daa1de42e689731695310e19d81ed295a0a2a61dc4e51ce130de2b08ece983307840f18eb907c63b1a600c0810d163b2c03380e301a603540678bc11ce204140808b7d1d9e3af476285310e420cf418582bd21fa29d45f0c4cb1da12f06345863c91930f8c0bc8123248d16fe0818e71007a041c75e810b1d9e038c06a81e117823b04464852f0a6216fc7668ecb053a3ec4152859f00e642fc0b248c981c6040c73881071d7a2f0476081e1007a020406a8dcd17c23b2c5e8829d05460a9403988c90f560d1c3e58ec702ca0f741f2859f1e152f860818e710216133c7674bd1806640f22dfcdcd0a5e14c42998ecd1d963b4c2df8fb0978307848ab4ba1899e39c253dc35f1b9a00bc0938a7b0eba48a43bc82a294f7043c018802f010e167c1af806d1b9a1a0c14e82a3054a2e8476181630fa61e8c81e8ecb1e5246c48d9940d01c61c64a8e8ec514f62eb675e8ba3949e4d025d0c3dd06be) (q (ReplayFast.packedGroup 6 0x7fc7638ebb26720d2c68341f381823b3c0b18ebd01ea14c40f98ec703fa3aec88781731d820cfc76281f31d8e03047678531099e39c40b98ec120523afc154821083e7030476781631d7a14c407a81731d820d2c33e800e82c70304767853102e63b040b181f303f207dc7388ebb1da63b1c07885a7117503060b98ec1056e0c3c2938ec5018239c40b98ec1077e3ae41008ec7295640a475f43bf877e0304738843d8b7605740c943bf861e149c76280c11ce205cc76080d320523afc11d8283050e292c1a686771d963b5425f87290bda1582187c0c11ce216ec75e81731d8207746e68801208a20bc8a686811d720c3c8648ed31d7642e40b281fd021e167c2d38ec707d23b2c1a5845f087a12fc81d83fd080600cc242878f07820efc90c8ed48d03080476386890d023b42344c0c1146d1a06400882f018239c42dd8ebd08be400a293c0c11ce216ec75e80f302e63b0415981dd01a61a042b086350a4e1a243d78ec708c208543f7882d11aa1a8c1ff47af8c6a16ec75e80f3040207f475c933908ca40c2344c5bb1d7a03cc0ee88010fe229a2340c7190a4f05cc76080c11ce20acc2dd8ebd01e605cc760833f03ba11941ba881b103a435c88187f1042a0c3c76986391da2061475c8a5321710c3e102893b1d8d03060b98ec1057203040768ebd03ee3b1c3d987d3216e201c33b88d481b71ca42b040c18c7a0c3c766808302e63b0415c86891da603040ee80db01ae37344b78ed509d23b4429384e122ba01cc7648ebf006e00148e8847b20461de42d786770d021d74465941b178a0d14762934f1d85149e04181731d821eac3d787cb1cf63b1c10081fd0a4d0c3e1878a2789c23b22436d36d060d0c3e8ce850d25da4dfc25140c182e63b0415c80d301820c3c76a86891da614f429c8ecb1d9a120c27092e71d92143497694f50ab91a260b98ec103ba080c1028eb921823b1a187c0c1019605cc76081dd0a823b4c10189ae85831e2c39a417382e6077434487cb05823b141688e71061e3484030886d1d8e3b4c3d887af0fe21ecc75e80ed08be08546578b370c6a3ae476781fb1d7601fc4bc87291daa321c2a090e492f3034c2b042c185821fae07980ef07c33af42dd8e70861f1a243e583e102e6077410081fd0fd63ae499c8ecb12f2058476a830f0e490b06160846508ba3af40fb8ec685831a243e5817303ba0b0440d881d0f5e1fc44368e710b760b3c75e8ebf042a28bc5138eca945f1fac763893b145e3b4a49dc20303fe3ae499c893a945f16ec75e86391da212cc5384a2782e60f84513868b1daa25e45174a2781be2f4415142c186ca0f840b982c1144e290c76582df04861c944848ed49487317c513c6890f960f840b982c101be16ec1678ebd1d7e242476a8a271d86092c8068ecb00ce1fac76390dd06120c0436c8ecd010614dc5ab47eb83ba08040fe82051d724ce48da8ed28d130f840b982c103ba1eac3f5881710da39c42dd82d1059e3af47628ebf08ca03cc10a86350d12401c7618a27867a0c2c5334689858205cc1688ec50b763af423280f312123b5406f8677051e1a2c3448ecb144e230c1bb8fcd1d8e0c247618201040a0c04a0e8eb91da61b0476685a710a1289e06987190e4230da484c34319c521b60b982c110da3b141668ebf007a201ca4c8ebd09aa07d47658eb90d1625e476a486d87c205cc06f80ef09c2512476484e909aa3afc7688ecb291a1a2c8e88ed50b7225e475c43e182e60a541f0883f9ce2201e27084d51d92408c76547b383ea07cc293ca271d710f860b9829503ba16ec16882cf02da3af475f8eb903260f843e990c902ca3aec2cf81fd097e3b1c2598eca87c305cc4bc8ed51d8a11940798ebf052a0a3416088450f460f84763883f2472530c761840303910f86762844b2366427438c86c106ee201c1849058849b12fc7654173849a05cc738816d148505ce0b9824d03ea3af4076806104063b4c0fd8ebb04023b1c16081dd01a6037c03987ab0f661ebc88387a307c20a6c7e2823904863b0c75f94c315aa0ba476285410a660c241ce8ed50e523b3a1f0c16d049905ce12680df01b6035c6e6803d007e3afc7648243053a0a6c3bd83e102e62a0a126c24d10da149c765486d948616ec75e886d1daa3ae416081dd049e298c76280f306861c74484846502ca0dd43d187d28a4f290c2dd8ebd10da3b5475c81dd0a7e2ab45318ec501e60d0c4848526955b034c994486d90da034c00e8079049b09346578eb8849b3af40fb8ec703f23b4c126886d0e09093675e81f71d8e07cc75d82c101be036c06b8dcb049a092c761841f080a318c10e8aad16f610b49344909841205740c98a4302ba167c06f8d571d96169c76982051d8e50c42598ebf0486296443689089aaf034ca4380789487034c06f8a4285830a946ad8eb904023b1c6ab81850581356e6b78d5b1aad35be15280df0536007406980791aad356e6ad829702ba298c6b0c2c71d89356e15280d301be4caa517ceb90402080c5174d57859639c2436d18d10da3b2a690c20303f23ae468eccaf1d7921b662f80d3032228fa160c4351da2037c0fd8ebb02da21b414d8fc51d7e0934761841f080a0b043c18b8099df14fc2a0853b1d96300676995371d9925e6152897903ee300475e4979854a3b1c1a789790b760b4475e8ec508c2) (ReplayFast.packedGroup 6 0x48475d81e901963b04032807f017e0d241df87c521ca42dc42984770b3e261c765867f096e004c145447781963b0403281211d7601fc05f81e9077e1f1485b803109823b2c33f949b241e0acc15a8ebf1d8a40a473843bf824604842a0853f0a763b4c7658ecd209a3ec21a4ced501963b04032812100620d243bc83bf0a7e11da1dfced51d7607a403f80bf019a1f6c3f8878f1da607a408780230052030407086330c6a08c40ce8ebd087208521a4ced502423aec0f4843501963b04032807f024a048c05f810f005e37343ae866504223b0c202834b069203321a5c123024200c42a0853f1da63b2c826903a86931f6c0ce421188320c1a065c169024a048c0178dcd0546032c76581f38d0a1a343ae40cb824a048c01782a30536048475d80bf1b9a0d1462f8ed50a7e019c25782a500fe16ec1088ebd1d8a077c23280f30f8a1e8c48440bf80520cec01180c101c202fc76584cd1d9e041462f40bf8696032c6e680bf1d9a0d2476a834f03e63b1a1a4c031005e1c9434586d5077219020f9c0290676008c06080bf1d9a03841a580cb0062006c0178dcd06920d0c0f98ec31d8a1b6c4aa83bf05460a6c346838705fe405c464818e877f02fc766834b06923b0c36d80311b9a0ee467040bf8696032c06380bf0676043c01784eb0a8a0ee432c8ec707c60efc75c86811daa0d241a18ec31d8a41649a786eb1d7e48d414e8a63054a39c401e915321711a0675c80310d1613042bb8a7b025519661dc834b019600c46e6834f068e3b54761868b0dae190691484c0877f0efc73880cb006200a40f98ed50d1640f2314c0230052041407043bf8a8a032c1f183b9006200a406084e71d9e0efc7618413025615dc81d454581960cec014802f01820a6c3928ed506863b1445b82d10a4f2734767434b81960cec01780c106963b541a18ec50a4e0a6c1688e7114460c3a293c0cb06963b541a48ec31eda0d3c7638413006200a4011801b178a0f8c21ec57b02550d362668eca8697032c19d8023005200bc06080e106960c1c761833d1d8a2df47388bc10e220e5414e434b80520cec01180cb0062006c6e68bc50af61c5c1a2c683280d032e19d8023005200bc0608ec1069a0cfc1a28ed51d8a3b0c065830122ea1c4a065cec1068a3b0c1a58ec7087a104c01880290046006c5e2834d1daa00bc6e686d701963b4c2768577202e170c09544ed8af613b2065cec1068a3b0c1a68ed50db23b34360834b1d8e10f42098ebb08060cfc76280290046255475e83e11d9e032c063810f006218ec4b487df10ba2204277862908f2167c23bd03b1d9510f6760833f1d8a0304014833b06963b1c01180e1068a3b0c017905907164a2a1f0c0c115450efe62983451d810dc636a93648583018c0328a6d1d710ab62728ed0850f03041ab802116f90046760823b1d9650444008805216e411442c801114ca3b04765823b2822200482291030a7e0d3403285bb1d7a05cc76780f1050e3b440c28a751d7225ac872428789963b2a008c53f069a19fc03285bb1d7a12dc0068011050e3b4c0b98ecf01e2132c3e28a751da10a1ea3b89a51d710846168869282e704140b98ed10c9215840628ecb0b763af403480c1004203841088ed50cf20a1c762916d23d20e0c1c08ec10d263b1c15b891a850f084408281731da219242b086410dda28ea108c069020a030401080e102e63b4432485bb1d7a29d40628ecb06c20d747608ec30c66058c33e90f10b3e16d4a568eb882e70dc4062c0c508f63b240b984d91d9d07ee160865a82e70314241848508f600c42dd8ebd00d203046e681731da207ec75c91c50b8205e44ff933308be0f7c76341fb818a11ec241843d02e71924320919f0dda184c29540c580d2030481e903b0b623b440628ec10042138c7678105182a05ca0f9c0c106760d0c0fd4173804201a4060810508a2475c3c8916d0cb103160b980c51d9e16ec75e80c10042058c0f9833b067e07ee5be8ec483e740f433b903b0b3e170475c81e102ca3b1c0788a13221e3b0c23b8eba82e716ec75e903b0b823ae40f0859f207a19dc065816316950596a5688d482c70ab41598ebf20523b12062c5bb1d7a40ec2e08eb903c2167c81e867700d2030408280c51daa0084070816506ba1f4c76190b727f903162dd8ebd1d7207844ca8b9a818307740b98ec101823b3c07883bf1ce216ec75e80c51da6080c10281ff1d723b1c75d9339069601fc3e78545042103160608ecf077e39c42dd8ebd0c7614cc07881731d8201940ee80c51d7208040fd8ec71d760d2c03f80cd0fe207ca062c0c11d9e14cc1df8e710b763af407881631d9605cc760828703fa3b1c1a580c50cee12fc973859f1d9a020c7ac428782e63b041df8e7107c20cfc76290291d7e08ec75d80c11d9e16ec75e863b0a66058c76581dd21920aa43e987d5216e22041438677097e167c31443e19d7601fc99c80c11d9e14cc07881dd0f9d0efe060830f89ce3b3a108c45f206107ce22f8214818b05cc76080c11d9e03c406281dd0696058c765800f0f3e167c1528d56818b030476780f102c63b2c0b98ec1010601fc0628ecd1d76120c0fd81fd1d723b1c007859f207503c607880f507c1058e0608ecf1742058c75c818501822f84767416381823b3c29881731d8207740b18ebd01ea07cc2d38ed3040a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32e76280cb0fd605d4760829f02423b2c0098eb9004600a4060853101c23b3c08293411ce222cc75e40cb824a3b540ba8ec100263ae40f380bf021e0d8c1ae8ec71d861014065819c824b049476287eb0569049617681211d9605d476080131d72079c087835106aa3b0c7638405024a22e2176c28b056905d601480c102ea038c3f5916d1d8905d60cd8175053e04847658013005e14fc76a836105460ee421e42e982420d3215ac1211d9614fc14fc013053d05d60cd81211d96004c75c8023005203040ba8361056a14c40708ecf2682041468e42b5802604840cd817506c20a2c14fceb903ce01fc108c063017e043c8694175a8ce25fc3478757025504860098eb9017e00c400d80c1207640f42cf867702ea3b3c0908e710b7618a40828ebd00f20784152829316963b02090c1211d8a00c481d85770b3e40f40098eb9021e07a42d88ed303de058482287eb0cee004c75c80bf1b9a53dc76081f30d16049c76a8ebb0a82443a0bac031207605d476985b11da2031461d41eb9da616c4156417581e200c481e8677207615dc2cf80131d7202fc0878dcd03de14cc0b3807f00163aec760812703e504860098eb9021e00c4090835306aa0d447608ec71d8640ec81e859f0cee4fe40b5c7d127f9048601480c1116e2df4293411583e640f2065c7dd108a20343ec9103047e0ba414183672341004e00981151daa0d5c76283611d820abc1ae8ec322f6004c08a8ed502423aec1b18ec706ba3b0c20280cb021e049609287fc822b004c08a8ec506a20d4c7618ec102d61ff40ba867727f905d60b587fd0026045476283531d820d4476184bd11723b2a0b5c1211d76004c08a8ec506aa3b1c1a88ec3080a032c08781258fae067208ac125024600c40178dcd022a3b040b58ecb03d607cc2608175053d07ae0b58ecb022a3b040098031052640f20b5c1151d8205ac73882c500c2048475d801306be3b1c3f580cb00fe02fc29f87c50f4611743f5890882d7048475d8013022a3b041af8ec706b23b0c2028123083e035400d91fd1d8e16ec75e84610fd60d948568ebf059e11ac5bd41158026035400d8115054a0ac42df41158fd6032c00981211d7601fc05f8031022a3b4c2a0816b1ce2281476591db0fd6284c761835b29363b1a0b5c0cb00ca048475d807f017e1f1485b816b1d96211ca0841e989d23b420b5c03102d640ea08ac031022a14fc8de8eca822b1fac06581151d8e032c0908ebb00fe00c48de8ecb0cfe526a08ac7eb0605032e00980d502423aec0118029019207ac0ef81e91da63af476391b10b7625541af8ed51ce23b1476082b101962aa476540cb818217d2009c1211d7600c415a8ecb002607ac8de8ed2802700a401180c101c20bb475e9341022a3b545c68ec50e3e14d410880e300263b1c0658ec102423aec03f834913c10bb608a8ed506960bb21a4c2b51d9600c48ed42ed82423aec0ef82b51d9600c48ed80cb1d82048475d807f017e00a401180c101c2038c108879e856b045476a82110052008c06080e101c6032c76081211d7601fc05f867f0a7e2e8c75e81df0f3d045610880290046030407080131d8e032c7608121024a048c0188dcd077e11e476682ed022a0d243ae86d710f63b0c0ba917b0ffa216c15a411585da1c5438c80c10242048c0098ec7077e0844014802301c2038c75d80bf021e0f9c08a845708aa100c22c90631d8a0dd440c87d712d23b4c2e184ec85db37340608121024604940098ec7077e11e4766867724320bb476544798daa1b6408a875c877f00a401180c101c2004c7638125024600c46e6909d0e2619dc90c8ecb05da3b3427c855514590bb610880290046030407080e301963b040908ebb017e14dc50e81df17590ad6360866509de130423c8eca842300a406585451d8104561f3949c819b0acc76282b5133239c2009c0cd0fb6004c14581211d7607a421a80cb1d8201fc0928123017e00a401780c11b9a0bb433b92191d96151408a8ec304220efc36086d91da63b3429e8a24822b07a408781148a8b030415982b91d8a11de5be8e70877f084436b86d90eba1de42f942ed8052008c06080e1019a1f6c009828b02423aec0f4843501963b040928123021e00c40178349077e3b341768211022a3b0a1dfc03100260efc8d68ecb0516048475d807f017e07a40658ec100ca048c09280290046030407083490f8e217423c87170d8213ba1dfc0130516048475d807f017e07a40658ec100ca00c409181250052008c06080e106921f1c42e80cd0fb610d4087802f1b9a3b4c1df8ecd12d2101476182110dae1b043ae84ef08f23b2c2e284c0877f3aec176837189f2184c30342ed80ca1b0436c82ed1d850d266e683491da614f429c8ecb1d9a13041b88932869303046e691ad1d9614c476783490a6e3b321a4c7150aaa155c9f8875d0b8618ca066c0130516048475d81e901963b04032807f024a048c05f80311b9a03341df8ed3069214c42978ecb1d9a170490c8fb0869300c409181250026048475d81e900fe02fc0658ec100ca0a2c066802900460304070881d100210d40178ecf268246040828ebd1d8a39c423082b106ea1c641a48ecb0a6e3b3438a867721e23b0c36c8210869337341a443bf9b9a14f47658349a43240f2145c0230052030485e4013804600a406090bd1daa) (q (ReplayFast.packedGroup 6 0x3b3c3998c19058214d403140c58e3a0d9401086f5001616ec75e8069018215040f2878f1d8e0d7c070829b020a0b04767873300c7251c23290aa8023031476989750a8200842dd8ebd018222a4762835516f9002e01080690182002c762806301e23b3c0098ed5002222dc1aa8ec70f1e0842008c2a500163b141698ebf05a20304010806900c603c4767801300223b52031c0210182002c7628b7d00163b141688ec1054a16ec75e833b06ae0d541a88ed51d8e3b0c33d81e3142614d42a082111d9d002e15280210b763af403480c10fd6002c767810500c6038419d816b1daa077c1678ec100ca19ec232828b018a2424769881b0f46150488192430f89077e0b58ed50e3a0084034800b1d9e041406080e106761fac1b282a50b763af475f81df1d821e441af829308d63b0c19884650516020418582eb12b243f437f8be483bf1c7419d87eb0b763af433d823b050a286c881830b10363b0c461835b1d8d05ae2dd8ebd004201a40058ecf020a030407083631d8e078c23083611d820d74761823f06760a9400687ff05062fa475d8801036245340b2c16b035d018e0058ecf020a1fac15280210b763af403480c11d9605940318ed501c20d841ae83631d823b0c7638081047e11840f1941b0a6e14f47668a8d1da5018e031800b1d9e0a942dd8ebd0e3a0d0c0b98ed303ca0ae4a87829e80c7002c7678ecb02ca18d40314165820a008403480c10cfa19e476090c51da9018e76580631d72002c7678105054a008403480c103be05940408a791d8603843c8835d0d25077e29e821082cb16ec75e81651d8e0d0403381050fd62d5c40b87c30571059603381050fd600842dd8ebd00d2030450591dd1daa1c741a1853f0572206440b885b109e07940ef8ed31d76180499e8ecd117a3b0a031c7eb06ca16ec75e846500c63b1c2358165059e3afc259899c82cb3b1c2dd8ebd03c205741528ec107d219f44e1949b09620592031c5bb1d7a07840058ecf020a1fac15280690182282c0318ec107c219f450289f10f3d018e0608069020a310a005c2a50b763af40058ec108ca0bb475c81e1069a1c843f585bb1d7a0ad410a87ef0fe6435c3d18fcd11860ddc4848ec31d8e0c2476a824b201a4c7c03142b58b763af431d82b48017002c75c82ed830a0ba62718ed085731fac2dd89a880170d342dd8ebd03c20cfc03287210fd60a9400584e31da24584297853318010ad60628ed28017020c76685bb1d7a078419f919d25ce167c33b800a853f1fac534428b8b763af40f2821182e63b4a0f3c35716f9067699182ac82eb03040b0916c82d7100c91c416182160c3a094ceb903da26ba093c9c71ce104862ae86190ac1043e738863d1ce203b475e810f1d721fac76283531d820ae41ab8ed50cf60d5476380bd02ca167c2708a96821f060c0f440cb8196132476540cb86a60a6c1f180c114c6008473880bf916e0c3a031cb671d75004e0859036801b048476580cb1d76003429e853713da3b4a006c0cb1d76004c75c80bf021e008c01480c1001a3b4c093816100c63b540ce80e102523b3c9a091911d7a51e4762412982c2018c76a819d0516049c0098eb9017e043c0948ebd03c2059a031c00d1da605840658ebb02423b2c01180290182018c76291911d9e133c23b41298242293c765406382423b2c0318ec10cfe003476981610516049c0098eb9017e008c01482b3024a07840948ebc82c3049c0068ed301963aec0098eb9017e043c3008ecd010605840b58ed506c63b1c0f6816682d705840658ebb001a3b4c3008ecd024e018c76081211d96004c75c80bf0cfe003c4288ec70d860d6c7614161824e003476980131d72043c05e87eb1d8a0d5c1a881611daa3b0c3e6885b02d5049e0318ec1001a3b4c0908ecb024e1fac1458ec506ae0d4476a8ec30cfe4ff434b816a824f048476580131d721694768859f001a3b4c09381e112a23af2094d0bb14ad049e0068ed301963aec093801304223ae2031c00d1da604a41ac8ec306c23b5404080bf06a63b143f580131d72018c1af8ec703da1f1c42e816b81963aec0908ecb0c0222f4766412985d20034769828b01963aec0098eb9017e043c011802901823b3c85d8ebd01c207840828e710c023b3404190d0824f020c4f6400d82d63b040ba835f00263ae40f781211d96169c0658ebb0252049c05f810f005e3734a3b87d510b20a2c0b38081010600347618ecd096e104c33b8f6d05461b6c1f2875c82eb05ac76081750fd63b141a9828a82eb3b1c0908ecb021e004c75c947721ae05ac76081ef0b4e018c05f816715aa3b0c1ac819d0e0905ae0ba8ec502423b2c0f38ed50cfe05ac0098eb903de169c05f810f0516002c0b3416b82423b2c0098eb9021e0d44761816b28ed079e0ba8ec500263ae40f781211d96169c05f810f06ae0a2c0b3819d81963aec017808101063b0c0ce8ecc82eb004c75c81ef02423b2c2d380bf021e1fac0ba8e710b763af414f8ed502ce00bc04080831d863b340f386d90e6d0a7e3f580131d7207bc0908ecb0b4e02fc33f82b30249079e0658ebb02423b2c0098eb9021e100c2098ec728ee456c91c41758fd605d20cec6d9035a0c1a0bac0131d7202fc0f79154824b215c7b584b68197032c0928ed502ea3b040098eb903ce02fc01480c106ae0a2c5be91551ce1) (ReplayFast.packedGroup 6 0x3afa004c009000200147608011000e038c0058e7100c242a401b803f007a031476440119b9a0204041807f1d863b3475d824b08264c7c7b686eb153500160668011000a0026003800f1d72078475e934103de3b4c0058e7109b63b2452784e51d9646ec768400580123b14066800f1d72001c071800b1ce2018487290a9230a440c002859f050a12d433b824c8023003c75c800701c6002c73880c3100500260078eb9000e038c0058e71020e3af40f09154800300040318ec4800300440058e7100020aec15880f11d7e090c7604001800e038c0058e71001e3ae476381ed000243047604001801e3ae476381ed001639c4030800701c6000442787ab00123b240608037007a031675f8243000e0344067800b1ce200340b540c1801e3ae476381ed001639c4030800701c600048544009801639c401f80c480030044763800f1d72020400080091d86030475f824501e2345406240f1800e03540058e71054a0ac414d8ec0818b001c071800b00e639c2060cec7001639c4004800f1d7207b400380e301e1004676380111d8203140608ec9001a0204761824b01063b3400380d112523afc004800f1d7207b4071800b1ce2018c76280f1a17242fca2440c1800e002c73880c11d8a042c26d8ece8183031403f8ebb0012003c75c81ed000e002c738800d018203c49a08ebd08c242e489b87d3036221140b240f18016136c73840c5801e3ae40f6800b1ce2018c3cd8ec4817f090c5414063800e002c0b08e708023003c14083e8801f0044003800b1ce2043c76585b91da213940074011801639c431e8007001639c4008818323a2018c5ac810c80c700340608179000e038c068800b1ce237340858ab51d8a40ec25f8aa30682199c3bd80631d810046003800b05d2003e9a08198800f00440078ecf000e3b2c0058b0b1ce10046008800f1d9e001c765800b1ce202fc75c81ef03d502fe0078ecf000e3b2c0058e710b720ab2008c00f1d9e002c7388ae9000e3b2c23d80bf1d8602240078ecf000e3b2c0378011018240f499e80e120763b1c1ae80f6817f003c76780bf000e3b2c00880f11d820cfc0058e7105621fac509867709b621fa007c0bf000e3b2c037801101e23b0419f800b1ce20ac43f580c1001e0084070835d1d860314509867712bd031600780071d9601bc060802101c20d8c062400f801e3b340418ed5000e3b2c05f801101e23b0419f800b1ce20ac43f580c10cf617d43cf80c59d8e03040f681f103c63ae47698ebd0b8220c2007c0071d964b9c33b8ed5018a3b1c0038ecb233a02fc00887eb01e23b0419f859f001e261c75c40c5800e3b2c24180bf00de002c738801101e23b043f580c1267a3b0c81d92e70cee03142888ec909be3b442dc95371d7207bc76940bf800e3b2c09280bf1daa14ec4c840bf8182001c765806f024a3b5429d8ecd21b600440788ec1067e1fac0058e71056202fc0948ec7267a25cc8ce4125824a3b4c00880f11d820cfc3f5800b1ce20ac405f81291d8e001c765806f13ed049600880f11d820cfc3f5800b1ce20ac405f81291d8e001c765806f0182150429c8ed51d9a0d8c86d40bf800e3b2c0058e71001a030454981790b7207a2003c00d0182001c0648127024a167c5498178800f03c476080bf1d9e19f40058e7100220ac419f82890ff61eac402885902c61fac2698ed100e6001c50684b71d7a167c0c18eb903de2544769416381e23b0433e8011067e002c73882b10fd6281a092c1250a6e14f476681631da5049600880f11d820cfc0058e7105621fac33e812482c702fc767800b1ce213245b089b50ab5049e00880f11d82002c09340f182c603c4767416382c60d6476183611daa00443f5800b1ce20b2438e81731d7e0bac36086c31d9a27f451341738486002c738816301b201b400684e11d92016c0b5c03508f618f2062c0c5187a27f20b1c06d01820084070410f8016317a078c00b139900460088ec4818b14342ae40bf80162e82008c00b1ce2008400881751d8100460088021018219ec33e8ed51d960d5c78840118022002c738806f0c7900460058e710596004476a80210016030406280bf1d821a4c8bb80e11d86043c1aa808121e23b1c881800b1ce213842748ec91da246ec6778e7b1da502fe0058e710c7a002c73883530042030405f40c5801620fa008c021001639c40608013061d002e0088ecb001603140788ece818b00441a6406391923b1a008c011018a04147678063207900460088ed5050e3b1406281051d9e0084034800d0cee1a2c760833f0566058c40d9103050a08e411d8ebf009a00d4031c47b00c5058e0088ed5050e3b143458ec105660cfc06281051d9e1c8415c40c580223b541438ec5001600842dd8ebd00d20304070833b06c20d741b18ec11d863b1c159823f018a19dc14291031036530c42040c58b763af40088ed506c63b1c1ae8ec3050e3b141b08ec10566002c0628ecf0e42230c1f8881a818b041437d4011818a3b3c0088ecb001603c62288a3e818b00441a6406389b23b22008c0111ac2004401080c1020645b40b18ec08023008406080111d82018c762810322d9018e00580111d82093c2dd8ebd018a3b4c0318ec703c611840b98ecf0a6a1c741b286f500163b3c3998947128a42aa031c71d06ca1bd400580210b763af41af87e30536))) (q (ReplayFast.packedGroup 6 0x2d0a499c06900ee3052498c07901aa0a6a491c06900963cba48dc5730b95245e33584f70dc924267ff871d1fb123ce10081f508de450a476c10b0ac1238e30c85510e6a14a407e88ca91b74a247cc48d58b42168c79d48cf8eaa1d6434848cb8a525224291440b88162c5a464c2f50cda50a2461ca9f0d3122f64be90df21d922ee2b580cd0bd61f0c3fe847b0b29040608091d68a5f0064a8340eb81d614ba317c62f126122e6773892291671acc5c548a98e1a48d2450c8f515a522061348271006921fe06c845281cb03944e8452f89fe14ba43dc56b25f114be29788ce90bb10e445f90fb21fe1cfc204485b91f62b9a42cc6b31a11215e6e788850eca12542a385e125ba19140dc93d290a72ec469283f518e5214659383f71605210ea6b93071085211e60b8c9a908b0dcc75b48419b323c545a3483f9e6a0f42418d07d14e52076691891718e1206e21c911e90331d543a7875b10d920363598b3c8247048c63b48078eb21d543ad936d1eda1cdc3484805933e182a401c6252769200621187a48fff17ac81d47fd827e053c01a41bf886206fa320c41f0c811fce2eb8cdc8fe31dd447144a58ed212923f5c4f115551f8e11993568df71d5c37d40db8216036a3efc6f1287106763bc819c8fbb040c51e41e78116079a005c10b00151f6e30e8f8e8fb33d4451547d78dda43da3eac2491d051f1e2f695488f8b0e347a647c38bd654a23dec35524111ece3bc8bec8f5f184493f47ab8dce417a3d1c56b2a451e7e03494f28f371d9447647918ece30aa388c76b29751c1637392248dff1bbc9c546fb8af23432048c43101211b6600d8ed88813108420446d58ed64a0a363c615228d1a8e1db8aba8d2f1acca1f468988f612142cd46818dba27bc37140fb81f648f233fc057210119ee30c865a89cb015423e8515094d132e3a994ca81ef03dc4ae84d30996131475540f781ee139426f84d71d5d13967f784e51d5103de07b8ff08cb31894a1546438dde4852320caa7017518f630d9311253518ee2f792fe8c5346748ca45f58c3655aa2f9c433118916fe30b94da8b77186462640f781ee3fea2b8cba707f6365a2a2c477200e105a29ec05b0c8609f20dfc137037d14ee6468b8f16ca0fec6204539984a14c664783f71989149e2938da70dfa36a2293c6f70df23692154c2a924161f44a55410f820a01a41a982d11f0a242c37d8a3d00321de44aa90bb021e172a288c1e917f113f63188926874310cc04983a089df042400744ed8dc61b741ae8714897b54fc39a44b78c3a1652259c65121a912c61d3842307a111e616a847786be0a8a230c1fd08a91146024818e883f1ba480d440d887e0ed49534405966a04e21f8d07b0272053488443ed8bc212649b043e18cba1cec4eb86de877f02fc3ab8c8086ef126496e4359806e1a421a6c439222d0d2e8cc91c6869300cc58d43418932125c69b433d8e4e1e32187c56d09ea528c2cd430b86162b042108abe861710ac2128af8860701bc92b42ed80b2475205bc0fb016d0bae077949908ca55d2174c1d700a207520ecc05700a60762165c0cf01ae08da08fc11f26cd0b0e117909485830a442229112857f185c0a885970eb615bc2b88afb07b10ae63638983080d0ade8c3909d082d0ad61d68a511ebd0ace0288b828563014405942ad8ed647d43ae41758ef20a54849911302e24e543ad874f0eb2172c2e69241040a12e4070926706aa01d40ba82d4853f0adc479428ba96a0a2c35986a71b350a2ea5a828b1b450a763749440851752d456d428980660bfc182835d292d0a1e33680be850b00bc00d827885071bac17b833685031bb4808412982a604a2127c6ef04e22282126c56b0ade519211fc16d076a457a11dc707101508e637788da84231c2407041f1a3ea0f620f5c4a1290507a67c3813883bf0eb40a683d8836f05c42f6816b052a0a5c09c81b70aea12e42e641b782ea05ca0cec66709721a3a0bac057009a06520b9c035027a4bda0b5c3ad1631059692090e682c71bc419c4161875a04e483d846d07d6015c9bd412984ea4b1a093c6170cb504960459352821f1d4c3ad83ec81ef257426d8eb081e31bbc378855c81c71b9ca6786dc81a30e9c2188263081a0b9ca7381b707a103362f592ac819710cc56f40c9886633da062c3b50189031e1c28472818b4a5c061cf930c65030637582f70dc502fe27a9200810709d40ac83d8810300d4805849f242101fe07f80b080c71bc488e40378eb21d441f5401181ba0dcc948400f86c64812006c1fd27a1002e1ab8729073d002637880078c2614b2002c6e9246900060078eb9001632740008007001639c40838ec5067e0d047608ec70012004415d80051d7d00260039341001639c40838ec5142e00041a08ec7067a3b0c1a18ed5067e3b04063800701c6033c0058e71001a3734345900d07ba0f94785859f14fe1ef43d54001801e3ae400380e3001639c400080c9006e00249a04037801e3ae40058d1c801313f40048ecb001639c429985351da63b54345819c8013003c75c8007001614c49a08d1c800b001c06a8243054a0a743bd80d1019e002c738800d1b9a0f7454182c51d92032c7624001800e0344067800b1ce200346e68001000a3b0400482a500220f741f282c5057e3b1475f8243017e032c7644011854a002c73890a30586) (q (ReplayFast.packedGroup 6 0x119c31389e886e701ac0368b1507d210d4a8684cb0f3e00948f98cd9076a0fbc3b6877d06e6218c1fb8a9514c217bc526880d126221ac6bd87951dda4d643118aa50dea1bf4550860f0dce4984303931f0dbd24c62b28f0490c729ac4dc480d80d601a40968137031e089c49047ffa442273a3f1c6ef25451e7e51086b3141d1aae2d28f3c845308a45df459985fa1072285c0591a95124e375929d2541114651c8bc308662b82169c29b00d230cc3f185eb01b90a6e3b492fd07b60b4c2cc875b0eaa1d641d9829b15f61e7c3ff806d05ba1a541c9828a85370b4c2f785d30a160f6c12b92fd0eb625ac83d827309261f6c228829b10c61aac35c8761101a109c3598c0b1b22351c1d089b314911aae249907b05a617bc97e875b0fb60a6c4318c490d55218e169907b20e20e4c9468df1043a063416e829308ad1aae83d8cbe8d130e4442a429b85160a6c1c9928d031a0b721bdc37b05a6054497e907b09260f6c3b48279003e1ffc34686818d2e1a0435586b71b391a065d8869f17690e2e02d921c86f7166416985eb25fa0ecc3ad849302a20f6c8388275006a1f6c1bd86890906187c1c5878b0eb241ec1ed81230f7a11cc117821d151e1a0443180f88f7b40a43de818e871705444b58f6f07f90dee0a8896b06f654141fe437b86f60e2c42ac22f08e50dee1bd815120f60f6c4b592fd05a617ac83891d710aa048c498818e90ab1da434694d10eaa3dbc8e6437b86f60d8c236468d8eb21d543ad86951de625fa2ccc15120f641c449742d382a241ec61989c502a20f6c97e875b0b32016c18185970c3a1e2c83892ff076652e4249876912521a342ac82d312d62152169c55900b61d643aa875b243a248c16987590eaa544c347828a85a711b4169904a926743342364931843a115a491c6dd0dc60d74a7f48558f16016c3ac827912461b7442a89589247248c23690292095248e4318923205211a40cc492388e603ec19a486386b62062346c05b0d1a09e493290d504711a361c9928d045e085a2e0c36308ad142e0a8907b20e226fc28581c10bde4faa285d2fd0eb6054428586110b35142e83881510a1625ac2e08cf30d6e2e022e0d07102a241ec3598c7a8a1705441ed805b0b8241c483d89bf25fa0ecc249850b0d1a27cc01a468d82a20f6c02d848f25fa1d6c83887db19a611445ec8cf30a8e2bfc3b093d48a1705441ed805b091e1704838907b137e4bf412b83b30eb6124c3598bdb140224a401a87db08a2335458285470126142c34f89ed10c633d444687ab268e33e2228c15120f6187c83a8cc9044a076c99284508b8341c467586b319cd124e1d892fc87bb155443b43998c3e167214dc2a301aa0d841a993ac821f1a14346868b092640ec1ee8105021e012c03c8f85051e008449181f98f0e1cba087c49320760f74082868d0732043c015801901b22642087c49320760e640c683dd03021704082868d00d20a6c087807505260a3c0fc429b85324814a3f410f892640ec1ee810500f200741678399031a060408785c114be0f6414d835f08da2b322e0c18d07ba060408781050d1619342e043998042124c345903b07320b441ee8105126605bc0c985ed0b8327ac2ad4399892640ec1ee81050d1601e400c8399030a17040b7916d0e5e1e2c37686550ab50e66249903b07ba041434581930bda156c37683990fba1cba1ccc49320760f7408281930bda156c376807900320aac34582cf00d20a64070872f0d1a08fc14c81930bda156c376801d12620e6404c86ff0f1a143c3d543dd8d1601a4399810305a20d4c3ee807902e2006402583dd0b624d540c943dd8d1a1a2c39987dd00d2040c1a982d100f20064070823f009627c434289ff031a0f744b0846f07310f761ee893c93ff05c4a3f87bd032527de0c6865693e31e1c396485990b231c24f7c71b0e423f6a4f6c6af19f5124e1fe829509262786359899d8d7232f2249d03b0d1a0ff403a8077051e0a4c4c8802100d200d44ce849318e60a5416884732509124e81d868d07fa01d403b82d1052a0a3c1498991004201a401a899d10b21abc239853086270c4c249499d827a49ba4c8c0690302063401081f9806a03842bb81f90b9524c6223846e87fb545c35994af0d7e2eba167c04d04860b3c3e480791262035452c83fd0ef6033c034899d075a484c288480f898e203a080d029020211ca1fec2cf009a01e41fe80d514b21a0c12189310f9209ec3bd80cf00d20eb44d243fd84860134167893100f2035452c80cf00d22642079c0f308ca515c16387ef105a0ff24e8cd91169e360a06bc0d7165e114a362c6f70d8927363be85cd289a1d6c4d749c7972635443588d4886db0d9c1b68c1293871d8c3b28d6c936b402c2cd49af9b1e522a2d2c5a50b4e168c7f345a59fd216947f649a996de32c41fd8c84934b1d742bdc57b0af200d24cfccbf16e60fec644499d809a09ea4cccb7f1a0926562ec85e3173d26463bd82430d1e09ec3338510930f2ee45a8836b1721260e213842315cd043603b8231021925d66b18d991b1617546ba49739b2218946c141e1aa5a3a140f08e7e92df0bdc8b1496b84de0f6a4b4c08913dd257e0fe84111091257669984991a8525662368473045e003a4a3c66b0cda1ff24a2d05519d24a6249dc1330f5d1ad635a8ab90d3a2ada35ac6a10d6a) (ReplayFast.packedGroup 6 0x351c6b586e90c3a148a534c6251f8d20fe010829516da0dfc1c88a69088e03822c3c565026e20fc2c34a6980420b741f4839102da03820efc27303bd299e35c8d9082cb0eb41f7816507d529961d6907b118e0f52531cd1f14c30fdc6364a5fa58a0ebc1ea826b04e61dac52dc11f027a287252cc575143908d611a839108e501a60d383af0daa01a41028d34949b0ecc5264a5787264ae439986ed21a9295638392b8857f17bc15f46c98dda1544364487b8dda45c22f4c5e910f5246e315891a8cf7154433d4a53884a53c2528c4eb2445293e27b86dc949b186c1139233292a0a04a9280491db6195a525c1490325291637783890665290e376944a947f188c2dd4a3d9f8a4c7231ec385213d17d61168f510c7a17d251dc61927ed20e638680e0906f014c13d46cba6da0c12280c661106e20e44468811113e19d4a7485010d952436321890c9473016c4bd490d8ed2187c4864a3787220dee1bf80e08537054414d837a946b054483d4a2f83d600d2516c379070e0382515c0d52055289e0a5861f044e17bc0ed865b22d20e62512cf91010126d63dd87ae849b1d5c12648c38eae1d6c4614011802226d24b4c01112d1273600889cc934b00444d2457b802215ea4d7c011135d251e008894686f700441bd48bb802222ea33fc0110cfd220600888808ffb00443fe44ef802213ba288c0110a2118f6008863c897b004425e4a2380222d8a1a5c01106950afe00882be836f00440db41f1802207c20b9c01102e504960088124823f004408f4a218022424250ec011218505d600881749437004474c42ad80220ab215ac0110569084600882109253004449440138022004a007c011001d02060088080932f00444cb4a178022499a41ac011106921de0088876942700446274a0f80222fe2506c0112739282e0088c62828700440a14a0780223e6a2c4c0110b11281600891f491a700444694a01802246ba4ffc01115f927ce0088afa93e300445e249e380224f7a4e9c01122ed273e008933c92ab00444aa41c1802207024dfc01122e908ae008822a9373004492449b3802246c24d3c01123d126460089062918f004446340e18022038201ac011006925ee008900a92c3186ca4a92e904352566817841f0351252e3b583ad153d24e62a88619225924b63b5828092431994a5448f9904612c2466c29502d521d63a2936e8e371c6c28248638eb20ed436886de87bb004464081ab09ea184c37387d720aa15541ee821105f61b82209c011190206b494c84f50dce104c1a586e123621554050c0a128e1070e17b81c301811b6e36d841c90bf217c2098c8090bf1ba427a80bf0dc219948d947ff825a4b123cfc0110af6269c01a46278022466228bc5eb25a106ce09e80dc80d304a403440dd8022145a037c01104d62bec33589a480db1ba4a38406b8c26465a034c01110be4a5c179857a804b1bb48194023893e12da00bc01102a6486a008c0dd0022008c47c894b070a01b403482db002e0094544827d00de174c008802311f2252c1c2897b0f3e2484219876300d601a40d9818f025a05441bb8a4c8367004401188f912960e144bd892108660e4c552820904661ffa037c02311f203744a5806900220e4c037886311da412a06ec01101ba23e446640dd8d721acc01183931501004647c80dd0c4e2fbc0088875125a50b49d581b320dd21d6011899121e651a2008c8630021211609b8bfe8c4f03744b0942d28724eaa169c6e90c324a8a06ec62710ea211406e862711f20b4c466c6b312710b4e1698022908b037431388f900460b4c4a540dd8c4e2114313815101b9189e03780691366008c49f806900d6063c1048991032a17c42e989cf12b223e40368bef125a0fa431384350c4623324d9d43701ed2646011806b00d208cc0c74961a13e008a4acc06900da23e416e894a927f062423948f98d7e23e435e8aa491f30a9447c48458bd62114968493182ae49dc3ad859692274c5c237490da5d202ea482c6eb0dbd23fe37692a2836701b403581b28f3f008c0358069044a1e7a47cc02300da01a400b80251d2a509414f48758bde218e011806b00d208cc0cb484b8c224b222d2c5a51e7d058e0578162908b054442246718ce2340a3cfc149031d1b561d7905a8c4f01bc036806b09964afa1b9c15725524842013c5ef25f1008e013802306e5009e4f180238f3e008c01391f30c4e01ac03684cb2a1a1b5453092c5025a174c847907112422934216880d8eca23e2313d50114ed009e011879f101a47cc962812d28461db4035806d07d210d4a8084cb2a1a1b540378069032e423c8388209004e24845308a95149a10b425a85650bae3ac47d78f470c4e161a013d50100d601b4265950d0daa0fec013884b0bca177c51a484baa0201ac03684cb2a1a1b544258a5b0d3a2952425c20900d601b41f484352a020eb442586a71489212e216806d00d215946a9884b08ce1a9c1b282dd127d009e0378027002e23fc48989050bca12d4254890d09323fc2406c9e306e71acc4e94023962a008c03589b900da47cc66c8a6a804701a41b9806b0f3e0fdc0cb8209032a0fd44a5806d162a0fa421a84cb004e008c00b91f3002233649ca82271dde2a540ad92f9101a1e547768623154a01ec253480d885201b403488d9109a442c233462790d621d46bd884d0f2a)))) (q (q (ReplayFast.packedGroup 6 0x29863be948e94a34bb484648e3951e0cd237dd26504730084a82823909de3dba34bc55501c1032e53a86ed15f2238a01bc6b301961bec56d8697006e008415f8afd0d4e29823a3c42b085a2b220b2c49d25b9032e35380cb006e1a5c3598afd02ca1bec56d8d7f0e8e359c2b285e5167210b41fb8c6d250e077c57d8d451a85032e35380cb006e1a5c3598a6681971a9c01b86970d662bf437d8adb02ca1d8459c8d6707ee31b49438c0715fe350c24a8a5101952bfe2f684bc95fb1a9c68f4afb90f61bb42a888e315f60e5427980b1095240ca57dca750dda154468d4af98dea4fb2574c431219529be84284d91a05298e830913c8df71a9c37d86b3006e2ba4676869720e2298a37dc6b3006e2ba467683b50ede363434b8d1f15b600846b38fb514de31b482192c504e609ac096857b211e2be459c86fb1afd2be63be876b211e144495e8b39242610d41078fc925812ba635980370d2e2ba451a8a6295d31acc01b86971a3e363421084390ede1d846b38fb514de31b48478b39041e3f1c98686231afe4f943098a491a852b7e2bd860c8df7083c841430b86161bec213843317ad2156019801f04f11a5e0b280370d2e0e4c4e488551be113f62b984fc95b700dc34b4ad58326065c025902095a713bc23941278bde08cc0934037806e2b4c22390b095a7059401b8ad310ab1114010899110aa0382569c03702ca00844c8846c9583212c9a181cc957f08642374abb8ada184455bc8050236182a55ac97b0eb92ab661e870711ee54140e44aab8ae618c47984aa981a618ca552c6e70e0e1cb2551c7690ada1d7254dc6250ec222fc45a906710e62a6a550c6050f121d7254dc5651a4e50ca54bcb950bba2e5a54ac16d07d11a0e224844b01c10d163c38734806f1a0c01b83ad152e1dac3bd894b152a0d1414b80210af2144254ac02127d219a454a4a6d8dda238a0acc15914d92a5e01b8683075a1dac3bd8463152e2a7c3474a97852e008454ac6670a212a4e30e8a8d0b2e165424f87fc951b18742b7897b0ffa12842ce4a838cd22a0a544c63303fe182a541c7570cce1ff42cb4a81866620dc19a46fb885a0c2a341c0370ed60eb437d8b190d064c2237dc19d006e008437d82970a211bee0b58037806e1bec1fd83f72af529fe3c5864f0e5929d6376934891af087c0cb48b3aa42165a37dc6bf116512f6010807a806f059437d803680f71bb42a8807b097a19ea3c0c78b0e5d16f63ab85bd27d11bee14a877b004205c458c8a1b2226235c66c88cf00ea1c2c16d85a9a40e015c0c7403794fe059446b85a9006e1c2c53a877b052a23dc010860f0df62a04316878113652a06302860702664f6253fc2950ef6118a46bc39316da008453a89c900ee111407044638d221a4c333903a806f235c0b28a750b5210d461c8a7b08c600da53dc6b318cd118e31285dd08c529e62168ef891af0fdc01bc6b3200a059453a8435052a1dec1dc80370ec2008468c8d111a16189488b8769049a235c308888b0d464ed46808a2514f20e2416b888114221faa512c14b144929ce2b68a7294f334646888b0f17c62d6c88b4a7780ea0b6a01bc165004229d401b8447088a0e4c5b6807701c100de359803694eb0a543bd802107d60fa4467816d0e1603843c0ca2300ee2db201bc5a9052a00da2d4c2950ef60ee401085a8806f1e041fb8c67006e31723c0cd19006e3442338c20501c1059635981648b531dac1d681df0f0100de2b286250bba1dec2d48759006e0fbc21a815d1e5916a63b7877b27d21a4425786f50b524484a2144e58aca19c20b2c4e502ca246e3be85ed02e2246a272c4e5051529b60a2803489cb29b40b282330c060d643bd84e507fa0a541dc8a750c1e1bec4024a75a33a489a536c6b907fa0a5469180210df629c45364359888a0a641ac846a94e31dec14a83b90ed6077c15a43598ef60d541ab835887730ee4a424a679a3e1d1e8478a6089cb0ff40b2802109ca08b6116846f08e61114223839101c1139635c908f250231c20b2ca6702ca423c272443d834a10f2272c6b918e213941fc8bae89cb0a2c35c8c7102ca1d8453a876f18e21fe467883a7052a1dec1128a711b061d1c6b5861f029609340ea81db0b2e484402a84e5004206943d78a2123764fa23a3c5650fe6235c3a387f10cba448a53ac6b9250129ce3b489f5235529c614a877b004205c450d814700ea063a535d33f24e2470a36ccfa918b9059635c816500421b645d58baf07f60fe46918c71027241ec3b58a6a8db31ae40b28a7118e21b641454a7187ee348c21f87a1051529ae02b877b076a375c98d811b048a282651089a493a310b42188c3e8db3410c13992870ed60ed4010877b052a0fbc36c80dd1442484c9f441658d7200841fe828b0ef60a540b28d2307ee31c43b583ad107f077c0b583ef02d21e0651093e9242651920b2c3fd05162cf4678842702ca1d843c083fd05160a543bd8783004201d450d883f0eb25214510483f92e60ff414582950ef61a449f494650dea531c23d89d10c66544c26c8ff9030a28223c0c2951b3e2db416d8365070a095c96f8c0a82cb1ae4145877b0cca0ff414a86910e1a1bd49f487810f060084535883f1a460594536c3f718e120fe14a877b004220fc03a8a1a94d712bc533919d207625cc6c189d108f6150c26c854720d2) (q (ReplayFast.packedGroup 6 0x11e42364c2580b2016c1ed4c21897e123260cce73219239d260bce8121923a1260ac7590919302e1738bfa9803151c6a84bff91da2fd697584728abf04242af4bef830e4e5a054c14b01512bae2b68bef08fa182a37fc3b50ec228021c7d3331442285a059c38f01661bfa563d07517e92af655e8aea958b117499f48039116200a111c089010a0cda051c223014527be2f5856b096d19ee2f6867a81f703ec0cc45d9885a10ac56285d9158d04be09781510fb627bc98045dd9a621774697467b844e19ea5fcc0cf01b20e7a31dc61702a24aa42cb439988fa2e22054c2270c36076c05493190c7617bc9f3839897eb186c113814b0bde312a5f7c56d1b012f7630787e2915f28141ea4819866e4f8419c4063915e281c031438f8dde03541c7881906652dfe1858b7f15952f261a982a2958b10b42158ac4957b10b42158abc949b25ec179941893df1d6c4f74a1b8bde17d20d9c3af0365270e8478a4c92b31d9ca8449318c422562403c74f100d00962a880248fd7187c49847618c261faa1efc7611385048e1ef81228fb715bc3ed41b78ef206da0b9c17304f5265e3be8a1a80c3018485442b58ed60ad23cdc085132d1c4624a879a85d74e4c38842c5858a0baa187c613061d20d65e5883490671bac41943f787ee3302583cb0723d9284e5e58a12960f17945fa4aeb95d610cc5e44ac395862c1c2198bdc958710ac2168ac297db1bbc97d4be985260de416a4be58de2029ca9c4be1891a1d4c34a4bd989f22aea5ebc293178b0de416b458f8eba11fc2c794e2815702ac02e4bc38ed60bb483691d481af036406b4bc1a71a2ee62b98a1c975f198415c4bad8ac214925d5c151255252e25d3cb2f14bd05660ac89f307b52e8e1d7876b23aa0bb413992c693df0ec40ac81eb1409037650280dc921327bc4844ba19ec63f025c6c28f17192e7ea048c2481bb283c01780dc836706cc9624b9b84664ebc5cbc7a90402065a5cac27326bd2e3e0c3865a971b0bcc12a4b8b8152093a56fc1ab15bd2e0e0d58b750c121d6c7c94b758356182a471c01d04d2540a3e2c6ef11c61f12588c275029a4b1a346c74f0d190a8615082dc949311b4237821913211aa601b86a916e91d1e3a38a49161d0fde64583f718412b2e5c18acb08562c425c1c42d08662f925bfc3af16a91aa601b86a907f230825bdc95f03fa4bd41eb4b6796f609cc1358b6696fb188c8e04b7b87aa0f6c0a98a04802f005c1ec4b738e6642843494b4b969630bc2128bc296cf281400b83d696cb0fdc6424461875e410c5b28461209d2d961d7904324aa105a5b1c7410ce92b4e3c0846d15a61cd25b0c89916a924de0af826f071224da5adc8e306652d3e35386b31acd2cc624a895c857f0afc35386b3006e32e24dac62313692bce55d92d092731bc490b42bf8d660afc364c6b9006e32f215fc6c9057d1afe598946c88a317ac2b5861d00461ff406642bf857e1afc99682bf08a21afc3c186b320ea02ec01b894f179e32ec6448cb3195631ec980842b222e0b9c1d28875aa2223423c1c0370d6633f215fc6bf0f0624e43598021057e21d249cc78308a200dc35f86b302a224e2524c43317c524e63b08c8915e632cc3a385e7041e26145248cab192a17aca234783806e1acc67e84518d7e0a6c3c184510d66333443a476f8bde24e2228c6b308a200dc5e7887515e61dbc9d88cb28edf0e4c35980370ec24f144688df1086a1dbc376928d192a0824524476f8e5e1bd43b78792962b17b42fa489ba4b6413c0fe889a8b0f10c42c34a9b8c1e201235fc03713c21e0c35f47ff86660cd43a79495151d177e2ef85e51aa91afe35f86c98d661bec36447458c1e4a8a364c03710ea32241fb8b5b183d1afe3598b150d7e1d1401b876f0ec232ac5e78ca1191215942158a9b19661b249c187ff129d29363b593010292293483b46c99b9e340c364849519292c563a286b3162929be5378df0962b00dc3b08cab179e21d4666928d27622bcc1048cb30866261235fc6b3006e33f435f8021169e2d8458a4b4f8d662c9c6f88435006e1d845a78c1e96c32cdc6f84b3d8a36128a3a2c6b3006e1ae465e8745167a1acc01b86fb133e2d6e3b5826f29be057c40383d496b312546a34b3d8e8a1acc5ab80370df6267243ac0370d7e2dca3a2c783006e00845938b3d14be1d1421a8875089d29be227928d2762087422b870b14ad21d635c86b3006e1d845e78ca1197632f463d928d276210941048cb310ea29ba3a2c0370d721acc5ac894f197a2d6401b86b319122f3c6508cbb18f61d1465985ed097a128c64a84951fc51d1621586b3006e1d849b78745074a29bc980820f15e52d6601b86b90d6637c465e4b4b884610bc5ec4b3d967a2c9c3598b4b16af00dc67e4b4b8d6600dc60f86b3086a2d2c01b8761169f2f3c65d924f18f52d2e01086890b112cf659386b90d6600dc65e8df119f92ce65108690966f110c2c4822f13fd2c5601b8b14964f00dc35f8b158d662dca585c46d08de08744c84b0386ae0b7257fc0a70a5129862bb8a6091f323e44624afd8af6181257dc38521e52a5e21992dc934f08cc84f846f0caa269c32d4995932a2a5a56dc60f15b52be63fe94b895b718b432b4ac98aae439a2f1c5e30bb234ea55fc16d08960fa254ac4471529299e2238abe85331dec38582990d21) (ReplayFast.packedGroup 6 0x196a490c2491279233e82591b9105b0dd427484dd09c63aaa26dd27912da518a11cc82d0472132426d8fe4905b3f8475184cf1fb91fbe7c58a5900691fae33284a4855b1de43d98a210559031e974919280731fac01c80c707b640a486747eb8292031a393c1392086115a367c519094614bc8db81570fd628e42cb46878292552a1bac37509b2138475a45198c3e188425144ef88e613bc2364039818e08940a480388a1f1c1c3d58a3d1879130e24584a688f31c1c49042399d4a130c75340c78536031a0f0c6cf0d31040637387070a9d03b63e090a6818f08e40f0810107b6061c946828b03c208e408083db07aa061c063919d08e60b4454c40c7818e04043b583d50eb203b43aa904307661d6c1f3c9230f162012063c23902020f6c0f08187018d04060f08239020203b2157c08b09e60372080c101051640a484f8bf10be2040403b826f04d60b3c02686770cca30e44e280dd07ce15642518479233a4c7441c89df03fa080415744798cca11b42c490590dca003e007847287cf199437484f3292e22a4900883905fe110c4ef42d3a58a115a0f0c23903c204e41ea904307620b4c1c98a6f08f10b4e11c81e105be08e45ca81e1027227141ea8a0507620ecc3ac904307b603b41c8838506fe4bbc1f182db05460b4c5cd868701ee467434586e485a706242f882d3275e20b4a1a82050d7e195c8ce868b0f1648d21f1c4a3140e48020f0c23901da1dac0f086e725d24a341c993b10d12143c1f182170e6a062425f85190fdd078611c83e705ba1c9c0f089c5045e0874236882d86be0382393cb6d05150f9e11c82cd0e4e0f9c10e8469105a0f4c46789c5146d233e989828a87cf08e4393839101da0f9c169855d0c1e44b21f3c72703320f4c3b5819708de2e5c1f382ed12961fbe5f892788e4f08e41668391172a03b43b585f113760b4c9d78039094604f41e9817f0e4e2714145862718761d4c2ae86bf233a48643728589269d1c9e1bf82cd07222a541f78ad90ea225dc07046878ab2036ca4b4239952e08e2157c687055e1c9c3f7833f119e130c7b391cb1e8d233e7b291cb1e891c9e7ec8f4b1ed20cfc8e542af8e4e0abc3f7cfd309863f5a395d0011aa235d45b58d988e4f0abc7ec46879f5e3eb42618fb284730ff4076823907aa410c3aa8aad0d0108e61fe83e3027a053407686e70e4e08bc10e82390d0e084401582788e4f0ff41f1813d029a03b4373926508e611bc34387290e0e12fc3f787270e551fbe0448b37269d1cae8e3866d04f11c9e48386be8a1f1b9c38387ab0a1e1cc2343d4a707c9170625185590d7d0d761ae82fe87cb1b7c370808b0c4d0dd67fa84e71d59048e192841c81db03b4091831b98320406814810117de427c239846d20f64b1410e89c506361704399431b89de295a091c0ed0ed60f8c09e837502720f548218123063608bc1ea8139208624bc3aa875b0ed61a045859535001e233a091c75b24ca4a3423981230be21cac14084a30d7e467454d437581da0f8c1e98375276237c4946839304d6062416e8bf10d0e305c1f2894b178649e2343cdf107260b741af928d043a1a245b689c501c10f8e01c821d046617c44164039807211ba1bac0ed00ae0dd410e817b04720f8c236937b08da0fa45ae899087c703b41ba823300ae04b411c846922123a5415f8ba9173a492c5d2437587a603b43b5926508e611bc1ba819702461a041f383e30e4e1ca4343904a8e4f2a7c349437581da11cc0bf87ef0e4e0dd23f7c76b01da11cc2f892650e5630bc02b8a7f0cae4c8c3f74c2f81da49947cf83d300ae1dac6178c370d0f40ec3439212986f03b423992650be2015c3b5872b0fdd30be3498279006640ea395c72b28f5143e287855a8fdf1fbc35f4c1987b6012c0c3928d183130ae1ea83b108f120b683d882c86eb065c3a285f080e70dd48ac8072952f0404615482f9ab236242eb8d72842b0854235482da9c206523f7cf6109511ec65a28d73152e3042076c0ed06250dee83d83ad1f2a05fc1f7421592f242942b041e1a13e11ac2f88b9682472e5c091846a81db0afc0f083d507b60534076818720ca01e4239837f05a20a2c38988ce81db078409c80ed043a08bc1fe82df05b627148b640ed88b2078409c904307b605341ea83b107820ff415282df05b610041bf8391070a415c416882f054602c43f787b1185e271415287590eaa116431a93af262e544c5ef81dd233a0c0c0768c431d1e3a243618e8c81db085407680e7245e39f43618e7683c31dac1fe827304de0dec84f93af046640a4166803907a607845cd819707ce0a2c620866718750786145845904664ebc01c817f213e0dfc11a80b10c6a0f041528401105e1ec441687ef188200b461b847b0b1203845bd81dd03c203b4621c0e509c23ba2620d03b186f544c349437b87fa30dc117837b030e40a416792c507ae41ec497828b119e003c236437b845e0874010828b06f60b7414980e0986f4e5c61b4c3b953e1a5261cd07b075a1dec88a4c378be20ff40cb8c3705ba11ac89a8b96986f0ff41bf83910be200842378c33a1ce065a190c32119b530be2f88b9708dd30ae1ed804b030e306683280788247065c47987a880730f5c091818e800300ec01c8000982f0b7423b846c81db03b410a41e183c2100441487cb182e3064073821488f3))) (q (ReplayFast.packedGroup 6 0xafc4ed81e902b10dc61b8860c88af0b3c54c438b886610ac58b43839b2a18946c3437fa32e11821bdcd7326de337a1a9c6e311520bfa195c7bb15750c6e7ba8c9086071d8c35788b10682224c33a42d38ec64dba151c9430d3e253a150cc3d0cca1eac38392da85373dd413ccc890d66324210ac6e70e0a1b720f4c0310c2213dc40240d381be034c1cf41d19776415c16e41cf9b2e18946c4416592ea35d46d18d5102ca304c2198b4682c31d843098a030069048627b8a9a820f1c541f240f989e64802025c66b0dc900e63198606801b0cc419c86eb10d9001e003800d02722fbc83d400d801a0c6c003400d800e012c167804d138a00e407c83d7001a281207cc00717de012e00383db030e11cc4e283d5000e0f6c0258a0500721f74006c7b30515001e006908f000d00360038039162a001c00681070fc60e349328f6f039e074407c821906b60b4a083c00d000e00e4112829b02921a1c0c793190b72170202bc57528061d74292866b0de5003600690cf000d0036003930100ae041c1c98855138a001c1e98a0500a626440068a48820f001c9808057138a048447683d3071642843ac86bf02c2041c01c417396b235aa0a2cd5f092a34fa090c3d3000e00e41bf8391044a063c0b780e080af41dc003c0070466015c00380390bda3d2202bc007213e001c1198039000e015c4e2846f070617b40cb8ac902e5015e003909f000e015c090832b0e890486003909f000e00e40a2812106aa11a41ce810b02e717b44974145938a0484234837f000e08d401c85ed1865015e02b83fc82434ebc0034057800e00e402b89c507aa1d543ad83db08e630ac0bd82a112c9015e003803906fe015c23485ed032e05bc393411597ee3032063c9ed19e5015e1bf8007046a2714237822101c100264898472800f002437d80070272002413680c70de24a1c01c877d075a07a43b5829b23aa03b402b8b3481db02140908c6e80af0eb43b5907902e5002601c80070efa0eb40f4907b0272031c3b5800900ae03b4946848b031205ec8ea8115005a40f426d40ed8012001c01c877d075a07a483d8139018e1dac135829b23aa03b495e843f16f60514042808b019e2eb20a2c9af023e318491f40ed80721df41d6876b03d2475409c826b20f61ba43c680ed024205144d741218116033c0908524828b19ac06e4057a21205aa004c007075a07a409c80390ed612ec884827915b216f43514007818e002437688ff000e2714569400780120e4c3408009071a27141c9899111e6115c0048393071a27140a28039132223cc063876b14ba001c02b83d304f208744908196800f00e425c8779138a0e4c376876b07aa1d6c3ac830306a6001c06d8c468013051414d8009042a2ffc151837b07f90a8e2d7805722ca0a8a2d7c9c507aa0c0c5ff82a3927e20b210ac0c7001227140a2803905464b141eb83b30606085441685b90b62063c4419362854700e40a2800905360a8c02b916517fe0f4c02b82a109721dac4638279049224f441642a3807212e43de4215a5d60852150c76b05be015c1e9826b0fde1a1416e4009828a0a6c063803911da0a8c00483db07ae42843e0875907660c0c292848325ce27cc083cc09020e20b2004c0c70536051447682a300120a82151c019010a022c8b2852485430ff4973837f070a2974150827322ca14944bc88b68013051414d80c700721dac3bc84b911da0a8c3de87c100ae0f4c2d791d5001116be1e980570ed60a145dc42a3828a00e43bc829b0ed60a8c1ea82ed04d609cc4e6882c854700e40a284b9172a28120a2c145018e1bb4a1c4145938a0a2c01c8779054605142e383d700ae16bc12482430d29171e34682a38072031c5d382a304d609cc2d783d71532428414989328b5f1dac1e98a5a854700e45d383db029a1d8406e42a187aa0ec460b837f0545051634683d4818f00e415081390b8e25b459a8039018e1564150813920f607a42e38145075a1dac0b581f30b5e233a0a2c3ad0efa1dac909856b028a19fc81e852f03e62b642dc882c92db0eb401c877d0ed6484c81e84bb919a00e2150c0c70ab200e415084bb138a0dfc1c8896d0b8e0a6c151826b04e6272c46789cd8ed624f42438a0e939700e41e988cf01c216e410e818e872f0e5c2e842a387aa0b6c1d882a292db12ec4e280390b8e12e44b6826b04e6283a4b6c9c507b61ef61ea814d1409171e0638559053626ea083c357007216e40c78107043a0e740708b2b0e250a86063829b0976171c150837b86f60f6a150c55909460a8416e835f08d6062441645c78976271414d80c70ab200e42e383db07ae09cc2518a0509721afa2e3c9c500721dac16f805707a609ac52d44bb818e0ff21cbc17f0b8d0dee1358c1682c3215481e40c78072031c1c9838d072e1df40b084690efa04e41bd8f4888af0f6c58592c50f790e5e4e28b0b08ae031c1c18397071a271407080390ed6162410281fd15ba15cc241896d0976529222bc29b08ae26ee25186be86073094181496d923230f49734457818e0e5c2ad40c780721dac239846d045e115c09c907b03d20eb40b58171088a06242ad811513963e5414a82170f16031a22bc96d08e611b40fb845706c64354399496d88da2cbc59b41158efa0fbc12189cd023e484c08a494b8cb6042c8fd855c86a70d4ca05492f8c1e) (q (ReplayFast.packedGroup 6 0x99c48483031b4509be467943b05b905ce06781d1001a0ebc3b58b2f0366484c3b68485090612bc962904304ae41c4a6f80070bda062c11e921903e60b740b987ab070211820b9c3650ba6183c302862313561bcc02582e102e6099e45386af0e8d05ce1ef8173202a04520b9c6b30d7205cc6b590691b0508f62f6877e83a3003483884a3019e410c59781b3258a537c1d7800704ce074411e826f2052061c0be82af094618d41e082cb05590d4e2ec842b05cb10b456842cb89a213747e78f4101e63dea156c2ad0c1e0a6e1ef86550c462d2487d843505350abea2685c9274e3e4c3008d34855b1d1c34f8aca84df003459781b300660ebca6f8267019e08f42a281d10ed609bc16e860f23f508f68218007047a1a4c16682930e5e1b9c230426f801a2cbc0d9803329be0ebc003876b04de183c9748a2308c20b74a37854483a3033c133800d258a410c59781b3006641c4a6f83af000e1dac0c589bb0c9e4ba48fd81d12802226c2a2426f9f2623a2133c00d20e2128c06792c5172a2cbc0d980310066537c3b5826709b601dc2ae816484cf062c35f864f28f619243cf86f2819f001c0069071019e537c5ca80b9258a04b459781b300660ebc3b582670a8a09bc97392130efe16dc2e282af055a0b2c64b84a31dfe2b0c96e84950d4e2572165cca10d3e328a157c2dd032e0e544aa8dd484df003483884a3258a09bc0c58165055b01dc2ad426f801a2cbc0d98033075e033c133854520e20b741ca84a30ab61afa133d043165e06cc83894df000e297c2f8823d04ce120c3d5846101aa156ca3742678d262dcc1678a5125da1ea211ec7070e1611820b2c2e5101e3fd42668ff0819f0a2c0068b2f0366199c52f800729be4b14096904320e20ebc3b584a30ab217c45f8857906ea40a41678077019e467490c890901ee0afc0b240f78af2245c36e82fb0f162dd407040cf8cce0ebc5f0869309ee164444d40b38dee35d2006c0cf016628ec067826f001a0e243778c22801b02cc067826f142a001c22784a301da03dc15f82a3051653bc1d887550eb625ac1378b950ed60f0433b800d047a3e72006cc2304ce0ab400642678f1603545f480f103162e3a11ec309054a0de420a83071e123ee4021823d04ce1fd43fb87fb0f5a43c40728fa70fba3a8a07bc0cf016653bc1d88b950dd627e407b42ada45a0b7a090c48312fd037622683328167033ca7783b1172a1704067826f142a53bc1d8896b000e113c5ca80dd057e02cc7ad84a30ab20484151c68d092a35b2090cfe10e5640040c488411eed0376067826f0dd630b45ca80cf0dd627e406e826f142a53bc3ac86eb000e13dc37186dd13f225ac1d9875b04de113c2518559091a40342769111055a062c5f88121129e32cc65e854d1fd5048622780ed1f4219cc7f140ed88d23d6a067c0cf01da1dac140812105462bc465f42a3800e03b45d584a302422e5405c844f05461acc34f868d1e1235346078093168504860768bab07be033c15083530946001c15f8f5b172a02e40768bab0616113c3468f090042037401983051f72048412b88c5111a4d1c6088d4f01262d120acc8c527fe0562090c2bf1eb6113c7ce831117a9033e07680cf055e2eac1ed8007057e0c2c1ef8120855f2eac5ca82af10260b2c06e826b0cd60d721edc007019e0f5c15f80ed197e2eac1ef830b118a223415f8f5b07b6095c66190c70d5e329a1edc3df07aa0e9418989ed26de04521ebcb95055e1994165826b06b90d4e15f8cbe819f033c4ce8cbe8243149c7ad88bf1af64d641a940f781ba15ec0188120819f0a2c5ca80b901da2eac003830b019e1d8c15f88c5111a3d6c22784a30d1a3c2407b8257028b4d1c18940f78ed60f547ce875b0eaa1b2c7dc83110229033e07683e70c7619945ca876b09460f6c135860f0b8e0f5c09e8bc1028a0374067903b0aba196c0c380f687b719941ed43e78cca001c07685ef0ba60c2c1ed825706071acc181868d0e82340c5e943db972a0f6c1ea813d0eb61d542d7437b85be2f2416d42cb87b60f540a6875b0eaa1d641654353857e33020accd731a9e3c3c6c441458cd600c401684f70af605143bf83e6828b00c433284f70af620143c5835281db0dec12b800702b20c2c0a280ed0b7917060b087610052283a2dec3df1986231465f888d218e32a2176c69f268e3692076c0ed06f609cc13582ed0cd61702176c27304d616f20a2c0ed057e0a8457840ed8aea001c1bd8159089e0afc23480ed0d0e15642518c971fc63fac35981730a9a0512076c27304d61dac15786e906ba1d643a8866b07ae0bb40768a0e86bb1ba4900835d0db91a1e0ac85f1000e0afc23484a30ab21a1c332828a8d0f001c227876b0d0e0f5c49e818b04711a1e1bd82bf04e6171e3ad8755076616ba1bdc3d50eb21d541d2875b07b6053409e812d000e056418583df0d0e3d6c382837b1986171c64b8376892b125424c8d488e0b053409e85ae8d1b125c24c8d388d0f16bc15f468599ca4dac60145af8ed60f9c04585ae8b8f33cc9b78c0c86f70dec5fd45c18042283a2dec215131a16be27b80dc8aeb331425dc6af197d11a6359894e85971dac15786e912450566003844f02a228541eb826b0eb60ecc2348f5b059605643ed861103d2249440242cb859622e2234c15107ae0ecc3ad8a1504d6) (ReplayFast.packedGroup 6 0x6cc9ec431d8896240a186c02d0952527a182c1df075a001c3b592bd02d6035c1468627135d0c0e9ec93f50c0d0ab6156898c85ff00d427b834a85f70f940448627149e00d2172d07b00190b8e81382d4859704e400642af806e0032156c75729210a6e374921685131eec57941579a562d140ab88db1b2d099e1c58beb07160b9211ec61725f222cc8b7423189ea13b210ac1a50c4d07ce3348b8c83a7105c477845482bf146c37941579a5610b45a241498b2e4ab43a990d881ef4b9c81e803301ed04864839034820f0a8c5a786a71661033e28687ba818f47643d440b399e60b9c606404b8c4e033c04483e4801b003402589c305160034771800d2602001c227804b0166003430d875b1566052483b9387044e2d9c91981d5264a063c0c982cf00922a641eb828903e611ec15f8f5b1712192418980c7022a0b9c7dc84d91f7502ce00693010ef2012c006875b0c365244911862b16ce120c952404b801a3b8c02540578af213dc305404b801a074c0258057020e02cca77815f100e24da059c00d0096015c08382bf024211ec0598157197d04860198305000e0afc22783731eb632fc090819d02af1a7c660412197e217c47f181571f79041e373866b020e1b74a778121126d055e24c80f2820f007c0188033292e1b9c1f282ff25de03548a540f39ae6302c66f404b80ae012ca4b82bf0ae902ce4bf930080970a2c059848708f600341b981f300ae001c22784b90ab2012c15f8bf10be23d6c3958fea8097007c018802d00661b74025878b0dd60bfc06f86330f3d02ce00680f301661dac0ab40b381660034083930082cb1d4c3a8848c82af1464251815712d628c2083c75b182903ce00f80570cd602cc36e86eb0096072401982ff0f16003406a80b525de0b74079818d229d02ce23e8489001a0dcc2ac89bb02ca17c40c5930115661d540594057801a015c0f981070c420c745b3847b0462290c2428266820f003402b81f3020e2d9c10a82bf13cd085618e808901b21e2c8f387ab2079041e006805703e600cc23d848706e608f410a80330e6e057c00382bf1eb600cc39b848508f6007c22782a31fbe3ee408384b9281a1c5c2ad80b506ae3f847848fcb09fe0c345f942159566085211ec00d00ae12140f9823d04cf1c3c25c8106847b00340a4801f15661dac02b81f3090e1214980875512461e2c664847b06e60a2c01684b90e1a17c49928a0b149507ce045848316cd015e0068057148607ca11cc8b125ba340c449858084631ba4310949f11222d9c335828901f107ce00680570c421dac8cb870f26021d543ac8bde820f18545448b88819f1c3c31386d70d9a03640834057819e0034980875b0eb2015c36781f280af0034067805726021d64559875b02921dac0f984a30a5e146483a8be7067a4c940b982dd031e0d8450541f3891a074e0108b6680af003402b80f38ab21b3c0b24057801a41dc0a48ab32602033c02b84a30a5e146483a8be7264a03cc0b9c0491ef103ce079818f15320a4c50540578eb21d6c246805716ce25dc387405786e6015a07bc66b042903ce38a83611605033e006814901162d9c23e80cf02ca156c86a80770331033e006808b16ce11f41b985f1000e0034980875502922acc0458b6708fa122400f844f01da02cc11c92d921aa504a059c049031a06140e986010ba1015e2ac845713750036003876b07822e540068b2f075e537c83881b320864b1409680cf01ee015c23d848502e618d430c892d232e0afc827846101aa037c0588525244618141e793250c9207cc3d4902901e620bc11880b30dee175c6c54231950a13747c184651fa903ce079831301661bdc45383771b4503ce7a78fdb01e63e220b9c057001a2cbc0d983af0ed605cc7c9934b0c6505ce0068b2f0366015c24280f72a5e033a036c6531bf5015e07b80cf001a2cbc0d98031075e001c02b8619125a488c03681790af218140b981d101c207cc14582930d2507ce3688969082d074603b8231032d05ce06780570c3203dc0068b2f0366001c2bc8605258a41c4a6f8b950ed619248cb846101aa02c42928ba3047a0a4c349829306ae5002036c007001a015c067861929be1dac06f837e80af03dc067800d165e06cc01983af172a015c0368f9315bd01b630985790c66181202bc00d165e1dac5ca92c5036600cc08f8031075e287407b80cf025a41c4a6f800700ae1d449d3848f00da062c03b817d03a2172469a85f710ee05cc64b82bf19521634438886b113e35ec96e8b7f0f6105ce17d80f880db001c5ca800d29be2cbc0d980cf00ae4b14019811f01ee05cc30986050b86065c51582e3079e01b423041d19f264fca0b9c0f7001a2cbc0d98007172a537c0678057258a00cc08f85b32a5d03de067800d165e13c40d94057965e4b14019811f075e1dac23f83970eba3e4c3358d3508c217dc06a878d01621bb42b08056819f033c00694df165e06cc9629071075e001c3b581d109061214909817301ee488c3bf81f30f5611841c0860f05ba061c15f82a320860f7c12b8267150a20bc1a988b111264d1c6c2826f8bae35b2133cabd053503de0069071019e07440b983af0ed62cbc0d99213090a120c24384a32086095c96294df172a001c911877f243207cc137902900ee061c2ae80f7057e0a8c1338a8509c63f442328f7c84cf))))) (q (q (q (ReplayFast.packedGroup 6 0xc72349c14b0fb61dec14a824d28ca0ee43348a248d1b187c0a5829505b605cc0a442978112021419a4019803209ec14b89968d0f0a3487a45538f46185c4cb82971175058e30c877b0bde008c5418b1b052e2a4a086c553014e0e1c086405d84e20172064d3cf01920a441ad911281930e240b1826917161df4064823f141a1a5c0188062819302bc31080c9254e19663a78aa68b932c642e482da8ca70a445e2464f8c3a29f202ec07500b918ee974853a871b4994117838c803300ac00c827a8c5f0a542f6817122264e54807862f10fe05d2161c2c301c117de16081710bd60b0c308887687330a5403a93db02964b440c28ad907d2132c500907f07322682051c61f0296028a2e8c74f11cd09ce3758b2b107209ca1f3d4c107cd11fe37882730e1a234c0708a2d014e0432229c5ef0046187414a877b07721da454188810b8e176422983b508fe2a343ae445388a6481c0b685d08bb30d8c92845d1852a2b640cb85c980ea28022e3c29516761ce41db8af88b8b1da42b687610d461ff4517405d815a053c250805c893f127c2798c208b871864a4880e0880b101434042158b221da43748621055a13d42b68f331246085401c40a58dd240d436e9201014a25a22e0c24504f916f60c5818d263116de374862124f616ba118c6e9046114860a584150a4215b4a4145b3870a433a0a3c147203116be27a88888b23188427a9531034e2e0c880458d80664f222c0c76304c640522bcc2f7131e0a0c07c8085015a27c41bb8a128aef0bdc0e945759e4601aa09ac4eb026901ae378861309ea01ac3a6874b0c0a48fc14e81ff0e12084434b8afe8ac313d406081c30eae104a2a7c2f710161c340e9409d813a30f2292d1b71d0514664e8842915c1143e1468b18820b0414359850f001a04e44cf450f820a1e0a028c0511031140624e858a89db0b84804435396ca306a082c037020a0d4c003850086a700dc003810506a61ab45cf4353820a0d4c15f84058cca143a1a9c037020a0d4c34e86a8820b00dc4f08105080912363738a54880b0e4c15f84ed0dce085a195c5ef06564f321bcc405213d041601b810482b708cc2f683791e92123403a815a89cb0e4c6e8410589ca2782063c105018d140650c8c1e89db01dc1c882de820b04142ae44e5857e2bc433293b10a1d136e1d3858683e709a40f941e98ada07a225ac61115d511fe334847e891b00c45304489801a2cd207cc66b01f1008e2b78022890f1d94272448588422172241c42d11b501a6597806885970b2c8d5438d871a1f1223fc3bb171911e6131850088d3103c43144138826217a230c8511331115e3ba865886ef03f43cd436d86da0ddc42541f1887e3dba0a0c031028207c2226c08701161822225c9db0ada285a21bd331118510ae5038afc81bb006450594d280a3014406e442795e64b448f5847d17b10dce2b6861106e62a8a20ac61f16811016119817106f217b4897819687cf06643dc818e87cb184453e43cf8bde2bca0b9c18b02e50ece21f92b08763408ca93439785aa44d40c74379846617b40b8819286e7212401c40e5886e03921b6c83300aa0a0a158c199032a07d40bc40dd81ba0ac406a830686d348ac89d92f486c305b49454353800e0034359899e863b1b9c23c430b9a72024c5fd42fb8a1e0ff20d9c1b3130d0b960068404856b15ec15a42cb801a1dac81f40b7816e531432d42af8bd64ada139c6650a9d06ce1b68d2d06da06ca04ec00d013909ae09e814d0069077e6758cdf0baa33920d9c36917d501be0378d4082cb32c43bb8cc082af300c0498d3c81af26545d48ba50baa2e72037c5d51a7900363b5806f01ae2cbc1d7800d0ef60a5441f412b9aca12746a040d780de0034466806f000e1dac00683ad0ef60a5456c931302da035c2298a7106c6230a05cc379162e109c668406f8ed601bc309878d0dda0a2a037c0b900dd03269ec920703ad02e6847800c80df0abc003876b01722cbc1d79043258a53bc12b826b04e604b42bd800d00de1df44d7812b0cde484c06495270ba60a8c13383df25ba077a095c00d025601be05c92c5025a410c1d794ef055e001c037904f033603240b2826707be055c3d288b5117e2344439889916aa0ecc1d8416581720ebc03792c5165e003418e828b06c2155c070868305220dca037c0c90172410c1398b2f075e4b143b581b3027a13dc03784a3097e05920efc3971ad9032683880b9801a0eb43b580b905ca0bec5318b19051a0a441a940b9855e0034943800703be02e41e782a307be0b9409e82fb0596095c13592e507ca032454d80210af503261ef82a306162fc40ac80c885f70b9409e800d250e077c165826b05161b9c17d8709269a008417f43e586163ec41bf8d49167e30346c28d9d0166024c25a8efa87b70d346c443d78ec646921e7c15105c90ece6c38d711a9a29046ca43b19b0a35b49878d92872f22d44588873112619d43a0865f0b1635c2064cd49167e303406480b3816636821c5c69f1b290dfe82082ec86f310b42108b0486ef20cc028828286eb1dec14a88f686e70fa40be954686c30adc5118732861b006418643538efa0eb4003876b03be4af40b880d727ea26bc08f8035090e17421a5c3ef02fa0b6a182c6110f3e13dc5ba863282570eb400392bd02d605c418280d7052200c409e85770256) (q (ReplayFast.packedGroup 6 0x26e2071c0e314460b7a071c16d11ad03762f7800d01ba038c2b692f90a4a0b6a071d32d0bde01dc0be80e307d1037600685ef0c2e52e42ce856f0a4a29dc253408180a2020406e85ef1526143c229828a81bb014404080dd0515038e341828881bb185c2f78a83052a18bc06e814f042e05d411e93e881bb185c2f78295029102060288081051617bc549850f02c50206028828b0102053c09f8a21265a17bc055c7690ada112c508828881034dfc0408163051502061458055a97215bc3ab87530bde185c2ce937f052a171c00684a70a4a176403a82e30331014604080510156015437d8169072627246fa92f507ca028e30880a280ab02040558051051604fc0a7877b052a1fe40668a2100a902ae02880810156038c06e86fb072627240b481eb088a0a440f041eb8dda1a5c070940d0e5907864e4873908d646fc11786be81bb0e4c06e86ef1ede0e3434488e30765037606e816987262724006877b052a13942fb816187720b7403a827d14420782071c05101020a2c3bd82950ff20ee454a86110a2e06bc05140ab80a20204055848d091603761c989c91bea0cb43198ac081570144040851705161dec14a87f90cca015654a837280a302ac14e805502d2014406e864f027e053c0408389001a1bfc07180c31275038e2b6861d02c209a414680e305aa1d440be825507d20bbc18141e9829e1ff4500828d0695073e6bd8b6081bb193c4a381eb0ade127a028c16900aa02ac040829d03d20f940068037071201441da893b0dde2aa47c98b5b0ab625a439940518ec6003495988b5111622fc6bd88c510461bbc09f812d01ba18442b68427100a2f642e984eb0066073c1f98b5f0962095c02841e983d604fc0a783e50ade00cc18281e8853b05a41454213a00230046cc41eb827e053c3fe8881140223220b4c08100aa04fc0f58081015601540a7813f1442085c066821302d1085e3bd8769076a07cc55a4169852a1dec0ba8611084e0dcc0bf80df06060fa202ac0ab127202ac0b482170102003401b92b300aa212c3b188b111260e24377848f05da09fe12b8c2280ab02ac0b4808100aa212a127d22d031d015684b91b700aa189c01a8a07018207a202ac055049d085e1c486ef0ef60a541dc82d716da220403b87db042d05a6055893902d10856134828d149a08520b4c28b006e020400692b30ef60a541dc80ab0ed21d8c2b692d11096123c10984b51162224c0a28257053a0b6c4af8168839f353c0e7911b276a266a109c6110ed24912071c3eb06d241fc0e640ab81c6122c05540e3810202ac145877b052a0ee40f540cd8a1e1f0c25c87fc8157020401b800d01560334071861114fa21a43b188b511160e2c109838323d5084e2b68611027e053c3b48593236e10ac25382890c462aa42ad8481060a0ed4109858f0eda2c4c20b40e3827e053c3b4829501c62884126946527d228448ce8aba819b02ac01b8081001a21a4066827e865b15ac2f583b1055d09fe3b1851725a2174c45a888b06c20e2a066c77b052a0ee43b4800d0c2229cc16d82d700ea0cf459c40ab81020334145813f01c602aa0f0c03328c902ae14a8611015505d62b7827e819b0a2c0408611019905a603a838e81c717ac0ba40cd8ef60a541dc80cd015503766358c4518ca0d3461a40ab8ef61da42b68a470de619943ae83b5100a46740f040a38ada00e2040c0810b660204051861f0ed240ba051c0810146052c30f827104d200444bd92ff212e41d43b4832f03b6254421540a38102028c0a590750c3e4b44425856d0d8e425c8db80c50156194c181829d05161bbc1c48b8b0666281c7b6896901c502ae83a856d018a052c36392d10c3e1da414a839905aa44fc3c683e903060cb40ed40818156020430f87690a421e32055c00d0d9602040a58225082a01241cb839126ee15b44d04081806e0374040814b04ae003465a8763109629cc2e0848f0faa1dec05f837e810303740a587db015628043b4856d0b2205a41c780810515037601b800d0ec61b3436580dc8707174c1b0c69f070503760a590750c3e00dc425856d212e46dc1e1836101b90f0e34f868d1b290d860cd814b25a241d42b680c51096123c2e9800d006e1d8c1ed83610e860f0c1d3867519ca3354401889481bb182c01c8a0701be03721edc14b25a241d42b680c5001a32d42e9861f0ec6066c1b094f10a12221432f868d070735341c193b4853b0a7416d4361988a319461a8625090909fe3ad87570ea60a548078b3b0bb2505a055c14b00ea12840554215851a506439c83610995068669583db19f102060a5884b09421f6c500816901020a3483a86930ada4b4430f82150ea2068413f907f04aa0fa4985944e82d305a421e427f82961f6c42584a1140215b49688ad7124e02041468a2304aa0b5413f829d830a0fa20d0c29d19024a6438481a1155221da10ac14b109612842b692d10fb641d430f8769042a1d74337828d07d60fbc181818516191b360a5907525a2174c65a8c0518064e145f946cb8296149442545e3852a2b622eec5e30bb9033e09385ef0466180c8f580cf15e517064fa85c08d7f060c1f4829101c11ab63bd829516711aa60b583f1801a0fc2287c3b70a1d16462c881a88d3b1da414041eb8ed215b42e281eb14221a8c3fe41eb8ed215b42e281eb076a0e3a18ec7ab233a) (ReplayFast.packedGroup 6 0x14435b8b5104622e02196cb51170203445db4313876a069c95042d3a9e2234211dc3b5254e4e5411d82d2860b236488b41358c2a069c20e8135215d0bbe6bd9117086a514a176d43d17010b4e94788ad003a158441942c397220d345c042b996a20fd45f5422187ea334206bcab904422e7406b8ba5056f04dc406428987da2e72126d4bd161108fe5fd813715a108e61da877b0cca2a8a0e4c6810ef630f40e488f684632edc17383a7085e1d8c9b789c10b010886218842315722c945c041f3a33a50720e8d30508be420a0bbc5d502ed069621481fa82ef07ac22d931482c318943ba8985225643ea0adc763047105562b586a3117505263b1849904710516223817707d104362108423188903ce37580f30962095c19c8333011a0b840e287e1238503ce410882521fe1f9c8e181c505c202348b140e387261da43bd86fb09ca2db4126804d0595037630f81550a164842031c22108dd012e37482311902069402540518042003401b80e300a2018c31e82330c0605d2031c06300a2003401b814880c70144071800d006e018c31e87f902e9018e02880e3001a00dc65a92b300c61bbc1c487350ba21cbc2ab85e316761c2c8734063806e003406e805181c601449d88062818300342f685f502b5018e071805100c60a2a03ec295152a05c42f682c10585018e14a8a9504660d6451b8ca501c1014603e80e300c6014406083890dde0ed439a872f0aae1a0c92e82b680a3018c03e83b501c60144006803701e605c42f692a703a21a0a079c2ed09321d8c34f8d871ad20582060c28b00c701f407182950f42336422480f300c61bbc1c48ac90e69018e03e83b501e607cc3d08449086a1dec14a83b9047e038c3178051001a00dc3b182b90182043423f88d300c62314437814520a631920a2c763118a21bc378861906263d5c09b8145091e0a2429184eb0d8905162c585630b85030601b80510f4210d415c800d05a600dc02882a309460ed43bd8295077207cc66c87631162224c060814504ae0f3416d807502fa28846f989a481831994060919d27d1018e113814700c50ae63b18d751aba1dd49cf86f50dee202c6b940f381c618bc028800d006e0bbc1ba821f05460ae407982d398ca31442eb8f0e81e71d8c45888c502d2224c411886f105e4d1c1e680f285731d8c62d8bfb1ae622c4131901c81e7162c4d6856520b901f603e82b907121bbc07180f300a200dc176872f0dea246c34f8d291b0e33d421c87751bc6414a15cc28b01e701f4071829501e61bbc1c48375043e1cbc5b686870e161cdc03b80e102da1ffc56c40f381c618bc028800d006e2f4c4f686af18f20ae46c5407d860a038c028800d006e03cc03e803700a2038c18280f305da246c34f8d8719ea0ae63ba85d7074e121a079c00d0c5e087c15180f318b631942eb8c5881e70a8407987630572345c67283a708721a1215cc5650bae21845488d4f19aa0ae4682421f852a21ec511816d043e0fa410285ba857310e416940f39a1e2fec66f80f31ae610e41d386610572470c37a847914ea34e2182c28b05df00dc02880e30c5e1abc17742d3874e0b4a177cbd3001a1d8c1448d8b17fa05862eb823881c7038c0b08305006e0cb417781f105150bbe00682ee865f260c61a843116090cb6182800d006e05d46fa828a860b003401b87f905df05d437d800d13da108c684417582ea2f1c2128c3482eb10bc2118bda82c300dc0718051001a05d40b0850f060a0cb437d82ee865b143c17683058726003437d84e516da01d413e4161806e01440ba80e302c20bb437d800d05df1a7c1774161872600343bd86fb052a0584272417585161abc0ba42e3844a051a0f0c4a30ab20a8c1098f4325ba53e43224175806e01440718175058205c414a8a950586174c0f08bd285bb0a541128147132d0a762b28ae883c3003463c828902d105d60288037001a1d8c5f88bd3118a21bc829849902d23192040c559094617c404040e3806e00340ba81e101c60a640a440e3806e003402881e102ea038c65a83890be22fc417181498d3e05220f0c69f03c103261c480c883c30b7424c803702ea0a7414c800d1b2a078463a42ef8ec636546b484990bc208e214cc171052a265c3d98cd92226542c03a85c9053216a216ec03700a205d414e817105ba0bb4138c389052a265c13882d685bb0b74176c69f1ae10b7614a837519b2178ca858c091ae6337c92680f3074a1bd45d7429d85ba126414e42e3854a19dc3bd829516da0ee403a80770d5a2884385869501c245940b68abf1f5a3f4c7a283e9067e472c9ec8f6485bb014414e800d006e2fc43b18169116a31ac3f98c64853b014401b8d0f006e35946ae8bf10ec607aa071c49901c501fe029807e852315942c2880c82eb05d402880370d5e0a2210bc881042d0a2624c8d74847b46748e8852a842f0b5c16d807514422ce458d869501b611ec31441fb8bb607ae3ba86251afa26120bac00d006e05d406ec6af01b905d6357817483c317840b44175806e36640288d750bc2003463c81698ec64b741e68238829334a42148c7481c7343c2148c5a81bb34b42148c7881030a8c5f882131fe9014602885ef010217d4067408180a2020434e80510102185c3b4945d0ada014404080dd052217bc30b800d29724be429280e305a2061c0fd86550c5a))) (q (ReplayFast.packedGroup 6 0x38e00c8d85181a10bc3b380cd09163522026c019009a31ca04bc0970032368a026c019009a2ec2066c5db2709013600c804d0ba6176c03692d11b0a18440668a7c809b0064606842f012e368c3b380e31ada01340aa8d850532367407b8da1028a4dc41da8f0c81ef006414c883b0ae603dc1da92a7086a104c6a4885721f63c8459f40f780320a6441d895701ee3fcc96041558032303421787670269013600c8d6d181a10bc04b8da30ece0e4c09a8d8502aa13945b68295009a265a0aacdf50032303421787671b3a051407b8aab05821a2407041458166368433186fd274504d63f988b481c70064606842f0ece1da430880e30262006469281eb1b09038e04b80191b4604d430880e314f904d600c81611b09025e35e80968263055453e4097806e025c00c8d92812f00dc04b8019176104868398d0a817b2cfc83a8d6c812f00dc04b80190a9a335c6928c0d0d4a37b46ce86f50dee1dec14a89d91b41025e00c8097006e31ca04bc0970b3e335c22c8019296a1fe414a8b4b028a05c458c91130bee403c1d28435003201b42a687190d7222d48458c0d19e60ffc6b6888b0c464dbc4148da10f964a640f040978032335c2a680bd0bb6025c3fc8b4b2701025e05e85db0a9a025c2179380817b1ae46c24097980e189431f9307235101062eb856515d21dd41b58d451a0622d445887850522203424d849110fa20444268131079a229418f8241002a1e643e687b5012e01044ad80bd08ce37b485c878f098e16b208fc697216901ee3b2876718ad014650385288033008400c807b00a204e40db848880a300640b6805120f6299409e814d00660ad2065c763023d01460b6877b00f600641d68051019621541fe907b07e2144456c83eb049205ec0bf8121159224ba090c77b0bb1047e15183d702b21984417411381ae2edc67f8b9c816f12641eb407b80321dac03d80b720f604e413a826d0226047c5328171257a05ac24484b9142244cc95f4113803202dc09c826d04ea41ec089813d0569044e00c907b025a01ec028803702a204d435081131a5236540e88d7081af2e442168ab8816f00643548019211e035c03d876b00a200dc0b6877b0196095c1428855039202dc962867f07e21444096814d09962ce4828813502fa17ec19e8e94816f00dc13380510ec604840b494f10f0a02dc4688815267e0b1c0d08ba8839328d400c41a185862e920b6c0510d0104863bd803704ce0144a7888d1063a04820b4cbeb15a230146018bfb24a62f6a09acba917222e740e88ba4824306842b88d2a819704e400c40b799d6077c66881eb19c901ee0038019804200dc00c80511659006603d80510196006401b83fd0d024cb48928121016e118415181350ba617b40b481f107920f2c18b853a826b1bbc30d82270cb62b542ab816d01c226fca5b4121806e014400c83fd265a449430d8277196a098409084610546128c2fc8e250c750486028801907fa089c33d85bb0dda154443d8a75170e07c43118d770dea1dd429d91450cc2091c9ee40b78dde4cb411380af0aa2051c090802480f701ec01b80510196102c95980190ec60ff405b9125026e04d423088c510de14042b2891b170d04d625e85d30bda20345c340b780a20ff437792fb003101ee06b803700a2032c15c826108164acc3b1807b224a04dc3c288c5104e21bc24c89ac80f700dc0288681003209dc95986170bde01ec2a98461016e07c4049853b1de2198426e83d680f717bc03d40cb8032032c028823324ca0ff2065c019046601440658a6713fe0ff2065c01900a200dc06b83790195035e02883fc81970984119860303e2035c09a86610392032c1518675111e225c87f8815104e0d2a0e4c89d1146208c40a834c826b20bc67c8b451b12136c6b940d78466180c3b7832a8033014401b8b2d00a200dc3b1801901ae237c0e483b503e60ff435b8b91085207ec189853b117e226409a41fb80a200dc5c8842902e20ed495d8435272a1d8c05d94f10dce2314468888d10de07ec5da928f26fa4d64336929e83e71adc028801901ae237c5c381c905de014401b8b9108521d8c45f41f18d021dec61e81f30f55072602880d711be006401b87632796072483a86b7173a2e04a7d88c5112621bc1f641c98d6e035c0288b8700a2035c46f86250eea00dc9e5876305da2e4206bc019044a180c0e4401980a200dc3b180d711be4acc2058019076a07c40b883fd257610d435b8b910442083c11d86ef0a761e14462879118d22234437836505c20bcc47886f50f020fb445d8b9c8443014446f8763006e2314437888d04c21a040fd853b268e431c2478497173a27bc23041fb8fd60a220f8c0d7006e4acc35b805111be2e1c01b876303f62e4200cc6b700a207c41fe803701ae08c429d840b11be4acc3b18785102a209c41e82210dde2e445c0820f074e10e48048a3305c20d9454083330d02007400c422188160ae419680d1044108c602883fd006e035c9598681187a0b8435b87631722474c5c041f1806e014406b92b311be2e1ca7888d10d6e0b0a06bc0510392035c0f883fc81af01440e48037049a035c5de877b0d01035e21f840d161600dc028826126360b843b1951b0472035c3c286b1058e205418c8c12839301441fe86fb00a20ff40e48230869b20f41a5c6b7065b0cb455c4231806e) (q (ReplayFast.packedGroup 6 0x123c65f865f01460f5a035c4bb198a279c03540f38976331437489e72896309c0358bd501ee03cc65b85b718fe108c1d384f5097633143d58cc1197e197c3b980a314a64eec1eb88850ac6123c2bf894481e713d425d8cc50f56330437492cf0aea1f5c0798cb102ca512c5ea848f158e033c6138ca918fe159465f80970cbe256444740f7a42a32a2079c4f50aea29b2071c74309da0f82067c6150dd213d42d7953117061d343ab8647014903262b285d71a8903060d39389017b1d3c20e40b38ece10c445840af8cc20f5a054c00d0d6e2de2051c26304be309c0068b78812f098c8fc409584c60e9c21182e7268e223c44b90ff102a2b14203406d91aa1692025c00d1f8a074c1af925a8083074c1aa925a80734d7420c40198042006401c83ad0ed6010483c816b14ca0fc2020c01905ca00e200cc0390032025c09e814d14421dec02080331639010601c876b00321dec04b83ad027a053450440198072423c01c8041012a012c00c907b025a2f740514019806e006401c800d0096025c09680a9012a0104051806d07be2cfc6928367015e095c1d0892d1a9102be09c8038815300dc5d840a3803200dc6c28d251ada07446c94097a0f600e204ac03900f70034a8d406d97c62d341fd8c0c809728d401c4041800e00e601c80190082025c429404181520ff401cc041123600e2020c03700da06c40258039008200646c98cd718e6333469280bd085203242f08d490a8e1c4484584eb16f901b600c8d93167e0254692820f18e6335c9598039015e352405980a300da0a8c03d40b3803235242a380b2815f00640258041007209c46ce8d931a4a193c036806b0c264f946d0862310850256020804b071200e400c92651ede37d41048435088a111c1978cf318e62cfc28780f71ada04dc05780f307660e32025c03900960254317828a812b012c31e8040809700dc025407b906223f2025c039009601ec00c8c731a4a10a40b8881d1b2635242a58cd700820c242ac80c1017a15f42f0849509463d0c96e93d3012a4212060c01918e634942148d4919ae083c0598857014502ce9498623118101ee0258019007202cc0208171103a19642f1807a8167006402580390a1e114466b881d1b2601b42a680b28157274428c8b0e809700e42cf82a5003211640258da31b2631cc6a4854b0156030459f8171044a0ffc2ac82a3094620a47a18f7d0f9618da060cd6d1b2610c442b40ab81ee00e2025c041070a00e405589c90a1e0b0420680af27860b8c9e782dd256215cc02540af8ec20384053932f17ca0c1c78989628157143c2284039806e00e2054c6fb008100e601c801918e602ac6928429008202a46c28bed014604c42b280af1a8a3522057c38910f502ae020863d015300e400c8c730082361466b80191b2602a40d28d24815349947b78775041210d403ec6250bb63f1a02ec10d279630d201cc04100ba18f403e8039003202ac0518565026200dc6a48c731a4a10a46a2407d80ba010401c863d0bde02a400c80ab051600dc3ba8cd701824acc4da90fa80bb017401c807c814704846b6407d806e020202ec0390082006402e807d1b22360c6a3881d1b46176c2a3838527861dc44b98435285501f6020805d003216cc03e405d80320174071407d8156033c03e405d80820e144e4828b0ef60a543fc83b9035e028a01cc05d008200e4113931902761bc430c80af047a051c145877b052a288434a405d8032010401c863d01560174098803718e62cfc95982b71ad904c62ef826e80bb010401c85ef152609a414683b70046017431e86190ca60b6c10a94b903d205f43a883e904aa0bcc1814039808200e43788621015e08f4145877b052a1a541dc8667042d00e600c803901c701f4055881d019f0a2c2a685db08ae1ae406040b3967e23ec69240ab8db2361203ecb211b2500e60208385139201f4055828b0ff21dec14a83b9035e184c01c874d201e1ce421b844521cd02ae1c289c905161dec14a83b904e62f94117807707cd01f6145877b052a1fe41dc85c480f71a946ce4041806e0102026c10303210106020804d00fa0de403d877b009a010403e801918e630345d8825d0466180c67983fd063a368405980ab21e64a6c1b2843514d502ae00c82330c0633cc1d38d85019e2cfc6b685d70b0d01f600c885280f70104340405588be24aa020c04d1236006403e8ba1009a0154055807b18e600646c28d6d0aca175c02080e31b3a087c1518d0281c7089c6b685d70aca22fc6819067054628fc8444041803236146068da3003234945438a8b0081030600c80e2815701345138055803201546398d85167e02ac6b685d7053902ae00c807d167e36146068cd71a4a01345d086170bde1a746a4877501261e143f480ab038a04b496840ab8412117c7f9865480ab006403e8ba100aa01ec6928c7315162a1c6068d851b4601046b6405580fa013430b85ef05162a0c0b18055029e02aa03ec04d026a04c403e80c0828b21d43c94135809a00646398d85026235b42eb856515d208b459f4131a65a033a071c4350f42255a04bc1cb07f60fe461f404d806e00646c9801918e6025c02683f5003230345d98d2501c6103467980f71ada04c459f822514ce27fa098cc0d085e1d9c09b88f881ef1da4308813081c70064606842f0ece361407181351ad9) (ReplayFast.packedGroup 6 0x4a62f381de81eb04a407a40618252018214cc1291d2d0a5609487be852304a43e741678252059a00ac12900290a36094884e820319940804289987a1a02063c2330b7e17bc0638126850f09cc00c8b78850b54f40d0426d850a22bc1368a0e850b09d49af4273854a09cc59380a884e70fe413941c5838a470a139c0190d6e32fa138d047148105ae00c816b16dd067e0e5849902e1037e1c980f680ff037c221819f00fe07540eb88eb1f02106a137cb470dee2d12134c7650f09094651492e125861e9c667416588524aba094c01902ca1acc4ea40c585ee1bac950925d0bfa10d44eb86e0805318541d6876b034e4b34094802905e615ec12888890a0e0312130ca890f5d071641e830482cb00644f2404b875e012a0a7cdf71bde1c7c6fe40d98dda4462044c089011603649d040fba0ea145c0a880ab19ae028413081e7039622d44338547092e1414275851702a241d405580a104c2079c0e586b30d3e03dc3bc854719ae23144118131027e053c09680fb0ad61da44ed8611156e2e0c85787af178228845168623038a0e940b294210661098628b85e915da488a12fcb1f1a0a083c6a0425d81ee1a7c0e5cb57039631ca07dd075245a17ac07d9075245a0acc12e84ad08f617ac825425d8bd647aa07dc0fb055d09568a4833881574acc35980aa84a70e240984251806a27c4a99424d9af22d6a124cb911572083c5d4424781320d12122c243106d09062eb880c842f286c093821728c2109a11fc00d044108ee5e786b317a908e600c8cbe8463176c9c0416b803205ac658422d80322dda091c019114100a60148122844300644d4421f80322c8a0e5c0192509047608e81ca842f286c1e74215a31e0f8a0fdc78b15a507ce00c8c9881c710e407141f1880a0ff20f3c0191839078653d8c6a838f00645b841af86fa06ba0e2c5ff038d068e00c8cc482db07a41e080a882af055c59941118962006463f40a381462f5205ec30b01265582053c16d184d028600c884680ff110c238401b8036029c376807f0c26068c0d380cf038901fe05386130dda4a8c00d80bd09ea028405b8acf13ea01fa05ec0a70c261bb400d80bd022218040e2c78d0e9e413a088c01b014e184c37692a3159e485c03fc6ed00fe3c4c29140bd8c261bb4951813303cd01fe3768f1300fe14aa053c6130dda044405081c50222252430980a7017a155406f81ab03e619c430440bd814e1a5c08880a103c2184c37692a3034a110409840a78dda184c294801b0222028405e80a6834b1e343a7841681431bb430984f5055a0efc14386e1034a06ac38482110d2e02820f0c1e100361bb408880bd14da184c50181f1072a0e044658697035607cc30490af20fd07c600d86ed022202f430981e114da280c397873503e207cc4c0869683e706ac5e68b7483e3155430989b306c618240d58696817b069c05e8eea8147028c65f41e7a4f618120f0c1110c261bb40e2d2a30266180405e878c8223184c376811109ea0714300878d0ed604ca0e2c6ed0036044427a81c504a6415c27880890c2607840f88a750aa24b8c316887b230e25a40f38a2301fa42d48e893e9057e0a7c5bc41f18036044427a86130dda13c40f081c503e21cd4a6a825304a200743098f9313a618cc07e84a5095242d20f8c01b022213d430986ed09e207840e282f904a202247c9869683c349ec1b841c586022eec7b841118dda184c3c686ed0c261d345ba811128e215544e989690e5d04463a6861316ea04442aa89d312d227aa08fc76b026104463a688890036184c37680a7a2ce232a00dc6ed0c26006c5c187df0f1a0f1c04c811106720ccc05382f112d21a5c398411180361bb4309878d0fbe0f1c5c181f102220bc419281c4822302643a783c70dda0cd420b80a713661cba00dc1f10dda184c300801b0f1a1d3c04c8f93083210744e780a70aaa044200dc1f109e2180404586130dda00bc00d83bd106a3e4c20e89cf137e0bc40538339023e006c0f041f18c2611340f886130c0a1d348f141f18ac21f7c09941118dda0cd419c90b505e624a2054c019197e00646138019015103fe41c880a81eb1dd431285650baa1d944c2880d270222d48a890fb03c603d443e8535069e04442d540f183ae0ba407f80f083d70bc4220841a83d3006429c41e189863c4a0efc019193d06de30a81b681e3147c07892d883a3006c1de92a10161072e1e994c083930c5407241c58d2e51c20dbc1a70925068e2db80ba82833b7c348412382520ebc0d18f07024605020d7c2f1066906960d682fe8343006466041918032267a0bcc767100105de1d781d280830ebc0204171803223720b6caf7026e32a2036c06d0d5505ae1fc8c1a82d300641a98cb082cb311495991a715cd058e392803318f9056600c8cbc82ab4e3c00c8b53040a28da0a6ccc50d6632f20a3c23f178d04f6a8c813d176609845e3413d97622ecc606413b849a52f457341358eca05da098c0191599048600c817880df01bc69c410d972210e45c040f780320fda079c1d9016f091413e800d294d01ae4f384f5097633143d58cc101e62bdc0358bd5086603dc65f865f014602dc1eb8ca9091e15b41ee40f781ee32a465f80b781e62bdc0358bd5086612ec66284f50f56330432f80a3016d03de0798af700d62f5421984bb198a13d43d58cc1061e)))) (q (q (ReplayFast.packedGroup 6 0x1e1c3b58115004200f400f83570572004c012903b23a2002c6de8105116e1ca4a1a823d05b60ca4567400b85720094021800b070a007c39482dc808740a4012811523a212fc8ce84af002600f43c487690f0e148c021955b1c5219cc15180510d91010e08a801f004a040c81491d1002600843c4876909c6136472d8e311c4a17c40c5818d030a195c6f98e0513660aa472740258026041c15c40138572007c01e8025004204543b4876b123e0b441668dbf01ee36cc26684d10946463c6e18dc509f6147400980db0ca236ac0ee86351b62010c3f68ea1036206d46d640518032009408a87490132040415f8bd4803f007c340801f0ed2018c9bc82d100a203dc00c86bb06f5018e00f8115097e007c012828b013602640d086b3180d007e01e81150e961d243c3876b0d2206ec8ce86dd00a2007c1fe82bf013209dc09e8db2803f040c03c801f021d01463c3874b022a467436e803d0f121da416882cd1b9236cc15f8051047a128c1518dbc80a30afc01e8115233a370448a93fb1b7a36dc33986c31b4100f60318789022a1e1c038823d122a467401e889100a20084516874f064623bc81d80310e9a201201ec063022a1e1c8ce878900e208f448a852320760234028876b159e00f2038c769094601c4058943b09ce02d60828e5881631da42748051022a018c8ce80250ed602641c984bf0f5602c415f8cb517f6259c601405180c604543a5874900a2042c81d84bf006602d42ae87290d22006489440b580c604548ce876923a213a407e85f10fae0ff2028c11500c646743c4878700a205cc11e405180a200941fe809915210146028809907f901463b484fb09461dac13b8051011a0b044a040b1804a2a42031c273009a1da425184fb004a139c26a8e610a3a03946ed404d80e203da012c1150e961d243b4876b06120094567827720523c4c1668b1b098203da012c309022a00940268063016a037c8ce91d1007a36f408a874b0e921d3c3b4874d09ba37142f88649154100f608a80df2076007c25f91d1054a00f42708769022a13a407e85f10ca219240858dd91c2e3974058929503ca06c40698459103d03f62708e5a807b00fc01e8e2481bf02d406f916901ef03dca398dbe81ef131c26a8dbc81bf376c26a8daa816b1d2c3a482d100161a54145876b07261ca404d80f680170b440858021022a1d2c3a487872076467425f80330d220d5c394800b01b64ebc8f3858925dd018e0268025061204543c4878700c603f405a82d1009206e471a874b0e921dac73086950cfa037c14540b581fa00940318309016a370c0a4c4d51cc103f6012804d00c60c240a48911016b03f408a87890f0e467448a8523290e02d20a4c1150f121e1c0248149037346740b9c9150a45052616881078e961d243b5869505160e4c12e4063822a1e243b487871bba13646ec84a3047a14a46ed847d099e12a40278daa809b0094184804d00a31dac1fe805105120afc09e8dd31c520aac572404d861204543a587490ed6013434083fd05121ca415f81bb0d2204f48e8890b02910136340810b06a20e7439481150e961d240dd8691233a092c9a84025861202340268351004a018c0858215073a1ca40dd868080c70c24026802500a304543a5874907fa1a045528bbb20ae0d22012c04d011a0c2408a87890ed21e1c0dc802500a208f42518063020a0adc6de410589c202f626c8dc280c71da43c481150f0e0234184804d03720094028823d0946467417c83090f121da43b58e591cae138c27f8e5b02e6062c0828b1f017a37ca028c7890ed21e1c73084d909ce39540288dbe804b04543a587490ed208540318e5509c213746df8e6305a217c434a828b004a041a10ac351004204543c48787047a40ec8ce88b7097e00cca1a87ab060106e626a808d0f121da43c384c7099a06e472c8dc300a3128c8c786bb009e01420dcc4d1098e12bc04681150f121d2c3a487690ed6018c6de8e251cb60b442f8818b0ca21a547188df303b6385c33e81b921d1018e085835100421d2c3b4878709461aec28692ef06021b74009800b01b61624031404d811a04543c4874b0e921da43c382ed0946463c11e82ef09aa1aec17d804d05a2013c34a8215140e0a2c15f852903421ca404d42fb9b6e0c446d942ed811a04543c4878705da0bec11e84c705dd0bee3b482f9820a0a8a177ce27062238fa176ce25062238f2163c13d1c550b0e7ad8e52823f1dac0f3876b0c4a05a208ac11f05720e4c08a86b30d91045608f82b9072608e4aa7811f05720e141c982c3058e1dac24c811521de1abc2f0885917fa10bc0ad42b984e61dac5938bb116d22e6400c82b90e9612641fe82fb01322edc5a8813d0cc210bc1eb42c3803255e408f41499b661384712411f823e0b7404c8381072a0084070859f0ed21d7c3b581cb02e20b0c3e38cb503ce07cc24c92dd0292017c1e68543188a13f442d42e583960b8e35781e881a7034c5fc874b0e92042c0099263073d0b763b581e90ed61abc0e542c78f1217b44d342b985720a2a161c76b0f050ae615c83930d010b06593813c85731dac12e42b789ce396202cc05922c90ad61dd859883b3076413e41298bca04a2159c619061901ae0358cc2855f0a7c2ea8d1680df1774037415582aa433a0b3c1ef02cd0ab600c8cac853f05c400682731709) (q (ReplayFast.packedGroup 6 0x11b4239957913664622007c001006201dc00c876b003e1acc0e59579001d007e000803100ee007c042800f004a00ac72d9169122a39a42668e62801f002c007846c80571da43b580250396396c35784a303d21474123401f80163924000803100ea1d2c3a487690f0e1dac6ef80e900560ce41678e3700ca0cfc00f80250396396c34f91650d2a068200fc00b0f0e0a5c1848e49000200c403b827308b211b400f847306de26cc0c08043102d00ae0058e49003200ac715831517a900ae3b4876b159e09f4254802b1cb61364012801f1cd100c6139800100161da43c3876b055655b4593833924ea0b1a001c0010ed25562000c00309d2000c01b87690ed6026c0188daf000215440388dad00c607ca000c0311b5e000c00080370ed2128c6de84c5054636fc8e289dd0f560afa018c09b02ba000c2e98197003200043b4864d192d000e0018dc5006203dc0018dc500021da48c7803b1b5e080c2da81208077000c3b487870f12128c1868dc5006236fc033800b1b72000401b87190e6a1cbc286851d0aaa37046d589b30a6e03a46dd81ed0531000e0058769000613840188e491cb6128c48a847b09f6377c78982c9039238aa018c001006e002c00986490689004e3b485b10be1000e3b4800309460132001c04d09f6002c3b4876b09aa391404d851d1bb6000c0728309062a14f471340038016391415282bb00a2389a000c003013600dc00587870032254c000801f0e5d00063b5876902e200dc018800300260004251803b030605ec01fce5b1be6175c2c1403b8016390c72e87890ed21dac70b81e508ca00ec6f9817f0caa07cc72d403b8ed6072c13987690076207c0d880b4800300dc04d80310006004c00587890e9a0004721850d0c0900063b4876b013600dc2a881f30aaa00c4001801304e600fc000811902fe396c7368e1d0a3a06d40f284651bbe06c48824001813600c400182730ed600dc00985550aa21da40f9803f0032254c0cc85f10b7205bc34b80590076000428e8df280b30cec38c82c509aa386201fc0ef09f6060c0fa817b1cb637e411b851d0076524c0d892031bbd004e012803f0032254c139871900161164239822f0306004c030833b2315004e00584df1c91000e018809b006e1c6400587490e9a004c2cf85cb29020164001803f04e65544012845908da11cc117821d01320624070833b06be01847018e2f1bde38ec0f792d30fa24832030c0ef00e5000e04d80310e921d3400985cb290201642cf800b017a390c0778273003238140f789e91c62023472f83430a82059c0018060817b004ca40800b0ed211ec78982df01632c9c143405980161da4725827300b213ec2708e5d122a11ec7898de1039238b202cc00b0ed2128c25980b11cb9004e018809b006e004c02c8e6d017a39943b485f1099215442518e5c817b1da48e884bf0be2467472e87ab0aa20afc1514059802600c42698e6523a2137c72e40138062016400980bd09a6381a05ed1d109be3812009c0590062026c01b87691c16004c2f884c90aa2128c70240598062026c01b800b0f0e07bc02c85a30b4e00640098e491cc627a471b81630e5d004e3b485f100161e243b4874d0aa2427c25180131caa4674302405980b2002c3c487690ed61d3400c816902d655e4344846d08e617c430381950b12487a02cc00b213e1dac0b440318f121d243b4876b0e9a371c0188daf00b237142e585a317e21954119816880b3026c02c803700161da42f885510ca2128c6de80b188e6004a02cc0311b8e026ca4085ed0b3e36bc0f787690ed6554402c8db1031243546d684fb25a61f343e987b7216e02c46de819f021209cc005846d043a02640708db706be45ec6da40b1801636e43b4891508f63c4c6d5897d1b6501660058db90ed21dac104846508e6063c14f81cb093201646de40319b8e026c3c4876b01623714018859f0b0636b4031817b1b62195431c81e68063026c05880191b8e1e240188dad23c2018c472811e806302c46e28019025a160c15885a1006240ec6df40b1801605fc0c18473016102d6359893481631dac0e5876902e2002c4c98dad0f121acc24c89351b7a558c0ed409b806e002c1a240718ed2160c2cf8bf080c7002c0bd8472808739a47058e6d0a6607bc146403787fa00dc00582d50ed2010c0388dbd00c6370c789847b099a36fa038c063017a010e03184e7016a018c27381490ed200dc1fe800b08f63c4c16a4037806e546c005804305bd016e02d836b03d1016e3b580711a49010e00c8243006e002c3a5874f0f0e401c78c84770a8a305c36f82bf00860b0a01bc063001600dc6dc84e71c8d00de031803700b61c743908e6b0d16052202dc03700c60b243b4810509aa139c7308e5922ca1a2c251891500b639ac27d8ddd013638a201bc0630ed2370c3908037054a04142668dbd1b7e128c48a91650d1613ec6d5805b1b9236cc04dc343117900de0318dc30e42002c3c487870ed608b415e8db304861f24122827700b614b46d58a811b7a3f142818037138d026608489e2811b1a2c5e8872480f31da4094954480e3098c62240638ed600f4172405180b6002c3b487870ed609dc2c692370956147412a40438e961e1c80386df0a4d00f6005909f17e900963b4876b033d007e00584ee80271da43b581cb02e21274050400b8f12) (ReplayFast.packedGroup 6 0x1bbc03b41918032037a0c6c45903ce335c321893908b202ac07d8191010a176c0c641918c4624ea0c6c8b51116421c9da8180806f23443ca4009806e002201dc0370075062e01b8238803f00dc00f406b806e01aa0c4c037055d029e01b80a6830f00dc1374185806e068a0c1c0370491060601b825e814700dc0514111806e04420abc03702ad05b601b816c815300dc0544147806e051a0bfc0370341043601b810c82fb00dc939405d806e01720bdc037279505d601b8174810300dc0404113806e044a065c037019504ee01b813a81af00dc06b4173806e30c2095c037025502e601b80b882df00dc133416b806e084a0b3c0370545058e01b81b282bb00dc2934159806e24d20aac0371969053e01b92b4829700dc4de4149806e26da09ec037143d04a601b8400824300dc6ae411f806e32c208cc03719a1045601b8c9a821f00dc628410b806e34f2084c0371a09041e01b8d50820b00dc6a04103806e2ae2080c037163d03f601b8ad081ef00dc61340f3806e32a2078c037129903be01b8bfa81d300dc60240e5806e2faa070c0371b31037e01b8cb681b700dc63f40d9806e337a069c0371609033e01b8b92819300dc60140bf806e2e9205ec037178d02d601b8b50814b00dc5b4409b806e2e4204cc037166501a601b8af680cb00dc5944063806e00646614061806e330c37b8cc480bf2c1c24c8263135901261da8042802f03cc00b4037803200da008c61d293e0042004c227001201249328afb07f901261e0800904720184171403b80322f52004c009078208e402485d30bde17b410d806300762bbc02f403b847209cc01d86af0459017e0b881690192033c050403b80ca00ea024c3c10bea2bbc034822724660664024805f035101a62fa814b02e215240b485d70192086c2db80a080130f0400c8009265a05c40ba82391eb601a404d85ed0131026e1e0801305c502660b485650ba62184050406980320024227932d044e186c32d865500ee0064004862b02e205a42eb8499167a3f8a004c22700124a6c30d820503fa00fc07893e2805318540d392cd0daa01a4178802904562efc341408d8ece4dca027c01d009d021611f816880030004922407980022b8a03bc001135501d6000894a80e7000484c407180023e2a032c0011261018e000896080c30004a4a405f8002107a02dc0010c8101660008a1c80a30004974404f80024752026c0010f19010e000875c807f000447340378d6600da01ec00113620b2a01bc03716ae00340c8403b999a186c11a81550aba3ce201bc6b3164e1ae435382bf02b2123465c402580022a9a00fc6f50df20a12009c0010501003e24e8b630a01002e33682fd017d000e24e83d68003003c000800b0ed21e1c00187310026007c027916503760a2a009c0030026174c000800b0f12135c0128473225a061c0388df6803f003c005878700061cc43b58e591cbe390c01f871f213e07a2001c0130ed21dac00f8003007600940b885e5006d00ee007800b0f0e1cbc01e401f8026174c000800b0e921da43a6801f00860094239909f2acd007e000800f00161d2c3a4878700760b3c348801e8077004c005804d00761344722404d8026134471340438026134472a403f8026000400587690ed601c40f993a91be500ee00c8013001e000400587690f0e1dac02784a30952081ca4b833900f2427c06c82bf00b62f52009c00f00161e1c397801300020614007800100161d2c3a48e6f007e3922009c00f0002002c3a58749002639bc724803b007f0a2c38e868f0d22000c1678e5b1c5619cc0ac403b801e002c0fc40138026003c0dd800b0f0e007e397828a8027007c00993230b62192c324903b005a003c3a484630162000403b829315b6038200fc00f00161e1c397801f00021dac01d818d1cde392438e803d03d100ee007800b0f0e1cbc3b5847305c900c6139802b964e2de200fc00f0002002c3c3876b0e6200ac00f859f031a062c239805f029e07a2015c02b0e921d2c3a7874d0b96398c8ce8aa08057003c2579481037600ac7378e0b1cda169c33c82ac805712bca40801f80021e243b489f70be1003e005876b001e427c0e586b300021dac005800f213e04c403b80750ed205c401280190f121d243a68031003e089c01d818b02fa19544d9802b22ca17340b485d7063500ee007801f044e002c84f80250f1248cc01d8657040e00aa01dc0010076003c00f82270f120754919876b0ed2002c84f8171006204c403b81cb004a00643a587870c9226cc0ff802b12d2128c16c81a50b7a029463f8bd51986309c04a8c908077003c00f82270f12075400c8655032618ac992401f801e1dac3b4800b213e05c4000813100ea00643a4874d0076463c8b281b5003e06340c085cd02d2175c0538df8803f1da43b58019014e1da43b5800b001e427c01d918f036a00646f7801f1bd100ee007876b0ed2002c84f8171004a00de0158001031a061c01f40318ed21e1c15993870a5e0baa007c7890e9a52443b4800f0be200040c2803129021dac005818d08e6072c359813100ee00644d980371c82384c22f8c90806f0064648845d08ca3852015c019001600aa018c76b00160004007818d08e6072c35980250032000c015ce431c2e007e2328c90801f0064000800b0e921da43b5874d006201dc0078bf103e6))) (q (q (ReplayFast.packedGroup 6 0x1d6437180570836017c008807b813e13dc4f8405f85ee1d6448283bb075e0a0c4b785cf00be0e1c4fa827a80bf06ac07f405780561bac4af8469039900463758011018100ae17b86eb0aee497447780d515620d8c5ad896f0dc20046279801080270064031816d0dee004c011818b0cc21d8c01c8b49005600340d280ab015a02cc45f83f322a2227c6bd84eb0c46068c3ad81b48057062c358802a802705b4009818b007202ac00686b101ad004e00c816d0316018c330876300720c2420188b1117e23143c2889f0f4e35ec411886f0fd21bdca8f83f305c200c40d280ad0d62004c02b813707a2099412d8043086a106c0cd8347037e3bf40f1845f01ce04f440480eb0e45010e3b1939f0e7a4cda018c00d0061004e470829e801f005c039805f0026062c00c8043078204ec0118115014e03cc051849d001e01e63a183d6801f12741e889fb104a21cc0074021815e014401081fa80bf008c02183c10276006405380f30ece062c05188b5118a21cc411805f192501ce0cc818480af1d0c1d2873f0345010e0d28057008601ea037c17f075e018c0ae870f1c9a073c45f4043834a0ebc039877900fe15cc021866904d64b1202bc1a500ae027403740718c461822037c1a5001a1a0202bc1a5208606940c5802300ae095c00686b70225015e00381a4804717ac0c586af004215ac058800d0046123c24b84b70b2a041c0cf80a08047015c058800d0092062c3578019029a028c011806f015d008e00c818b0d5e053402b80b1001a028c02480af0ad61874459802300ae06c401087eb13e20a82037c1b10e0e0674308814280af008402b83fd018a1bec011826d0261015e0d880210ad601bc30e9447096e008c5498a83027e2204147805717ae302416b83890e2501be0c586af003203140a6405b817a4f5466340578de2088c17a8947066e1454371404982ea005c09d403f853e2a14812401d80ba00e40aa40178116015c00b81532589005e01c803f002e049405d86e70f16015c02d818b0ec6069c03c82e90412079c0aa81690c4a261446089750a9601ba00bc039024a02ec373878b00ae007402d803f0d82062c08781a700f2037400b857303b20ba4285860b012e012409886070da619dc318855f0376106c558829302d6059c7d58fd11f460a9c7e14057824a00e405d81b10cca015c7db808100e215cc02c40818072049405d808b0dce016c03c808080af022c3c5803f0072049405d890f13e2069c02b40038e7605540c581710146000a04bc15502fe1d8c462888d0d3621641a0809680ff2cbc0a5403f82ca00fc0b2801916a608943c5847300fe28da02dc12500b5059600c8125007207c405d4017965e0ebc0d38057056a005c20e41438ad622cc480412580323b8c00480f6821f00e401d40b584e602d201fc039007e0894344810e807f243c01f87d9011202ea06ec7570eb21b6c305408b8c2a013203cd3db0c3e069c2b6860b056a037427b81428073069c01c82270072186c0eb803901160ebc03c408b8072107419283d500f300240d2403980b6062c0e480630cc218540d3876300721bec00d941508321d6c30584eb02c900e60c581c900c618540d3803903d6375c11481b9169201e421a808b0c161d6c20e82e100c230a2045c079034e185401c82290116162203cc039034e2f2c20c875b024900e630a81a7121e013401c841b05e20c9c50581d68073072430a81a7086a072c193840f03ae00e40fb80792202247203cc06309d625c40bf877b00f213e20e5c43500c618540d3841d0eb61d543ac83b50c16181c275891903761b444b8835f0d3205fa0e4c6150001059613c841b29920b840b281a4824b18540f582290c16181c09281d70b123c0c20d41b98ae606e430341bb883a106c10283a2837318c443b404f8aca162a017c665005e0d743a9875b0ada013a0dbc499031506d63088604815f02bc03141b382fe062c350809b0df6546a0d8c17f0d3e062a017c4f50c260d743058605005e4c9a024c77d009101fe10c807e81ff2cac07f412984e604a20d7c42d24d506a6a78818a834b006407b41a3aa3e47c497941a18dde006c3b384310f0a209c1e0801902620e240d0819b08320e9413f83d083431d9c2418278833f0e4c0fd41998d5e062a0c9c5ef152505ce00681988257048c66540fd81fa083c072410f8b1211ba07dc3a701b502b647a8cca8053043c1318a908037006c49c8019015a006c03b80fb20fe24ec0c986fb0dde2cbc014819e81f7006c062c6fb01f502b600d86fb053603ec00c807700360a6c37d8d7920fe02b448680c1951e0db2056c01b0df6064c37781af03a610440e640118016022c0568515006a004408d81d08037064c37d86ef0342006c12983328037068400d819300ee10d40608c3d02fe062c32f83c704ae3c5c37d8173018a042414f849d025505ce32f817302570f5c0db80aa818b30f40bf87730cbe095c3778429011a0f5c3c290fb273e35ec09586230dea49843ac866b036e03143f28c6911021ad2060c6fb0036068412b80630346064c37780c08347062c05080ab0bf205c20d0c6fb165e00a40c9801b0df61bbc00c819f808209320c9c2f7033e0c84821819f0712064a0cfc01b00ee1bec1ad86ef003211549768734833309cc0674197801a02c20cac273038d064e37d813080ef) (ReplayFast.packedGroup 6 0x151c0f0898904c6024c2b689a309d6098200dc01b092e02bc131805a80370004011810b04620412005c0070df6012405a80010df6008c0648775000e02f43b3800b1601005630e80230ada13d454484f50f5d003e13980010046029405f81c702fa1d9c118400b81d21894064400183161abc000818501624ec400081850016005437d800f0242012478b8bf102c2077a00ac00f0162006c5f880148037061400093b10161003e0588185000233340078015276217840c58499001600040c286fb18aa2c1c4c482630122006a007c18500021bec0078ccd001601240c58f17155e03bc03280d9118a1e144118815107a034400dc063091a06c200ac1850002062c24c86fb199a002c024845925ba051c0ad8d03008e098c12c85670ad2052400a882b0251002e0038001803605b402b80010152053c3b383c10072007400580110f0a209c01a81108017007400080a90ece0f0400586c1003204ac01d836b074201ac08a401d803a0064051401d81520f04000812b01521d9c000814f002222d44398785107a002c3758039026e006407680db23860b8400f80428017018c0008039003a332c37b80251efe02ac02780530002006c05581590016003c1208084804b007400686bd0135007600d8001003a00e4012803f00c61d9437b80010172004c3c2883d0f4a234421c86c5273e1e5c275873f0c4610240d2819b02e6184c304403f8eca018c05c8785107a1e94468803f0dee014c027c1370eca22d443980438086062a01fc06301a6061c080843910361b143cb819b0c2613ac038402580020094006812b004a003401c81a50002006c005816f001e04dc1208019023d009603186f70036000401c8765001605bc3d288ab001e22d443981630e46136435e84e3286602fa00ec039003a004c00d80010eca018c005800f02de1e94468802525e600645a44025804a018c00d80010dee1d94005816f25c2227c21a803f001a496c0b1839b05c2415c037951f04a2197411d877b028100fe0d2801b001600040b782690fd200ec02a812a804b007400d80010eca0464665800b001e039404285f30aca21bc01f401d80021d9420180b904d24b8441e889f00ae0004031840301721e9446886f7087209cc9798af50f2e1cfc3ba84eb0c4610240cd860d0ae6000e05f800d02d1000600c801700620f040b8801b00620f040f4803101f6036c07680010ece08ec9b7806b01b600c41e0801d01f603b4000876704764dbc031811500061d9c13492e1273e20f443286f50df2470c0bf82e10cca1b940c584eb093a1c6a000c0ed003600c40008025022900061e0801d0ece1854462886f031612740008061015e0f3402140058dd213d433280050dc61bd41708144806300c407b401b832e069402b8429032e3c5c00d88bf21fe53ec449817911a2017c027803b00b2062a00dc05f0036015c0cb8013001e05c410f813502d1017e0088013032e015c214804f1e2e22fc87f87a511a20e9c377842920120b840988a450316095c1eb80e3015d006e0cb8171032e006c0d2405984c6025433a80630dce038a00dc057003610a402781971e2e10e4004808d116a43fc439881b033600d42c585630e7a183c7f986068037002402b8429009e065c78b88b510e6006409180db00360044007811e80af006413c4053803203b2027c1b70073065c0b84035826e04aa015c60f00a1006e09b804e8027006406d40118016004403b804100a600340ca801b299206ac0d6819b24b60bc417983af00ee062c0318bcb0dde00e402f8013005604b41ec8257064a09d401a805700b210b40654059853e021413881088057062c33087630056120c04281890eea18942b2930f10d6221c54e90670f3a082c10687010e0616ac08b82908027017c00d94c9035a066c92d82e1075e062c0318bcb0ec600e42b98013025a120c03d800d075e01640d9401387b209d402c817f0dfa004c478405f803653240d680630316017c2b98039001a040c00d83af031601a403dc27507a901a65e580590d4205fa02fc03900ca006ca6481ab035a496c17882f317960264588803500be04e4034405f8dde095c19282710202015e309869709e214a2029c0410072069405580570ae6017c029806501ea0262029c0530109017e005807703cd015e008800b00ee01040f380390156006c02b806500d203d41da92a70131015e01c818b0ec602ac45a888b0f0a1fa40d2805700f6535c107862300be05c203dc763015623144378845053d017e09981bf0336183202bc5e102e1014e0c587630c4a014c2ea817080a729e414e829e8083002c03b818b00221d8c01c80230ada184402081a5015624e40c681910142332c04281a1025a165c2e9938480830544005801b24b60bcca6481ad075e020c308856d004601dc2cd8a07018606d2015c065053e120c0ef40138156003435080d68023002c00d82f7083606aca7e8bcb042226fc015896e8017006402f80571af200e400982f70dd602240c58011131e2d6c029800b01f227c401a92a10a9e046c0bf92c5034a1a6c298401180be015c01c801300220bdc02083770f82320c55883bd0af20804289824e80bf015c01c801300220bdc141896f19062ac41aa88ef040252cc08e818e80af004c17b81c3083617f4000402b85ee105c03d81c280230bdc37580890056)) (q (ReplayFast.packedGroup 5 0x2e0c58497000e05bc00287630a8e002a007c005000e0282004c009002e007c0d28001000e010400b816f000a01cc0c5800f04c602840958497015e00740d8400f8002001c020803a8013065c0d28005000200241954005800e000430e80230ada00840208005001a0064821804b10aa00f44d887510efe02dc92d817706c6311a002c005000e0004010804102de004c0c5876300461e9443c800f002a05a4012c5db1309005600080050026001c010804102de0094007812b0002001c01080410ada004c002861d002a062c01180fd041e0214802862526ea5114284402580260014000818b0ec6001c01181e1198e3dfcaaa85db1315008601081a5000a007a010c3c1000e001405c8013031600040118019169203b40104013800a001c01380110002008c014903b004a004a014c001006600b40c94027800a007c0c5803b000a06941318001000e05bc013856d000100160028001025e0692002c017001200a4003817b07820004011801902d2004c01d81e701da0e9c3ba81c5000a06c2014c9390001005600c8031000200540038017003203b4011818b078205ec004816903ce0b4c88b400585ce001403140158002007c0c58007095e00940098041007606942b6861104c6008c0b480ab0ec62314411802703ce1894014850907a21984096806325a200542e993b7014100a60c58763000e007c0558001095e0094009804100761e94468802302d200640d282630ada009c0f391170fe20d3c29f87850fd204ac033874307560ea41e283d704f206bc23a80450876023c14a40278ec6231441185ef29724be4096848f00f20f42012c019000e100c22780ed0002008c00f816901562d240c580210bde009431181cd245601b2012c001000e00640768023169200dc003801f015606a2010c0010046001c0b487631a26079a00fc001004600645a4800704e600348388151044204342b692d129d6174c0c18a69038d007604987ab187a13ac170926d0379006e0038052801f079c003c001000e003c00c802b0536007a007c007001e001c0008617009a15b42f781270466165428d80750002001c00d81270c2e15b42f7859513fa182c043804d0b7e18b41198471088226e40af401b8002001c00e8001000e185c028801a803f008c063401b803600042b680070362008c00f80630032009c0938a1b018e1434017401f8002001c360801d8bde085a00dc007001f18f4000827301e20702005c001004608c40ab93d2800f01cc003848b0001001e00386fb0092003c0d8848d0726333403180070df6012466b818b0016006c2a184d90e6a1e2c00e80290041007633080010046) (ReplayFast.packedGroup 3 0x26002400280070002008c00580190006042c0c0877500f9000e00180188017062c35b8007001200540c586b7000a002c067800d001d000e001800b832e005c0c580070ec60004011805d019a05a2001c18b0d6e1d8c003800100460064005801101720334001401983161adc0038009002b071c00681e68027062c35b80090026006c00b8019001600540e380e904c600340f040198026001c00d801702de0024002818b0ec60004011810b020a060401240158026001c00d801702de06c40c586b70d5e002424b800b015e03840e3837501bd004e00380110035)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42870 : (runProg 6 (evenMask 217) (s42870,get4 s42870 0) p42870).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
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
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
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
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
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
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h27 h28 h36 h46 h52 h54 h63 h64 h76 h94 h100 h103 h109 h114 h124 h127 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s42870 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3503,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z748 71),(R Z4414 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u28 (R Z1420 u12 12) 28),Z5282,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R u109 Z2336 109),Z6178,(R u109 Z2336 109),(R u109 Z2336 109)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3757,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z917,(R Z4682 u114 114),Z917,Z917⟩,⟨(R u65 Z1695 65),(R Z5432 u27 27),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2651,Z6749,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z365 71),Z4083,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1072,Z4975,Z1072,Z1072⟩,⟨Z1931,(R Z5602 u114 114),Z1931,Z1931⟩,⟨(R u63 Z2839 63),Z6978,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4254 u27 27),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1215,(R Z5113 u124 124),Z1215,Z1215⟩,⟨Z2145,(R Z5803 u114 114),Z2145,Z2145⟩,⟨(R u52 (R u28 Z3080 28) 52),Z7465,(R u52 (R u28 Z3080 28) 52),(R u52 (R u28 Z3080 28) 52)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3563,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z794,(R Z4462 u124 124),Z794,Z794⟩,⟨(R u62 Z1504 62),(R Z5322 u27 27),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2394 126),Z6358,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z286,Z3808,Z286,Z286⟩,⟨Z968,(R Z4714 u124 124),Z968,Z968⟩,⟨Z1756,(R (R Z5467 u27 27) u114 114),Z1756,Z1756⟩,⟨(R u52 Z2670 52),Z6833,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4114 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1103,Z5014,Z1103,Z1103⟩,⟨Z1969,(R Z5639 u114 114),Z1969,Z1969⟩,⟨(R u52 Z2897 52),Z7067,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u109 Z629 109),(R Z4290 u114 114),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1233,Z5160,Z1233,Z1233⟩,⟨Z2194,(R (R Z5858 u114 114) u124 124),Z2194,Z2194⟩,⟨Z3325,Z7535,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3609,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z830 1),(R Z4567 u114 114),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1581,Z5348,Z1581,Z1581⟩,⟨(R (R Z2477 u46 46) u64 64),Z6498,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),Z3874,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u52 (R u28 Z985 28) 52),Z4924,(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,⟨(R Z1817 u103 103),(R (R Z5501 u27 27) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2719,Z6888,Z2719,Z2719⟩⟩,⟨⟨Z472,Z4172,Z472,Z472⟩,⟨(R u7 Z1137 7),Z5047,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),(R Z5736 u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2945 57),Z7265,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z676 u46 46),(R Z4318 u27 27),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1288,Z5201,Z1288,Z1288⟩,⟨Z2233,Z6006,Z2233,Z2233⟩,⟨Z3385,Z7661,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3672,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z879,(R Z4614 u124 124),Z879,Z879⟩,⟨Z1614,Z5386,Z1614,Z1614⟩,⟨(R u57 Z2512 57),Z6634,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z3951 u114 114),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨Z1023,(R Z4946 u114 114),Z1023,Z1023⟩,⟨(R u52 (R u36 Z1834 36) 52),(R Z5553 u114 114),(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨(R Z2769 u125 125),Z6926,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R Z515 u12 12),Z4214,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u71 Z1174 71),(R Z5082 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2081 u100 100) u103 103),Z5770,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7337,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4360 u27 27),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1381,Z5238,Z1381,Z1381⟩,⟨(R u36 Z2253 36),Z6090,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3451,Z7771,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3519,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z758,Z4434,Z758,Z758⟩,⟨(R Z1470 u61 61),(R Z5299 u114 114),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R u109 Z2345 109) u125 125),Z6214,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3761,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z942 u27 27),(R (R Z4686 u114 114) u124 124),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u65 Z1703 65),(R (R Z5437 u27 27) u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2657,Z6781,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z369 71),Z4094,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1076,Z4981,Z1076,Z1076⟩,⟨(R (R Z1949 u46 46) u54 54),Z5610,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2855,Z7001,Z2855,Z2855⟩⟩,⟨⟨(R u76 Z585 76),Z4262,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1221,Z5120,Z1221,Z1221⟩,⟨Z2160,(R Z5812 u124 124),Z2160,Z2160⟩,⟨(R u126 Z3205 126),Z7485,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3581,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z798,(R Z4531 u114 114),Z798,Z798⟩,⟨(R u62 Z1513 62),Z5327,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R Z2423 u45 45),Z6382,(R Z2423 u45 45),(R Z2423 u45 45)⟩⟩,⟨⟨Z290,Z3825,Z290,Z290⟩,⟨(R u28 Z972 28),Z4905,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5471 u27 27) u124 124),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u52 Z2675 52),Z6856,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R u65 Z431 65),Z4126,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1114,(R Z5019 u124 124),Z1114,Z1114⟩,⟨Z1974,(R Z5645 u124 124),Z1974,Z1974⟩,⟨Z2914,Z7077,Z2914,Z2914⟩⟩,⟨⟨(R u109 Z638 109),Z4296,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u57 Z1244 57),(R Z5176 u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2210,(R Z5869 u124 124),Z2210,Z2210⟩,⟨Z3341,Z7599,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3615,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z847 65),Z4575,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1590,Z5366,Z1590,Z1590⟩,⟨Z2485,Z6518,Z2485,Z2485⟩⟩,⟨⟨(R u7 Z315 7),Z3878,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u52 Z989 52),(R Z4931 u114 114),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u36 Z1822 36),Z5514,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6893,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z478 76),Z4180,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u7 Z1145 7),Z5057,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u36 Z2042 36),(R (R Z5741 u114 114) u124 124),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z2949 121),Z7275,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z680,(R Z4330 u27 27),Z680,Z680⟩,⟨(R u28 Z1299 28),(R Z5209 u27 27),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2237,Z6026,Z2237,Z2237⟩,⟨Z3415,Z7675,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3679,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z891,(R Z4652 u114 114),Z891,Z891⟩,⟨Z1640,Z5399,Z1640,Z1640⟩,⟨(R u121 Z2548 121),Z6674,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4056,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1044,(R Z4952 u27 27),Z1044,Z1044⟩,⟨(R u52 (R u36 Z1838 36) 52),Z5568,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,⟨(R u126 Z2806 126),Z6938,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u76 Z522 76),Z4227,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1195,(R Z5086 u124 124),Z1195,Z1195⟩,⟨(R u57 Z2093 57),(R Z5775 u114 114),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7388,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4371,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1388 u92 92),Z5244,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2269,Z6110,Z2269,Z2269⟩,⟨Z3458,Z7779,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3531,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z779 u12 12),(R Z4447 u114 114),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1485,(R Z5308 u124 124),Z1485,Z1485⟩,⟨(R u126 (R u109 Z2380 109) 126),Z6294,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩⟩,⟨⟨Z265,Z3778,Z265,Z265⟩,⟨Z948,Z4698,Z948,Z948⟩,⟨(R u36 Z1714 36),(R (R Z5441 u27 27) u124 124),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R Z2661 u116 116),Z6793,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4100 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1082,Z4986,Z1082,Z1082⟩,⟨Z1953,(R Z5619 u114 114),Z1953,Z1953⟩,⟨(R Z2874 u103 103),Z7016,(R Z2874 u103 103),(R Z2874 u103 103)⟩⟩,⟨⟨(R u76 Z594 76),Z4272,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1225,(R Z5125 u124 124),Z1225,Z1225⟩,⟨Z2175,(R Z5840 u114 114),Z2175,Z2175⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7507,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3586,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u76 Z802 76),Z4543,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u62 Z1519 62),Z5336,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u109 Z2440 109),Z6418,(R u109 Z2440 109),(R u109 Z2440 109)⟩⟩,⟨⟨Z294,Z3833,Z294,Z294⟩,⟨Z976,Z4911,Z976,Z976⟩,⟨(R u36 Z1770 36),(R (R Z5479 u27 27) u124 124),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u52 Z2679 52),Z6865,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨Z450,Z4140,Z450,Z450⟩,⟨(R Z1123 u94 94),Z5026,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1984 7),Z5710,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2928 u128 128),Z7101,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z652,Z4302,Z652,Z652⟩,⟨(R u121 Z1270 121),(R (R Z5181 u114 114) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2220,Z5970,Z2220,Z2220⟩,⟨Z3355,Z7615,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3644,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z854 65),Z4594,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1602 u127 127),(R Z5371 u124 124),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2498,Z6586,Z2498,Z2498⟩⟩,⟨⟨(R u71 Z319 71),Z3882,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1002,(R Z4935 u124 124),Z1002,Z1002⟩,⟨(R u52 (R u36 Z1826 36) 52),(R Z5519 u124 124),(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,⟨Z2749,Z6897,Z2749,Z2749⟩⟩,⟨⟨(R u76 Z482 76),(R Z4195 u27 27),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u71 Z1158 71),(R Z5071 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2070,(R Z5750 u124 124),Z2070,Z2070⟩,⟨(R u121 Z2955 121),Z7295,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z693,(R Z4344 u27 27),Z693,Z693⟩,⟨Z1313,(R Z5217 u27 27),Z1313,Z1313⟩,⟨Z2241,Z6042,Z2241,Z2241⟩,⟨Z3427,Z7707,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z141,Z3712,Z141,Z141⟩,⟨Z902,Z4660,Z902,Z902⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5405 u114 114),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u52 Z2563 52),Z6713,(R u52 Z2563 52),(R u52 Z2563 52)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4062 u27 27),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1051,(R Z4957 u27 27),Z1051,Z1051⟩,⟨(R u109 Z1902 109),(R Z5574 u114 114),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u126 Z2818 126),Z6955,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u76 Z529 76),Z4233,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1204,(R Z5095 u27 27),Z1204,Z1204⟩,⟨(R u121 Z2119 121),(R Z5781 u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3021 57),Z7417,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z725 7),Z4396,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1392 u92 92),Z5264,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2289 u100 100) u124 124),Z6134,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3472,Z7799,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3546,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z787,Z4454,Z787,Z787⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5317 u27 27),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u126 Z2388 126),Z6322,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨Z270,Z3801,Z270,Z270⟩,⟨Z961,(R Z4704 u124 124),Z961,Z961⟩,⟨(R u36 Z1726 36),(R Z5460 u27 27),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2665,Z6815,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z415 65),Z4107,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1098 u54 54),(R Z5006 u114 114),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z1961,(R Z5632 u114 114),Z1961,Z1961⟩,⟨Z2878,Z7031,Z2878,Z2878⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z4280,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1229,(R Z5151 u114 114),Z1229,Z1229⟩,⟨Z2186,(R Z5850 u124 124),Z2186,Z2186⟩,⟨Z3317,Z7516,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3594,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z811,Z4562,Z811,Z811⟩,⟨(R u63 Z1557 63),Z5342,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2461,Z6446,Z2461,Z2461⟩⟩,⟨⟨Z298,Z3861,Z298,Z298⟩,⟨(R u52 Z980 52),(R Z4919 u124 124),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1805,(R (R Z5494 u27 27) u114 114),Z1805,Z1805⟩,⟨(R u52 (R u36 Z2683 36) 52),Z6884,(R u52 (R u36 Z2683 36) 52),(R u52 (R u36 Z2683 36) 52)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4166 u114 114),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1128 u94 94),(R Z5042 u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1992 7),(R Z5715 u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2935 57),Z7164,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z663,(R Z4306 u124 124),Z663,Z663⟩,⟨(R u121 Z1277 121),(R Z5190 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2224,Z5986,Z2224,Z2224⟩,⟨Z3375,Z7652,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3651,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z871,(R Z4600 u114 114),Z871,Z871⟩,⟨Z1606,Z5378,Z1606,Z1606⟩,⟨(R Z2505 u128 128),Z6610,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u71 Z325 71),Z3886,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1019 u116 116),Z4941,(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R u52 (R u36 Z1830 36) 52),(R Z5545 u114 114),(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨Z2761,Z6919,Z2761,Z2761⟩⟩,⟨⟨Z486,Z4201,Z486,Z486⟩,⟨(R u71 Z1167 71),Z5077,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2077 u100 100) u103 103),Z5757,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u121 Z2962 121),Z7314,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z703 u94 94),(R Z4350 u27 27),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1339 u94 94),(R Z5229 u114 114),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2245,Z6070,Z2245,Z2245⟩,⟨Z3445,Z7723,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3718,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z913 u114 114),(R Z4675 u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u1 Z1672 1),(R Z5415 u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u52 Z2619 52),Z6724,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u71 Z361 71),Z4070,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1060,Z4966,Z1060,Z1060⟩,⟨(R Z1920 u103 103),(R Z5582 u124 124),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u63 Z2830 63),Z6974,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z545,Z4244,Z545,Z545⟩,⟨Z1209,(R (R Z5100 u27 27) u124 124),Z1209,Z1209⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5798,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z3058 121),Z7457,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z740 71),Z4404,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u28 Z1409 28),Z5273,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u109 Z2326 109),Z6154,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3491,Z7812,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z749 71),(R Z4416 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1447,(R Z5283 u124 124),Z1447,Z1447⟩,⟨(R u109 Z2339 109),Z6190,(R u109 Z2339 109),(R u109 Z2339 109)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3758,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z938 u27 27),(R Z4683 u114 114),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u65 Z1698 65),(R Z5433 u27 27),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2652,Z6761,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z366 71),Z4084,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1073,Z4976,Z1073,Z1073⟩,⟨Z1937,Z5604,Z1937,Z1937⟩,⟨(R u63 Z2840 63),Z6983,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4256 u27 27),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1217,Z5116,Z1217,Z1217⟩,⟨Z2151,(R Z5804 u114 114),Z2151,Z2151⟩,⟨(R u52 (R u28 Z3091 28) 52),Z7467,(R u52 (R u28 Z3091 28) 52),(R u52 (R u28 Z3091 28) 52)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3566,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u76 Z795 76),(R Z4464 u124 124),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u62 Z1507 62),(R Z5323 u27 27),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2401,Z6366,Z2401,Z2401⟩⟩,⟨⟨Z287,Z3809,Z287,Z287⟩,⟨Z969,(R Z4716 u124 124),Z969,Z969⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5468 u27 27),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u52 Z2671 52),Z6848,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4116 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1105,(R Z5015 u114 114),Z1105,Z1105⟩,⟨Z1971,(R Z5640 u114 114),Z1971,Z1971⟩,⟨(R (R Z2902 u54 54) u64 64),Z7070,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z631,(R Z4291 u114 114),Z631,Z631⟩,⟨Z1234,Z5162,Z1234,Z1234⟩,⟨Z2196,(R (R Z5860 u114 114) u124 124),Z2196,Z2196⟩,⟨Z3326,Z7541,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3610,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z840 65),(R Z4568 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1582,Z5349,Z1582,Z1582⟩,⟨(R (R Z2478 u46 46) u64 64),Z6502,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),Z3875,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u52 Z986 52),Z4926,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u36 Z1819 36),(R (R Z5504 u27 27) u124 124),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2735,Z6889,Z2735,Z2735⟩⟩,⟨⟨Z473,Z4176,Z473,Z473⟩,⟨(R u7 Z1139 7),(R Z5049 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2030,(R Z5738 u114 114),Z2030,Z2030⟩,⟨(R u57 Z2946 57),Z7267,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z677 u46 46),(R Z4319 u27 27),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u28 Z1290 28),(R Z5202 u114 114),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2234,Z6010,Z2234,Z2234⟩,⟨Z3386,Z7662,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3674,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z882,(R Z4616 u124 124),Z882,Z882⟩,⟨(R u28 Z1618 28),Z5387,(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R u57 Z2518 57),Z6638,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z334,Z3959,Z334,Z334⟩,⟨Z1027,Z4947,Z1027,Z1027⟩,⟨(R u52 (R u36 Z1835 36) 52),Z5556,(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,⟨(R Z2770 u125 125),Z6931,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),Z4215,(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨(R u71 Z1175 71),Z5083,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2083,Z5771,Z2083,Z2083⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7338,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4362 u27 27) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1384,(R Z5241 u114 114),Z1384,Z1384⟩,⟨Z2254,Z6098,Z2254,Z2254⟩,⟨Z3452,Z7772,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3521,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z762,Z4436,Z762,Z762⟩,⟨(R Z1471 u61 61),(R Z5300 u114 114),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R u109 Z2346 109) u125 125),Z6218,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3762,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z943 u27 27),(R (R Z4687 u114 114) u124 124),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u65 Z1704 65),(R Z5438 u27 27),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2658,Z6786,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z370 71),Z4096,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1077,Z4982,Z1077,Z1077⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5611 u114 114),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2858,Z7003,Z2858,Z2858⟩⟩,⟨⟨(R u76 Z587 76),Z4263,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1222,(R Z5121 u114 114),Z1222,Z1222⟩,⟨(R Z2161 u46 46),(R Z5814 u124 124),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3207 126),Z7495,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3582,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z799,(R Z4532 u114 114),Z799,Z799⟩,⟨(R u62 Z1515 62),Z5330,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u109 Z2428 109),Z6386,(R u109 Z2428 109),(R u109 Z2428 109)⟩⟩,⟨⟨Z291,Z3827,Z291,Z291⟩,⟨Z973,(R Z4906 u27 27),Z973,Z973⟩,⟨(R Z1763 u114 114),(R (R Z5475 u27 27) u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u52 (R u36 Z2676 36) 52),Z6858,(R u52 (R u36 Z2676 36) 52),(R u52 (R u36 Z2676 36) 52)⟩⟩,⟨⟨Z436,Z4128,Z436,Z436⟩,⟨Z1115,(R Z5023 u114 114),Z1115,Z1115⟩,⟨Z1975,(R Z5648 u124 124),Z1975,Z1975⟩,⟨Z2920,Z7079,Z2920,Z2920⟩⟩,⟨⟨(R u109 Z641 109),Z4298,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u57 Z1245 57),(R Z5178 u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2212,Z5954,Z2212,Z2212⟩,⟨Z3351,Z7607,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3616,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z849 65),Z4580,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1591,(R Z5367 u114 114),Z1591,Z1591⟩,⟨Z2487,Z6522,Z2487,Z2487⟩⟩,⟨⟨(R u7 Z316 7),Z3879,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u52 (R u28 Z990 28) 52),Z4932,(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,⟨(R u36 Z1823 36),(R Z5515 u114 114),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6894,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4182 u124 124),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u7 Z1146 7),Z5066,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2044,Z5743,Z2044,Z2044⟩,⟨(R u121 Z2951 121),Z7283,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z683,(R Z4332 u27 27),Z683,Z683⟩,⟨(R u28 Z1300 28),(R Z5211 u27 27),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2238,Z6029,Z2238,Z2238⟩,⟨Z3422,Z7697,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3707,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z892,Z4654,Z892,Z892⟩,⟨(R (R Z1653 u92 92) u94 94),(R Z5401 u124 124),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R u121 Z2550 121),Z6686,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4058,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1046,(R Z4953 u27 27),Z1046,Z1046⟩,⟨Z1871,(R Z5570 u124 124),Z1871,Z1871⟩,⟨(R u126 Z2807 126),Z6940,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u76 Z523 76),Z4228,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1197,(R Z5089 u27 27),Z1197,Z1197⟩,⟨(R u121 Z2112 121),(R Z5776 u114 114),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7392,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4372,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1389 u92 92),(R Z5245 u124 124),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u76 Z2272 76),Z6114,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3469,Z7787,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3533,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z780 u12 12),(R Z4448 u114 114),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1487,(R Z5310 u124 124),Z1487,Z1487⟩,⟨(R u126 (R u109 Z2382 109) 126),Z6306,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩⟩,⟨⟨Z267,Z3780,Z267,Z267⟩,⟨Z950,Z4700,Z950,Z950⟩,⟨Z1717,(R Z5454 u27 27),Z1717,Z1717⟩,⟨(R Z2662 u116 116),Z6800,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4102,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1084,Z4987,Z1084,Z1084⟩,⟨Z1954,Z5621,Z1954,Z1954⟩,⟨(R (R Z2875 u103 103) u127 127),Z7022,(R (R Z2875 u103 103) u127 127),(R (R Z2875 u103 103) u127 127)⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z4274,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z1226,(R Z5146 u124 124),Z1226,Z1226⟩,⟨Z2177,(R (R Z5841 u114 114) u124 124),Z2177,Z2177⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7508,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3589,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u76 Z803 76),(R Z4548 u124 124),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u62 Z1520 62),Z5337,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2452 u103 103) u127 127),Z6422,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩⟩,⟨⟨Z295,Z3837,Z295,Z295⟩,⟨(R u52 Z977 52),Z4912,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u36 Z1771 36),(R (R Z5488 u27 27) u114 114),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u52 (R u36 Z2680 36) 52),Z6866,(R u52 (R u36 Z2680 36) 52),(R u52 (R u36 Z2680 36) 52)⟩⟩,⟨⟨Z457,Z4148,Z457,Z457⟩,⟨(R Z1124 u94 94),(R Z5027 u124 124),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1986 7),Z5712,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2929 u116 116) u128 128),Z7112,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z653,Z4303,Z653,Z653⟩,⟨(R u121 Z1271 121),Z5184,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2221,Z5974,Z2221,Z2221⟩,⟨Z3357,Z7623,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3645,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z856 65),Z4596,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1603 u127 127),Z5373,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2501 u128 128),Z6598,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u71 Z320 71),Z3883,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1008,(R Z4937 u27 27),Z1008,Z1008⟩,⟨(R u36 Z1827 36),(R Z5536 u114 114),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2755,Z6898,Z2755,Z2755⟩⟩,⟨⟨Z483,(R Z4196 u27 27),Z483,Z483⟩,⟨(R u71 Z1161 71),(R Z5073 u27 27),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2071,Z5754,Z2071,Z2071⟩,⟨(R u121 Z2956 121),Z7298,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4346 u27 27) u114 114),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1322,(R Z5218 u27 27),Z1322,Z1322⟩,⟨Z2242,Z6046,Z2242,Z2242⟩,⟨Z3428,Z7708,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3713,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z904,(R Z4666 u124 124),Z904,Z904⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R Z5406 u114 114) u124 124),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u52 Z2576 52),Z6714,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4064 u27 27),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1054,(R (R Z4960 u27 27) u114 114),Z1054,Z1054⟩,⟨Z1903,(R (R Z5575 u114 114) u124 124),Z1903,Z1903⟩,⟨(R Z2821 u114 114),Z6965,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨Z531,Z4239,Z531,Z531⟩,⟨Z1205,(R (R Z5096 u27 27) u114 114),Z1205,Z1205⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5784 u124 124),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7428,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4398 u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1393,(R Z5266 u124 124),Z1393,Z1393⟩,⟨(R u109 Z2322 109),Z6138,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3473,Z7804,Z3473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3547,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z788,Z4455,Z788,Z788⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5318 u27 27),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u126 Z2390 126),Z6330,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨Z272,Z3803,Z272,Z272⟩,⟨Z964,Z4710,Z964,Z964⟩,⟨(R u36 Z1727 36),(R (R Z5462 u27 27) u124 124),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u52 Z2667 52),Z6821,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u65 Z418 65),Z4108,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1100 u54 54),Z5007,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z1962,Z5634,Z1962,Z1962⟩,⟨(R u52 Z2884 52),Z7056,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨Z599,Z4286,Z599,Z599⟩,⟨Z1230,Z5153,Z1230,Z1230⟩,⟨Z2187,(R Z5854 u114 114),Z2187,Z2187⟩,⟨Z3318,Z7518,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3595,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z814 1),Z4563,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u63 Z1563 63),Z5343,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2463,Z6450,Z2463,Z2463⟩⟩,⟨⟨(R u7 Z302 7),Z3866,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z982,Z4921,Z982,Z982⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5495 u27 27) u114 114),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u52 Z2684 52),Z6885,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4167 u114 114),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1129,(R Z5043 u114 114),Z1129,Z1129⟩,⟨(R u7 Z1993 7),Z5718,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2939 57),Z7258,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z666,(R Z4307 u124 124),Z666,Z666⟩,⟨(R u121 Z1279 121),Z5195,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2226,Z5994,Z2226,Z2226⟩,⟨Z3378,Z7655,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3663,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z873,Z4602,Z873,Z873⟩,⟨(R u28 Z1607 28),(R Z5380 u124 124),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R Z2506 u128 128),Z6614,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u71 Z327 71),Z3899,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1020 u92 92) u116 116),Z4942,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u36 Z1831 36),Z5547,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2764,Z6920,Z2764,Z2764⟩⟩,⟨⟨Z491,Z4203,Z491,Z491⟩,⟨(R u71 Z1169 71),Z5078,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2078 u100 100) u103 103),Z5758,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u121 Z2963 121),Z7326,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z704 u94 94),(R Z4352 u27 27),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5233 u124 124),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u36 Z2247 36),Z6074,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3446,Z7729,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z194,Z3719,Z194,Z194⟩,⟨(R Z914 u114 114),(R Z4676 u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u65 Z1689 65),(R (R Z5425 u27 27) u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u52 Z2620 52),Z6725,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u71 Z362 71),Z4072,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1064,Z4969,Z1064,Z1064⟩,⟨Z1924,(R Z5584 u124 124),Z1924,Z1924⟩,⟨(R u63 Z2833 63),Z6975,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4246 u124 124),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1210,Z5102,Z1210,Z1210⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5799,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u121 Z3059 121),Z7461,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z742 71),Z4407,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u28 Z1412 28),(R Z5275 u124 124),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u109 Z2328 109),Z6158,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3498,Z7823,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3506,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z751 71),Z4428,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1461,(R Z5296 u124 124),Z1461,Z1461⟩,⟨(R (R u109 Z2342 109) u125 125),Z6202,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3759,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z940,(R Z4684 u114 114),Z940,Z940⟩,⟨(R u65 Z1700 65),(R Z5434 u27 27),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2655,Z6764,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z367 71),Z4086,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1074,(R Z4977 u124 124),Z1074,Z1074⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5606 u124 124),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2848,Z6986,Z2848,Z2848⟩⟩,⟨⟨(R u76 Z581 76),Z4259,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1219,Z5117,Z1219,Z1219⟩,⟨(R Z2157 u46 46),(R (R Z5805 u114 114) u124 124),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z7471,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3569,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u76 Z796 76),Z4520,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u62 Z1509 62),(R Z5324 u27 27),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u63 Z2407 63),Z6370,(R u63 Z2407 63),(R u63 Z2407 63)⟩⟩,⟨⟨Z288,Z3823,Z288,Z288⟩,⟨Z970,(R Z4722 u124 124),Z970,Z970⟩,⟨(R Z1760 u100 100),(R Z5469 u27 27),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u52 (R u36 Z2672 36) 52),Z6849,(R u52 (R u36 Z2672 36) 52),(R u52 (R u36 Z2672 36) 52)⟩⟩,⟨⟨(R u65 Z428 65),Z4123,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1108,Z5017,Z1108,Z1108⟩,⟨Z1972,(R (R Z5641 u114 114) u124 124),Z1972,Z1972⟩,⟨Z2907,Z7073,Z2907,Z2907⟩⟩,⟨⟨(R u109 Z632 109),(R Z4292 u114 114),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1235,(R Z5163 u124 124),Z1235,Z1235⟩,⟨Z2198,(R Z5864 u124 124),Z2198,Z2198⟩,⟨Z3331,Z7582,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3611,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z843 65),Z4570,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1584,(R Z5350 u124 124),Z1584,Z1584⟩,⟨(R (R Z2480 u46 46) u64 64),Z6506,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),Z3876,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u28 Z987 28),Z4927,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u36 Z1820 36),(R (R Z5506 u27 27) u124 124),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6890,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z476,Z4177,Z476,Z476⟩,⟨(R u7 Z1141 7),(R Z5052 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u36 Z2035 36),(R Z5739 u114 114),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u57 Z2947 57),Z7268,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z678 u46 46),(R Z4320 u27 27),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u28 Z1291 28),Z5204,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2235,Z6014,Z2235,Z2235⟩,⟨Z3388,Z7670,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3675,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z884,(R Z4650 u114 114),Z884,Z884⟩,⟨(R u28 Z1623 28),(R Z5388 u124 124),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u121 Z2544 121),Z6642,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4052,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1030,Z4948,Z1030,Z1030⟩,⟨(R u36 Z1836 36),(R Z5557 u124 124),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R Z2771 u125 125),Z6934,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),Z4216,(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨Z1182,Z5084,Z1182,Z1182⟩,⟨(R u57 Z2086 57),(R Z5772 u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7373,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4363 u27 27) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1385,Z5242,Z1385,Z1385⟩,⟨(R u36 Z2256 36),Z6102,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3454,Z7777,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3524,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z773,Z4444,Z773,Z773⟩,⟨(R Z1472 u61 61),(R (R Z5301 u114 114) u124 124),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R u109 Z2347 109) u125 125),Z6234,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩⟩,⟨⟨Z247,Z3763,Z247,Z247⟩,⟨Z945,(R (R Z4688 u114 114) u124 124),Z945,Z945⟩,⟨Z1706,(R Z5439 u27 27),Z1706,Z1706⟩,⟨Z2659,Z6787,Z2659,Z2659⟩⟩,⟨⟨Z386,(R Z4098 u114 114),Z386,Z386⟩,⟨Z1079,Z4984,Z1079,Z1079⟩,⟨Z1951,Z5613,Z1951,Z1951⟩,⟨Z2864,Z7010,Z2864,Z2864⟩⟩,⟨⟨(R u76 Z590 76),Z4264,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1223,Z5122,Z1223,Z1223⟩,⟨(R Z2162 u46 46),(R Z5838 u114 114),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7503,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3583,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z800,Z4539,Z800,Z800⟩,⟨(R u62 Z1516 62),Z5333,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u109 Z2431 109),Z6390,(R u109 Z2431 109),(R u109 Z2431 109)⟩⟩,⟨⟨Z292,Z3829,Z292,Z292⟩,⟨(R u52 Z974 52),Z4907,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5476 u27 27),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u52 Z2677 52),Z6859,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨Z440,(R Z4130 u27 27),Z440,Z440⟩,⟨Z1118,Z5024,Z1118,Z1118⟩,⟨Z1976,(R Z5650 u124 124),Z1976,Z1976⟩,⟨(R (R Z2925 u116 116) u128 128),Z7081,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u109 Z644 109),Z4299,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u121 Z1265 121),(R Z5179 u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2214,Z5958,Z2214,Z2214⟩,⟨Z3352,Z7608,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3619,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z851 65),(R Z4582 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1600,Z5368,Z1600,Z1600⟩,⟨Z2489,Z6529,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z317 7),Z3880,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z997,Z4933,Z997,Z997⟩,⟨(R u52 (R u36 Z1824 36) 52),Z5517,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨Z2746,Z6895,Z2746,Z2746⟩⟩,⟨⟨(R u76 Z480 76),(R Z4184 u124 124),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u7 Z1148 7),(R Z5067 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u36 Z2047 36),(R Z5745 u124 124),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z2952 121),Z7287,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z689,(R Z4334 u27 27),Z689,Z689⟩,⟨(R u28 Z1302 28),(R Z5212 u27 27),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2239,Z6030,Z2239,Z2239⟩,⟨Z3424,Z7701,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3708,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z895,Z4656,Z895,Z895⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5403 u114 114),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u121 Z2551 121),Z6690,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4059,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1049,(R Z4955 u27 27),Z1049,Z1049⟩,⟨Z1894,(R Z5572 u114 114),Z1894,Z1894⟩,⟨(R u126 Z2812 126),Z6947,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4231 u114 114),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1200,(R Z5092 u27 27),Z1200,Z1200⟩,⟨(R u121 (R u109 Z2115 109) 121),(R (R Z5777 u114 114) u124 124),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z3018,Z7399,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z722 7),Z4380,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1390 u92 92),(R Z5262 u114 114),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u76 Z2275 76),Z6118,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3470,Z7791,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3534,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z783 u12 12),Z4450,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1490,(R Z5314 u27 27),Z1490,Z1490⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6314,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩⟩,⟨⟨Z268,Z3782,Z268,Z268⟩,⟨Z952,(R Z4702 u124 124),Z952,Z952⟩,⟨(R u36 Z1723 36),(R (R Z5458 u27 27) u114 114),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R Z2663 u116 116),Z6807,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u1 Z398 1),Z4104,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1088,Z4988,Z1088,Z1088⟩,⟨Z1957,Z5622,Z1957,Z1957⟩,⟨(R (R Z2876 u103 103) u127 127),Z7024,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4276,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1227,Z5148,Z1227,Z1227⟩,⟨Z2183,(R Z5845 u124 124),Z2183,Z2183⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7509,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z804,Z4554,Z804,Z804⟩,⟨Z1553,(R Z5338 u124 124),Z1553,Z1553⟩,⟨Z2454,Z6430,Z2454,Z2454⟩⟩,⟨⟨Z296,Z3840,Z296,Z296⟩,⟨(R u28 Z978 28),(R Z4915 u114 114),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u36 Z1773 36),(R Z5490 u27 27),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u52 Z2681 52),Z6874,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨Z458,Z4152,Z458,Z458⟩,⟨(R Z1126 u94 94),(R Z5036 u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1987 7),Z5713,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2930 u116 116) u128 128),Z7114,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z654,Z4304,Z654,Z654⟩,⟨(R u121 Z1274 121),(R Z5185 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2222,Z5978,Z2222,Z2222⟩,⟨Z3372,Z7627,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3647,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z859,(R Z4598 u114 114),Z859,Z859⟩,⟨(R Z1604 u127 127),Z5375,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2503 u128 128),Z6602,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u71 Z321 71),Z3884,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1017 u92 92),Z4938,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u52 (R u36 Z1828 36) 52),(R Z5540 u124 124),(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨Z2757,Z6900,Z2757,Z2757⟩⟩,⟨⟨Z484,Z4199,Z484,Z484⟩,⟨(R u71 Z1163 71),Z5074,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2072,(R Z5755 u114 114),Z2072,Z2072⟩,⟨(R u121 Z2957 121),Z7301,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4347 u27 27) u114 114),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5220 u27 27) u124 124),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2243,Z6058,Z2243,Z2243⟩,⟨Z3430,Z7711,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3715,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z907,(R Z4668 u124 124),Z907,Z907⟩,⟨(R u1 Z1663 1),(R Z5410 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2585 u54 54),Z6715,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u7 Z343 7),Z4067,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1056,(R Z4962 u27 27),Z1056,Z1056⟩,⟨(R u109 Z1905 109),(R Z5579 u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2825,Z6971,Z2825,Z2825⟩⟩,⟨⟨Z535,Z4240,Z535,Z535⟩,⟨Z1207,(R Z5097 u27 27),Z1207,Z1207⟩,⟨(R u121 Z2123 121),(R Z5786 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7440,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4399 u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u28 Z1405 28),Z5270,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u109 Z2323 109),Z6142,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3488,Z7808,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3548,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z790 76),Z4456,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5320 u27 27),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 Z2391 126),Z6334,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z284,Z3805,Z284,Z284⟩,⟨Z966,Z4711,Z966,Z966⟩,⟨Z1729,(R Z5464 u27 27),Z1729,Z1729⟩,⟨(R u52 Z2668 52),Z6822,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u65 Z421 65),Z4111,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1101 u54 54),Z5008,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z1963,(R Z5636 u124 124),Z1963,Z1963⟩,⟨(R u52 Z2885 52),Z7059,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R Z625 u45 45),Z4288,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1231,(R Z5155 u124 124),Z1231,Z1231⟩,⟨Z2188,(R (R Z5855 u114 114) u124 124),Z2188,Z2188⟩,⟨Z3319,Z7531,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3596,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z817 1),Z4564,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1574 u27 27),Z5345,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2472,Z6462,Z2472,Z2472⟩⟩,⟨⟨(R u7 Z304 7),Z3868,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u52 Z983 52),(R Z4922 u27 27),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5496 u27 27) u114 114),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u52 (R u36 Z2685 36) 52),Z6886,(R u52 (R u36 Z2685 36) 52),(R u52 (R u36 Z2685 36) 52)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4168 u114 114),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u7 Z1132 7),(R Z5044 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),(R Z5723 u124 124),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2940 57),Z7261,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z669,(R Z4308 u124 124),Z669,Z669⟩,⟨(R u121 Z1280 121),Z5197,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2230,Z5998,Z2230,Z2230⟩,⟨Z3382,Z7656,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z87,Z3670,Z87,Z87⟩,⟨Z875,Z4607,Z875,Z875⟩,⟨(R u28 Z1611 28),(R Z5384 u114 114),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2507,Z6618,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z328 71),Z3911,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1021 u92 92) u116 116),Z4943,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u52 (R u36 Z1832 36) 52),Z5548,(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,⟨(R Z2766 u125 125),Z6923,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z493,Z4204,Z493,Z493⟩,⟨(R u71 Z1171 71),Z5079,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2079 u100 100) u103 103),(R Z5759 u124 124),(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7335,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z705,(R Z4356 u27 27),Z705,Z705⟩,⟨Z1378,Z5236,Z1378,Z1378⟩,⟨Z2248,Z6082,Z2248,Z2248⟩,⟨Z3447,Z7769,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3722,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z915 u114 114),(R Z4679 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u65 Z1692 65),(R Z5426 u27 27),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u52 Z2623 52),Z6730,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u71 Z363 71),Z4080,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1067,Z4972,Z1067,Z1067⟩,⟨Z1925,Z5598,Z1925,Z1925⟩,⟨(R u63 Z2836 63),Z6976,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4247 u124 124),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1212,Z5106,Z1212,Z1212⟩,⟨Z2136,(R Z5800 u124 124),Z2136,Z2136⟩,⟨(R u121 Z3060 121),Z7463,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z745 71),Z4408,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u28 (R (R Z1415 u12 12) u27 27) 28),(R Z5279 u114 114),(R u28 (R (R Z1415 u12 12) u27 27) 28),(R u28 (R (R Z1415 u12 12) u27 27) 28)⟩,⟨(R u109 Z2330 109),Z6166,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3500,Z7827,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3517,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z754,Z4432,Z754,Z754⟩,⟨(R Z1469 u61 61),(R Z5298 u114 114),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R u109 Z2344 109) u125 125),Z6206,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3760,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z941 u27 27),(R (R Z4685 u114 114) u124 124),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u65 Z1701 65),(R Z5436 u27 27),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2656,Z6772,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z368 71),Z4088,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1075,Z4980,Z1075,Z1075⟩,⟨(R (R Z1948 u46 46) u54 54),Z5608,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2852,Z6988,Z2852,Z2852⟩⟩,⟨⟨(R u76 Z583 76),Z4260,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1220,Z5118,Z1220,Z1220⟩,⟨(R Z2159 u46 46),(R Z5809 u124 124),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u126 Z3204 126),Z7483,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3570,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u76 Z797 76),Z4528,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u62 Z1510 62),(R (R Z5325 u27 27) u124 124),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u63 Z2420 63),Z6374,(R u63 Z2420 63),(R u63 Z2420 63)⟩⟩,⟨⟨Z289,Z3824,Z289,Z289⟩,⟨Z971,(R Z4724 u124 124),Z971,Z971⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5470 u27 27),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u52 (R u36 Z2674 36) 52),Z6851,(R u52 (R u36 Z2674 36) 52),(R u52 (R u36 Z2674 36) 52)⟩⟩,⟨⟨(R u65 Z430 65),Z4124,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1112,Z5018,Z1112,Z1112⟩,⟨Z1973,Z5643,Z1973,Z1973⟩,⟨Z2908,Z7076,Z2908,Z2908⟩⟩,⟨⟨(R u109 Z635 109),Z4294,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u57 Z1242 57),Z5174,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,(R Z5866 u124 124),Z2207,Z2207⟩,⟨Z3335,Z7597,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3613,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z845 65),Z4574,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1585,Z5363,Z1585,Z1585⟩,⟨Z2482,Z6514,Z2482,Z2482⟩⟩,⟨⟨(R u7 Z314 7),Z3877,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u52 (R u28 Z988 28) 52),Z4928,(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,⟨(R u52 (R u36 Z1821 36) 52),Z5511,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6892,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z477 76),Z4179,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u7 Z1143 7),(R Z5054 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u36 Z2041 36),(R Z5740 u114 114),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7274,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z679,(R Z4328 u27 27),Z679,Z679⟩,⟨Z1293,(R Z5206 u124 124),Z1293,Z1293⟩,⟨Z2236,Z6018,Z2236,Z2236⟩,⟨Z3390,Z7673,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3677,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z885,(R Z4651 u114 114),Z885,Z885⟩,⟨(R Z1630 u64 64),(R Z5397 u114 114),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u121 Z2547 121),Z6650,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4055,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1032,(R Z4950 u124 124),Z1032,Z1032⟩,⟨(R u52 (R u36 Z1837 36) 52),(R Z5566 u114 114),(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨(R u126 Z2800 126),Z6937,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R Z519 u27 27),Z4220,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1193,Z5085,Z1193,Z1193⟩,⟨(R u57 Z2091 57),(R Z5774 u114 114),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7379,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4364 u27 27) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1386,Z5243,Z1386,Z1386⟩,⟨(R u36 Z2259 36),Z6106,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3456,Z7778,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3527,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z774,(R Z4446 u114 114),Z774,Z774⟩,⟨Z1484,(R Z5305 u124 124),Z1484,Z1484⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6262,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩⟩,⟨⟨Z261,Z3775,Z261,Z261⟩,⟨Z947,Z4694,Z947,Z947⟩,⟨Z1712,(R Z5440 u27 27),Z1712,Z1712⟩,⟨(R Z2660 u116 116),Z6792,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z387,(R Z4099 u114 114),Z387,Z387⟩,⟨Z1081,(R Z4985 u114 114),Z1081,Z1081⟩,⟨Z1952,(R Z5615 u124 124),Z1952,Z1952⟩,⟨(R (R Z2872 u103 103) u127 127),Z7012,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z4271,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1224,Z5123,Z1224,Z1224⟩,⟨Z2171,(R Z5839 u114 114),Z2171,Z2171⟩,⟨(R u63 Z3231 63),Z7506,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3585,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u76 Z801 76),Z4540,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u62 Z1518 62),(R Z5334 u114 114),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2434,Z6406,Z2434,Z2434⟩⟩,⟨⟨Z293,Z3830,Z293,Z293⟩,⟨(R u28 Z975 28),Z4908,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1765,(R Z5478 u27 27),Z1765,Z1765⟩,⟨(R u52 (R u36 Z2678 36) 52),Z6864,(R u52 (R u36 Z2678 36) 52),(R u52 (R u36 Z2678 36) 52)⟩⟩,⟨⟨Z447,(R Z4132 u27 27),Z447,Z447⟩,⟨Z1121,Z5025,Z1121,Z1121⟩,⟨(R u7 Z1981 7),Z5708,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2926 u116 116) u128 128),Z7089,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z646,Z4300,Z646,Z646⟩,⟨(R u121 Z1268 121),(R Z5180 u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2217,Z5962,Z2217,Z2217⟩,⟨Z3353,Z7614,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3620,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z853 65),(R Z4584 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1601 u127 127),Z5369,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2491,Z6570,Z2491,Z2491⟩⟩,⟨⟨(R u71 Z318 71),Z3881,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z999,Z4934,Z999,Z999⟩,⟨(R u36 Z1825 36),Z5518,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2748,Z6896,Z2748,Z2748⟩⟩,⟨⟨(R u76 Z481 76),Z4192,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u7 Z1149 7),Z5069,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u36 Z2048 36),(R Z5748 u124 124),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u121 Z2953 121),Z7289,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z691,(R Z4342 u27 27),Z691,Z691⟩,⟨Z1305,(R (R Z5216 u27 27) u114 114),Z1305,Z1305⟩,⟨Z2240,Z6038,Z2240,Z2240⟩,⟨Z3425,Z7705,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3710,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z901,Z4659,Z901,Z901⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5404 u114 114),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R Z2556 u114 114),Z6698,(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨(R u7 Z340 7),Z4060,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1050,(R Z4956 u27 27),Z1050,Z1050⟩,⟨(R Z1897 u45 45),(R Z5573 u114 114),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u126 Z2813 126),Z6953,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4232 u114 114),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1203,(R Z5093 u27 27),Z1203,Z1203⟩,⟨(R u121 Z2117 121),Z5780,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7405,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z723 7),Z4383,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1391 u92 92),Z5263,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u76 Z2281 76),Z6126,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3471,Z7798,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3545,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z785 76),Z4452,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5316 u27 27),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u126 Z2386 126),Z6318,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨Z269,Z3783,Z269,Z269⟩,⟨Z958,(R Z4703 u124 124),Z958,Z958⟩,⟨(R u36 Z1724 36),(R Z5459 u27 27),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R Z2664 u116 116),Z6812,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u1 Z401 1),Z4106,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1093,(R Z4989 u124 124),Z1093,Z1093⟩,⟨Z1960,(R Z5623 u124 124),Z1960,Z1960⟩,⟨(R (R Z2877 u103 103) u127 127),Z7026,(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z4278,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1228,Z5150,Z1228,Z1228⟩,⟨Z2185,(R Z5848 u124 124),Z2185,Z2185⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7511,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3593,Z35,Z35⟩,⟨Z808,Z4556,Z808,Z808⟩,⟨Z1555,Z5341,Z1555,Z1555⟩,⟨Z2459,Z6434,Z2459,Z2459⟩⟩,⟨⟨Z297,Z3854,Z297,Z297⟩,⟨(R u52 (R u28 Z979 28) 52),Z4916,(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,⟨Z1791,(R (R Z5492 u27 27) u124 124),Z1791,Z1791⟩,⟨(R u52 (R u36 Z2682 36) 52),Z6878,(R u52 (R u36 Z2682 36) 52),(R u52 (R u36 Z2682 36) 52)⟩⟩,⟨⟨Z459,Z4154,Z459,Z459⟩,⟨(R Z1127 u94 94),(R Z5040 u124 124),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1990 7),Z5714,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2933 57),Z7148,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z657,(R Z4305 u124 124),Z657,Z657⟩,⟨(R u121 Z1276 121),(R Z5188 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2223,Z5982,Z2223,Z2223⟩,⟨Z3373,Z7639,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3649,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z864,(R Z4599 u114 114),Z864,Z864⟩,⟨(R Z1605 u127 127),(R Z5376 u114 114),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2504 u128 128),Z6606,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u71 Z324 71),Z3885,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1018 u92 92) u116 116),Z4939,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u36 Z1829 36),Z5544,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2758,Z6917,Z2758,Z2758⟩⟩,⟨⟨Z485,Z4200,Z485,Z485⟩,⟨(R u71 Z1165 71),Z5075,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2076,Z5756,Z2076,Z2076⟩,⟨(R u121 Z2961 121),Z7308,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4348 u27 27) u114 114),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5222,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u36 Z2244 36),Z6066,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3443,Z7714,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3716,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R Z912 u114 114),(R Z4674 u114 114),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u1 Z1666 1),(R Z5413 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,Z6719,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z344 7),Z4068,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1058,(R (R Z4964 u27 27) u124 124),Z1058,Z1058⟩,⟨(R u109 Z1914 109),Z5581,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R u63 Z2827 63),Z6973,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z538,Z4243,Z538,Z538⟩,⟨Z1208,(R Z5099 u27 27),Z1208,Z1208⟩,⟨(R u121 Z2125 121),(R Z5796 u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3032 57),Z7453,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4400 u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u28 Z1407 28),(R Z5271 u114 114),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u109 Z2325 109),Z6150,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3489,Z7809,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3550,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z791 76),(R Z4461 u124 124),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1499 u125 125),(R (R Z5321 u27 27) u114 114),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2393 126),Z6346,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨Z285,Z3806,Z285,Z285⟩,⟨Z967,Z4712,Z967,Z967⟩,⟨Z1743,(R Z5466 u27 27),Z1743,Z1743⟩,⟨(R u52 (R u36 Z2669 36) 52),Z6823,(R u52 (R u36 Z2669 36) 52),(R u52 (R u36 Z2669 36) 52)⟩⟩,⟨⟨(R u65 Z422 65),Z4112,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1102 u54 54),(R Z5010 u124 124),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z1966,(R Z5638 u114 114),Z1966,Z1966⟩,⟨Z2888,Z7062,Z2888,Z2888⟩⟩,⟨⟨Z628,(R Z4289 u114 114),Z628,Z628⟩,⟨Z1232,Z5158,Z1232,Z1232⟩,⟨Z2189,(R Z5857 u114 114),Z2189,Z2189⟩,⟨Z3322,Z7533,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3606,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z823 1),(R Z4566 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1580,(R Z5346 u114 114),Z1580,Z1580⟩,⟨(R (R Z2475 u46 46) u64 64),Z6466,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),Z3873,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u28 Z984 28),Z4923,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R Z1816 u100 100) u103 103),(R (R (R Z5497 u27 27) u114 114) u124 124),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u52 (R u36 Z2686 36) 52),Z6887,(R u52 (R u36 Z2686 36) 52),(R u52 (R u36 Z2686 36) 52)⟩⟩,⟨⟨(R u76 Z470 76),Z4170,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u7 Z1135 7),(R (R Z5045 u114 114) u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),(R Z5732 u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2941 57),Z7262,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z675 u46 46),(R Z4316 u27 27),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1282,Z5198,Z1282,Z1282⟩,⟨Z2232,Z6002,Z2232,Z2232⟩,⟨Z3384,Z7659,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z88,Z3671,Z88,Z88⟩,⟨Z877,Z4610,Z877,Z877⟩,⟨(R u28 Z1612 28),Z5385,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u57 Z2509 57),Z6626,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z330 71),Z3947,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1022 u92 92) u116 116),Z4945,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u36 Z1833 36),(R Z5549 u124 124),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R Z2767 u125 125),Z6925,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z4211,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u71 Z1172 71),Z5081,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2080 u103 103),(R Z5768 u114 114),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2965,Z7336,Z2965,Z2965⟩⟩,⟨⟨(R u7 Z707 7),(R Z4358 u27 27),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1379,Z5237,Z1379,Z1379⟩,⟨(R u36 Z2250 36),Z6086,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3449,Z7770,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3756,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z916 u114 114),(R Z4680 u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u65 Z1694 65),(R (R Z5429 u27 27) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2632,Z6748,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z364 71),Z4082,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1070,(R Z4973 u114 114),Z1070,Z1070⟩,⟨Z1928,Z5601,Z1928,Z1928⟩,⟨Z2837,Z6977,Z2837,Z2837⟩⟩,⟨⟨(R u76 Z576 76),(R Z4248 u124 124),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1213,Z5111,Z1213,Z1213⟩,⟨Z2138,(R Z5802 u114 114),Z2138,Z2138⟩,⟨(R (R Z3069 u124 124) u127 127),Z7464,(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨(R u71 Z746 71),Z4412,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u28 (R (R Z1419 u12 12) u27 27) 28),Z5281,(R u28 (R (R Z1419 u12 12) u27 27) 28),(R u28 (R (R Z1419 u12 12) u27 27) 28)⟩,⟨(R u109 Z2334 109),Z6170,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3501,Z7845,Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42870 ok42870)
