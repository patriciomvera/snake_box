import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s32847 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3187075) (lf 155653) (lf 155653)) (node (lf 10773132750418740527108) (lf 128655746220096) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12175256455500754599946) (lf 1130534361507938372) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 131407411994799)) (node (node (lf 7379382255801213173892) (lf 15033524320) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 95119232770189) (lf 8855419057754612645974) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353737) (lf 7231889365801174908940) (lf 132506252353737) (lf 132506252353737)) (lf 16577650871)) (node (node (lf 1543675923) (lf 119856968712216) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 1130494775330652172) (lf 12282388627) (lf 12282388627)) (node (lf 1126021967331803290) (lf 96768029491236) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3244303)) (node (node (lf 10404368998033136959498) (lf 9150449850652492824628) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115691421873) (lf 1103500666968145956) (lf 106115691421873) (lf 106115691421873)) (node (lf 61029808136231) (lf 114362765934666) (lf 61029808136231) (lf 61029808136231)) (lf 3195205))) (node (node (node (lf 1335431) (lf 1026904287253135384) (lf 1335431) (lf 1335431)) (node (lf 125906229436549) (lf 125357748158536) (lf 125906229436549) (lf 125906229436549)) (node (lf 14027415693) (lf 1130534362850115672) (lf 14027415693) (lf 14027415693)) (lf 132507191877809)) (node (node (lf 11611021453) (lf 981902375571374166) (lf 11611021453) (lf 11611021453)) (node (lf 7449468967) (lf 8855491117547673960538) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215052822) (lf 909804095509413900) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 2105581)) (node (node (lf 1243006692703223812) (lf 8855446045267516456984) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 34638307581975) (lf 1130500273425743892) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245099679) (lf 118758396592166) (lf 122610245099679) (lf 122610245099679)) (lf 3490073)) (node (node (lf 2080595991) (lf 8486484157588052852788) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 16443064362) (lf 13624713411) (lf 13624713411)) (node (lf 2040037) (lf 7969903271426765963326) (lf 2040037) (lf 2040037)) (lf 3244369))) (node (node (node (lf 4630618117) (lf 12080021515) (lf 4630618117) (lf 4630618117)) (node (lf 1368229) (lf 8855491107652069310536) (lf 1368229) (lf 1368229)) (node (lf 6376005711) (lf 96766150443016) (lf 6376005711) (lf 6376005711)) (lf 2007251)) (node (node (lf 1187979) (lf 1035951068926492768) (lf 1187979) (lf 1187979)) (node (lf 62125695672337) (lf 9150666053121420951658) (lf 62125695672337) (lf 62125695672337)) (node (lf 48934106505241) (lf 8191327227616722354196) (lf 48934106505241) (lf 48934106505241)) (lf 17248821441)) (node (node (lf 84023517546408279781031942) (lf 8043681230626878980140) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 172627486654490) (lf 1130507970141470742) (lf 172627486654490) (lf 172627486654490)) (node (lf 17248821471) (lf 130853293113386) (lf 17248821471) (lf 17248821471)) (lf 3244331)) (node (node (lf 1302681) (lf 8486403093894271664182) (lf 1302681) (lf 1302681)) (node (lf 56630151028807) (lf 1103496269726875696) (lf 56630151028807) (lf 56630151028807)) (lf 9224444023324234498250) (lf 3457381))) (node (node (node (lf 188423) (lf 1116998268757737479) (lf 188423) (lf 188423)) (node (lf 129204227498147) (lf 128657893703776) (lf 129204227498147) (lf 129204227498147)) (node (lf 62127843434569) (lf 7969876220142187741192) (lf 62127843434569) (lf 62127843434569)) (lf 2023543)) (node (node (lf 1140957193) (lf 100065759117336) (lf 1140957193) (lf 1140957193)) (node (lf 106114751766673) (lf 1130507969201946632) (lf 106114751766673) (lf 106114751766673)) (node (lf 1117015867454570696) (lf 7969849206241004863510) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3547567)) (node (node (lf 1261056275853262856) (lf 8634058105779951190060) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 516151) (lf 137999044624410) (lf 516151) (lf 516151)) (node (lf 15504007363) (lf 12751257662) (lf 15504007363) (lf 15504007363)) (lf 3359031)) (node (node (lf 2617548835) (lf 8486511180285328752694) (lf 2617548835) (lf 2617548835)) (node (lf 44535120437257) (lf 16443490398) (lf 44535120437257) (lf 44535120437257)) (lf 62129856929895) (lf 3408241)))) (node (node (node (node (lf 286731) (lf 3383707) (lf 286731) (lf 286731)) (node (lf 15369281699) (lf 8486484164185122619456) (lf 15369281699) (lf 15369281699)) (node (lf 13893198019) (lf 134705073340486) (lf 13893198019) (lf 13893198019)) (lf 1080995317913600174)) (node (node (lf 614411) (lf 15435874311) (lf 614411) (lf 614411)) (node (lf 8707709976289488486540) (lf 9150593984532266614870) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107619411) (lf 7674638245168773726220) (lf 6107619411) (lf 6107619411)) (lf 25233924214)) (node (node (lf 10134659219) (lf 128653061865496) (lf 10134659219) (lf 10134659219)) (node (lf 169328347856932) (lf 16845471756) (lf 169328347856932) (lf 169328347856932)) (node (lf 1826911) (lf 11006427172) (lf 1826911) (lf 1826911)) (lf 3178773)) (node (node (lf 1269909) (lf 117659824472116) (lf 1269909) (lf 1269909)) (node (lf 17248559295) (lf 1130500274633703462) (lf 17248559295) (lf 17248559295)) (node (lf 16577847527) (lf 118761215164496) (lf 16577847527) (lf 16577847527)) (lf 3227975))) (node (node (node (lf 1597579) (lf 1080947482781679640) (lf 1597579) (lf 1597579)) (node (lf 10846928735012479320070) (lf 136352864600136) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15906513093) (lf 7969624018563054534664) (lf 15906513093) (lf 15906513093)) (lf 17248952529)) (node (node (lf 1417357) (lf 1035945568885194763) (lf 1417357) (lf 1417357)) (node (lf 12819243183) (lf 9150612004428334268512) (lf 12819243183) (lf 12819243183)) (node (lf 135804250415255) (lf 90169885884436) (lf 135804250415255) (lf 135804250415255)) (lf 1941693)) (node (node (lf 99516071190675) (lf 98967589650476) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015642841239) (lf 137998641971220) (lf 105015642841239) (lf 105015642841239)) (node (lf 1008928926708908190) (lf 7969930279830390702118) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3326235)) (node (node (lf 6375596055) (lf 7896071254737473241142) (lf 6375596055) (lf 6375596055)) (node (lf 15235375299) (lf 138000118366250) (lf 15235375299) (lf 15235375299)) (node (lf 2040009) (lf 936856480001867844) (lf 2040009) (lf 2040009)) (lf 3408215))) (node (node (node (lf 10000343173) (lf 1008906381149601846) (lf 10000343173) (lf 10000343173)) (node (lf 1450149) (lf 126458199326806) (lf 1450149) (lf 1450149)) (node (lf 7449731147) (lf 9127378952) (lf 7449731147) (lf 7449731147)) (lf 2023635)) (node (node (lf 1695889) (lf 1117018061242564708) (lf 1695889) (lf 1695889)) (node (lf 11216124826914795126800) (lf 1130485978969063432) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526963769369) (lf 90170020102166) (lf 66526963769369) (lf 66526963769369)) (lf 3195139)) (node (node (lf 118209782210711) (lf 8633977040986658373676) (lf 118209782210711) (lf 118209782210711)) (node (lf 1581245) (lf 1130517865746268182) (lf 1581245) (lf 1581245)) (node (lf 17248821457) (lf 8191327239711350259754) (lf 17248821457) (lf 17248821457)) (lf 3391789)) (node (node (lf 15100797081) (lf 123157516910646) (lf 15100797081) (lf 15100797081)) (node (lf 98531217785703672605851654) (lf 1130534360165761072) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 9224444022773874507946) (lf 3424615))) (node (node (node (lf 1237127) (lf 1026930675263766600) (lf 1237127) (lf 1237127)) (node (lf 1053937981860438154) (lf 128658162139236) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 12396716465226540187664) (lf 7969930263337716285448) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 8121147447)) (node (node (lf 5435957257) (lf 8855256894083166552088) (lf 5435957257) (lf 5435957257)) (node (lf 16174817457) (lf 1103492968507588616) (lf 16174817457) (lf 16174817457)) (node (lf 9150593986187843141784) (lf 91269800181786) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3227913)) (node (node (lf 119307280507029) (lf 9150611975841031946284) (lf 119307280507029) (lf 119307280507029)) (node (lf 864796144030826654) (lf 1130525562596212762) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 8634112179769926238370) (lf 122058542137406) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391803)) (node (node (lf 11476967587) (lf 109964048269376) (lf 11476967587) (lf 11476967587)) (node (lf 14027399365) (lf 1130511271360757822) (lf 14027399365) (lf 14027399365)) (lf 62129856897071) (lf 3539313)))) (node (node (node (node (lf 548899) (lf 3539327) (lf 548899) (lf 548899)) (node (lf 12148121765) (lf 8634085138372831739968) (lf 12148121765) (lf 12148121765)) (node (lf 15772246211) (lf 1130522267282505802) (lf 15772246211) (lf 15772246211)) (lf 62129856716849)) (node (node (lf 1663115) (lf 16107044871) (lf 1663115) (lf 1663115)) (node (lf 3288719403) (lf 8412724223781565628506) (lf 3288719403) (lf 3288719403)) (node (lf 14430134419) (lf 111060070252556) (lf 14430134419) (lf 14430134419)) (lf 17249018073)) (node (node (lf 10403111059) (lf 8265105198911463276568) (lf 10403111059) (lf 10403111059)) (node (lf 103915996881045) (lf 1130514566540247052) (lf 103915996881045) (lf 103915996881045)) (node (lf 6376087639) (lf 8781505953182282924068) (lf 6376087639) (lf 6376087639)) (lf 3326229)) (node (node (lf 12684845205) (lf 126455917625396) (lf 12684845205) (lf 12684845205)) (node (lf 1597507) (lf 1130511269750145062) (lf 1597507) (lf 1597507)) (node (lf 1892581) (lf 130856380121176) (lf 1892581) (lf 1892581)) (lf 3162443))) (node (node (node (lf 7158066364012550996100) (lf 981879282806915079) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 8412697192288196706376) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129756332376260) (lf 7453160220494521352200) (lf 129756332376260) (lf 129756332376260)) (lf 9445818464107209818288)) (node (node (lf 647185) (lf 1008926172627337306) (lf 647185) (lf 647185)) (node (lf 16040452267) (lf 9150639026026098540640) (lf 16040452267) (lf 16040452267)) (node (lf 1108004270019068054) (lf 107762072190996) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 210014640652350)) (node (node (lf 99516071190661) (lf 7379517379178834346028) (lf 99516071190661) (lf 99516071190661)) (node (lf 1107989974220161190) (lf 1130534358286712852) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510338137) (lf 7969786166841337839658) (lf 6510338137) (lf 6510338137)) (lf 3162407)) (node (node (lf 1564831) (lf 8486367065097252634678) (lf 1564831) (lf 1564831)) (node (lf 11953940559313576148996) (lf 1130525563669954602) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1630363545429098570) (lf 8191291225207982391364) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3342681))) (node (node (node (lf 11074117765) (lf 1116992772206690358) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 123159932829786) (lf 1400875) (lf 1400875)) (node (lf 14027448523) (lf 122054918258696) (lf 14027448523) (lf 14027448523)) (lf 2056371)) (node (node (lf 1302663) (lf 1117024658312331376) (lf 1302663) (lf 1302663)) (node (lf 11879702701) (lf 1103473177297993736) (lf 11879702701) (lf 11879702701)) (node (lf 12691900403601495359512) (lf 104463671476246) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3260675)) (node (node (lf 7896026205551489900678) (lf 125355869110316) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564735) (lf 1130493676758532122) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 111062486171696) (lf 7181475939) (lf 7181475939)) (lf 3211569)) (node (node (lf 1843353) (lf 131953610063926) (lf 1843353) (lf 1843353)) (node (lf 1646665) (lf 2007110) (lf 1646665) (lf 1646665)) (lf 15906726061) (lf 3391851))) (node (node (node (lf 79791760533807327459983364) (lf 1053952273296474184) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055131685) (lf 131956831289446) (lf 26941055131685) (lf 26941055131685)) (node (lf 16174948559) (lf 693631313126834188) (lf 16174948559) (lf 16174948559)) (lf 7986798679)) (node (node (lf 11879456909) (lf 8486367048604578218008) (lf 11879456909) (lf 11879456909)) (node (lf 3691421747) (lf 1103500665089097736) (lf 3691421747) (lf 3691421747)) (node (lf 6376087579) (lf 114359544709146) (lf 6376087579) (lf 6376087579)) (lf 3178765)) (node (node (lf 10268876937) (lf 8855491092258906521644) (lf 10268876937) (lf 10268876937)) (node (lf 864796144030826654) (lf 1130500274499485732) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 195719848542244) (lf 114362363281476) (lf 195719848542244) (lf 195719848542244)) (lf 3350935)) (node (node (lf 12013887651) (lf 8412616123096857378880) (lf 12013887651) (lf 12013887651)) (node (lf 13490495625) (lf 1130525565012131902) (lf 13490495625) (lf 13490495625)) (lf 61030076833839) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 900803497418096664) (lf 1204357) (lf 1204357)) (node (lf 15369412773) (lf 9150666030031676768320) (lf 15369412773) (lf 15369412773)) (node (lf 129207314768067) (lf 1130522267685158992) (lf 129207314768067) (lf 129207314768067)) (lf 16175194349)) (node (node (lf 9887652990688889487364) (lf 16643981319) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3154468903) (lf 8634103167064992415834) (lf 3154468903) (lf 3154468903)) (node (lf 52232775721031) (lf 7674701295563557027852) (lf 52232775721031) (lf 52232775721031)) (lf 2105595)) (node (node (lf 1220629) (lf 8265123213309972791320) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 1130534357749841932) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 105784551419033653416149022) (lf 107763280150566) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3277079)) (node (node (lf 1548429) (lf 8043744285419708792884) (lf 1548429) (lf 1548429)) (node (lf 5033746499) (lf 1130522264866586662) (lf 5033746499) (lf 5033746499)) (node (lf 2040039) (lf 7969876249829001691198) (lf 2040039) (lf 2040039)) (lf 3293515))) (node (node (node (lf 2483101701) (lf 1116987274648551468) (lf 2483101701) (lf 2483101701)) (node (lf 127005875298467) (lf 8634103157169387765832) (lf 127005875298467) (lf 127005875298467)) (node (lf 129756332327052) (lf 90169080578056) (lf 129756332327052) (lf 129756332327052)) (lf 1666396739890462770)) (node (node (lf 385055) (lf 1053962168901124186) (lf 385055) (lf 385055)) (node (lf 8781505959783715651750) (lf 9150666049822886068324) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53332287348809) (lf 118757188632596) (lf 53332287348809) (lf 53332287348809)) (lf 17249018081)) (node (node (lf 47832447000599) (lf 105564659515436) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653868811560468630) (lf 1130496975025029142) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025179345) (lf 111062083518506) (lf 123710025179345) (lf 123710025179345)) (lf 3309863)) (node (node (lf 14966579355) (lf 109963377180726) (lf 14966579355) (lf 14966579355)) (node (lf 15369576645) (lf 1130507971886301232) (lf 15369576645) (lf 15369576645)) (node (lf 131407546245347) (lf 999917870841004102) (lf 131407546245347) (lf 131407546245347)) (lf 3342687))) (node (node (node (lf 13221798021) (lf 12886007872) (lf 13221798021) (lf 13221798021)) (node (lf 7181000739) (lf 131956025983066) (lf 7181000739) (lf 7181000739)) (node (lf 16040714443) (lf 7674701293364533772296) (lf 16040714443) (lf 16040714443)) (lf 9224480056518695862450)) (node (node (lf 1695903) (lf 8855211858086892765208) (lf 1695903) (lf 1695903)) (node (lf 16174686383) (lf 1130500272620437512) (lf 16174686383) (lf 16174686383)) (node (lf 136903762043081) (lf 114359276273686) (lf 136903762043081) (lf 136903762043081)) (lf 3350935)) (node (node (lf 48929945346069) (lf 136350985551916) (lf 48929945346069) (lf 48929945346069)) (node (lf 35738356211743) (lf 16442933274) (lf 35738356211743) (lf 35738356211743)) (node (lf 15772459235) (lf 7674701315354766327856) (lf 15772459235) (lf 15772459235)) (lf 3391797)) (node (node (lf 15101075609) (lf 9150548930943806783542) (lf 15101075609) (lf 15101075609)) (node (lf 48933703852103) (lf 16443375696) (lf 48933703852103) (lf 48933703852103)) (lf 1941733) (lf 3244399))) (node (node (node (lf 10268778629) (lf 14362435670) (lf 10268778629) (lf 10268778629)) (node (lf 1351106279510458404) (lf 136355548954736) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027399313) (lf 7969732107153134878732) (lf 14027399313) (lf 14027399313)) (lf 16712130775)) (node (node (lf 1450129) (lf 8412616101106624823320) (lf 1450129) (lf 1450129)) (node (lf 12282405043) (lf 1130534357481406472) (lf 12282405043) (lf 12282405043)) (node (lf 122610245001371) (lf 91270471270436) (lf 122610245001371) (lf 122610245001371)) (lf 3293453)) (node (node (lf 972861642219094152) (lf 7379562419573154644020) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 175926223028272) (lf 134701180829732) (lf 175926223028272) (lf 175926223028272)) (node (lf 15906676933) (lf 13959299142) (lf 15906676933) (lf 15906676933)) (lf 3473729)) (node (node (lf 29140078338083) (lf 119859653066816) (lf 29140078338083) (lf 29140078338083)) (node (lf 14564270217) (lf 138001863196740) (lf 14564270217) (lf 14564270217)) (lf 132507192090855) (lf 3449251))))) (node (node (node (node (node (lf 286725) (lf 3219847) (lf 286725) (lf 286725)) (node (lf 10773348923200854310916) (lf 131954281152576) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12175328513094792527882) (lf 138002265882694) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 1080995317913796814)) (node (node (lf 106507) (lf 15301927012) (lf 106507) (lf 106507)) (node (lf 6936768500368374268044) (lf 9150566962934502342742) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709085524113) (lf 7969759128750899150860) (lf 123709085524113) (lf 123709085524113)) (lf 1117028512710705334)) (node (node (lf 1812111379) (lf 123155503644696) (lf 1812111379) (lf 1812111379)) (node (lf 819754100241744018) (lf 1130496974353940492) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1126020317460381850) (lf 7010555471708161441828) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3260687)) (node (node (lf 14698143899) (lf 109963242962996) (lf 14698143899) (lf 14698143899)) (node (lf 12953575613) (lf 1130525563267301412) (lf 12953575613) (lf 12953575613)) (node (lf 13208400242012121219142) (lf 118760812511306) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3342661))) (node (node (node (lf 1597575) (lf 1035911486507892760) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 126457259802696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15906463941) (lf 1130534363252768862) (lf 15906463941) (lf 15906463941)) (lf 16175177937)) (node (node (lf 11610988677) (lf 1008923973335646294) (lf 11610988677) (lf 11610988677)) (node (lf 7449600047) (lf 8486529217773582450784) (lf 7449600047) (lf 7449600047)) (node (lf 119311441748119) (lf 999876089399001100) (lf 119311441748119) (lf 119311441748119)) (lf 2105533)) (node (node (lf 1243022085866012676) (lf 9150593950447406153752) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 65424633159703) (lf 16442884116) (lf 65424633159703) (lf 65424633159703)) (node (lf 1008928926708973774) (lf 122056931524646) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3162395)) (node (node (lf 4228112411) (lf 8855419039062914973748) (lf 4228112411) (lf 4228112411)) (node (lf 14161584323) (lf 16845717546) (lf 14161584323) (lf 14161584323)) (node (lf 1876169) (lf 7969930293024530235454) (lf 1876169) (lf 1876169)) (lf 3293521))) (node (node (node (lf 2483200005) (lf 900819990092513334) (lf 2483200005) (lf 2483200005)) (node (lf 1450151) (lf 119861129461846) (lf 1450151) (lf 1450151)) (node (lf 7449747535) (lf 7969786148149640167432) (lf 7449747535) (lf 7449747535)) (lf 2007219)) (node (node (lf 1187975) (lf 1080987065200279648) (lf 1187975) (lf 1187975)) (node (lf 62126769446929) (lf 1103458883646619656) (lf 62126769446929) (lf 62126769446929)) (node (lf 66526426882073) (lf 84672461881366) (lf 66526426882073) (lf 66526426882073)) (lf 1157561459784024256)) (node (node (lf 100615582834835) (lf 8265042159511796252716) (lf 100615582834835) (lf 100615582834835)) (node (lf 172626681348122) (lf 1130511268676403222) (lf 172626681348122) (lf 172626681348122)) (node (lf 141302345441489) (lf 7674701312056231444522) (lf 141302345441489) (lf 141302345441489)) (lf 3260715)) (node (node (lf 1581215) (lf 9150485880549023481910) (lf 1581215) (lf 1581215)) (node (lf 56630687899719) (lf 1130517867491098672) (lf 56630687899719) (lf 56630687899719)) (lf 9224444023324234498218) (lf 3539301))) (node (node (node (lf 319495) (lf 1116998270033264704) (lf 319495) (lf 319495)) (node (lf 129204361715875) (lf 131956428636256) (lf 129204361715875) (lf 129204361715875)) (node (lf 62128917192777) (lf 909801896486158344) (lf 62128917192777) (lf 62128917192777)) (lf 991351)) (node (node (lf 3288473613) (lf 7896026202248525037592) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607917) (lf 1103489669972656136) (lf 132504104607917) (lf 132504104607917)) (node (lf 1008925627905540248) (lf 8191210135125922136086) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3383707)) (node (node (lf 1261056275853246472) (lf 8855419034664868462636) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 516143) (lf 1130514567479771162) (lf 516143) (lf 516143)) (node (lf 15504007331) (lf 111063425695806) (lf 15504007331) (lf 15504007331)) (lf 3424567)) (node (node (lf 2885984291) (lf 8634085132875273601078) (lf 2885984291) (lf 2885984291)) (node (lf 48933166948361) (lf 16846143582) (lf 48933166948361) (lf 48933166948361)) (lf 7584211051) (lf 3441009)))) (node (node (node (node (lf 548875) (lf 3408255) (lf 548875) (lf 548875)) (node (lf 99517413499043) (lf 8634058116775067467840) (lf 99517413499043) (lf 99517413499043)) (node (lf 14698537163) (lf 138003608223814) (lf 14698537163) (lf 14698537163)) (lf 1080995317645164718)) (node (node (lf 1155211) (lf 15436144742) (lf 1155211) (lf 1155211)) (node (lf 8707709974640019669132) (lf 8634103164865969160278) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12470404365078690807826) (lf 7969786150348663422988) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 206716307161176)) (node (node (lf 10403094675) (lf 131951596797976) (lf 10403094675) (lf 10403094675)) (node (lf 169328347856916) (lf 1130507969470382092) (lf 169328347856916) (lf 169328347856916)) (node (lf 53332690034775) (lf 111061680865316) (lf 53332690034775) (lf 53332690034775)) (lf 3195157)) (node (node (lf 1269901) (lf 119858847760436) (lf 1269901) (lf 1269901)) (node (lf 12953559217) (lf 16443031590) (lf 12953559217) (lf 12953559217)) (node (lf 16040911015) (lf 122059750096976) (lf 16040911015) (lf 16040911015)) (lf 3260743))) (node (node (node (lf 1335443) (lf 11543085063) (lf 1335443) (lf 1335443)) (node (lf 10847144907794593103878) (lf 8043744296414825070664) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14027366541) (lf 81372987424776) (lf 14027366541) (lf 14027366541)) (lf 17248952497)) (node (node (lf 139275) (lf 1035945571368353878) (lf 139275) (lf 139275)) (node (lf 16040468655) (lf 8634112177562782056544) (lf 16040468655) (lf 16040468655)) (node (lf 1108007568621101266) (lf 91269397528596) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 1153058959936815292)) (node (node (lf 12147925139) (lf 8043591158634331406380) (lf 12147925139) (lf 12147925139)) (node (lf 105015642742935) (lf 1130514567077117972) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008928926440472734) (lf 8191327237512327004198) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3178789)) (node (node (lf 6375858207) (lf 8043645207327418089526) (lf 6375858207) (lf 6375858207)) (node (lf 1017928978064244931) (lf 1130514568553513002) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1117024664420122824) (lf 972885277557702724) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3178841))) (node (node (node (lf 11074084997) (lf 1026920779659116598) (lf 11074084997) (lf 11074084997)) (node (lf 1351817) (lf 128657222615126) (lf 1351817) (lf 1351817)) (node (lf 6375989319) (lf 111059801817096) (lf 6375989319) (lf 6375989319)) (lf 2023603)) (node (node (lf 1302667) (lf 1117019160485757030) (lf 1302667) (lf 1302667)) (node (lf 91882494649641645491191824) (lf 1130488177992351752) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 66526426767385) (lf 91269531746326) (lf 66526426767385) (lf 66526426767385)) (lf 3219847)) (node (node (lf 6715326495144419672198) (lf 117659287601196) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12685058221) (lf 1130522263792844822) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214564909264) (lf 104465416306736) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3457325)) (node (node (lf 15101075615) (lf 125356540198966) (lf 15101075615) (lf 15101075615)) (node (lf 98531217821732469624815622) (lf 16443228222) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16175177963) (lf 3457383))) (node (node (node (lf 1368199) (lf 1026930675532202056) (lf 1368199) (lf 1368199)) (node (lf 1053936882281627786) (lf 131956697071716) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 101553901350691461298454544) (lf 8191327221019652587528) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 974951)) (node (node (lf 5436219409) (lf 9150404799263056248856) (lf 5436219409) (lf 5436219409)) (node (lf 16174686353) (lf 1130514566271811592) (lf 16174686353) (lf 16174686353)) (node (lf 1117015867454455960) (lf 104463939911706) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3260681)) (node (node (lf 10268893321) (lf 8634112148975479734316) (lf 10268893321) (lf 10268893321)) (node (lf 105565935550638) (lf 1130534358689366042) (lf 105565935550638) (lf 105565935550638)) (node (lf 1876069) (lf 130854635290686) (lf 1876069) (lf 1876069)) (lf 3440955)) (node (node (lf 12013838499) (lf 7896107289032050409536) (lf 12013838499) (lf 12013838499)) (node (lf 114912455598217) (lf 138001460543550) (lf 114912455598217) (lf 114912455598217)) (lf 7584211023) (lf 3359091)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100064618266635) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611185285) (lf 9150611986836148224064) (lf 11611185285) (lf 11611185285)) (node (lf 15772377291) (lf 1130525565817438282) (lf 15772377291) (lf 15772377291)) (lf 202317723713616)) (node (node (lf 1155085) (lf 16107233392) (lf 1155085) (lf 1155085)) (node (lf 3288719399) (lf 8855446081551400173658) (lf 3288719399) (lf 3288719399)) (node (lf 14698569923) (lf 114358605185036) (lf 14698569923) (lf 14698569923)) (lf 1153058410315284696)) (node (node (lf 12013723795) (lf 8412679151501408124952) (lf 12013723795) (lf 12013723795)) (node (lf 1098981675319574692) (lf 1130517865075179532) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6376087583) (lf 93469628776486) (lf 6376087583) (lf 6376087583)) (lf 3162391)) (node (node (lf 12684845197) (lf 128654940913716) (lf 12684845197) (lf 12684845197)) (node (lf 4765294659) (lf 137999849930790) (lf 4765294659) (lf 4765294659)) (node (lf 16712081639) (lf 130856782774366) (lf 16712081639) (lf 16712081639)) (lf 3195211))) (node (node (node (lf 1089541) (lf 1035922481624170540) (lf 1089541) (lf 1089541)) (node (lf 12282290339) (lf 9150566955237920948296) (lf 12282290339) (lf 12282290339)) (node (lf 114362766885004) (lf 7969669054559328321544) (lf 114362766885004) (lf 114362766885004)) (lf 974947)) (node (node (lf 253963) (lf 1035947770123173978) (lf 253963) (lf 253963)) (node (lf 12819226791) (lf 9150666047623862812768) (lf 12819226791) (lf 12819226791)) (node (lf 1108007568621101206) (lf 9932685332) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 210014640521278)) (node (node (lf 12147925125) (lf 100067101294636) (lf 12147925125) (lf 12147925125)) (node (lf 1107989974220161174) (lf 1130488178931875862) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510338129) (lf 104465013653546) (lf 6510338129) (lf 6510338129)) (lf 3211559)) (node (node (lf 1826975) (lf 8633941017687197483062) (lf 1826975) (lf 1826975)) (node (lf 11953940559313576148996) (lf 1130534359763107882) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1630363545429098538) (lf 8191327254005001420868) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3195229))) (node (node (node (lf 13221601413) (lf 1116992772475125814) (lf 13221601413) (lf 13221601413)) (node (lf 58827026571307) (lf 125358956118106) (lf 58827026571307) (lf 58827026571307)) (node (lf 14966989007) (lf 130851011411976) (lf 14966989007) (lf 14966989007)) (lf 1859795)) (node (node (lf 1433735) (lf 94568200896536) (lf 1433735) (lf 1433735)) (node (lf 106114751783085) (lf 1130494775062216712) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709622509769) (lf 107762206408726) (lf 123709622509769) (lf 123709622509769)) (lf 3285391)) (node (node (lf 7896026205551422750854) (lf 126455380754476) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362592311) (lf 1130494776270176282) (lf 4362592311) (lf 4362592311)) (node (lf 7181492323) (lf 114361021104176) (lf 7181492323) (lf 7181492323)) (lf 3244337)) (node (node (lf 1581201) (lf 136351656640566) (lf 1581201) (lf 1581201)) (node (lf 44535120453701) (lf 2056262) (lf 44535120453701) (lf 44535120453701)) (lf 16175177957) (lf 3441003))) (node (node (node (lf 9740205138888510980100) (lf 1080973870792310856) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055131661) (lf 136354877866086) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085573321) (lf 90169349013516) (lf 123709085573321) (lf 123709085573321)) (lf 7986798647)) (node (node (lf 14026940557) (lf 109961363914776) (lf 14026940557) (lf 14026940557)) (node (lf 434227) (lf 1130522262853320712) (lf 434227) (lf 434227)) (node (lf 6107586635) (lf 118757591285786) (lf 6107586635) (lf 6107586635)) (lf 3195149)) (node (node (lf 14563877013) (lf 9150666019036560490540) (lf 14563877013) (lf 14563877013)) (node (lf 105015575691422) (lf 16443015204) (lf 105015575691422) (lf 105015575691422)) (node (lf 1603336999258325028) (lf 118760409858116) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3375425)) (node (node (lf 15235113123) (lf 8486403099391829803072) (lf 15235113123) (lf 15235113123)) (node (lf 14564335817) (lf 1103512763341062206) (lf 14564335817) (lf 14564335817)) (lf 7449960527) (lf 3375481)))) (node (node (node (node (lf 1335429) (lf 10201653272) (lf 1335429) (lf 1335429)) (node (lf 15369281669) (lf 117661166649416) (lf 15369281669) (lf 15369281669)) (node (lf 8634058124478159274122) (lf 1130525566220091472) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 17248952559)) (node (node (lf 1206988890464952330) (lf 16644104312) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 4228243499) (lf 8855464095949909688410) (lf 4228243499) (lf 4228243499)) (node (lf 52232775720983) (lf 8781505939988143390732) (lf 52232775720983) (lf 52232775720983)) (lf 2056429)) (node (node (lf 29138736029715) (lf 8412697165899917639704) (lf 29138736029715) (lf 29138736029715)) (node (lf 1098981675319459988) (lf 1130485979774369812) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 123710025195735) (lf 11140644902) (lf 123710025195735) (lf 123710025195735)) (lf 3293463)) (node (node (lf 12684796045) (lf 8265105214304626065460) (lf 12684796045) (lf 12684796045)) (node (lf 5570617411) (lf 1130525563401519142) (lf 5570617411) (lf 5570617411)) (node (lf 1892553) (lf 936853181466984510) (lf 1892553) (lf 1892553)) (lf 3342667))) (node (node (node (lf 4630585349) (lf 1116987274916986924) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 9150611991234194735176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695823) (lf 91268592222216) (lf 1695823) (lf 1695823)) (lf 2023669)) (node (node (lf 647199) (lf 1080983766396960858) (lf 647199) (lf 647199)) (node (lf 1450033) (lf 8855491124144743727206) (lf 1450033) (lf 1450033)) (node (lf 66526963769431) (lf 130851816718356) (lf 66526963769431) (lf 66526963769431)) (lf 17249018049)) (node (node (lf 84022336846697872777953286) (lf 8043645201829859950636) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228210715) (lf 1130500273559961622) (lf 4228210715) (lf 4228210715)) (node (lf 15101321433) (lf 114360618450986) (lf 15101321433) (lf 15101321433)) (lf 3326247)) (node (node (lf 12819095703) (lf 7896107283534492270646) (lf 12819095703) (lf 12819095703)) (node (lf 13490495621) (lf 134701986136112) (lf 13490495621) (lf 13490495621)) (node (lf 131407546245291) (lf 8191327257303536304202) (lf 131407546245291) (lf 131407546245291)) (lf 3375461))) (node (node (node (lf 7231862348606289805445) (lf 12885426187) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90068884478223274941366282) (lf 136354072559706) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040845519) (lf 7969849198544423469064) (lf 16040845519) (lf 16040845519)) (lf 2040053)) (node (node (lf 1695919) (lf 9150359763266782461976) (lf 1695919) (lf 1695919)) (node (lf 12953460909) (lf 16442785800) (lf 12953460909) (lf 12953460909)) (node (lf 119311441666201) (lf 118757322850326) (lf 119311441666201) (lf 119311441666201)) (lf 3449251)) (node (node (lf 48929945346057) (lf 8486466138791496826924) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362592311) (lf 16845586458) (lf 4362592311) (lf 4362592311)) (node (lf 15369789635) (lf 7969930285327948841008) (lf 15369789635) (lf 15369789635)) (lf 3424565)) (node (node (lf 15101075601) (lf 8265123229802647207990) (lf 15101075601) (lf 15101075601)) (node (lf 44535120453641) (lf 16846028880) (lf 44535120453641) (lf 44535120453641)) (lf 15906676909) (lf 3285391))) (node (node (node (lf 13490004101) (lf 14630838362) (lf 13490004101) (lf 13490004101)) (node (lf 1351104630041640972) (lf 8412697199984778100822) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16175079633) (lf 91268860657676) (lf 16175079633) (lf 16175079633)) (lf 16712130743)) (node (node (lf 1712273) (lf 8486403077401597247512) (lf 1712273) (lf 1712273)) (node (lf 12148170915) (lf 1130485979237498892) (lf 12148170915) (lf 12148170915)) (node (lf 120410684874907) (lf 93469494558756) (lf 120410684874907) (lf 120410684874907)) (lf 3326221)) (node (node (lf 1269787) (lf 105565196386356) (lf 1269787) (lf 1269787)) (node (lf 21475369022) (lf 137999715713060) (lf 21475369022) (lf 21475369022)) (node (lf 15369543845) (lf 14496235590) (lf 15369543845) (lf 15369543845)) (lf 3522881)) (node (node (lf 55528894275619) (lf 123158187999296) (lf 55528894275619) (lf 55528894275619)) (node (lf 972891882211803272) (lf 1130517868833275972) (lf 972891882211803272) (lf 972891882211803272)) (lf 132507192090831) (lf 3473785))))) (node (node (node (node (node (lf 548869) (lf 3416479) (lf 548869) (lf 548869)) (node (lf 11611185315) (lf 136352327729216) (lf 11611185315) (lf 11611185315)) (node (lf 12175328519692063694858) (lf 138002668585030) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 1080995317913796782)) (node (node (lf 221195) (lf 15301640203) (lf 221195) (lf 221195)) (node (lf 8707709976289488486564) (lf 8412724221582542372950) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8855446076609906933904) (lf 96766418878476) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 2039929)) (node (node (lf 5570207763) (lf 125354526933016) (lf 5570207763) (lf 5570207763)) (node (lf 1482805) (lf 1130500272888872972) (lf 1482805) (lf 1482805)) (node (lf 794715) (lf 7969786163542802956324) (lf 794715) (lf 794715)) (lf 3293455)) (node (node (lf 14698111123) (lf 8412616116499787612212) (lf 14698111123) (lf 14698111123)) (node (lf 12953575601) (lf 1130534359360454692) (lf 12953575601) (lf 12953575601)) (node (lf 13208400242012121219110) (lf 122059347443786) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3162439))) (node (node (node (lf 1204363) (lf 1053925885017407512) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 128656283091016) (lf 1368103) (lf 1368103)) (node (lf 13624713357) (lf 76974940848136) (lf 13624713357) (lf 13624713357)) (lf 16175177905)) (node (node (lf 1155205) (lf 1026938372113596502) (lf 1155205) (lf 1155205)) (node (lf 11879702699) (lf 8634103170363527299168) (lf 11879702699) (lf 11879702699)) (node (lf 135804653084887) (lf 8191327223218675843084) (lf 135804653084887) (lf 135804653084887)) (lf 2007277)) (node (node (lf 1243022086067363844) (lf 8634112137980363456536) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 11437512784544503578646) (lf 16845537300) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8265145767599913156766) (lf 130853024677926) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3195163)) (node (node (lf 6375596059) (lf 7379562420672666271798) (lf 6375596059) (lf 6375596059)) (node (lf 15235326147) (lf 1130507971483648042) (lf 15235326147) (lf 15235326147)) (node (lf 2040049) (lf 8191327250706466537534) (lf 2040049) (lf 2040049)) (lf 3342673))) (node (node (node (lf 4630683653) (lf 12214919222) (lf 4630683653) (lf 4630683653)) (node (lf 1368201) (lf 123159664394326) (lf 1368201) (lf 1368201)) (node (lf 5302214727) (lf 104462731952136) (lf 5302214727) (lf 5302214727)) (lf 2056439)) (node (node (lf 1302673) (lf 1117015861950873696) (lf 1302673) (lf 1302673)) (node (lf 11215908654132681342992) (lf 1130480481410842632) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526963769417) (lf 7010456384819777716246) (lf 66526963769417) (lf 66526963769417)) (lf 3162371)) (node (node (lf 118209782161559) (lf 8412616112101741101100) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953559221) (lf 137998776188950) (lf 12953559221) (lf 12953559221)) (node (lf 15101272273) (lf 7969849217236121141290) (lf 15101272273) (lf 15101272273)) (lf 3309867)) (node (node (lf 1843359) (lf 117659958689846) (lf 1843359) (lf 1843359)) (node (lf 56630687948871) (lf 1130522265537675312) (lf 56630687948871) (lf 56630687948871)) (lf 9224444023324234301610) (lf 3359079))) (node (node (node (lf 581639) (lf 13422878792) (lf 581639) (lf 581639)) (node (lf 783720904639398026) (lf 136354475212896) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 53331750363153) (lf 936823494653034504) (lf 53331750363153) (lf 53331750363153)) (lf 8121147495)) (node (node (lf 5435957261) (lf 8412535036313332006936) (lf 5435957261) (lf 5435957261)) (node (lf 132503030833297) (lf 134699301781512) (lf 132503030833297) (lf 132503030833297)) (node (lf 1117015867454570648) (lf 7969930271034297679894) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3178761)) (node (node (lf 10268893333) (lf 8412724198492798189612) (lf 10268893333) (lf 10268893333)) (node (lf 106115691372719) (lf 1130517866014703642) (lf 106115691372719) (lf 106115691372719)) (node (lf 15772442819) (lf 114361960628286) (lf 15772442819) (lf 15772442819)) (lf 3522871)) (node (node (lf 2886000675) (lf 9150593966940080570422) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852041) (lf 16443621486) (lf 48933703852041) (lf 48933703852041)) (lf 62129856929871) (lf 3457393)))) (node (node (node (node (lf 286739) (lf 3441023) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 8855419045659984740416) (lf 125905692565667) (lf 125905692565667)) (node (lf 15772278987) (lf 138004682096710) (lf 15772278987) (lf 15772278987)) (lf 1076488969238724782)) (node (node (lf 1269899) (lf 15435874315) (lf 1269899) (lf 1269899)) (node (lf 8707709976289488437388) (lf 9150621006130030886998) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698602707) (lf 104463000387596) (lf 14698602707) (lf 14698602707)) (lf 25233924184)) (node (node (lf 12013707411) (lf 136349643374616) (lf 12013707411) (lf 12013707411)) (node (lf 169328347742228) (lf 134699570216972) (lf 169328347742228) (lf 169328347742228)) (node (lf 6510338139) (lf 114360215797796) (lf 6510338139) (lf 6510338139)) (lf 3227925)) (node (node (lf 1548443) (lf 123157382692916) (lf 1548443) (lf 1548443)) (node (lf 17248559281) (lf 16845684774) (lf 17248559281) (lf 17248559281)) (node (lf 1108016365720846502) (lf 130855843250256) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3293511))) (node (node (node (lf 1597587) (lf 11543830572) (lf 1597587) (lf 1597587)) (node (lf 10847144912192639614982) (lf 8265105225299742343240) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15906513037) (lf 7453151213295266594824) (lf 15906513037) (lf 15906513037)) (lf 16174948529)) (node (node (lf 139271) (lf 1080981567373705302) (lf 139271) (lf 139271)) (node (lf 11745452199) (lf 8855473106447699329120) (lf 11745452199) (lf 11745452199)) (node (lf 999917878962176150) (lf 93468420816916) (lf 999917878962176150) (lf 999917878962176150)) (lf 7449862207)) (node (node (lf 10268876933) (lf 8855247897879028072492) (lf 10268876933) (lf 10268876933)) (node (lf 135802505322647) (lf 1130517865612050452) (lf 135802505322647) (lf 135802505322647)) (node (lf 1004422578034032798) (lf 96768432144426) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3195173)) (node (node (lf 1302683) (lf 8265006136212335362102) (lf 1302683) (lf 1302683)) (node (lf 1613893) (lf 1130517867088445482) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 999906875724578884) (lf 1925227) (lf 1925227)) (lf 3211609))) (node (node (node (lf 13221568645) (lf 1035927978913873974) (lf 13221568645) (lf 13221568645)) (node (lf 1450121) (lf 131955757547606) (lf 1450121) (lf 1450121)) (node (lf 7449731143) (lf 114358336749576) (lf 7449731143) (lf 7449731143)) (lf 2056419)) (node (node (lf 1433739) (lf 1117021359777448042) (lf 1433739) (lf 1433739)) (node (lf 11216124835161333678096) (lf 1103472077786349576) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12691900407449987498056) (lf 93468555034646) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3227907)) (node (node (lf 7895918115861830975622) (lf 119858310889516) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548469) (lf 1130525562327777302) (lf 1548469) (lf 1548469)) (node (lf 1859683) (lf 107763951239216) (lf 1859683) (lf 1859683)) (lf 3522861)) (node (node (lf 1253521) (lf 126456051843126) (lf 1253521) (lf 1253521)) (node (lf 98531217821735768226848774) (lf 16845881406) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 15906726117) (lf 3539303))) (node (node (node (lf 1122313) (lf 1035937874518523976) (lf 1122313) (lf 1122313)) (node (lf 1053937981793255562) (lf 136354743648356) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14027448521) (lf 81373255860236) (lf 14027448521) (lf 14027448521)) (lf 974935)) (node (node (lf 9731940489) (lf 105563317338136) (lf 9731940489) (lf 9731940489)) (node (lf 8855301943827497320592) (lf 1103496267042521096) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1794139) (lf 10335338522) (lf 1794139) (lf 1794139)) (lf 3293449)) (node (node (lf 14563877015) (lf 8855473077860397006892) (lf 14563877015) (lf 14563877015)) (node (lf 105565935550622) (lf 1130494776941264932) (lf 105565935550622) (lf 105565935550622)) (node (lf 55531981545509) (lf 13153910852) (lf 55531981545509) (lf 55531981545509)) (lf 3473723)) (node (node (lf 15235063971) (lf 8043681241621995257920) (lf 15235063971) (lf 15235063971)) (node (lf 14564270277) (lf 1130514569895690302) (lf 14564270277) (lf 14564270277)) (lf 7584210991) (lf 3391859)))) (node (node (node (node (lf 1106053) (lf 117656804573195) (lf 1106053) (lf 1106053)) (node (lf 15369347237) (lf 9150620994035402981440) (lf 15369347237) (lf 15369347237)) (node (lf 129206509461699) (lf 1130534361910591562) (lf 129206509461699) (lf 129206509461699)) (lf 202317723713584)) (node (node (lf 9887652990688889487364) (lf 16107044875) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4228259887) (lf 9150593986731289870426) (lf 4228259887) (lf 4228259887)) (node (lf 14698569875) (lf 118756651761676) (lf 14698569875) (lf 14698569875)) (lf 2056427)) (node (node (lf 14161207443) (lf 8634040080386325397528) (lf 14161207443) (lf 14161207443)) (node (lf 1098981675319574676) (lf 1103500665357533196) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6376054863) (lf 96768163708966) (lf 6376054863) (lf 6376054863)) (lf 3211543)) (node (node (lf 1220749) (lf 131953475846196) (lf 1220749) (lf 1220749)) (node (lf 5033730115) (lf 1130514568285077542) (lf 5033730115) (lf 5033730115)) (node (lf 16175128777) (lf 882809985267433534) (lf 16175128777) (lf 16175128777)) (lf 3244363))) (node (node (node (lf 872488965) (lf 1053936880133685292) (lf 872488965) (lf 872488965)) (node (lf 12282355879) (lf 8412724213885960978504) (lf 12282355879) (lf 12282355879)) (node (lf 129756332376204) (lf 84671522357256) (lf 129756332376204) (lf 129756332376204)) (lf 974899)) (node (node (lf 385035) (lf 1035947770391609434) (lf 385035) (lf 385035)) (node (lf 16040452263) (lf 9150621013826612281444) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568553951382) (lf 111060607123476) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 210014103650366)) (node (node (lf 810731505810817156) (lf 8633895976193365557292) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1107986125593821334) (lf 1130493676490096662) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332690018385) (lf 107763548586026) (lf 53332690018385) (lf 53332690018385)) (lf 3227943)) (node (node (lf 10671579287) (lf 8855301946572114755638) (lf 10671579287) (lf 10671579287)) (node (lf 13490495683) (lf 16443113520) (lf 13490495683) (lf 13490495683)) (node (lf 1630363545428901930) (lf 972891874627551302) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3277151))) (node (node (node (lf 11074183301) (lf 900825483422728199) (lf 11074183301) (lf 11074183301)) (node (lf 7181017131) (lf 126458467762266) (lf 7181017131) (lf 7181017131)) (node (lf 16040730831) (lf 7231979435594699227144) (lf 16040730831) (lf 16040730831)) (lf 1859763)) (node (node (lf 1695879) (lf 7895981166252251250712) (lf 1695879) (lf 1695879)) (node (lf 132503030849709) (lf 1130496974085505032) (lf 132503030849709) (lf 132503030849709)) (node (lf 136904298930391) (lf 10066903062) (lf 136904298930391) (lf 136904298930391)) (lf 3293443)) (node (node (lf 1253401) (lf 128654404042796) (lf 1253401) (lf 1253401)) (node (lf 4362592287) (lf 1130496975293464602) (lf 4362592287) (lf 4362592287)) (node (lf 6913024067) (lf 118759067680816) (lf 6913024067) (lf 6913024067)) (lf 3309873)) (node (node (lf 1843345) (lf 8043744286519220420662) (lf 1843345) (lf 1843345)) (node (lf 48933166964805) (lf 16443326538) (lf 48933166964805) (lf 48933166964805)) (lf 1974509) (lf 3457387))) (node (node (node (lf 9740205143286557491204) (lf 1117002667811340360) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 24741897609229) (lf 131957099724906) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206729) (lf 7010501415318493364236) (lf 15101206729) (lf 15101206729)) (lf 7986667575)) (node (node (lf 1187977) (lf 7896107267041817853976) (lf 1187977) (lf 1187977)) (node (lf 3557187619) (lf 1103503963624030216) (lf 3557187619) (lf 3557187619)) (node (lf 6107521051) (lf 8191210137324945391642) (lf 6107521051) (lf 6107521051)) (lf 3244301)) (node (node (lf 119307280490633) (lf 100067638165556) (lf 119307280490633) (lf 119307280490633)) (node (lf 1581121) (lf 16845668388) (lf 1581121) (lf 1581121)) (node (lf 195719848296484) (lf 130855037943876) (lf 195719848296484) (lf 195719848296484)) (lf 3408193)) (node (node (lf 8338730055520019054755) (lf 8633977051981774651456) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119311039013001) (lf 1130534361105285182) (lf 119311039013001) (lf 119311039013001)) (lf 7449927759) (lf 3408249)))) (node (node (node (node (lf 1597573) (lf 963853892201398296) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 119860189937736) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027415749) (lf 1130534362313244752) (lf 14027415749) (lf 14027415749)) (lf 16175194321)) (node (node (lf 1206988890263601156) (lf 16643981323) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 7449468971) (lf 8634112174264247173210) (lf 7449468971) (lf 7449468971)) (node (lf 48934106488855) (lf 7453367388276404027404) (lf 48934106488855) (lf 48934106488855)) (lf 2056381)) (node (node (lf 29138736029701) (lf 8486484142194890063896) (lf 29138736029701) (lf 29138736029701)) (node (lf 1499191) (lf 1130494775867523092) (lf 1499191) (lf 1499191)) (node (lf 123710025162959) (lf 111061815083046) (lf 123710025162959) (lf 123710025162959)) (lf 3326231)) (node (node (lf 103364428988556) (lf 8265123228703135580212) (lf 103364428988556) (lf 103364428988556)) (node (lf 5570650179) (lf 1130534359494672422) (lf 5570650179) (lf 5570650179)) (node (lf 16175112393) (lf 972881979022819390) (lf 16175112393) (lf 16175112393)) (lf 3178833))) (node (node (node (lf 1409392645) (lf 864790088797028363) (lf 1409392645) (lf 1409392645)) (node (lf 11879637157) (lf 8634112164368642523208) (lf 11879637157) (lf 11879637157)) (node (lf 5436465227) (lf 7969741112153366380552) (lf 5436465227) (lf 5436465227)) (lf 2056437)) (node (node (lf 647215) (lf 1026943869671735392) (lf 647215) (lf 647215)) (node (lf 62126769446959) (lf 9150639029324633423974) (lf 62126769446959) (lf 62126769446959)) (node (lf 53332287348761) (lf 7969930269934786052116) (lf 53332287348761) (lf 53332287348761)) (lf 17248952545)) (node (node (lf 84023517438318590189256710) (lf 9150449846254446313516) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 172627486720042) (lf 16442900502) (lf 172627486720042) (lf 172627486720042)) (node (lf 141302345490641) (lf 118758665027626) (lf 141302345490641) (lf 141302345490641)) (lf 3162411)) (node (node (lf 14966579351) (lf 8043681236124437119030) (lf 14966579351) (lf 14966579351)) (node (lf 15369543813) (lf 138000521019440) (lf 15369543813) (lf 15369543813)) (node (lf 131407411962027) (lf 8191327260602071187536) (lf 131407411962027) (lf 131407411962027)) (lf 3391845))) (node (node (node (lf 1105927) (lf 12886040640) (lf 1105927) (lf 1105927)) (node (lf 96218878664867) (lf 125359358771296) (lf 96218878664867) (lf 96218878664867)) (node (lf 1071978771065200842) (lf 882780298453483528) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 2007269)) (node (node (lf 7600842271574581133446) (lf 98966247473176) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879686289) (lf 16845438984) (lf 11879686289) (lf 11879686289)) (node (lf 136904298930377) (lf 130851950936086) (lf 136904298930377) (lf 136904298930377)) (lf 3482023)) (node (node (lf 48929945329673) (lf 8412697176895033917484) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362592287) (lf 1130507970409906202) (lf 4362592287) (lf 4362592287)) (node (lf 15369789603) (lf 8191327243009885143088) (lf 15369789603) (lf 15369789603)) (lf 3473717)) (node (node (lf 1008911880251703440) (lf 8486484158687564480566) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 48933166964745) (lf 16443441240) (lf 48933166964745) (lf 48933166964745)) (lf 1941677) (lf 3309935))) (node (node (node (lf 13490069641) (lf 14630871130) (lf 13490069641) (lf 13490069641)) (node (lf 97318390292645) (lf 8486484176279750525014) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101206673) (lf 93467883945996) (lf 15101206673) (lf 15101206673)) (lf 16577781975)) (node (node (lf 14027202705) (lf 8855337958876459368472) (lf 14027202705) (lf 14027202705)) (node (lf 12148170899) (lf 1130488178260787212) (lf 12148170899) (lf 12148170899)) (node (lf 1126021967331868874) (lf 7010528450110397169700) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3162383)) (node (node (lf 6107160603) (lf 8043645206227906461748) (lf 6107160603) (lf 6107160603)) (node (lf 175926223028272) (lf 1130514568150859812) (lf 175926223028272) (lf 175926223028272)) (node (lf 9003074083391570215076) (lf 14898937926) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3547567)) (node (node (lf 29140078338053) (lf 125357211287616) (lf 29140078338053) (lf 29140078338053)) (node (lf 1663051) (lf 1103500669115629636) (lf 1663051) (lf 1663051)) (lf 132507192090799) (lf 3506553))))) (node (node (node (node (node (lf 548871) (lf 3359103) (lf 548871) (lf 548871)) (node (lf 12148056227) (lf 8412697187890150195264) (lf 12148056227) (lf 12148056227)) (node (lf 99740291233317385788735498) (lf 138003205521478) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 8855513644349823500462)) (node (node (lf 352267) (lf 15301959780) (lf 352267) (lf 352267)) (node (lf 8707655931444491223180) (lf 8855446079352376918102) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728595) (lf 7010555458514021908492) (lf 1728595) (lf 1728595)) (lf 206716307161176)) (node (node (lf 1812127763) (lf 126454038577176) (lf 1812127763) (lf 1812127763)) (node (lf 29140480991253) (lf 16442818572) (lf 29140480991253) (lf 29140480991253)) (node (lf 23354671194) (lf 104464611000356) (lf 23354671194) (lf 23354671194)) (lf 3326223)) (node (node (lf 981871590588432522) (lf 8486403092794760036404) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 141300197744817) (lf 1130496976098770982) (lf 141300197744817) (lf 141300197744817)) (node (lf 16040911075) (lf 130855440597066) (lf 16040911075) (lf 16040911075)) (lf 3211591))) (node (node (node (lf 1335435) (lf 1080947482513244184) (lf 1335435) (lf 1335435)) (node (lf 56628540137507) (lf 131954818023496) (lf 56628540137507) (lf 56628540137507)) (node (lf 15906463885) (lf 7453115184498247565320) (lf 15906463885) (lf 15906463885)) (lf 132507057660081)) (node (node (lf 11610988677) (lf 1035945571099918422) (lf 11610988677) (lf 11610988677)) (node (lf 11879702695) (lf 8855464099248444571744) (lf 11879702695) (lf 11879702695)) (node (lf 122610110881943) (lf 82473304375316) (lf 122610110881943) (lf 122610110881943)) (lf 2007229)) (node (node (lf 10268876947) (lf 7379508371979579588652) (lf 10268876947) (lf 10268876947)) (node (lf 11437512780695877238806) (lf 1130507970007253012) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1008928926708973726) (lf 972868784883286054) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3277083)) (node (node (lf 4228112407) (lf 105565330604086) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 1130511270018580522) (lf 14161633475) (lf 14161633475)) (node (lf 1974473) (lf 8781623061066245931070) (lf 1974473) (lf 1974473)) (lf 3195219))) (node (node (node (lf 9463472261) (lf 12214951990) (lf 9463472261) (lf 9463472261)) (node (lf 11879620745) (lf 125358687682646) (lf 11879620745) (lf 11879620745)) (node (lf 6375989323) (lf 107761266884616) (lf 6375989323) (lf 6375989323)) (lf 2023651)) (node (node (lf 1433745) (lf 1117018060974129252) (lf 1433745) (lf 1433745)) (node (lf 11216124835161333678124) (lf 1130484879457419272) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 53332287234073) (lf 8191048005539336503318) (lf 53332287234073) (lf 53332287234073)) (lf 3187075)) (node (node (lf 118209782145171) (lf 8486403088396713525292) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953559213) (lf 1130514567211335702) (lf 12953559213) (lf 12953559213)) (node (lf 17248821465) (lf 8781505956480817807402) (lf 17248821465) (lf 17248821465)) (lf 3375405)) (node (node (lf 12953313433) (lf 119858981978166) (lf 12953313433) (lf 12953313433)) (node (lf 98530627489893313900199942) (lf 1130525564072607792) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 9224435015574619766954) (lf 3408231))) (node (node (node (lf 1122439) (lf 981894678989979720) (lf 1122439) (lf 1122439)) (node (lf 8633859947400709554314) (lf 126459138850916) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12396644407632502259728) (lf 972852292208869384) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 8121147479)) (node (node (lf 3288473609) (lf 8486322012608304431128) (lf 3288473609) (lf 3288473609)) (node (lf 12953460881) (lf 137997836664840) (lf 12953460881) (lf 12953460881)) (node (lf 1117012018962432152) (lf 90170288537626) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3211529)) (node (node (lf 84122774184073) (lf 8855446056262632734764) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115691372703) (lf 1130522264061280282) (lf 106115691372703) (lf 106115691372703)) (node (lf 15772442787) (lf 118760007204926) (lf 15772442787) (lf 15772442787)) (lf 3359035)) (node (node (lf 3422871587) (lf 8855473083357955145782) (lf 3422871587) (lf 3422871587)) (node (lf 119311039013061) (lf 16846274670) (lf 119311039013061) (lf 119311039013061)) (lf 7584211047) (lf 3482023)))) (node (node (node (node (lf 548883) (lf 3473791) (lf 548883) (lf 548883)) (node (lf 125906229436579) (lf 8486511185782886891584) (lf 125906229436579) (lf 125906229436579)) (node (lf 14698504387) (lf 1130517869235929162) (lf 14698504387) (lf 14698504387)) (lf 1974385)) (node (node (lf 1400971) (lf 15436177510) (lf 1400971) (lf 1400971)) (node (lf 1433647) (lf 9150666042126304673878) (lf 1433647) (lf 1433647)) (node (lf 14430134467) (lf 9395814412) (lf 14430134467) (lf 14430134467)) (lf 16712130777)) (node (node (lf 14161191059) (lf 8043744270026546003992) (lf 14161191059) (lf 14161191059)) (node (lf 99517816152213) (lf 137998105100300) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510338135) (lf 118758262374436) (lf 6510338135) (lf 6510338135)) (lf 3277077)) (node (node (lf 10403094669) (lf 125356405981236) (lf 10403094669) (lf 10403094669)) (node (lf 1153027620231151792) (lf 1130507971215212582) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15504023753) (lf 122060286967896) (lf 15504023753) (lf 15504023753)) (lf 3342663))) (node (node (node (lf 1597603) (lf 11543085067) (lf 1597603) (lf 1597603)) (node (lf 10847144912193109417990) (lf 8265123239698251857992) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15906414733) (lf 82472499068936) (lf 15906414733) (lf 15906414733)) (lf 141303419117745)) (node (node (lf 253969) (lf 1117010364392734806) (lf 253969) (lf 253969)) (node (lf 12819226795) (lf 8855491120846208843872) (lf 12819226795) (lf 12819226795)) (node (lf 9076798002144061571222) (lf 96766955749396) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 210014640652382)) (node (node (lf 12147957909) (lf 7084369473998944649260) (lf 12147957909) (lf 12147957909)) (node (lf 855784546461073558) (lf 1130525562193559572) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1843297) (lf 7010555475006696325162) (lf 1843297) (lf 1843297)) (lf 3227941)) (node (node (lf 1302679) (lf 8412580088802280210486) (lf 1302679) (lf 1302679)) (node (lf 1459205866317692932) (lf 1130522265135022122) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 61030076604459) (lf 7969930296323065118788) (lf 61030076604459) (lf 61030076604459)) (lf 3277145))) (node (node (node (lf 10000375941) (lf 1080963975187660854) (lf 10000375941) (lf 10000375941)) (node (lf 96768164659336) (lf 136353804124246) (lf 96768164659336) (lf 96768164659336)) (node (lf 7449862223) (lf 118756383326216) (lf 7449862223) (lf 7449862223)) (lf 2056403)) (node (node (lf 1695883) (lf 1117024658043895920) (lf 1695883) (lf 1695883)) (node (lf 11216124835161333661712) (lf 1130493675550572552) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 12691792317210438467608) (lf 96767089967126) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3252619)) (node (node (lf 7896026202252887867526) (lf 123156845821996) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548461) (lf 1130534358420930582) (lf 1548461) (lf 1548461)) (node (lf 6913040483) (lf 11811733552) (lf 6913040483) (lf 6913040483)) (lf 3178801)) (node (node (lf 1581209) (lf 128655075131446) (lf 1581209) (lf 1581209)) (node (lf 98531217821735768159698950) (lf 16443277380) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1941739) (lf 3359083))) (node (node (node (lf 9739988966106397196292) (lf 1053952273028038728) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1417261) (lf 128658296356966) (lf 1417261) (lf 1417261)) (node (lf 15101206735) (lf 82472767504396) (lf 15101206735) (lf 15101206735)) (lf 974903)) (node (node (lf 1187981) (lf 7896071238244798824472) (lf 1187981) (lf 1187981)) (node (lf 1466419) (lf 1130517864806744072) (lf 1466419) (lf 1466419)) (node (lf 6376087627) (lf 111061009776666) (lf 6376087627) (lf 6376087627)) (lf 3326217)) (node (node (lf 119307280507017) (lf 9150620983040286703660) (lf 119307280507017) (lf 119307280507017)) (node (lf 105565935485086) (lf 1130496975964553252) (lf 105565935485086) (lf 105565935485086)) (node (lf 195719848542276) (lf 111063828348996) (lf 195719848542276) (lf 195719848542276)) (lf 3522875)) (node (node (lf 11476983971) (lf 8265042170506912530496) (lf 11476983971) (lf 11476983971)) (node (lf 119310502109321) (lf 1130517868430622782) (lf 119310502109321) (lf 119310502109321)) (lf 7449960551) (lf 3424627)))) (node (node (node (node (lf 1138821) (lf 819738704125280280) (lf 1138821) (lf 1138821)) (node (lf 12148056197) (lf 9150639008433912496192) (lf 12148056197) (lf 12148056197)) (node (lf 129207314800843) (lf 1103500669920936016) (lf 129207314800843) (lf 129207314800843)) (lf 202317723467824)) (node (node (lf 1206973497100812292) (lf 16107266160) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 7449485359) (lf 8486529214475047567450) (lf 7449485359) (lf 7449485359)) (node (lf 1761367) (lf 130851279847436) (lf 1761367) (lf 1761367)) (lf 2056411)) (node (node (lf 7748434236364146507923) (lf 8855401009271242670104) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098977826827436180) (lf 1130525561656688652) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6376054815) (lf 104464745218086) (lf 6376054815) (lf 6376054815)) (lf 3227927)) (node (node (lf 1548437) (lf 136351522422836) (lf 1548437) (lf 1548437)) (node (lf 5570601027) (lf 1130517866820010022) (lf 5570601027) (lf 5570601027)) (node (lf 1974503) (lf 7674728344649111994430) (lf 1974503) (lf 1974503)) (lf 3260747))) (node (node (node (lf 1409359877) (lf 1080958477897957420) (lf 1409359877) (lf 1409359877)) (node (lf 15503646887) (lf 8486529204579442917448) (lf 15503646887) (lf 15503646887)) (node (lf 129755929673868) (lf 7969687068957837836296) (lf 129755929673868) (lf 129755929673868)) (lf 811059)) (node (node (lf 253959) (lf 1053962168632688730) (lf 253959) (lf 253959)) (node (lf 16040583343) (lf 9150639028225121796196) (lf 16040583343) (lf 16040583343)) (node (lf 1777753) (lf 114359142055956) (lf 1777753) (lf 1777753)) (lf 17249018097)) (node (node (lf 1237015) (lf 7379562415175108132908) (lf 1237015) (lf 1237015)) (node (lf 1107989974220062870) (lf 1130494776001740822) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510288977) (lf 11409080362) (lf 6510288977) (lf 6510288977)) (lf 3260711)) (node (node (lf 12819095707) (lf 9150449851752004452406) (lf 12819095707) (lf 12819095707)) (node (lf 15369543875) (lf 16845766704) (lf 15369543875) (lf 15369543875)) (node (lf 1630361895557480490) (lf 999913472794427462) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3318163))) (node (node (node (lf 13221666949) (lf 12885426183) (lf 13221666949) (lf 13221666949)) (node (lf 7181033515) (lf 128657491050586) (lf 7181033515) (lf 7181033515)) (node (lf 14966972619) (lf 855758700689211400) (lf 14966972619) (lf 14966972619)) (lf 1728691)) (node (node (lf 1433759) (lf 8412490000317058220056) (lf 1433759) (lf 1433759)) (node (lf 12953460911) (lf 1103478674856214536) (lf 12953460911) (lf 12953460911)) (node (lf 123709622509721) (lf 111060741341206) (lf 123709622509721) (lf 123709622509721)) (lf 3318163)) (node (node (lf 13745439023113) (lf 131952938975276) (lf 13745439023113) (lf 13745439023113)) (node (lf 532543) (lf 1130500273828397082) (lf 532543) (lf 532543)) (node (lf 6913024035) (lf 130853695766576) (lf 6913024035) (lf 6913024035)) (lf 3375413)) (node (node (lf 1843393) (lf 8265105215404137693238) (lf 1843393) (lf 1843393)) (node (lf 40136939708425) (lf 16845979722) (lf 40136939708425) (lf 40136939708425)) (lf 16175177901) (lf 3162479))) (node (node (node (lf 9740205143287027277830) (lf 14362402902) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 26941055082509) (lf 136355146301546) (lf 26941055082509) (lf 26941055082509)) (node (lf 16174948553) (lf 7453223273088327909388) (lf 16174948553) (lf 16174948553)) (lf 16712130791)) (node (node (lf 14026940553) (lf 8265042148516679974936) (lf 14026940553) (lf 14026940553)) (node (lf 450611) (lf 1130525561388253192) (lf 450611) (lf 450611)) (node (lf 52232909840411) (lf 7969930273233320935450) (lf 52232909840411) (lf 52232909840411)) (lf 3260685)) (node (node (lf 14563877001) (lf 8855256909476329340980) (lf 14563877001) (lf 14563877001)) (node (lf 175926223028272) (lf 1130507971080994852) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789637) (lf 13556596806) (lf 15369789637) (lf 15369789637)) (lf 3440961)) (node (node (lf 1351717) (lf 117660629778496) (lf 1351717) (lf 1351717)) (node (lf 14027399305) (lf 134703328313412) (lf 14027399305) (lf 14027399305)) (lf 110620845065368920025317422) (lf 3424633)))) (node (node (node (node (lf 1204359) (lf 1008889888475185176) (lf 1204359) (lf 1204359)) (node (lf 125905692565637) (lf 123158724870216) (lf 125905692565637) (lf 125905692565637)) (node (lf 15906513099) (lf 1130525566756962392) (lf 15906513099) (lf 15906513099)) (lf 16175194289)) (node (node (lf 1187981) (lf 16644137080) (lf 1187981) (lf 1187981)) (node (lf 4228243495) (lf 8855473103149164445786) (lf 4228243495) (lf 4228243495)) (node (lf 52232641372183) (lf 8781532961585907662860) (lf 52232641372183) (lf 52232641372183)) (lf 2105589)) (node (node (lf 10182836929063844724740) (lf 8486511163792654336024) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 30239992635415) (lf 1130496974890811412) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610245099727) (lf 114360350015526) (lf 122610245099727) (lf 122610245099727)) (lf 3408153)) (node (node (lf 1302559) (lf 8412697181293080428596) (lf 1302559) (lf 1302559)) (node (lf 6644392003) (lf 1130500274902138922) (lf 6644392003) (lf 6644392003)) (node (lf 1974501) (lf 999903577189695550) (lf 1974501) (lf 1974501)) (lf 3211601))) (node (node (node (lf 2483134469) (lf 12080701492) (lf 2483134469) (lf 2483134469)) (node (lf 11208532105) (lf 8855473093253559795784) (lf 11208532105) (lf 11208532105)) (node (lf 5436465223) (lf 93467615510536) (lf 5436465223) (lf 5436465223)) (lf 2007267)) (node (node (lf 81605370723245044590002182) (lf 1035951068658057312) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62126769446957) (lf 9150666050922397696102) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526426882121) (lf 8191291198819703324692) (lf 66526426882121) (lf 66526426882121)) (lf 17248952513)) (node (node (lf 84023517546404981246148614) (lf 109962706092076) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 172627486720026) (lf 16845553686) (lf 172627486720026) (lf 172627486720026)) (node (lf 15101321425) (lf 122057199960106) (lf 15101321425) (lf 15101321425)) (lf 3195179)) (node (node (lf 14966841503) (lf 8265042165009354391606) (lf 14966841503) (lf 14966841503)) (node (lf 1026930679425286276) (lf 1130514568956166192) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407411765419) (lf 8781650096957661364312) (lf 131407411765419) (lf 131407411765419)) (lf 3424613))) (node (node (node (lf 73735) (lf 1008911878707740736) (lf 73735) (lf 73735)) (node (lf 129204361732267) (lf 126458870415456) (lf 129204361732267) (lf 129204361732267)) (node (lf 1712209) (lf 7674728314962298044424) (lf 1712209) (lf 1712209)) (lf 2007221)) (node (node (lf 1187857) (lf 7084369463003828371480) (lf 1187857) (lf 1187857)) (node (lf 16174686381) (lf 1103486371437723656) (lf 16174686381) (lf 16174686381)) (node (lf 136904298930329) (lf 855766397270605846) (lf 136904298930329) (lf 136904298930329)) (lf 3514795)) (node (node (lf 1261056275853262868) (lf 8486484153190006341676) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 4228309039) (lf 1130511268944838682) (lf 4228309039) (lf 4228309039)) (node (lf 15772475619) (lf 107764890763326) (lf 15772475619) (lf 15772475619)) (lf 3522869)) (node (node (lf 1335331) (lf 8634058111277509328950) (lf 1335331) (lf 1335331)) (node (lf 48933703852101) (lf 16846094424) (lf 48933703852101) (lf 48933703852101)) (lf 1957999) (lf 3375473))) (node (node (node (lf 13490135177) (lf 15033491552) (lf 13490135177) (lf 13490135177)) (node (lf 97318390292621) (lf 8634058128869695373398) (lf 97318390292621) (lf 97318390292621)) (node (lf 16174948497) (lf 7010528436916257636364) (lf 16174948497) (lf 16174948497)) (lf 16577781943)) (node (node (lf 1204243) (lf 117657945423896) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 1130493675819008012) (lf 12282388643) (lf 12282388643)) (node (lf 1126021967331868826) (lf 7969759141945038684196) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3211535)) (node (node (lf 6107127827) (lf 8265006135112823734324) (lf 6107127827) (lf 6107127827)) (node (lf 21475369008) (lf 1130517866685792292) (lf 21475369008) (lf 21475369008)) (node (lf 1892455) (lf 15972810822) (lf 1892455) (lf 1892455)) (lf 3178821)) (node (node (lf 55528894341157) (lf 126456722931776) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979639883) (lf 1130522266879852612) (lf 58829979639883) (lf 58829979639883)) (lf 131407411994831) (lf 3539321))))))
set_option maxRecDepth 524288 in
private def p32847 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8bc76e4ee7850209a276bc3d11dc206ec03482970d2a193c3228611180a2eb422682af07f23b5c13684ab00560532772c3d107ee2fea771c7390f6e1e325fdc0871dc21914326858d052e1a6c34c863117f63b8c60c87310e6a1b1c367874f0e023b943088c0516ca306c22681a5017d3b9634a8abb04aa0b22771c087052e1a545cb8b531736110c30881a5157602fc12a87051d660b22770c06300ca2e4a5fdc087052e1a5c34a8bfb0886184455d8a9f04aa0b243a786c70dfa1cc405f8c191dbb05f45a94bfb8d2e2e5c6028c19089a3b82056c0ed01160f4441981bb17ce2edc14b8697015a02c40758bfb1dba0fdc5cb8c0518323b8639c86d70f1a0f241e68399092e303c76fc4570a593b7634b8ddd1daf06ec0348bad172e3014157837301ba0c7422b822f181e1ce41cc86d70f1a0f225fdc0eb015a011c04582970d2a3b5476b8bfb07ee2eb45cb82af1db708ac76cc1df04d93b5e1fb8c1a9dab2f8c056829717f62e3460cc1e504552fee07580b1015a1ce436b878d17a60f441e483cd072612645fd83eb07ea2ffa5fdcbfb07de3062769c39907913b461fb80809d9f16bc27b84049d9b0e6424f83ce9d8f00ac1364e9f80c61a541148e5703be2e7c157826c9ca701340404b7f811a394a41ac399080520ce5f382b31d3e3a247668835033e0dbc1b9832b046e2edc1ba819f015e0a74043806b0d2e2c241398833058a1d3c3a886c70d961cf43798b7f1bba03ec75880dd0312114404a8003007a096c2d78b2a96ff1a6c34c863112e218441208ec716fd25c634a896d0bde25c241acbe71d9a3a7c74482b300d606c41b78373065608dc5db8b0906ea1a5c1398eab0876110c227883301ba03ec0ed8529183520ce34a88350bde20ca755c08704e6038c7554ecd9d3e3a247368ba29d9703fc0838e7b16a93b26037800102750b2e16580be9d8f038c01f8ec5812a0b14761c6f31d83200c3a84ebf8122114406e4eb79d6e02fa75ec7f10e2d3aee38b8eb98fe21c0275bc7031d6b37e409d4e9f84823a7a165c70505963ace36b87549d633abc5b481a916653abe0d081a516993ab600283c89d570a5c728806100ca2d12754c085010e2d52753c0eb01ce2bba74fc2b301163a740358be70ca2193c74f81b106de0dcc1ba832b01de03740c58195022e3a9c5d18b3f176e2d6c14e81a1010a10ec327864d00c2394407580e717b62b7402384511bea10ac1d54ea7976e2dd41388ba28e2720043894ea580de02fc725ce4b0dc93a8e24f81409d431f6c3934e9f856608cc7244e9d8d2a07bc1364e9b8afe0f3a74cc31d06ea3a4274bc29300c602fc728870106ea1b3c1b58735063a08a274ace5706ea0c741b54e739ce61cc2749c1a102753a461628e0104513a3e40087309d1b3a047444e8b90061c92744c69d0d361a54743c289051a023c1578e8583d209b2741c8010f091e5e0c080bf0e4a1b4e40186fe800f060439287270d961b4c37f8797017e001c2004e81836239fe154838506dd398e73187049c8b1944322806900d60cd47224e7d8d8e1b940374e7b836e38fa73cc109029539de09d806f1ceb1c4c739c8010dc939c6401870a9cdf20243f54e6d8d2a396e0478e5a9cd730742108b189cd3377460e4e6783162c62732c71b03ca398e1148e618dae1ce272fc80b0fa320143e84e5d8e7202fc36b87049ca71a5c7294e5b855e09a272ccddd184502de05c80b71caf07941144e5583ae14a2729c111030d39461628e4f817e39363a78e4b90021bf2724c1b106e5391e2258c0c9c8b034406983729c8703143f2c0c706e51b7636e87e49c83198c37186b09c7f1a5c6e6c08d030d0db63318dcc86d70db406b836a8ecb1a5415b860d01b20dba370c6e10ec9388671087669c7b389c371c6e3100d38ee0a283349c730eb421c4e378cca1a1a71ac6630d65386e70d87669c670c2c718c7f50eb320143ac4e2d8cbe38b236dc7f70db61ddc1bc46e38dc61fcc3454e2f869a1aaa716c2f90629387633d8e1c9c57198c3454e298dc61dca713c66f0d6538961bd83250ee61d8640487608eb71d6c1bd86db0eed388e4038e2190121d5a70fc1390649387635d87ef8cb61a4a390c7ef0c71058e0b186df8dbe1c8270dc8090fe51d8e36d8763064938663fc875a9c2f00ac01685689c2b07cc15882669c27193431f8dd49c230abc1324e0f85860dfa706c2ad04cd382e1d780130efe20043624e098b9e104c2184e078d5e184c702c80710121f7a701c65f068a0c4a700c7311bff20043a74dfd80ce03d40b880809bf71e2c6fcc7db0e3137de0d985289beb033c06a803083db07ac0f686589be7019c07d817707ea02026f8c45b01b937be2298ded836614921f7c0f500ce05dc1f780808a4f13b46ee85269bd705cc2754de98a7e379e22984849bcb03e41764de38f0a3786400879c89670aac30544ad896619242564ddf8a921aaa293caeb09ee2bda291c52701b2148a6eec1b30a7e114c2944ddb80ce03dc1f58080841f088410780309bb30d3c3554dd78c9e19046eac3490d55374e15882689ba307bc1324dcf8d1215c43dec7f5090720143de447388e6120c06e4dcd8d121ac43f98dcb9012201a6e4ca63097629326e3c6690d15371617b83530679370e0f782ad0475275e6e189bb098a275a6e1c4bb097e26fa6e0c2bf04f1) (ReplayFast.packedGroup 6 0x55c09d4b4b81ce038c5624b4384ee09cc5b74abb8fe21ba23cbc0631db91b5e2d78b948d9f018405f8ebb02811b1e34b86d6815b20cc5f38bb7015a1e5c36786c717291b5e24b849f0a5a2e6a363cb93089a2cdc0308abb052e1944322833506d606c4737837501b60abc75c8b871d56021c58080bf08421bf45cb86c70c221d3c16646cf815a2f9c5db829710661a5c34a86510c8a018c722833506d6390c73780cd01b60abc774841b003a00b41c883a11cf61b3c5a28b43167211342c08c190e721b5c3c683c907a20f5c1ea8ac9169605dc04046cf9d520dd4031829717462f4c5ad81e5089a16040d0822b1d561cd458486cf08421c045ed8ef581d602fa774c79717ad3b9640487669d8303ec2a281dc9d2b0e8421c4e5581b20dca365c1e500c6096c39e873f0d8e1b2c3a787331d2a0b124b8ce310d111f6639f8ec105911e5e0568b3f106602b473780db03621914328833506d61e5c0d486971caa2f8a3cbc833015a39bc15786450ca20cd41b5837512e22f9c2248089176e0a5c34b86950c9e2e8c2d78eab1612062c5ad81070fb237745f184f70f2e039c56e80471be62f7c257849b14fd1e5e03187968fb32f9c41980ad1cde0abc5d185af12e211240448bb7052e1a6c34c863117b603ac30887d895ff09c457f4dfd809237f276ec03700dd3ae634b81a91caa2e6a719ce330d1139be328864503620cd41b940ad90662f9c0568bd30b022e32727cb950b02300a60fcec301312fee40186f29597393c1644abb81d6038c5cb8421160125c64198b8c92d730142108b0e8fb3018c34b869515421f640be86c7017e1d3c38082cd0d9e0dd439a836b12b70c7472b483596a616045b047d98dfa17ce0be80be8bd7372c3dd45278ae218e473787ba8a27021c03181e51832096c39988030e7d096675c873483b7018c60c40ad83762dfc5f38bb7052e20cc34d86990c9a19142c68acb03b602b428982590c62108412a8efb1dc21a5c34a8a9d0bee1f64367873518322d4c27a8b948a27021c77082970d2e1a5430882c104aa2a7429385eb084217cc05f817d0a2637745b445f3810e3b8437f87010d961b3c3c9873518322e4c41a8b948a4f021c7708b97180a2d9460c844d1df21cd212cc69504aa2aea056c0ad0152076a056c1db1596021c05688330c8a19342c681bb16fe2edc5f3869b0d321a5c34a895f12d625c412c85af0be618c40798421172a2d8c0be8e9701ce3b5429341db815a06ec5db8be70d2e256c0ed8443089e11346028b179bba302a4adcb7f01be039c0718c1e83b73a24565808710663b84322864d0b1a06ec5bf8be7176e0a5c34b895b018e03241b78edd03b609cc2948b1692b73a2456580ad10661914326858d03762dfc5db8be70d361a644ad863117f625c41398b0f16260f6c60fced5158925c634a896b0bc625c24adc0871dc206ec5bf82970d321a5c32786450c7a377458b827312be251c76e8efd0d2612ac4b7895b0a2212fc60f4b17810e2c0457e8b171dea306276ec2970d2e1a544af896b0bc63b72565c8331dc21914326858d03762dfc5f38bb7052e1a5c5658ee5170e2d545d48ad5089a039c7748b031da60f6c1ee83d7175a2ebc5d3841d175603ec6ee8efd1dee2ec427b88b49dfb06ec5bf80690d3a05b42a281dd06ca39e40ce4ef1817e025c777c6fd10021bc2774cacb10663b9456a8ba91de20f6c1eb8bad08562e9a772c695011e0abc1348eef1d112b2e05680690d2a2b2c04782af04d209b4744801b01da3b92565c0ad03762dfc56580f71dab01a476a8ee582d6020276ac69d1ca7011c024819c95972f9c5d4844d03762dfc75480ad10663b84322864d0b1a01a45db82970d361a6434b8631175a03ac3088a9f147e3b741ec83d3018e2ebc5d3816f1ca502b64198ee10c8a19342c681bb16fe2f9c5db82970d361a6434b83d1015a3a247368ea915962c0c5c38ba901c611347698ad507ee18c45d68611153e3ba476e4ed3806a3ab4039822b0dca0044363878507912b2e0dd8b7f015a3a241e888330c8a19342c68be7176e0a5c34a8acb1da63b9423b8ed504e625ac4b6c5e312d93b567708b01161e2b1460c844d1d593b4e34b80e701c62b146ee807b1da92b2e5fd80eb01c62c4a056c3d110661914326858d03762dfc5db8be7015a3bbc7548ef115963a9c5fd4acb88420a5c34b86951df63b4c0738acb15d6149c2d78a9c9df711242268c029da73b8434b86951da62e4c5b08c03183216bc39a8a9d1df31b3c0be8ef29da73be460c87391d5a1b5c575878d1da53be634b869516a62e542d78399153a0f240be86d98f1e02fc36c87069d5b1cc439c86c70dae1b943c68eac9de320cc7778ee10c8a19342c681bb16fe2f9c5db8297170e2ea456a844d01ce3bc42108bab07320f243c2878d0d8e1b5c372873900e6000c1154ef783762dfc5aa8ea900d20dcc06e831d08a608bc5d88ef58e6a06943678ef38e0202fa778c69b0d3218c47764eef81161a5415782690502093a776cea7052e1a5c7548b5517522eb456a844d0c222a7c0be8ed7817e1bf438086c70d9e1b943c48ead9d5a01ca056c08b10661914326858d03762dfc5f38bb70d361a64076807f015a3b941fb86311dae29c2775c7f10f113ba61578ba29dbb06ec5bf836f06e60dd418e82cd0e9e1b1c37e8731017e)) (q (ReplayFast.packedGroup 6 0xd5c7ba82cb01b2032c34a8f791ef60c7c149829905423ddc7ab431f9e3a02140cf80d901ae017c34a831f17de03a422080bf0e021fc439a839d04550c7e7bd8323063e3c74083805f073e08ac39c87b70f1a1b545f6844706ed1b5606c80cb0d2e1a5420d8beb0722127c22583ce873f036406b8695073b15fc3068bf50b022faa1bbc085033e017c38286d5017e039c7b8837700261dd41ce839f0fdb20143f686389ef73c74083819f00be3dec11487390f6e1c6c0a0849f17d53dee06c80d701961a54149829905422ee47bbcba517ea3ddc1344f79826e035c7374f7785be18227bace6f17e13bde0d98b68859704dc06b8e6f171e0d5c0d98b9b1dee035c09b8e6f171e19443228339035a2d4c042819f01b2032c02f86970d2a3dd45ce86090c1e3ddc5c3826d04d200bc137841b172a13dc4d582e31712039c14a82ca93571a5c1b089aa9eef035c09b8e6f171e06b419d8b529eeb06cc5cd80d7026e39bc3568b8e9ed7017c7b54f7395761d4a7b8c03500763dc45854f1d81ae032c34a81df03ca3c727b8c42b17d13dbe02f80769edb125c29785229ed700e40374f69806a02527b3c57f0c193d965d98f4117093d8e02f8ea49ec30a6c1488bb89cfb017c73e4f5f8b5e304a7aec035006e2c040c78b1c9d930a8c5d94e9b81b2035c06880cb0d2e1a545f6841b17d600bc1c8849f1d3608ea73bc0d901ae1a54723c58b0c19003602f8e470f6e1ce4114800d000639da723c05f0dda1c6c764444f889e391a12cc259045d39f673e86fc9eb73d4457d4f5988962d127abcbb906422cea742c2a91e1d1b4e00980bf0da61b223a2c7b70e892dc634a8b71173e023c7424f539ea62daa7a0c1e91e813d5603481bd094e05327a9c33b17651e3e3b8878e9ea3022c34a827f04d13d3e1558f4d8c3e1822777ceef017d3d2e37f80be9e93119c6f086fc9e8f2e7c7a2c33b17713d0e0478f289e831a54047827d04d53cf602f80e11e793cfe0ab8b249e7b02540388f3b95761bd279cc2a906dd3cde1ab83789e6b0a941364f298d2a3ca2799c80b0ed320143b447438fb61d0a798c7a50ee21bea797c25b012a1d143db86f89e5b3a045ab4f2b8fee1dda794c1ef055a09b2793c7b70da93c961ed8e4b817e392c0384f238c4218223fbc7f90fed3c8638280be9e3f2d745bf8b409bff2cfc4f1cb7f16b50c2e179830a858f278c1638b5b1bfe2f3278ec26d174937fe5bf869d0d3237fc3288645066537fe1c78f1e8e7b1cf46ff82c49e2337745b24e9d96d639ee3568b6893bf02a414646cb80c61a5472b82291db22d52163cf031e0a278c4ef8e7b16ae0b1c5a9829300c602c4744808b015a3c0c34a83751c8a03bc0d8837301ba0c7422c845516c62d9404480eb0d960b145aa875304da1fc40ef873504510b1e0588e8901163c0c74e82c69cf73c0c32886450d2a02345bf8f111cf600ac19a826d058e2eda4f1c9df1d0219443228f1d16ba3c8416d89e31e3d3c8678e8b5d0ca2191434a836113c624d278fc3610d2a0d5c4d94e2986f21d9e71487669e3b2dfc32886450d2a0ccc78e82db1e3e24d278ec6510c8a0ccc34a8f1d13663c7e1b08bcc9e3b0d5c5e64f1b847a0cc278cce3106113c5e23d86309e03183c30249df84de194432289df1cda2d6c5bf8f111dfe0cd41218f01173e09d41208b709e2b19b428786b293bf277c5e64f1385e60c22786c08d0d2a3c32788cf031e1f06dc1b94f0d84d609a401580d71c7d3c2e331868893bf277c5ad49e384860cc24efc36106a20d5c5bf86970ca2191434a833313be26cc0eb850513c53c262a78dce96ff06d45bf4f07806a00dc585818f164d3c160d8836e9e070adc15480ac9e03062c5824eff836e2dfc3288645057602b415b8373066a062c1208afe9dfb0bdc1b0833e9df31a5415b84551c6b187430448079012201c71a470b8e16200c3734b6f85e60cfc3b388090fe61a223aacb550b5e2d8a058c2bb015a0adc7248e6d058e0aec05682b71c8a1944322831d066a06ec1b7837516fe3aa43d18ee10eaa037c05880e301d62dbc765845908aa116c5cb8b651836303c6028e57073213dc39c87b70f321002765c6951d692dbe5818bad011620de22a80dc8f470a441498b868eab3b845bf82c50ea61fc439a87550f46395c5c647a39dc22e1c11481e104962dba3aac2c50ea61fc439a86e91dc23aa434a8755045e395c114857f15aa2ea4001860500e618741ed8bac8eab0b143aa87b70f463b8434a8b5317262b4c41b860f0c1210ec22d8e51034a2e6a41bcecb172e03ec30e8455106e0372765c697087e0f6c565846b034a14bc5cd8ea788b614a2163c2bb015a0adc34a8ef906ea06c41b9831d046e0cac302860d0c1e187422d8241048a3a9c16382cf0ea61fc436687171d460a4477e4ea380c22ec45d48ecb03523a8a77ec061056e1a54306845b08b2021c5a18eb1035239ec6058af71706304c07f81e300720e6400942c79d4e2ce414882c716922d143a98b3515920f6c03287f100721ba40394ef986d608dc3b24ef788962e4a774c10b1cf53ad630685970c112d0e34a86050c1a183c21d82ca8beb3ad403187030e6e02fc2fa82308e7f096c05f86d30e7d2bfe5a18aff16053a5e04782af0d2a09a4136826f03be3a5a76ec2591cad3ae63f887349d572ce458f8ad51c87) (ReplayFast.packedGroup 6 0x23c38087f10e6a1bf4400874f0dca0a8c165805f0d2a2ef47ed826f04d600ac0ef81e904522dec18e83211ed62d140aa814a9fb70a8c34b82c90c223f666ee8c049f7b023c15180850346017c05f87010fe21cd43c486fd10021b9416586951fae2e54727822b045e077c0088003063a0c8413683cf00de2d1c06984971f793f5e042805f017e1c043f8878905961a5c1cc8fd70e56036c2968529092e0f1c1ee83db17332e6429c8b968e57023c37f88030d921bf4400872b0dca021402f869504d209b4137801b0056077c0f48b6d0072004c037820102060554182813516393f5e1cc808f00be02fc38087f10f120b2c34b86950b020f3c24b852d01b609b40ef8e5c9fab03e406e4fbf80be3efa7e9c2a3010a068c02f80bf0e021fc43c48bab170e2ea4165805f0d2e0e642c083cf1f56125c5d684530a593b9e7e08fc90d2e3054773843d1cd13b9e5d9808f1e520d444ed81a3010a017c05f86fd0e0220043f886e50f1230345c2c2cb0d2e0e645c283dd07b6308460e84530a7214a25c2c08f0596017c34b8695078e01cc24b8035007214b458c8b8501b63b9a7b2c7010fe21cd437e88010dca2ecc0478f29173a0d444ed82cb00be1a547b282a503c23dac136822902aa0084015831d0642052c5a74fc98d2a116c7e48fd1856a391a7e4cfc71f963f347e44fcf864200327e6cfcd18062ea421e8e3518093f36222843f175638d46074fcb852a0a7c5c44fc988b6068c042805f0d2a02fc38087f10f121cd47e48ba91db73b6c1588f669db7017c34a8b931752023c1588eda9f931a5c165845b0a5a125c294805f0d2a2df41cc83cf078e15fc1ee83db0c1a0ac45d7cbad0a722eba5becbab1c6a2df27e3c45b1e9f1a547a74fc5820e3f0e19086ce9f8313c45f14fbf8b0239727dec15502a13d461528f509f7709cc7b44fb987b63edc2f084689f6f0f6c02f83cd0a16119a7dac31d06e53e7e04886970d2a3e7a7d9c3a101e303c421c4f9f88a203f47cf841a9ef3017c6068f7918013b5e2c08ed69f63017c72b4faf95761d027cec09108b21a5c34a841b00463e743044e01859a380472b4fab887a017c1cc8faa9f5b017c7d5c3db07913ea672b87311d5a3e9e400857f0e9e3e843024b8380be1a54794826d173607a414f8bf517053e9607380e116093e2634a808f04da00847c44f9d81223e727c4c69d0d361a54047826904da03740f48f889f470f1c038849702aa05327d0c60f05993bbe77780949f3f008c06e4e639cc602fa7cec47f01b93e6e07780dc9f1303cc1464f81811e1a54158826d005e1a5c22c841a9cef15fc72e4b7d80be1a545d58c0f011e3ca415880e916f938d622a8695056238d25bec26d07b62e540f4829f16fa2fd605f80391f110b2e34a80d701b206b473b80e701c203a41658b5715fa2d942108f231f010b2e0d88bf505963d6e19d8bea8597035c06c82cb1cee039c0748bf51e9a06cc0d88f431f313d3634a8609177a188460246d58a8a1b525fac1b3036206bc73b80e901c20b2c7a18f4d1eb63e6419d8bf49f1f308c24f8b4e97eb193c32284b50d2e1a545f88b4117ea2fbc585849f08423e3c53f4f99974a3e5e38d8bb09f2b30543568c129eb70b2c7a18e7701c203a40d98f9503620cec5f88bef161613dc7ad4f9597622c0c5d684f708422eaa7afc6ad1ebd3e4e38380be9f231fc43664f7b9d923dea7c7c5af17d93dee5d2829d17e92fa620d8f7b07422fa27c6cf531d9f0cec7674f8b817e3e2637e88010dca01ca7c3c3db02ae01c27c2c157027939de16582431ced3e0e24f8b469f030b2c7a181ad1eff0b1c3aa8b6a9efb16bc2034ec985363b227bdc6fd10021b9402f8f7980760f5c0394f778f3a11a274dcabb0f4139de5db82cb1cee3a6a76bc05f1dad3a6e0d682cb1e863aa40cf805f10663d6474d81b317ce1ab45f14ecf8d5a2ec274dc1b316ba2fd45d28bf1035e3bdc5a080bf020e1bfc40187931d9e067c77b80bf0e021fc43c48e9b063a2fac7bac49f0d9d3bee77d8c0d088a30527b8c6fd017d3d6e2108bec9eb33d8414a8ba49e9b39dc1654e4d9c9a02fa165c1af05953c760f28e5c9c9b39341664ef788962faa4edc9db05420a8c5c749db973a0a7c5fa46d58c5a121218fc58118310b2e0d982cb035a067c06b805f16662cdc5a68085063e3d6436a8b3913b62d3c1508ef71cba039c0708f5b16753bde2c08b4493b70b2c0d68b3303662d3406580d90d2a035c36a8b39166e09a47ac831f010a067c02f860d0c1215fc4ed8e5d05260b7c59d4e5d9cba08aa36ac2cb03662d347ac8b37063e06b45998085033e036406b805f0d2a0a6436a8b4f0c1a18242bf822b0e721edc38280bf13b7039c0748b3b0c422d2236ac2cb03662d3406b86ad1cde2d02365c00f03010e7e34a8f4c863f035c065869503be07941368b3885971944322813705960c7c1cf835106420ce436581b317c6041c190829f01b2035c065805f0d2a0cec36a822f045215fc0ef860d04da1c6e3568bb28dab067c34b87390f6e1c6c0a0850f0a2226ac0e589da86470c8c11746cb853e06b406c80d701961a5477b86cb0e6220043a786ad16d61824307839d16ae039c166439f9ef22f321cec0d90d2a035c7a643778b5e2e92191ce0105990c7e09b81ad01ae0d5c0d9831f1cde2d7218fc0d7026e))) (q (q (ReplayFast.packedGroup 6 0x3b5c6018c1f08013b5e19d80850346017c05f8ed71ec91b2e3658f8d17d5401e2208c0a9f1b3e343658f4f1f29400e1529002a00b017c05f86fd10021b9403980031cb9400e34a808f04d20b9406e4f8d8d962fac36585f300be3e347ca500197361ab45ce4f9598161ab46064f8d834610ec06d80cf010a1a5422c8c0317260a7c05f86fd0dfe200440186f10f261004002833b161f2ea47a88269161e09bc04c46cb8be6021402f86970c9a191434a843f07b61b2c7a789db0b1a3e345f88b8f17ce06942c080bf153a1bf438085e310021fc43ce878908d6143c7ff4f8d8d963d3c4ed843f010a05ec165805f0d2e1a540d180bf01f23e54048841b004603741528f8c9f2b1c043f887890dfe200c3c9843f0be602147ca8fad200210047274b01970e3d445805001887e17cc7ca86ff10061e4c042840118293e561cc8f949fff0f1c1e6839107323fa47278c148d970f6c21f85f3010a017c34b864d0c8a1a543658bf1171e06947ff8be713b616342c080bf153a1bf438085e310021fc43ce878908d6143c1e64fff81b610fc2f980850d2a11645f683991ffa3f047d54ffd8f0e3fee401879308013fd65858f5117491b2e1ed843f010a0b2c02f81a31fea276c05f86fd0e0220043f886e50f121b2c24b8ffd1ff605540b28071000a00dc7d68b310b022c727fec0850346036c067817b0d2a3e347c78b8304da127c0ef8fbf166d1b2e38087f10f121bfc401872503460f6c21f85f3010a017c36583c69ff703547fcc6510c8a0cc40a84ff780be1c043f8878912d60f1a7fac459034610fc22f808500be1a6c7fa80bf05360a7c5c38f5108693fd622c80db087e1a5438087f10f1225ac7d68fc18afe187c3024fb581aa19443228fb50662054a7dac1a3010a03fc0c0496b834602141cc833b16f917ce7e0896b0be6039c07487071d023f627a4c6971bb917ce7da8f491ed63fd441985f29feb3a042f94f499e9217cc74080ac8be717cc4b58bea9fc302fc75d813c9e9317cc7da8f4f1e922ef41498b929e9325ac7da8f4f0be62fac191c2cb00be1a5415b836f06e618243068375063a183c2bf8bbd06462e4a2f9c5f31fc225ac7e08f49015a1c1e34b87069fdb1a5414786090c3a2e5c1498bc29e9317cc7da896b1f821a5c76582b70e0f37745f745f39fc21a5c7e082cb1f6a14a4297852d092e25ac042805f087e0f6c7a48f431fda2f9c4198ba517720a74308846b0f4a1dc438385f29fdb0ad47f64f4987b610fc7f086971f820b2c7da85290a5e14b424b896b010a017c7f98be71fc605f47a480be9fe70f6c21f805f1fda0a3c15b82b1174a2e3c0f28ff1078e0e441cc8fe917d93fc634a87850f1a20043db879d0e7211ac115860f0afe180a7f0c2431fc13fbe19583729fdb10fc34a86090c1a183c6f1c57f1bc53f864b58fc11fc23fae34b8ddd1d022fba5ccc44d0d2e0b2c29684970a52017c5cc839107323fa47278c1107993fa634b86951fcf024420d4e459c8a03725ccc44d0d2e0b2c29684970a52017c1e383cf07ba16045cc4fe180be3ed47e08697059614a42978f4f17ce0f6c7a4844d010a3f826f1c3cd1bc611aa7a4c44d1e913f963ce84669fc305f405f82a117193ed65e98fc108a62f6c4b58fc108b6115c7f08fb5106613d45f64fe184863ed64b58fc108b62f9c7f0829d08ae10ec06d80850596017c0be80bf0e021fc43c48735171a07942c08fab04623ed45f64fe19f82116c4b58fe11fca3d0c4198ba49fcb3f0422d84530d321a6c7f0863107b62f9c22b843b01b6033c0bd864d0c8a1a542c68eed04d209bc0be8fd79fc6021402f8fd7177e18445654fe3852e0a845c44eed80be01b45cf8b870b023bb27f0c96b1f82115c2298fe11fc63d447408ba49fc725ac7408b0a9fc31a6c04984349fbf00d41cc80970dea1bcc3f888030f121e7c5bd4fdd88a630124b5cfc112d6038407480e71fb20cec7e84fdb80d60a9c06e4fd98d2e37745e14fd18d2e3774589cb131ea22eb258ccbb31ea22c627e2c69508863f446064bff87ba0f5c5ff4f9d87c2119a078c0910d2e1a5420d83a100461a6c1538f9f01e20372603cc0707ca119a7b6c6971fb13dae34a8fd09e3b0a9c1cf4e7780be39da773c1a3010a3f12735c45b181925ae19d896a98230f741ed8c110a72303a610c61108d1307e02f800500e530067278f1c97f30f746104baf88a6116c60e4b7b80be1a5c1ed83c71eda119a4b5c1a31f82021434b86951dce024422b841b005e0e845bd8b911f0209b413582a504de2ebc6068bbd17f2110c01d896b183e3f6a5d7c44d087e30047358f7900763cec04c4b918d2e2ea421f8ddd17592dee34b82cb08ae14b424b80910d2a106c1d08391004600bc1a8805f175e3ca47c0826d13b60a9405f86fd0e0220043f886e50f123de45c88b7b17252e4602f83c7079e0f5c2c08b90975f1a5c16584570a5214bc048869508360e841c8805f17522e9c5d783d70f0a1e2440087f10f3a1c0423380bf175a0a3c7ce8ec89dcf3f0434b8ee71ed6110c2248ddd181d3dae77382a303463f04042805f017e1bf438088010fe21e743c48f6b1e862eac5d48fbd9e86017c34b8399175e114c1218bad173e18441ed846b1eda0f1a5d7c2cb00be1a5c2968529092e0f1c1ee83db175d3dae7738fc11fa63ef427a8c0296f7) (ReplayFast.packedGroup 6 0x3a42118c45b01b603c404282cb00be08c41b9831d059e2e6c5e38293017e3b745c142cf81e20b3c12884070f460a645c44407859e0b2c06d823106e60c741b7837508b203c4042805f017e1c043f88735176e0e7c7d88b94873f021402f80bf0e021fc43c486ff10061e4c2f983991f56101c2bf825516850b3e06d82cb04620dbc1ba8459019e0f6c078808500be1a541cf826d04d200ac0ef81e904de2e0c5f48293172a2db401c80730dca1ba440087f10f0a1d4c7d582cf0afe3c025f4c0db01aa03c404282cb00be2efc5b88399007201cc37288010f0a1b141e38013092e127c24c810316762f14590816902992e0e34a80db019e0f6c165836f06ea0e7c134826f00be02fc38087f10e6a39445bbc2cb01b60dcc18e80cf1d3e2e221cfc05f0d2a2e7c5c38293017e40147d386fc8463116c06d80cf07b602141188bf117063d4a118c45901b6033c1ed80f1010a017c34a839f046209b40f48725171e2ee45bb829317e91c961ed80f1010a017c34a8fcb017e1bf445a8ff7100215fc3ce86050c1e143c235439f88b2036c1ed80f1010a017c34a83779ec202fc37e88b5100215fc3ce86050c1e11a2118c45901e217cc04282cb00be2e7c5d28295017e1bfc7fb8803092e127c3928fb5167103c616582bb04620a9c1bb843b073e03c47a6844f1eda302a078c39f08760a9c22280f11f3e2dec77d40f181e2303a1cfc43b087e10f40788c0286ef2fa41bb81a31d023fac76c43779d020e7c5f48231054e01ac15d85f305963f747a68ee717de2f9c07e8f9f06ee03727eecfdd1efa2fac7e9c6ad18153df66068f6588aa30121cfce8117d208c41538f430be60214165805f1eca0e7c7be4fbd88b6115460d4f6597d208c41538f430be60214165805f1eca3df67bd80bf0dfe200c3c98f7d174a2fbc5f38f9f1e462fb27bec08500be02fc19d86ff10061e4c5f48231054e3d0c2f9808505962eb47cf8fad17553d96042845908aa303c5f78bad07320a6c5fcc0bf1ff61bfa5f4c231054e01ac04282cb17f22fa40d18e8101f23b6406e808b01222fac5858fdf17d92fa6740823117d23b9c5f5437786ee2fb2773cf431dcd3c762d78c0297d32fe41188f430be60214165805f17d23c747bd80bf0dfe200c3c98f65174a2f9c79180f117d93d961188f4305963d4c078833b1ec93d4e19d8bb09e3b3c741184be997f208c47a185f3010a017c34b86951efa3dec05f86ff10061e4c7a98ba517ce3c8c5f6809117d13d4e1188f4302f61ab47a94f8d8116024421a4f7d84620a9c1cf8bf99d022fe2791c3991ef905061e3800f073205045a34bf997f22fac1188f431dce2fe65fc81a317992fe61188f4317f23dec2f9808500be02fc79186ff10061e4c7c68bf108ae2fb47d6c39908013e361188f4317f23dec042805f017e3c8c19d8f431762115c7b2c7010fe21e2437e88010f3a3d0c7b28fbd17553c8e5fc8bcd010a017c05f833b0d5a3d925fcc2311e86116c76c8bf917d63b9e19d8ba89db3068c0d28bf097f3021402f8bf9017e3b6414d8bcc9db308c47a18ba297f30f6c22c845b04620a9c34a86fd116a20042bf879d0c0a183c2358be308b20f6c5e6850f1fed22d638087f10f123eac7d6896b17d908c6740823084b3096405f46cb8532395a202c70717e108c6202823117de03f42f982cb0d962dec45a8bea86ef1a5c34a808f06ee22e245acbe7171e1a5c32686450d2a16042c688b3116a2a7406e85e3054a2a7c5d282d504aa257a5bdc69505563c8a365c40504622fbc5c785f30d2e1934322869508aa2fac2c68be70b022a742f1862d153d08c6202823108761b2c7a78f6d059605ec2268efb183a3e7c1528f528d971b2c2278c23089a3e52365c43b1e9d08c611884050d96068c042805f1e9e276c05f87010fe21e245bd8b991ed92dee34b82cb0a5a125c294805f183a303429c8bf91ffd1b2e2f986970c9a191434a80cf01b6114c22d8457175e3f745cb8c0f0b1a160454e85af06ae178c7e98a09153e0b8c134423184623d3c80081a3010a017c1188f4f13b602fc2f982cb0d2e193432286950b1a3e545bd858111662a7419d86ad0bc62ec48018a9e84631b2c4ed82311f293b3660d86ad183908c680081a3010a017c05f87010fe21cd406d80cf0d2a3b342c0833b06c21ab45d88ed904613b360d1808500be02fc5bdc33b1ec91b2e06d81a3080a17cc04282cb00be116422a8c0f18362e5c6028399053e02fc37f870110061fc439287890d963b341e78b49092e3ed2365c6951f8110165bd8405171e1b2c2f982cb0d2e3b9c29685291e9e125c2978be717d61a5c32686450d2a0f6c58785810b1a1e1454e88010bc61e742354ee78be6021422d845717d62f9c5f6858107323ff47d54ed78f0e307e4018792880b10145bdc43b087e110c7a78c0c880b1b2c2028f4f13b62dea603c08f054a03725bdc697059614b424b8f4f010a068c02f80bf0e021fc43c48b0f0dfa20043ce85290a5e2e4c7738b45094e301a587c05f07b63ffa202c1a30d96021402f845b08ae276c05f86fd0e0220043f8879d0f1210145c98b9507322dea202c0850346017c05f86ff10061e4c37e88010de2115c06d80cf0be61a5460f83db1cd6300c20284010b5e00145874c1f810a068c02f80bf0dfe200c3c986fd10021b9422d84570be6)) (q (ReplayFast.packedGroup 6 0xdcc191823105220ad418f84550c12183c1b78375010a017c7a48b9b034a393218fc31d010a2e5c1958f6b16923d947de810703423dd215ac32304620a441658141056e0dcc18e836f06ea01dc042805f0d2a395c39c87310f6e2004382874f017e0b340d2860f1f7a1822118c141056e0c8c03b8ef905960dcc18e836f06ea017c34a8bad011e3ca4736826d172e09bc0ef82931d21050615a8f5b056a08c403b8377010a017c19180f102823d0c7ac80bf0dfe200c3c986fd10021bc42f9831f17de2f9c7918bed08423eec585431f86760ad60a08f4300ee2eb45d2823117661a5c6ee8ece846301dc0a08695056a0c7c19d823117dd0c7e15a8f430d2a2eb4118c4551c8d05060a08f5b0461095e36b8b9c846305045f581411726050403b8377010a017c11889db017e1bf4400874f06460c7c12b8c0d0bce1e8a18fc1411751095e04780bf0dfa20043a786951cba077c1ab826b04de0b120a0c07706ee021402f823113b602fc38087f10e6a050419d8b8f063e2f9a0a0c645046219342c689db00ee0ddc19185f3010a017c34b869502822e3c5d28be7011e160454e8e5d03be178c135826f159505062f980f100ee08c412b8377010a017c4ed80bf0e021fc43c48141173a2e1c3838b990e491c1e06d84510e560e645ca414180ee08c41bb808500be276c05f86fd10021d3c19187070c8a19342c685f30d2e1a5445a858102822db245ac5f301e201dc12b808500be02fc37f88030f261bf440086e51ef210747d68c1484af1914326858d0d2e1a6434d8695172e18c460e858102822a7a118c07706ee03c4042869504ae3d941188f61116a0cec5c781e51cee0e7a45ac07706ee021402f80f104623d8405f86fd10021d3c12b8f6506461a545cb8bef03ca39dc301870786ae3e82118c07706ee095c5f5807706ee095c7b28323010a017c14a80bf0e021fc439a823086ef068c3838ed884af095c1bb80f11ec2021402f80bf16861c043f8873508aa017c34a8c190afe0e7e30e860286ef01dc19d8bee84af0c8c03b80f10be6021402f825708aa38d47f68ba5034602fc1bb86ff07ae200c5d38793083a25ac2008b7c84af0c8c03b8695172e2eb45f7829f011e0ac413481a304de095a191c0f1064602b4191807701e23be45e1432381e22ef40788bb90346021402f832317920a8c05f87010fe21e2403b88b51e860e7c5cf48b597922f0c2c9845317310c8e0788077178638d47a3407781e201dc21d80bd087e110c6068fc50646110c21f843d181a401c5f58c031f020cec5c847a386ae0b32392c6ad1735095e042805f06ae394203bc07717a508c65d486951db501de22f80f10be61a5c32686450d321a6c34a82310c6201dc4198be70b1a1c945b68b890b0205062f18a9c80ef117c07886990d3608c4318814107b617cc165805f0d2e01dc7a18f4704ae3b645f3852d0a52184439284970a5e378a12bc23100ee3d0c7bd80f104ae3d1a03bc45f01e21a6434d82310c6205042f9808500be193432289db0b1a01dc05f81a317ce1c945dc40778c8a19342c689db08be1a6434d863107b60b2c34b86fd0e0220043f886e50f121cd458784970a5a164c3928f8f00d201da392c61116d901de24b82cb00be2e747c7807300ee000c0aa8229063a05422c9cbb9080f2f243568bc6846305041ed85f30d2e1a542ef823106a20adc304860d0b2a164c1b68a32846305047b582cb0d2e08c40d18ed90a5a14a424b852f1fe508c60a083db01e20214165805f0d2a08c47b080bf0dfa1c0440087f10dca1e2439a833b171e401472b807300ee15fc18e800502aa18341e380d3092e04e40a88b40873f03c47a2423181e208c41cf8fcb05262e3a1cfc23102820f6c042805f0d2a02fc1bb8f8105623d9c45a4377810a017c05f87010fe21cd437e88010e9e1b9434a8b87174a4014039857f0006180c114860f06a60b32118c0f117722e7c7c082b11f921c945e3414188be03c42f986970d321a6c34a82311e86050441986311e8e0ddc0d18ed917ce2e9422b861117da16bc550437781e208c47a1814110663d1c7bd825787b6021402f80bf0dfa20043ce8c2117cd050611880db0596116c0a08ed91fde3aba0a0c45908b608c47a180db07b603c42f982cb00be1a5c32286950c9e0ddc1b7837306ea0c7419584b5080e050414886e904ae29fa0a0c3db01e2021402f80bf0e021fc43c4871702821ba45f1839f1f051ba65e3849f1675101e5d88bab16720e64751849f0e3a1e3c1e3437788b2036c1ed80f1010a017c34a837708b208c47a180f10be6021402f8ba5173e2eac14a839917f108c61ed845f01e217cc32686450d321a6c11886310b1a1ba420381a317ce2db430887a317712db634b8695154217bc54f47a380be2e245bb85811d59101e0788231015a03c411886e9080e0f6c3d18b4386762e3a3d1c085200a16045f346e99fc62f9a203c69b0d3a03c434a80db019e05ec22f83db04621ba4134826d03d20a34137808500be02fc37e870110021fc4372879d0f12101c3d1845d1fae2e1460a47a387b6109423486111ef11ba6322864d0b1a1a6434d86311dda2eca203cb8916e22f240f08fbe8463036c1ed80f10596017c34a845b046202e40d28ed917362f1c1b7837306ea0c741678fa917610b3e06d80cf0d2a09b413481df04de) (q (ReplayFast.packedGroup 6 0x308c53f8087089e1c643ed8703162602fa58cc79313b6050403b82cb00be1a5c34a8b190a5a125c5978091083600bc01683911c7e2dac5a98835089a0f3c3c687b70e723cd403b805f18322d52597c1410d2e0b2c58c852d092e14a43c989db0c8a193c5978b7f168314ec2584b2f9df601dc02f8b6b16a62d8c3aa858107323d041e78b510f1a07843db873904552c663c9814100ee0b2c34b86951632024420d802d1c7e3a7258cc79313b6050403b82c705963bec4b58a33054a3e5c0438f5f162f1a5c04682cb030e03fc5bf80770b262d3c7c78b9d06421b3c589c0e11ccd28ce34b8a328eab01dc7bf414184860502382c077058e0b2c5b28b6b1f3e1d520a0c07702822bf406d80cf058e0b2c34b86950e0a3df45b08187005609b45d485af18063e7c6024afd81b6033c03b82c705961a5c34a8453175e115c5b28c0f030e16bc015826d17591c163c9814101b60b2c3828f9f1d991c1603b85930f26276c06d80cf058e0b2c34b86950e0a2dfc0c3802b01fe042c1368b0f01c23e5c73385af03162c42382c43b01b6033c03b82c70d2a2dac5a98b630eaa02247a8826d15fa077c0708fbe8283090c03b81410e0a164c3c989db16251c1606d80cf00ee0b1c73584571e3a1c12589c0e90876036c06782cb00be1a5c34a871b16fe061c01580ff021609b45d48b93168a2ca4043832102ae3ada587c43b00ee0b1c02f8a7d010e02fc38087f10e2e29fc2d78b95168e142c5954a7f80be2d3c598850b173929f621d80db019e017c036860d170e2ce40448321017e3aec755471b80ee2d820a0c79314fe090c04dc0db0d2a033c34b82cb030e00ac136810b01fe2dfc03b82c70136115c0a085f5834e2d3c5a382578b5e2ce20a0cec901d210ec03b82c700be05043d18087017e1c043f8871704ae017c2c08b4f1662142e1908e42828303a421d80db019e017c0a08c15172a18345a385f51655026e5bf86450c9a163406d8695019e1a5c1658187005609b4764810b01fe0f6c074843b00ee0b1c02f864f0b2612d438d850b1f32021c05f86fd10021bc43ce846908ce095404d8a7d0bc2399a53ec6970a1e29f238dc0770b263b2402f8c2317622e6c5a68b2f0beb021c0f2832102ae17d2285cec907b603a403b82c700be1c6c3d18087017e1bf438088010fe21e743c484671f72142c5a78fc317391e8e5d98581170d1c6e76480e900be1c6c04387a294ff01dc1638b6b14fe3d0c5874a7f80ee2dac15183db01d210ec1638b530b0229fc587c75508ae39ea53fc07700be3d447698afc92d701dc74e47a3817e1bf438088010fe21e743c48fb68f2701dc165869705561c1c07887a316ba2fbc0468187003e3f5403b8f1f16ba1a5c04682cb030e042c59381571e0e017c21d845908b62fb45f88beb07321e4a3d1cf4f0e0e03c403b82cb0d2e033c21d845908b6164c4b587a316ca3ef46078b7f030e02245a480ff093e0d8c53f496b80ee116c2c9843b019e1c1c07882ab00be1c14043829b017e1bf440086e512d51e8e03b845b0b26116421d80cf0e0e03c415582cb0d2e1e8c3068b631826021c14d8b7f030e2d1c07f849f14ff0d8436747a38f463d0c03b845b0b2610ec06a80cf0e0e03c415582cb00be1a5c53f8b7f030e00ac07f810b159615fc7d581410f160a6c3ed8bb116722c7c38c8b01893e3e12565c6510c8a0ccc11d4a7f8f463d0c03b845b0b2610ec38380f105562d5414d83768f4701dc22d859308b210ec067870701e20aac165869714fe2e543068b6318260a7c04387a294ff01dc22d85930876033c15582cb0d2e1a545658187005609b453f829b053e2e1a53fc70701e20aac34a8a7e959701dc22d859308761c1c07882ab0d2a2d4c14f8a7f9f820502519c08d030e007c7ea49ab893e3e14596496b80ee0b2c02f869716c22dfc0c38b4502162ca445ac0370fd3055c03747a396fe061c5a380ff06423dd23c9c3db093e01c4395c3c70e4b3a0c372470788aa2dea2f9c07705961a5c34a8b5d174a02342f9470580ee0b2c34b869516c217cc5d4460d80ee0b2c34b869516c62eac2f9cec7030d164e0d381ab169a2dfc5b4437781120f6c02f8695028202fc2bf86fd0c0a20043078f768283017c04486d91f5501de165807701be039c074814106ee3e945e1808b015a101615b84551c890dde740814180ee03a407381410b26090c20285f300ee039c07080e902820ddc3068b0b17ce10845f685af171e2f9c34b864d0c8a1a542c68beb0b022a7236bc7e90efa1dec1bf460d8676101603b80e701d2050420285939fb2164a202c07701c23fd4121807701c22c040748fd102822c642f9807701ce0384074814106ee1a5c32686450d2a16347ca8581153a178c3168b6c86ef2f0c5f7833b162508c61c7831e82830b2c0a0845516f601dc07480e71e8a08c20a0c07701e303a45ed407781e201dc0a080ac859f017c7004141828201dc34a843b056e3ad203bc14100ee0b3c77b8404859f0cec167431f86ae26aa167c1410d2e0b3c227831f0646113458b43238d2e396218fc141089e01dc60e8c1b089a3db2167c141059e2ea42258b9117610b3e7c08fcc84632f0c5cf82b11f1105060788141046202b215ac05f059d08c60a0832300ee0b2c34a82b706e608c414882b5063e115430682370d2a050415b80770596) (ReplayFast.packedGroup 6 0x2dac073844d017e1c043f8878904ae3fa41c883a116be0f5c1e38497093e14b45b442a780ee0b2c02f8b7f16ae3aa45b580e7089a02fc37e870110021fc4372878904ae3fa4016839107422d7c01d83d71f45096622c8f6a81371a5c04c80770596017c04d80af0176164c22b852d1fd229f424b839107422dfc2538b5f16c22ffc01d872b00e5026e0a08fcb0d2e026404880770596026c5de8b611726039c5bf818702162b2a04dc14101323f2c07886950d2e02441658259030e00b420d809b08a2115c76642599f9603c403b805f16d62d5c5a98835089a039c12b8fe907422d7c1eb90051d5a0024115425788ae25aa078c69500ee0b2c02f84591f023fa401683a11c7e2d7c5ab8b6116a63aa45aa803b07ae039c03986e510021bf439880bf183210fc2bf839f16c9026603b82c701e202647a1875516fe17d407880991e861d5434b808d0596061c085814106ee2dfc764825900be095c5a38b2b175600dc0ab80871cfa02fc21d8fc5089e303c6ee8c1284af03c404c8f430eaa1a5c04682cb030e042c0a0837716fe3b2402f808904ae02fc2238449087a39a4611425780ee0b1c7a1825700be1bf440086e5054e16bc45a8b1e854f1bf440086e500be22d4598409984b201dc34b869b0e3602642c98ddd031610d204cc14101e209644ed871b0d2e0234165818702160ddc5bf8b1901e2276c0a082590e360a9c04c8447089210f41918c1c81333c340448697011a0b2c0c3810b01fe0ddc5bf805f017e1bf438088010fe21b9438b8a7f0a1602647ae8b370fd22c7204cc08900be02fc38087f10e6a1bf4400874f0de209bc03b82c70592178472e822f000607841908099166a0a0457d450b80be2cec590850b17110a9e34b808d0596061c08580ff16fe2d0c5a6425981e2050403b82c704b23d0c3aa8b7f06ee17d43aa8697011a0b2c0c3810b16fe3b2477d805f054e1b1c5d58b471656021c01b8157017e1bf440086e500e20f6c6088afd0a511b1e34b82cb16fe19143278a331d92017c04480bf0dfa20043728077058e2dfc34b808d0596061c085845315fa1c147ef85af1ccd0a9e3aa8697011a0b2c0c3810b01fe2dfc77d8077058e017c1538089017e1c043f8871704ae1b1c2d78f8f1f0a2cc2363c05f163e2c045d8425784ae2d3a153c05f17562d1c5958c13010e055c24f8fe084b303c403b829d16fe09642c98a7d01362bf212cc14101e2276c14e8697011a0b2c0c3810b01fe00ac3228b7f06ee193c5878a3301e2276c0a0829d011a2dfc1bb86970596061c01580ff02162c3c77d805f115202fc38087f10e2e1b1c078814113b60a745bf88a90d2e0234165818701fe0ddc77d82a70dd23c3413782589153193c32284b50c9a16340448c15168e304c727849f1151096602f8b171ca216041a982588dd32efc7ab8b3b0dd2022436742a7853a02345bf83770d2e0b2c0c3802b01fe042c5878efb00be0a9c7cb8b13010e3002587c69501b609b4587429d80ee2d6a078c0f11ed60504078829d0e3602345bf82cb06ee1a5c0c3810b1f962e4c53e8acb968a2b2c594429d81e23dac078829d16fe29f40a083770d2e0234165818702163f2c76582b1054e2c665ca8b4716562b2e1908157001929f603b82cb0d2e19143278593146714b45a0852886ef062c7d242a7873211140448fcb0d2e02341658187021603fc5bf805f017e1bf437f87011002200c3f886e50d921c5c39a82a706ee1b1e59b8b1d0d8e3e121bbc697011a0b2c0c3810b01fe2dfc02f81e5002600dc58d83211cad0a9e34b808d0596061c0858b7f163e2ce41bb8b86853b03c403b8b631ed60e64222814100ee2d5c14a80e705961a5c5a98ecb05622d540f2829d0a520a9c29d8b66854f1a5c16585290a5e14b424b807700be0f741e38ff11e210a7603b8b531d960ac45aa81e5088a022414a80e700be1a542c980bf1cba1bf42bf88010c061e74307861d16ca0f6c23440f1828201dc165805f0d2e1a5406780db0876115422d80f10b260a745bf81870056042c1368793054e300c5a28b29011200dc0ab8ea4854f050406d80cf0d2e0b2c14e818700562dfc06a82a70b162b2a3c9cf611eb22e7a382c0f100be2c7c59c8bad006e3e1a153c0db0d2a033c34b82cb02820a740c3802b04da042c07f8b7f00ee116c2c9845501e210ec02f8fcb14fa021c05f86fd10021b9438282a7172a2d1c1bb8b2a8e0b03c45cb8b49165a0dde0ab8796854f10ec0a08fcb00ee116c2c9845501e2036c1bb429d80ee116c2c9845501e210ec06d8b5716c62d945b0829506ed050603b82c70596017c34b86950f2605045ae8f1f17ce02340c38f07005a042c5938157054e021c14e85af17da106c5f5843b08a2115c0788bef17e20f6c0d48e4a854f05042f982a5174905063c982cb0d2e1a6c34a814116323d0c1538a330e0a1d5422f809108363ecc7ed4b19828201dc16586970d2a2c645a8809108362d84016818696a32c643c989db028201dc16382cb0d2e1c6c0468b7f030e28cc07f810b054a2d3478e8b7f17562ce40d38b42969b017c5a78bb3173a069c1908e6514fd2d0e34b808d0596061c08580ff16fe01dc163805f011211242d78b87163e2ce40ab832102761c643ed8703017e0384597c18b16052c4e03b85930d2e02341658187021603fc5bf805f1766))))) (q (q (q (ReplayFast.packedGroup 6 0x1a7603b8ad48d2701dc562464f80ee2b8231ec73d04b518362ec86aa8beb06bc03481651cf117ce2b280308b271f9c3a5450b81ce1e5a227c42d1bbd106e1a38284880f09cc1388c76880b358c69c833b19dd0ffe29f8dee87d71514242439f806a09cc797432b8a5214ac246850286471d0c393431f9a3a0c8466b42d9834e0032163c7710f3502fe7408098816b2004391409997ae2f3404c8189031602240bd86510c8a2dfc19982c70d320cac34e838f016a0c7c1ff80bf1e861e4c59f8061034e0b6411f8aff16ea2c94584804301c63bba16cc32b176d061e22a8434817f02640bd86510c8a2dfc19982c70d320cac34e838f063e0ffc05a8697011a06b40c380ff0032062c044863d0d36193c16c83231f9610d421b8ddd1be6026c1f585930d2612bc0aa81d1167e04ec38c87db0e0602fc1cf80e316110e7e5e38bc50936275c4ec439d8106038c13b803f01290dde0098f270e7102d6044818903162dfc03b869715b22b245a58ac5158e0a5403081a7007a0ddc04a86f310061bfc05a80bf15de111c6ee8af686ef01dc13782731e1a2b5214ec08d03720a72195c24d05690c8e59f832117190b660308063166d026604c824505690b2e0d780dc856b01dc56e42a7811e374a04cc09916b5026e0268dda81332f345eb809909ea026a12bcee30457018c115425381ea019c76842318e0602fa05ac43d1de9026e34e86510c8a1a6419882308133026404d81b3016a093412b40b5873a026a04cc0770131026e5ad80770132026c34a808f054a09b40108f411ea209a41378253010a068c1268efb1dc202d412b829d81fa096622980dc84af01dc57c86ad15ed094e04d8f510d361c1c21a414180263e4437a40b580ee2b4c5778acf158a0a7c01f80e51ddd026e03b8099016a026c19d8f7e813702d47bf86510c8a026c19c8ba517562e1c59c83210d2e19343228ba90b1a1e8c27a89dc816b1944322809b067202d45ae8b6316a62ccc19086970c8a193c7e38b61096a2da424f84ef13a902d604d80b506762f3205ac6510c8a0ce45d28bab170e2ce41908b390d2e19143278fc7175212d45d8849f09ee275204dcba3016a026c7bf410b85ae037205bc2d901b9026e126809a816b3d3c5ad845b01f22e8c322864f013602d425583f91da902d60b580691ff1026e03b833b15c102661268ae080ef0264740809b00ee042c04c409b813201dc7a1809b073e062c744825300ee02641cf88330596026c04682b300d60dbc1b981d301ba116c19580b5167606a45e3409b813201dc16582b306e60cac7a180b51d620a9c3aa407781320b2c34b8695016e024403b8b7f030e00b420d80db1cdd01de05b8091013602d405780b9013201dc16586970d2a2d4c5ab814116aa0abc1b7837304da0dd418e802f056a106a0a0c09b00ee2d5c5a980b7013202b405a80af017202641658695056e11641b783730c120dd418e860f059d02de05b809b0132095c05640f18fb61c3a05bc09b016a02bc05c809900ee0b2c02f869516a62d5c05b808f1cda0abc136826f06de0dcc0ef8e98816f01dc5b180b5015e02e404c82cb0d2a1d545aa82b706de0dcc1ba831d059e02dc30787390c1218143db84550afe1e345b28fab16c102d604c80b501e20e7c085c259106503c605a809105961a5c34a80f1030e00b420d80db028103c605a809b013201dc5a98b57052603c405640b5813202d41918e8106ed02d604c810b05960acc1b9832b06de3d0c14e8407011a3ba41cf88330316074c7448405089e02d4129ceff016102d605a8077058e2c845cf8b05177a2f0c01b815704a60f6c79e444f96760a4459c4407813201dc5aa82911e590a7604c810b05960acc1b7806b00be1a5c14e808d030e3ba407f81d301ba10ec20380bf010e0224306440781320b2c1598373063a017c38087f10e2e101c79f813a880f01dc6ff439f9d020262085c0990ca21914085832316fe0ddc19a8e848647039c04c80771e59042e04c810b051e0a745bf8e6e84af02645bf82b71cdd042e04c810b1e0605065bf8e6f0131042e04d807716ae2d8c5a9810b088e10f45b48f4916c9042e03b8b6301120264165805f017e3a5c380875516aa1fc415b873512b60dca04dc09900ee0b2c328864505520dcc4f18334813301dc165805f0d2e1a540a0809916ba2ee478f808d16fe061c1bb802b005a03fc085809b17da106c5f580db0876116422884570be609b47bd8be717e2021c0d4844f017d026e03b80991e3e2d7434b808d0596061c0858b2702ae05041bb8f07058e022404d8b8f1e862e943c985af17ce095c7b181a917e20a9e22d8f6a84af11145f5409b811201dc04c8f1f16ba1a5c04682cb030e042c593815702820ddc78387970dce200c379818b012e2c2a04cc14100ee0b2c02f86970132026c0358f430f26096412b80af0176164c22b852d0a523fa453e849707220e845bf84a716ae2d845b58bff0a7e0f1c5b287851bc20e7a12bc6950d2e024403b82cb04ae30345b08187005a106c22b8fd284af1a5434b80910596017c1538257030e0ddc01680ff0216106c21d845108ae101c191844f017e021c0418b2e889f017c37e870110021fc43ce8717073e2d244d58c1a873f0f6c610432380be2ecc5a78b31183a021c01b81571e49095e03b82cb00be1a5c5ab8b331d52) (ReplayFast.packedGroup 6 0x3a547f34b13962e06845894b17962e33140d48cf4962f069c0d181ab198d2c4e0d281a319c52c3e07480e101ce3222585c3c916131c940394259836603ec12c4b058abe1702580c03b07ae0f24392807095ff147c57ec48d09f92bee2ee843695f3187c1764af7834e0c8409d451b891a146c27e496b8b9a25aa100c2011a712bce372807295df0214031829f0346398a575c1af070a0772573c03900e517ce2b385f295c313b42964add8c12173c4ee4201840233ba317c2a91e0908061008e810c5d2b6615482ec95ab0d34189431f863e358a1c5c38d07161aaa569c0a905d92b3e17c8312959714fc0ee4ac9806a0f843e08070958f06f40a54ac58b9e171a53fc6f1012d18be19d8d62859701a416546278c5e189c3554a7d81c200d40374a338baa1aaa4f1c1bf13551f560f1825b0faa080a4eec60b0c12276e2af85c693b30e4c1e345fb8bf60372100cd51040234e24ebc7dd077d275622d840493570adc6f8496b8ab2171a100c20119dd256e74d846691b702d40c048b58f8201ba454c2f3067920d61df85d90869200618487590eea0de23dac13d1bf2004a3a2c74101de1ed23a0c6290c461aaa397c0c7018a0dba31ec12b040e00c2202c2b70c150e7e07880128653171c2ac856704450a1e07382730f25080668e81e5050e0ca41008c908653039c1488087073d08061438d1d080a1cbc0ca815501de06c4073807703ca018c148808706a232d4081815702ba335c5ea8d830402342c0cc832903ba14bc2a2853b0a8e36046c286ab034a110421787850e8a35ba194c1b100a206640438375071218f4355826f0bb210b43a08805065a0ca40a6831509461fa60f682228f3b01cc73986ca8f372aec03947458f3a1e6a3a0c14b100a17642bd84308e5f065465a81030a1600dc203c6e71ce20482143c2871002312c1258291080e32443f48d0a850f0a1c3a28c4a840307940318291010e09c43f880430a26096c3a0872f1d721b34101820104521554178867306f61dd424187ed072e15ba3a2cd1d04961d12419c02b02991d160778155008e02041f8874504e2342a3a2c1e500c60a44043825b0e82065465a8d0b1aee35bc081804310650a1e14387451001200e1c983c89003038c6484745850e312c0ca88031a3a0794148825b0e823af4057874502d605dc65a8cd71b06040c09e849d1aed1d1602380eb01be02041fb8d808df3174414242879a3a200414343c5837604240a5428783ca018c1488087106a309c139851304b61d043a28ebd1d721be4114831d050e17d461881a1020e04f479083c518c50a1e6138287185920d641a824b02e237f40f282910506101c289825b0e823ae411486730b4616a464888d711b61fa47844835992209cc0f2829104b61d1437c8cb519220a1e01e809485070a1c35482829003065440047d985221f6412d483387261b32400c801189520262e786aa90032004401c271100520160158113062a088a400cd1d03ca0a4412d87410e1a32d408188011007092c6854801808604823fcc57b077d1ebe1398291010e1ebc001863c8fe3021c13881e30c791fae7d780728fd300fc0f1825b0e8a1be404a47e78ef60dea3eec3a5074619623edc1a50f091f5e15b83708fab1cbc3a047cf85261f2e071803f04ee1eba3e4c33702991efe3df87328f8b015409a47c18dce1efe5fd80968f73038c149803f03c209dc114873317f602523dbceb90d951ed62278484866f1a04198432f865e192c19b47b3845e1ec677183c8800f0224003463d852218f23d7c0831d891e9e0418eee8f4b19a45b742cf85260b3a3d1c0651d591e6e0748f9c8f2f020c79e479381063da2289c2990a2501ce02f807280df017c037407580be01d2038c05f00e108a60318228813b020c04e425b810e096a0c0c08503010f2e03283ca879301941e4409581060252201c08908050f1e03283c6879f01941e743cd80ca0f32116c063045908be031822e827b018409e413f80c204fa09dc061027510060448400812f020c04b47218ff21c823c8c7f90f911e263fc87be8e9320143a446cd8fe21b32397c7f10e5d1c363f8870c8f0b20047b846c590021b123c1c8010fad1df640087908ef71df43bd476f8efa1dba3afc77d0ebd1d363be874c8f031f9c3ea47718fce1f2a3aac7e70f8118e640486388e9720243e7474390121f1239ec7710f711ce63b887b08e6b1dc43d247318ee21e0a396c7b70fb91cae3ed87b48e4f1f6c3d745079006141a245c80309151b2640186c88e47200c3c046d190061cb231cc7eb0c71141e3d9850689171e9c24540138da2004a366c6cd00251b2636480128d8b1b1400946cb80c61b2a38dc10700c23a4a38cc08f1c291c5e0478e0c8e1f023c708470781f637a218bc65f062d0c6632f83188b871a542e1423b80d608ea136c08f04d90996047826484cf023c1334269811e09a2382c08f1ba109ae047826a89ff1a5c27f45c78d2a171a280c6970a01140e34b850289fb1a5c27e414b80d2052a0a8c06902a1054e03481528103019c040414f80d2053a0a6c069029915f632e857c8b8b1a542e245c98d2a17222e0c6950b810c5632f83148637197c18d43138cbe0c4a05fc3fd017d0fbe02683ee8e0701ac6e1470180ee2be237fc07715ed1bf603b8af28de701dc57546e980ee2b9a363c07715b1)) (q (ReplayFast.packedGroup 6 0xc363ac830c8dff11941e880d501a6030c03580210dfe32dc6598cab090a0f5c3078cb1083a324465a8cbb088a0e6415085810e5a16b42d7826d19591bfe37f81731d391bfe23283d10dfe03540618e9717ba362424286230c52065c3554e9796163a5a74ec3d1161613aa74acd790ff30f5c6b8400b804600543fc40098012002c1e7446587a22c2c033889318920f946bd84651bd632ca232c89300ce31241f28d7b00d2335423283d11616055c0808e9d0dca1b9c3898bfb1d3e323c0c58ced03423a5409e4e9f80ce312401b80969d3b019c624803700d233540ab806e9d37198c3574e998826170274bc4c511353a5624b84e09d2713e42944e7d8bba02a421c489388c6224c1e983db00ce39f46234e91873210025f8c1a117e13a16068801f1b9939f6011801507a2167c1df46ff81aa034403386970a521bfa73dc54f0add39e606880c302aa077273bc067010602246128425189539ae0338069185e06840c68c349c5f0a841498c530c3e3102585ce3516160f440338023002a39ac6248e2f1ccd39ae1e88067004600541ed83d31cd539d67338c48909f213c4244b0b8b522192008c01100062c2a1d8c3b10e461b9a735ce2f188d39a60338c46915b1694456484f88c6213a733c3db07c235b2732c6e51d060f1a731c023002a15e41df48278bb61aaa40fc81f08c6209a400c2f110012c061c98b009cbb1d7c5b64e599ee60b22727c0d501a201a42958e4f0a51395e39183ae9c0f19ac2f38e069c9f12342584e4d82ae3362725c0d10186391e1a481dc8c47035406186229c8b034406181dd069203543a084849c870de471ec77b10211c2e385806e9c6b16a471a4b4d969a0c4a71ac023002a16942d083bf01aa030c24280671af231346b883d710c938be2d083be992303540618c9080130a4c00447a38f4608aa712c39307aa0f1a3d0c2a104551e6e233879b0f41387e02380ed01011e661598fee8e5b100c2fb872d0f3138562478e1187521962706c165029938062058afe9bff2cac346447389a6152c5df84729be305ec1fe85009bdf027c21a4de98e961d5a6f1c17b067d37863fa84830add376e34086589ba715442b74b9f83622e7a6e8c413086d370e34084aa9adf1a84206843496a3178c2a88b510b6135461a785dd01520a2269cc35b06f5276e048808f13b534ce1c782bb0c29342e6ba8c5307ae35fa681cc3b1a320f5c68d4cf59a2634742d78d2498fb15442b8875f8ebe1f0a440c08b011e176c10e828a90fb084418d484783ae211a41ac091011600a400b8835086521e613b8c7c908f22044238c0b0a0a21f2423c879108e14244588cc7812202342804cc585321e12423c847092e033c06680cb06e614ac1b08d689163144428788b09923187424246238c461212644c4d51809321e6e586b098c70244047896b011600a400b85cf18c531de2e385c90b96182a63ac5df0d6130662ea8c1898c710dc21a8475077d30c62b887550eb930b6045808d0339309e06780cb01220234605852b0a01308e1b0836c984309d41388c86983b1fd43ac8f12983731d41398d0298330244045847b0869305612a85b28ceb19d470f45878b0e1962609c255068616cc608c7810ed91d8e2a88570864b19a419246e18ec62032192c3250d161b843ff4b458cbe2d12607c1e50d8930362428434981702440468853891a140a194c0250196052c09b8329039e214a431c65f1c5d214e423885d0cd20bdc1a98e2486530094065814b02da054c0668c0b0d521a8c1a78349069a0da4048808b002e023c602885310c620ec1a98d33191a095413a88cd0652341a605c08b011a17d40ce4c058cf21fba601ce75027530060f881f30cb12ffe29d852a97f3018c0f086c497eb11241cc8581079d2fc60838b9297df2d6c7f34bed853e06ac7794beb8b5a099a5f4c66b0d612f8e07c8bd7836203725e9c1b301b92f366b983e11b112f26152827d178f07a41324b6f9a9e35840d88b6e978b012c0404807900e1fca5e1c7bd0d112efe03484ac8ae715442b94bbd80b2275a5dccb1f0b652ede30a8bb38dba1fea5d8cb2b1b8d2ebe21f83db16120f325d6c4f708012eae3e08072975316bc2014ba78dee025a5d2cf3b01292e8e0228120973f023c15780dc973b173c2e14b9b81ce01ba5ccc3e3080f101c0384b978d921b9a5cac06f0dce2fec3c94b9380c23f825c8c05900612e3e07a817701012e262b0867f0cb12e1e06480c70c112e1614881e304e2096a5c1c0951d860b225bfc1b50222054a5bec2f9069a0c525bdc67b0fdd2dde70c877696eb09542f18d4696e30d8471e4b6f85520dca5b6c54f0ae12da62c28b678e861eea293c54f0a4d2d96097831496bf08441894b5d8d761aaa5adc48d09fd28ce2f186b08d6f196c35b8a3296af172c3554b518ade2d3e3c487d28ebf1d7c1844b4d8caa15f25a5c7f51e150d061ab834096931af43554b4785e20d6c1924b45868a1aaa18bc2f9062d2d0e1a28314967f104c2814b3b8a1213fa59cc0a108692cde2ac85c0966b104c27e479f8e461e7a599c65d0c192cc635f86aa965f0eb42b74b2d8aba156c0184b2b9e560dea594c1d5038a0372593c2f306852c86044808716352c7e3fb87d2963b0b6c1c74b1b8aa216da3c6c2af1e1d0026031878d1dd63984779800904552c660458f9a962f) (q (ReplayFast.packedGroup 6 0x204c0c68cee90271b943be8e830dce01ac02e839908020f3c36484ed044e3a14674450b82760f6c1e8849708cb38d4270437d9b2636142d78d3e8503019c15a813b000204641e8806902f2391429f8bbf1b1e127c40e41db8352127c09e419182760f6c1eb83dd1ae635c42a2813b07ae01ac68c83db1ae21bb475986e50f063a3c1e880d501a6030c0338021090a3244307862d1a1635342268581052e0b240ed85f704de2fac69a413b80020f4406a80c300d601a403386e91b6200dc5e88d1b19aa055c0c8813b1cce35e42a284850c5a353c073850b0dce2fec3a080970332323a09dc00100d233546d88157006e22bc6bc80e9114e36c4000806919aa055c0808037032222bc6bc80e906fa14ec6be81a9088211941a8871302760c745b7806b1a36019c02e802105760a4c3c28087010634dc647824f05021c3a232c06919aa01ac68d805d065e358414f832110263ada1becdb1000200dc0348cd502ae06444578d79096e01ac68d8b0b08ca23145fe837d06a20c84197884886fb353c6b0838510be0df4604cf2b0d192ff61e8806b00ce0aec005824e915f10ac64788ad81c222d20c8cdb1000201a466a815717a2019c374811907a230246bd81791c8a14fc5df81911af9228e15f837e8dff034c06185d50dfd14f60cc86aa8323126c40e4077810e0794364400d998a1bc2000c0d5001a030c1e888a3090a00040c8853d00d601a4033805d056a2b6c6158c49187630bc623844b0352127c1c98c910c5a342c6208581079e1e3c03b8c2503361d02451c0010322019c6248c4707a6313230cc6190c1501de041829301c63e4a006c001032200340338c49188e0f4c2a28c4c8003003445185451146000403b800d07a232cc5e881731c89228e45183e1000235e2453c6e500dd188e2a28622914700040c88d6c80131fec3464001832200341ed80010a8a3a52000c00107b60f5c0c8815500ee0f4474a8bcf1c8900061ed83d70a7a112c0c8800d07a20354061806b00ce017445181a9093e3a5468c8545090a32443168d0b1a9a160407380090001228e0348cd2902b078411446d584aa3712313c5e70b05150e2f3835b17d106461e88ea5001a14f406a80c300ce0ad4313841d0a8632cc2a284850daa06443a046d59aee1424676850109ee21ea2a1c62707a210742148067056a3a94006853d0a1201a436a8c2b185e312c24f88150a861aac65a819109ae30d428084f71141205603380d501861214005862d1d2e30e236ac6d50c4e0f440118015083a0efc2148067056a3a94006853d0a1201a44518543102a1aac1e1849f0322335c661850109ee164445948a381aa030c65e48158a8632d426b88768dab189c1e8842b001a14f406a80c300d601a402e8ca7195631b40d4803501c2002c6548eab0daa32ba313c067056a00341e888150c4e32da40ac81507a2019c15a800d07b6189c615481580ce0ad400683d11966189e0b98cb50a8e1a44275431187ba0f5462340bf8cce1a2a006c00d197d000607382930f0a2e4c372800100dd0036451853d0a122efc1e880d5018601a40068485192202fc1ee8cd50936189a05fc509177e01ac0348d7b19b634846c8849f0b02165c453400d914601dc05f853d0a122efc035806900ce01740068cb91af6336c6908d5508960f5c5fe81a9093e0a4c0738d73102a1e1412786f10af606641888c950f2709bc3c9400d8a7a14245df80d301a201ac03483dd1a9e335468d80e70352056c24d8293001a3f3c40e831d1ac207641b448a38a7a14245df8067195a0ad46248c4f15b612641ea8c470852189c0cb8dde8c4f0f4406a80c3090a228c30784c5115a22ba05fc067017e30ac05f8cb307ba32e205fc197017e0f4406a80c300ce32fc6dc8c49189e2b6c1ea8627188e36dc2424db9997e02fc1e880d5018618b42428bfd1af62f441f18db71ad92ff665f83d107ae0f745fe8d731b6f10a46ef4cbf9d5a30266db83dd117f0f6c6c446ff8bba0bb229ec8bf0dfe32fc7518c09032e14f2188c01500420c44111453d87a20f5c1ee8bfd0a7a3a7c6dc4bfd9d4a2ff274fc3dd07ae01dc35584290a7e36ca6dcc3dd07ae0f6c03b83d1182e36bc73186aa981332fc7518c091b6f35ec6d6c3e51af1302637f88bf197e3a8c29f853d00ee36e460483e307ca36b474f8db68a7b14f41ed83dd0a8215246de453d9af635f41f2853d1af13a8e65f8ea31d59201e4038f0a9d5b019c6248c4f07b23132751c6ff0a7e3a8a755c29303c209dc3d3809507821bd475c822a9d532b941ea8ae29d4b008c00a865d077d3a8e0338c509d3f065c21486aa997f32fc0338c510a761bfa65ace6319691bce00f80150cbe04d205fc0d500ce008c7f480bf0de536c60338c489983201c3434cbf8dfe32fc1eb83e10a8a14ec6db4cbf8dfe22fc29d807707a2008c00a8d7d07b6151c6608173197e0efa660c5451b6132fe2ec8cb48dff1bfc43f4cbd8b3e121245fccb3195a1bfc1e88cbd197e0354061806b090a324465d8cab0b02165c45f4cbf87b632da65eccad07ba0f6c65e8cc10a8a32fa65ec53f0a7632f2656c06718551bfe29786ff00ce312423286ff07a20354061806b00ce313461d8485192232b46294e9d8ca6191c2584e9783ee01ac033824e996b007c00a8863026932b62c0859711151cb67258b3103b9) (ReplayFast.packedGroup 6 0x335e2f38e4099a703ec2424cc59e321a323cfc6630f3e1f4a661c7d1197f1f843094cbd8cd6179c3574cb594ea179c5374a3f8bc617bc51f4aad8bc617bc5564cad8bc617bc5384c918a1a143c5214c398976131450d4c0998120dfa612c4910cb12dde5bb837e98433cac3444bcd979a313a60dc02101a609b25aec65b16b92ffe06b81dc97fb2c9c7108f1297db0f0c2c14beb8bc6002a520c2db05191b8e3718a4097c7178c7204bb380b210e25d7c781101e1ac25cdc3bd043e15f25cac7f71e152dc62f38be896df06b406e4b6b877a10e2156c00110c907be0f782ad04d92da625d88fe96cb0b741464b638bce308a5b0c2b10c111e6e074879a96ab19bc5b8463d842e18f2402c1091009064622581908c4f19ac3134b539842306a59bc06317d92bae0748bae8f5f038c3d742cf81ce0b3a076c08b01d92b4e07c8aea80ef018c03b4ac981ca025a51ec2a917c526ae0d98bfe918b03945644797806a1e5a311c43d0c45180e0dc8602915f0d345b248a7835e38323ccc1bb0f311e8e1ad8e268c9b02140448b6316c2021c5aa8f4316a63e045b5864d0c8a1e8a011c69501a601a4011869701aa3f9c0358e6f0131224e2e68b3691030d2c440485f8d723222427c12f16f91c662de87188e0b0ab4382484980a2088a008c581002120760428087164d204e22d82b101b91e8e2c0858d11191e860ff827a8f3f1fdc344478389b612b23a2c019005a0efa396c61717661a3238bc65706690f2e1c983ca8c0f116415885bf0c0d004600887a28dff06fc29446e38bce178c51e4605806a1812076c06701da26aa36cc16f07ea387a315c1e1053e08a2312c5630061002e331800a8c470e54200461983de1c5a302c0e11729180e22b8e928bef173c2b284110b81142e01b8b9a88cb180c06d86048847153c5b685e716d10a061ef8041087e0e4c1408e250623395c3c3428187be010407284bd075e1e7c233427d897a130c5324191810a019424c81a50db238920a0c04d07e2020209dc6650a9e378434440bb90fe12ec43b40b38b021e8204ac0d501a6186202ec6410c7612d2006c4ff1fcd002e37186ae800300040338095001600340ab8159189d0036005813b00d2019c61783dd19b5002e000809502aa019c15a813b07a201a40058c2f167a0f6c0c88e4c8017000404a81570016019c56d809502aa0ad409d83d11cd20f4c0c88c4c801702ec03380950002055c56d8155056a04ec1e8806b0322313421f800b016639e42a3853b18a206a473b800d0d561bfc127400d80d6019c61d80d300ba00840cc834f184a09940728097001a30fa059c06b00ce0254000815718760f4415a815515b60644626800b1872078405d81d7012a00040ab8e77020204ec033805d016610bc2118c251896039404b8399028102ce04a81550002392c033815715b60ad4059419181aa034406186230a8a1cb4242400b87a2002a059cb3100d6019c04a800102ae30ec56d8155056a01a472586ab071202ca05dc06b00ce0254000815718762b6c0aa82b501a2030c034803d008a30946238199085610bc3558c4d0a8e07741c486bf01670cbc6228321109d025609d800100d2019c0598c2f020202ec62683d3087e311c14081a9093e0c44620819108ca019c05983d1000201a461781010176313409d843f07a6311c14081a9093e0c44620827d0e2a2fec0358c3b15b60ad406980c300ba398c0058c3903c21b241cc8c4b084a0e2c61280e5012a2e4c1378e2f05d911960598067027602ec62683d31cee311a188c06700d230bc0358c3b052603ac73b8b92850302cc033813b0176313465f806b00d2314429d8893161623141408849065e0d444034281961623140338069185e01ac61d8321100d09f60598067027602ec6268cbf000201a4617810100d630ec57b81db18a214ec4498b0b100e23120c8c043049230e205dc13b00ce02ec05983d10622313c2a28c911a16113406a80c3090a18b4620806b187638bc0008c47008a2b6c15a805d0322309404180e30e8239ac778419181aa06643a240bb8002019c03480b3185e040456d82b502760f4406a80c30856309401e841d189611141cc80bb090a09f438a8191034230d40c6874084fb020c03580671876034c02e8021183e2fec36480770806078461f85ad1872099c137827d012a038c62041918166019c0008069185e0f4409d80bb08be040409e8497093a119462740bb816604ec000811900d2019c2a2853f189e05e45df8c5109322072059c0b301ce038409d83db07ae02ec6a98d4d0856321205dc0b301c204ec1eb83dd07a2035406180bb0c5a12140c8842b0a8a35ca0c8c545192902ee05980e102760f6c03382b517b2324c05d86250c5614f205dc13b07b63a5405980e119262f6403382b501a6030c217838b15a502ce000803700de1b9c0c880b30176000409d83db17f600dc2128097192502ee000813b07b601a466c810100d6347c372803707a23604044839917f2002c68640b383221b9c5fd86e50f06000401b813b07ba0f4406a80d3018601ac0348021085602cc6658cdb18de15142428c91083a183c3168cdd012a335c667844d0b020a5c2fb85af04de16b41338ccc81670f4475286e50e26000401b813b07ba019c15a80d5018604041408545090a10743a0850b027a04fc05980bb0342)))) (q (q (ReplayFast.packedGroup 6 0x156430f500b939213144dc475b8eb60c22546c66d1519083e1a6820ea0130d3432a86471d3a22bc18a84ab037a04ac0a54f279e4e140a803c49f17e1401625b84ad1871400e1ab837aa003213c17c87c89fff103c21847c98f920cba244c48914b53ff60c184fe9ff709546db420f841e3fb47fd49b786ae26da7fdc12b06293fe601b80709e331d2c2d948f591ea3c627fbc3351feb045432c4ff39aaa343c1388d3c9fe31a046124fef825600c27f6c2fb05fa00c27f5c2ff1fd53f2603580d31f9112a625484a30cb1187e30f85c29fd70c04018432b831e0caa648c8f30992287a4dbc361136d2a0e2878a82922332444884f63921a3d8c5324fe7830a140a7dfcfbf14093f8e3408491060219627f0c19d038237327efc50917293f7605484349fb7313c3028c949fb304bc18d4f358cae0cc2528cf35140924661ab833c922329142888a50921f243c48c851112213f5e1b089a69fab060c2814fd38cf63f3a086c10d021e19627e8c0c901b207727e7c30106613f360d9852a9bc307346f04db79e260d5c6db4fc5983a3c2a30fc5590ba2171c22c834f042a0a1430f8fc49f970d5c5b84fc980d203441b7832e9f8f125427f4fc5869e0a142c884b2972b2e5474d4fc386b639027e0c4c312153efe4fb84c311d93ef61ad836c9c97392c4054fbb91ba132c4c14fb9927e132c4694fb7944a132c4844fb586b6201a7d9c4cb11fd3e560128f949f63252c26188d29f5f292c26189089f5b107c3554fa9949e24342608a28958f12c456384aa9f4b09447d24fa78d722dea546c66b15193e961fe85b69f4707dc1274fa184660cd27cfc5510b613e7615f8f969f373e0c1894f9986b60de27cbc5e3176e38aa7cac017026a30b265fc483197d3e4e15f8e429f2338f435844898912293a7c7c4bb148d3e2633e86590c4b15843124cc18cc63302004c0090ae13e1e14a80eb1ca13b3e35f8ece9f0b143c4034a438976290a3afc4bb129515ce3af85729f07081c10b80309f0307dc7014e3b8d0238ea5c4c48f17113db62f78a729e633cc42334dc19eda3702378c77d0de100263aa80089eff085c18c4e799cf23dc27bdcf7b0d193df63438f7b8f7a1d8a643c1d301b91f7e64387de9d9b0d6c2f18ecc8e5708c439585189ef3090419a4f778bc62eba72fc5eb0ec51ad67b88e5f0d693dd63ba88a2950314342878a80929b14144a6490f8a1a143c4874baf975e3dc62a885b292db17bc4b64f6d8ec61d343e14f6b825a02940ce4f6983fe31f236bc6d70c2d3d9e3bc83789c97120c6e944bd88da392a027c04f026912e625c8a1b097a23ca7b2c0c90a553d8e2638a288ef31b743bc452588b614927b0c48f0cb13d7e2f18f0c9ebb0ff41d68430897312e426388fe9eb7014c0ce4f598bc638827abc2bf0c293d4e3a187de9ea3178c33786ae9e9f178c15f8f0c9e9b09442d94f498ff61dc42c24f47876e15f25dccbb90d113d16334866513992dae2ec80a516d53d0e2ec801d014a0ef474b4f418aa617bc2d94f3f8a0a287279ec5e306d93cd679a89fa9e77265c4c684c513053cd626289e89e4f115c2954c0d8116024406080cf18193c964c6898b8a0a262a61ccf2718723c92797c50514b13cb679388f5121a3ca613e8a4e9e4f291453284bf143d21ee282887a85b3336c6908c4f1aaa32e46b3829f0642055c07382d89e4b293c25c8a289e4705341974f1f8aa617842d949998a1e14344cc48f5899212ec26288f49e3b030406581dc9e333c6426184cb14593c6647b84bf12213c460ce80ef03b93a5e74b843681e703cc2424267854a099a787c5e31d35390e72186b09e1b2edc7854f098bce184a783ce2106b6390a52bca610a0a295a782c3c30c4d3c060ff8ed18cc63b42400c2bf03fe2002768ced11e151d263a487f49d27143474945638cfe158c32c4a898a22143454442398ca6192411c858c950b14445424eff8f7a1a1a77dc19508713b6e2a98eda9df30d6c5d8853106f638f47134ef78bde3b1472f8be8938f271c28289c88db71b6c3444ef58bbe0aec3184eef9786374a72bce5713f13bb652d850514c9294e529850514b93ba602c83be8f3f1e7c7624ee78bde19ac3574ee188ee39f276dc3c3097e3b6c3454edd8e861fca76dc7fb0ee2160a618cc311c213b660ff8ed58a9e19946e74ed385e219cc31c4bed8aa617bc5f64ed18fea1d6418486371b9d3b3e174838e9d9b390c7104ecb8cfe0cd2756cead1b8d0bae23d854a816f0bac05b4ec98cca1a22763c1ff1c230bc418443a7874e3842762c5530bde16c2761c64909fd3af60fb8dce9087000442143a9875215a275dc17b16b53ad622884590c613ac62f78be88fcf1f9c4084eaf86b6271a756c2f11e313aae15b86309d4b11442424ea38cee163274fc67d0b1929061a38a409d2f3f9c22884389d2b03641b84e938a1e29ea742c34716b939e63e987891ba521d6000887497630d6c5d84e77805600b413680db1fcd361606b80d91b0939be0db836e9cd705ec5934e69805a007409a4e578a0a27ea726c3b91cf9392e23c80dc9c8b196c35c86aa9c6b123c0184e2f85760dfa710c66f06b61ac2706c6690d1137860e080dc9b7304640bd819c9b6f38844544db186ae3c2c70d88a89b270c2c7188f0a9b0b09b40178fe69a7f32f45cacb95101934d632986470955) (ReplayFast.packedGroup 6 0x2b4456b8aed088a0a4c1ec82570799436e0fd8e5c951f01fc1e88155096e04640e88a8f17a22b6c01b80750dca3a0c1348bd521b6108486e83faa1b71a9c86d50df8476093a86ec6e502320f4435390d9084a436e301819ca1b33a0c1348bd4a1af069c80a4a8f951e12dc31d864109552a3e0e886e10cb62a3c5228a4f0b36292476487f31b9614c465e504581d24112833c54f20cd43565e783d517a11b860e884b70c76196c32085a718721b842584b2b8cd22caa869c40f0a511b8632d86e1039e2942370c6410cb630e431d84b7095614240a28f61026e0dd432d8a510cbe3cec17886e0a1a3131452e44af8c7619040d981af095d11ce28e8472a19f297c26489068dc30d6c37050cd82321a9c61650cb8c76190403484b096c301145b04a8f8cb6372454750c985e609541a14e5f9cbe28ca863c5d1218b157c2e14bb98aa617845dc4cc38576330a6e0c2551b81430e0868030a1830d345674ff19fe200c285fc45b08ae2c1285ec42f0a7942ee01a8f8aa1731a040a284b0a16f1a5c35550b586c20bdc19e50a588b64292859c73317f60e72858c47b086117e62fc8b04a15f023c1589036a15b103c1d54f358c923cd2855c361136100462268010a153038403950a7856209b2714cdc506a638a2852c2b70c1104f6083813ca147041c0c050a19802099284fc27305220b1284ecc010e1d426e1cc84450791426601a8070a12f04540a9509587fa13f219fc2f7067d424e0de81508f5f16bc3d7509185220b32847cd1b06423582398c7310df542361a785d11c89422e2d48e1ea11303d40d781dc9e2306bc78841b5822206d2843c0490269421607a81dca10705440a780c5003202027dac5cd1f690c9e0308063064d420670f824e8837175c20d507f8212053a83ec1bb02a139660738e5900e541ee21e8468a0f3016411150779fda00c40948314a0eb19942f786aea0e7234c838c4c9129d41be7d88958a0db1a542e78b5c9a67179c5b685eb09060d443f08d32a0930db48248f0ca0d728cc824c351209141a612888a89f0f11040d58f86a0cf179c2b787bb1b961d0c5b8858520cb0d441128330a0c71dc44075061868a2b3a82fc34520bb08645674419883213f22f5cb710bd62db2825c1fd1e25394607584411ca1330e2a887550f02412c2b845b1998616c282dc05919151b8633786e11c4d096612c84aa9f17017c7c550178302405c03850558352126c80a504f88963892134c44507320f1a0f9c26904ca07cc2e04b99806e2e621c1c38907061aaa5b0c39307aa0eba2dfc5bf16c13ed62ac85c29d87417c3ba4e3d9a420c846b34de381ce01ca005cb0b001522ee77e88b78ed21dd4801400b916e226c00580bb10b222dc44d84b70d022efc2848fb510891e8e3d18e3d200522de827800b10b2198434588b38ffe1dec80148a185ee378a433c7f31b961e8a3d8cd6b0b023582252c44d03c21ec2005c4a51d86415443f904f00161414000859b10cd002e005863b0046141445985e70bde0d2445d88b70d7e2d5a252c4a5209e21fc25d88a11d87413c25280bb1d8605ec82a883f209e198482e905b06a21acc405905f8ed2415a82ecb5510893b0e06a84a501a214ac761505b80d601a4197505983fe2db2450c5051141415e179833ea0ab129443b850f10fd414e2998612a0a3177c005504f9616226a43dc87f0a1e143445044a5894a073c40d44a590fe21ec252806900ce007c00a8155099204d481a487b8cf2226a252c67911361a044228661096e21fc34587f50ed221ec2528b5b02f63bf25fccc3b0b023122579c03917f22bca826c43f0f35412e7b881f704a20a12824c2bb071d18ae05d889a86ef07841bb862a884719ac2114afb81522bea7ecc34d1fb12e6e2ee8b9a81db06fc0764dd18b9e3742453c109114d40ee33d86b920753ade0308eb695f30aac57c50478b022fd4771822e8f6316043d880b2a08b0f8401d807097e302145f8504396ee0c2a170c2e105a60372820c04901012d7e1a58b5ea07f2f74355503d86961aaa81dc4df0fdd40e617e8314a06f03ec41b4dd98bba3762595cb2b0d11298603f814509b605e2512ca25098a298281accb9189e055c66d503381ae036430447cf9aaa343c64a87cf1a4140c61ab8e42a05f022c0488436a05b023404885029e7f3cfc50f4ff19fd63fc2815c6550c8e0cca2aec55d041208cc0fa50179d161b9a546c6631519402e0df836e95ff13f42818aff037203727b0d00b13a537a61908cdc9a63031c5ff4d2f835a373254ac05702692a260c2812703392a0e5448a83152934b624783aa9a0b1a047b0422185160a3416a826c841f08841074c158bde1b1e2a98c1484f3095413c46939bd216ca058c6c701621a4a67fc2711151309633e8c2499fb1cbc0ee48799a5a21e467d4c7f9a7a35541398c9496a72d4c6978c7f04ee33f2645c091202d320e34b902a98f331e46988c8b04ea341263ccc7904e209dc6414c7998f209cc67f502b9fd6376a814c8530a02409e229852aa04b04bc0ee4fc7830a3f1a811c2a504d1376e2468ddaa0430a9415585c2a03f0a9413241b5836a0532058ce6d016209cc34e501d80822b2280dc1e904d540660da8111029506de0db8dcca02f0e840185015820204f2809c2e305194046157826ca01f3fa404c500d866a0cc40dd814c8c3f)) (q (ReplayFast.packedGroup 6 0x40f2781c5e10c2515f6781836e8647176c2be425ba16a3bf412d8323030142fe1d683fd15f50c961b082f70272130c19250ab84aa42d2770c3ad1dc141ce2e7867d0c922cfc59a8183217e14aa838c1bf0a55419e2098ac49fbb17747ee46af95061aba5ebc6550c8e0cc23a3c5e10aa61d1a598c44103561e1246fc2b717ad1ca61a48b308def0d8446f42c782020c841bb40058882039427b81810e523a8416386f70802001404b5059868a38b25d4c39517513fd6232860b08b2171a7d8c40d0f353e4625d89f69ec700ec1f08c769eab05b40a64f1987b631da401c43f07a6200a771c5590af90fae07d861d08aa0faa41bc0fd106d122e22b848a9da70c84114479b8b9e2c1239ec03b0f35158e39e873a84730bfc11c85629d6f110c1518ef2906f0aac41b4ea382da3b02739c3d313b1188631084849c73300413643eb87e60faa705c0e91f1537b621e83950805044e0898ff49b8b08a47398f6e9b5f05b47aa4b918fba2e42648c1bd029931de0748072968303ac15083db0021144e13885128b132d0425a45878b12161a630cc7718c20f6c6d74c7787a60f5c6344c1b9ec6303664884cb098a240a5e0c4c914b926be1ab8361135d2d461ab90aa968f0d5c1b0892e8fb303ac3ec4b1da0e62562576c1af02990a6e043829a951f0e841df48df86ae237a532c55f1d45277e2948c2701b903de07b904093bb0f544794971803600bc1df496b825e30b247fcdc71c36371214dc29b1d6d1d1e13c82551e321d1a455c9dd0b892266455850f118122562ec8c0d077240ba448c6bf1689223606780cd0122023c63b4889868e2c723d6c02f005a0c0a3d5c2111fb11d0e145828d1836301a392ceff1ba51b8621c8435075a0ff45a84639811e02444b5463786ae3e44801456d8cba18fc31d865b0b56090c2c645438cb629e228ec0f5178913365b6858503ee089412744c7881a1702259c58d0b5512ae22c84fc891713e46f6439b81d2039c5e0413f820204fa0f3c1e103ce0c22116c1e104590c1e33489711c210bd631b8308844f01d408dc72504d1000e00184b70cb6197c08d88dd1312265c26589830b4e166c4ca82271321046e1cd811b00061974353865b0d4a0c1c482890d098a23cc2cd89071e023b5417a88d2860f196c08d852f073612dc1838003219a18ec353869f0c8205640ae84c7099228a45278b3d15b60fc4122807d049642245e884ab179e2e2c5b9838f072612944f18be48737046c001865d0cb61a9415d839b0916131c2648a2914da29e42cd8a730a9e12cc4ac82db140a0dfc36b877508be120c2b780a91c7112ce0ff8b6d09061f8429b86168917000c08d865d0cb6241448684c511e6166c48382bb1e023b2446987ff05b61dec1bf88ec8737197432d82df073624144868f0111a50e6e32d84c70992169c514411b896e0c1c001865d0cb6046c4818a6514ba132c648859b14be0e6c15d8ec90fea1ffc241877b06fe27ec16d905920e50e6e25b83070236000c32d8a651206197452e8f0120e2046435386a5015235440ce828d04a205ec0fb8bfc860f432c43b411b8006046c183865b121a3c2c3ff877b03ae400c4764307800604640ac815d060e387c56d43078d4e06741cd831d060d0e6e56d8b07049a092c1228bb516e61ee45c54307a0322cf217ac1f713bd046e00184b70cb6169c08d88ff121a242c2cd8907044f15b4785411b8236089c2cd8a48844f000c32d8a4f0cba291c7808fb11d921ffc3bd822705760b6c1bf8fbe844f1974523865b149e3b540fb80031e023ec435386a513bd047625781d508e5046e2cd81590b4e0f4417a82270cc63c2c3f98761023627345a386e082373c2c3f98dcb0cba046c53589cb0a86075c4fe411b9e16047408d84b70a9e15b444888950c71089e08e811b0cba196c44e8a6d14f2133453989d311321eac18386c503f6089c21143078a9e19ac2f383070ade1eec3a18ed30736160a17ac5a70cb6166c08e811b07a2197431d8643091622745368a79099a29cc44c87ad0cd60bd43649067060f153c3358393072e189c3e384830fda0c1c5b642f58cb6197453682f521b5122e25b859b0b4e197431d86411e161fcc6e584b314ce122c53544b3896e43342d3859b023a046c1e8863f0d4e1a94780851d111a254c44486390aa229bc76881f7151e170c14285c708b212ca547c2511b621b860eb89fe8c733c2c3fa84830fe6198c2b78dcf060e07ec31c83971c151476785856d12ae3c2c3f98dcb0c7e18ec35286410956142428e8b951dce177c53a85c304be2ca22b6c7f31b9618ec320848b997a142425544738d3e11cc06e422b83fe3972001c003151e01e4245865d077e0e841c886e10cb616ac1258245049a15fc5b98b8b176a2f445ea81e1052611141158ee3079d122e86a8bcf00062a3c37081550cba190c32d865f143628a44c18a211da207ec2b683070b560914126857f171638ec5da89b9052619a411586890e661cdc3fa87270fda133c2828105072e122a575c1e1079b0a4c115425783a230e2001cadb0dc22a3c001815504ae197432d8bcf0b5615fc5e883dd15d601d45ec86e5083a436212bcadb0dc22a3c00181550cba196c1f180750dca16ac741857f07962f42001c65d0cb6000c01b803d008a010c5718ac3159a16ac2128241049215fc2158ae515d2) (q (ReplayFast.packedGroup 6 0x3a643298b3499c3126c6704f5b80ae3d6a0bcc06700d205e2896c241096542862e085c7056242821b9c0db06e517962f284610c251d7e3af894e96df00b400f8b7d0c7a2b3a4cec6a90871266e0468b6e933326644cd899c9fe33fc464980eb19093fc607180e51aa51d363a6827898e709c46394f2981960dba14dc1010535367e6828ff096d33ca45b44d83810a360a24dcd9f093e126c6ce4d9f9b3e12746d243b3808a0eca895c495092600c2235cd910c223552221c4430c2211aa14dc1a7053544a60d9854a960b2c1452251198d121fd43e88bb704e216ca5dcc6651771430e3328bb69b93372453c4f1f80861f5271bc5d10ace09842e1487d80e63ea401b8c6c86970d2c43e4aad955a2aba08bc495022d204e04788128fb702143ed4c1d893604f2607c0e100212f2606280d90909266e288899a963f3074343496f9c6e2c7c78f470b80ce0124861423d92d225cc2f5896e83d723844e284c313a504962d484e481570ed47ff406f84960c6a028c34d0636092c1a6831505fa0c6c65b8305189a017c01b805119b2329c080811f0e1203c4375806f00ea142c05580e10002354c6498bc9047a022c69d8d1f181e3e0a028ccb7006e2df418280512032062c0aa816d192636248948ff70dce39c40924051869a0c5417e8b7d00a2055488c405196fa0ca40348cb719e2040c042803700be0d3418a82fd063607ac182811f0e121c2c07080e71926354c028823d179200c468f8d3b181f0e44607470b996e0c1401b8cf102061c2c08f512987ba35e288cc1af0295442e07e8484879336446878d891af60f246904ed79d223b5c1344cdf8932126c66f50e98152177474b4323842a0c8a86ac4130f353b0e0bd8ec283eb159c0fa50b18726399270dcb271c361a1a761cec306f53aae1b782a91d5542a634090a8960b180458250a98962436c1598716a13f08141098030a13335946a586111ad531f61798c7c9d3b0f9c74e4e4f86ae3302005c00b1c9d42361ab9056a113192c32186510cae38e282ac3611e29413e3359118a08f19f48774ed3853e3b4a7aac0e3213d2b2e0d98aca9d231114748462181fa1882739c43f1ce53a8e0d78ea29d1306bc7aa40b19d1202c2809c5d52161401e34a908c9fef038484c441b85c6106a7d4c03521513c660b590888b7f11642df4ddb82b241526d5c499209d28be2eb8a2e9b530fd487445f98b9617e26c1c44b200d2bfe2468afe98cb0c047fb42218bae0882630c2a1208d201600c880498bf1a5c6ed4a2f868e404a515c4c11f511cce515850f145d04f60d0813c87930784059873b0f1e160422688031ae6318464a873307a20f241cc8c5e98c307840598e8f0dca00fc78c8c4f216609346aa473383c202cc39d878f0b02200c6b9873318bf10946c1473383c202cc39d878f0b023184399806507323eac6278c5f1c3d31860f080b30e761e3c2c08083011232546c184211b12200c2128d7298bf37f40b58cb919b6010c08086c887030e041c386aa9707038c5c147b385421eca38bc6490e2d317662e8c6107ba0f641ea8c5e98bb36ac62e83e307be319262ecda907ca31726d5d0d51b5539d673a8d7885d71af417551038d76442a1f8c3f707e239f2795d0031e56440a893c2bd0bd2185230bc2bb08be185a892c193086919d617b8674a24711d42184bb7976e1a22890c35706d9447e11b832ea23b198c4598688904f19744134dff86a237fa86ad0d51b692afe88e8abf0bde2b0288ec5e30bce2af288dc5d9081e0edc21b462188aa18823d9c44d0b021eca88cc5530bde161288bcaff082e0374831c5211ff93ece2a78cbd20c6189a65fc5e3197e374a522c5c70b82240e158860a8fbf1f7c30944c1898212fc7d944c191e6130c50d44b98972287c48184c114891cfe043873ea22b03e40ee5113896204245634ba5a15203845d247e786ae1f9c5b85111849e443e159823aa21b075c271510b868a0c4c32587eea213179c7864ee38b9a3b8a266c54f101620342418791099914c640385311bfd1cc621f8468875f01041d78731012d0bd60ff84830eb20bd42b84c758a9a18cc63a85c2a20f419c3298b3ea20b22cc7155103899238aa880cc1d1c5502fe25d80bea1ff0d5c78a4cc999f2341c1908cc8a127129c8494ba988922ea287ec0571cd20efa87dc09304e621e287cc1330256189287bc05713ad3d4602989d69c97392c7a850f58bc63dc25ccc10317312c261eb8b08975b111c5d64e659e3210fc7324b09961209a271ac2551e3d043e0878e34982316cc608833c965b2cb410e8322a1e71af45ab50f18cbe3fb48078658a1df136c2585051a0a216324d4c35713513a662e78e98a1db3bfc2ba50eb805e099413582b10bed43a60ba80f6a1cf17545a44b578d2a2d5a711ce111c4638822fdc5fd0bf543961a58fed063138b61a2906100aa38b2871c68d02be1b7c3fe4f679ece185281ec5dd207943861a58211159d3c6e1a282f920c23c6c1c74f2984fa3ca42648a4497a7024422b8bd2a1bb1a84354838ea06b11d421c4ca799b232dc0ab8c4c95272a045494b6996d22432617d03521ba329c0ae8c2ea1bb056c0ac8c2a96d32da448150db8c92195c19950d9852e1f2a86acc6107c2319a866cecf0b55250e2af85590b5525064a185051281432e0bd833b0a060ff477b503d8cbe) (ReplayFast.packedGroup 6 0x1a2e0eb825a8a1b1ccc28685111459096e4dc8669137a096c3d18a5113de2d543458f850a1214343fa89eb13da1da44508b5a8f47287c7c28a1b0f46142428688bb1d76287212dc25b137e26e23adc1ff0eb526fe4f49105096e1e8c28482ea937713ac80c84ac900f178c3d2c255175d13c612a90f4867f0b6c8408a4084b728a419f8a211372289c4c183611e161e947688f011b26308c40387f5034a13c40fd81030bda178c3b4825a867f28a419f89bb137a26e459589e8867f0cfc71587f50fe61da46e589b906c23bf4713817b0a122d6c27f8a1b0cae0c9445788f28697075c4df42d58bc60b5219fca29069626ec4dc83610cd21a1c3fa8769067e28742788b549377075c252434b937633341a58cc914510d2e25b87ab06962d7c09586570c962b1a664ccc91e1533366668a290d1a33263ff89b90ef63322666c211145226f43468ccd0fea1ffc15d87690ef60b941bc8251216a2692666c68d0ffe1dec05789b91993289c4f4893f19870afc7cc4c8b8bfe180406e49bb991607444dd4c8b937a0dac51584e71acd26f61ab8361134926ee61c84e106d626ec1b08d669377270c4d289bd137614447274c87980209aa641c2551ee1305e27a8b1a8e971eec3a58f70981f0b4416e80dc981b06bc0a84c0785e63da25e9cd2f0339185e30b8e7c977f38440fb8b96976f1ffc0fb8b9f8ef62e5e71780ae97233dec4c942e5869e0b92596c1bb09692ca60da8f1096334064788410b85ce042a409c1f702f100060008812933700044cd4b0b800244aa57fc0011b3d2996000909e947b000488b40b7800202da4f1c00121c9277e0008b2c91bf00045e9410f8002043a312c0010c49233e0008f889197000487c48c7800243c22fdc0010bf5226e0008ebe912300045c8488b8002416a41bc001106d220e00088de88e70004239487f8002321a43dc00113bd0476000811c821700040854877800242ba170c00105c121d6000903684b3000412c4873800241da437c0011bc121b60008afe90cf000464548658002320a107c001041d21660008fec90a300047f544bd800212f2425c0011f0521160008b9e907f00046034839800228f2416c0011631207e0008b288c7b000431e481b8002278a14ec0010539037600080dc806300040184819849218c240bc1f70ec51f0e17b855104aa30423c1c3790ef3094415d8d508e9b0d4c59546f383ee2902315c3490d6d17ce3ae875516d912960e78c1a88330d2483643818bba3a120bfc17f0ec50b962ee80a905150b5636e8cc30c2905fe3a687c282fb05f40bf86d2855b1f847ab4221800244ac20c80308227034c32c40d583be2e5a069c0010be503460008f9a812b228c3bc8f5680d7173c6eb8b3480d317443554067800204cc7f74023800202a405782d505ca06744cd84711fba10342058221004300ac697401f8212053200ac1130299000642c8b0b055a0924010801500021e0c00f8067026a1bcc1c082ad004601ac70186570c96166c1f483ed0c560e2c04a83c880cf00041a482ad10ce205a010c2ad102e019c124800106920ab416d80d300420c6c1328cfb070a0624683833b19cd019e40b8001069207dc18d802101a60ab416d82650f0606541c28e0301a22164272849700d6019c1c083f30cae192c40c862b023241841e8884500d2423c25283211876347c06a8d1880d30ab400082db00d233348718c6f04ea20e2252cc451abe359406ac03b21610346000881703ee380c32b864b070218ac03580670b360d2418d865f07a20ab401180d501a201a41fd84b1071a075c0c48dd5012a107c281852b10f635f46958db3094a36fa315c00100d212dc25881d70c5520663c1881a902f0e042d1859b055a092440b883f055a000416d888303fe20b240bc06900d600041568385065e3324425885087030ab400082e90f06008c06a806900ce216488584eb070230bc1c686f31baa398c62e886487031e0c42c84eb10ea303415680d500020ba4885802300d601a40338819103e31746948ce5182e398c40b83811b45219e124831a909b0a8460744a587261292156c2ad00ce219c03585a30b36093c441888b03ee3b52425c84b1daa2132434cd7b1a4216046c84867855a01ac0348067049e169c2d1859b03ee233c46388cb10ce214419783510bd5219e46588cf00ce01ac12781f701aa034c03488670c16179c6f4842290cf01ac033824f03ee17aa42cc1d70001210e2ea88908f07073c00044cd84aa39e224dc34f0509030e33280c282f30b7c05740c38bc22eda05fc49b19c502ee15d80af869e02a42ee828c801702bc03840018186206c42c800103a2002c43f8877017e1ffc3bd80bb107e213c69c8844817721fc43b80bf0ffe1dec05d806b00ce0dfc15d84cd108a3e8c756400b83a20ab403484db0f0605e4097800a902f01ac034835106420cbc40b40018002226a09cce3d19b5030e000889b018621a418e80d110b2034c1b88843027221da061c8690cd2216406880c302aa077415684d3177e1424433868890d33f24422484380d20d6c66844cd80d601a46ff832e80033f242d285a1108616a442c80670cde0004439886910de388440786dd0c2a0aec2cc84cd10d921be03585df0bce178c4368a6510dd210e2d488428cef19dc3f7456f8a9e0f0c2b78b670c4d3d262a78f48a25f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19a434387f50ffe1d643bd88cb1a7227f449c8ec712f5232e33486870ffe1dec3fa87591196233c5df898e919719a434387f50fa2120c46589fc919f19a44674c0b85be175c58c4b9987da40d25b7c97513963c044994179842205e2392cf7d0aa2225c3924b498cbe2d22467c8cf0d0d2d962a888971ba52d0e1d688708ef32ee43bc80c296330a14146870321012c262a98bb90bc2030c128858505760a0c112908084b3036c12c425b8d0a096a565c6971011008e1a78022947b0d345b7444381d6110a512c6bb111127e607d8aca858f018c163437780c60dda12cc0cf04b1277e3299008938b123451e49b387b6399249ac03b1611244e15d90fa921305745cc411d89a60472261c4c314e50a86736909c80230a84008461f8ba2187a412c82512b1238e44089de841f083c6f448d58d1a233e3fa87d10906232e2a888c79ba622e63b18897875a07dc438c2e51f4a2bea412c93f098a253a40bd07f029e0bf45a1480791da132c4f440a18bba02845b2400d801a08445af82fb0e911a76146869d05151d2617280af0d3b0b4413642d59e160b543fd400d8b22165c006405b8776029402d44c186ae3f5a18bc65f21ee3dfc4eb4117876a0eec463400d801a213c260400d801a1a14260867f05f208dc19883350376045c1a2906113de20142cd81d709d6225c18b411789820be433f823706620cd40dd87490b36045a260c00d0cc61a243fa87690127393c4e8400d8126213c00641b7819a3ca2006c09305f219fc11b8331066a06ec1a8859b0cbe00341a290611c5a27bc402901b098239045f18cc10bbe1a740db8807012222e42778200900f38b411b867f0c4b18942c644c1a0c207dc17c867f046e0cc419a81bb068a27bc3318351096e0c5c26084cb104a397c4104317a0c2081c7169059021e0c5a260c8711cbe21aa18bce2d05f219fc11b83310c4a370c8528e9e801b0be433f823706620cd40dd83510cbe15f408b8015036a0534329854d0ac20424643836f062e130406d81f71c562f8c66087f50a12120c27f800d0ae208042778a98822f0be433f823706620cd40dd857d1e721cbc1b78117019a09ea34ec6971816123446744bf84961a7213dc2f90cfe08dc19a865f028e2e244254117862e410412740938b361a141928093022e073c13d84bf126a271233ac8171fb1045e049859b0cea045a250c6ad094119d6342832503ae198c33a86870ffe1dec4d988cb0cea26cc7a84675897e132c47188d51226245417b836104aa178c2a88c10822f024c2cd88f50cc61a1c3f987610fea1f4408b89cf13963e5c87a8f7d04e224ca08bca4b0cea2422049c093100e045a13dc27b139e26ce71587f50fa22f8c2f189af19062d1a403c1d90cc624d44e58933139e269c1ab8806926b198c49a8a0112aa308466149358cc6178c49a8fbd12723f5c3d24935935e0db208bc0930b361a14192811703ae38ac3ff877b04f61f0c465c9b312691f0e60b893284f738ac3fa8f510ed2398a08bc4cb1f7233fc7db88e104aa19a41b08f768127166c3428325022e09ec1a688af025e3f6432a82fd185a07dc42580930cfa103c57e82410a12414213dc685098a3d8451285e306c229743e1894e822f19f42cd868509d6045c4238de1005e37fa08bc59b0d0a13ac60d867d04f612346f88697069a3c7432f86590ac2232c18c8b19022e212a47fc48508651d261a689ee80af085c02b831a84f73bd44e3894d0cd21a1c3fa87690fa209ec4fc8a5684f723fc4fe40939dea3f844e3894d012619a413d87490d0d26ce45189b29ea32ec45004e639cc6375260bcf4f134d27e617b86d504aa0d0c60b89f89deb253412a8a5694970d845f1467594960d8433a4ebf8bc61f84405906b0c293aee2a686551f0215c2439c85910e53ab64e78975219224ca749c561076a124c8564dff9be2380c5a182171bfd398e2f18fc290e721cc01580d09c9f29d485589569c7b17bc7e14e2f8daa255a710cfc1149927264e484c911c135a64e484bb1389358e668815b188932361498e58950b3a4c54240059aca358c6b48ceb000a32325e0c55318251ca65e089048ba7174c32e87289c2f07fc6db4de19bd2085c1038de09bff043c8894df18cae0bf45634de9869a2b5418d813310b137861a6806710b20c526eac939215628026d9c2df1b3f08540574d2f84323f62496c993215624b2695c6630d61341e32f88af069a19448734cff899624124a6c94d129d16d612a90c91be216d267dc6c11ba9086e53184c91215082610d82090061339e7628ce38a124252666c4c514c52d261a68b489993019c5be4c658cba1a542ac8fe296ef243c6c74b5b9f2227ea23fc47f08e203725aace170219291e71587ff0ef61fd43b48357220233fc79b49eb93d6291a261ca490986241a5a2c50514a92a165428a909657229c1974a8f891a418a0f9c1f30b8928b64f78334943f03147b24a1b9f1e29724f7c2f9029a042418a49ed88623d4421a49eb898624124dfcb771e25045e0c281169377319480648f79096418245dce211dea3e62450c47b015e3f7473e8059151d1cce24788ce88d711ac6c4468b83ee388a05dc1f701750c96514825b8d16096c252825b0d1626e40e78b550a1238ac3f98dcb064a1ccc79f4325864a415450d432591ee0c9451647a38baa2d12399c9bb16b5) (ReplayFast.packedGroup 6 0x3bb2516c5d910c5107e20f85d9068a08645a6441f839e1e8c2d5841f10b628b462e8324945b16ac42d88471bc2158440b86c118722f245168241147e21c43f28a818272274a51fc6a1082217dc21b809f191528b63608e030cae0eac4fdc40919a5107e0eb81cf14561bf443187a30b56216c42383251bc22f342d58561068a334c20f84550c92195c89683128f471e8c48bc1cf22191e8e35f81cf03ae12e437e87a2922b315c1e98c5891fb245c5f1891491f72f1c2e38e4921b923e647e88fb1a6623e24b7c96f1875279e0ab8cd490b708dc42d49e384aa2ee220fc41f07551b8e51f86e28cef1aec33b48ed8a4623b243ecb0f10fa1bb475989e313ce055c66a8ccf168233724f3ccb3195e2d0465d49e39a2a344c7aa8c7a909b26e44f1815b19aa31bc4268cdc93c732546bd884d1b2126e6690815b19951fe635d85990ff126d64338ac493631afc5ab49ad991617da45cc8ed117226b44d88c3718ce30a46218c3318d6038c1498d8293630f6c6bd49ad9ab631a46728db519ee36f41498b0f1b0522fe6bd88bf189d25be68d83db1a3d170e7fa85c2882b10542e048ed8a1a363a471c2b104c9236e2e185c50122034a46acdfd063522e661e8d2707b634a2450cd4f1a9a0f5c62047e589022f243f28484912f17641db8b4c9103320464e85af193d21ce20480dc90e31a1400685aa90b70d1417c867f06620d9c17c867f14591fe6888838e816302c41c747df8bc61f7a2cece750b3a1fe462648279b1a36042d78d3a8f871f0c62683d918911f0e1ee8dac879b078485983cc8ccf2a0433347798caa0eaa1cfc39f1ae51d863368bec8ceb09544ac4667950e1444549459d9cce0f4c623448181b639521b9c1bf06e641c21cfcc4f07ae35ea1cbc37309090dfe6668a2686ab1a5c41343279dba1a22175c6bd05d611ec80991291dbd0c6624187d11ba63d747cf42f18cc6178c88c42a5815e0b941528e3883fb3b146718ee683d7103c0c2803082f3199c76d4131815e354473e8fdd03d2222c7e38e76825323b426489fa820b04144e78481025205e46978129020a1a140988f61134e163c2ce89cd13a21de406182bf126504c6082868d0fea1d640988f1312e904c6082812902f204c44e384ed0d1a1fd43b4875902aa24cc4d389751d5a07f4179830b04aa0cf408181ea8263271c2cf834f0152225488d8131043e083454480308263167c4e8868d0ffe1dec3fd86dd015e185c15d83b90e5a26e4231837f135904a60988105139615440bc8fd902523af2098c131020a2dba0f5c12106aa0e5a098c10511aa272c4ba8d69069e3b440fb8dd4825300347a241058e9a280409481eb020a19a434487f31b963d6433486890fea1da4717412982620d3c0bc8129020a07ac33486890ffe1dec3fa8759177e1fcc6e58f59132907ae2cf81ea843b023c045828a83d705e40e88105026219a434487f50ed23be43e14131820a05e433486890ffe1dec3fa8759177e225c3d5898e820b04c40f58104826305e408286690d121fd4241867513f904a6440821d026204a447183b710e5087610e85dd06320bc432a8f4685e30874440831913c619545cd410582f20e7c1788155020a19a434487f50fa2164466142f1873e0bc4501877916110bc60bc8155020b25ec17886690d121fcc3b083270fea1d644bd89fd1c66041470847258aa222e4777439f873e167c0bc866903a21a243fa89fd0fa2120c34287251ba63b8452847c38daa253a25dc9890976263228dc2df114102de05b863089df030406682ec890307440bc439791b61c220f5cd2f02f305e44e781790e9a28020bcc179072e23820bcc17909960e5c34289a703d627244dc848109de163c4e644ef9e161fcc6e587f50fa217bc7628ee706da0ff4277851b1d5d12061cb817913923c2c3f98dcb0fea1f442418663096e272c2a88eef0ec607dc42d8b430f861af4240854b0a12003477389cc90b73c2c3fa848313961d8c0fb86631dde0eb42a887d110e22dba1cbc74d072e0e7e3348c210d110e5e3a6885a820b010c34487f50fa215445908eef03f61fb40828397073e2e8a44bc6890fea1f442a88eef112e373a42dc17904de19a4403885b10ae169c50186890bc61fec7868b9506da1b745d8492f881e140a467c4eb158d232e73e88671fb9185e30b80ae82f3232c4e788cb163200340bc88cf1c561fcc6e5892f13ce3e745a38be2925f24bc4da896f1361279e4f383571d6105e62cf88cb163205e40068933139a272c34682550fea1f446e34dd5938e02a42ee8e0101422a3c3a14dc78bde3dc258cc8cb119e2c643e1c7c313a12c662cf88cb16de233e465834f0d1a1fd43e888cf1b8e08542ed85910b462c6415d8f9713ce0b942a985ef1e99371e46588d591aa272a467c59f069e233c4e54bb19f0e184a467c551119e0022465cbb111952e7e5cf87fe9a730e4c4d948cb91962802467c1f70b2e233a465cbb11195330e49c8a031c6a27fa641c4631e05232e4658c82961316444ff48cb8cd2330c34387fb0ee2232c10a85910b46280c58489fe9987167c465496f84aa25ba467c5a71815232e465800d119e320c6e387f50ed238f436a8952990719a43438c218fea1da46ea48cf9196003461088cf1c7a299a610c2110cd227f42a886870fea120c3e88b431ba5305e3258df09197)) (q (ReplayFast.packedGroup 6 0x2bfc09284ad14f229cc46688c90cd6397a256c21b219e17ac394412580a2081c10b859b06e616a4187821903ee0492254c15f06360144103821700ce04ac1b2859b06e60844387830f0cbe0df420ac88d15fd0e26028815f040e085c033812b06360d942cd821106ce1a04187821906e610547bc412586a20d1432f8c5f15fe22341c481251dda3cbc5f18a56882b1c3c028865f094e12a41be83a90ad2119401481d3097a21c21bec5cf05950dce34a8465049202b218dc0670d02057c187831384820cc2165c56511b637d4305428388222b120b1c9231242335c48f4125918222f469988c280cf01442d382cb02be211c1038067042e049418d8b0b03121332092c2cb102e057c1088847040e019c141837d061e046402883d1068a0dd432f8523024a16a45b48683076a43ac189910f09020dcc20280ad074e06544268163078b35746dd8ca51b7e1ebc6a44163950638ac0b187fc86270e3c1898699074d0e5e2b283c4862743740ca8436824b0494165c2cb02be211c1038067081e062442942cb80a216a477680510626057c10c8211108e081c03389df050607dc20a839705950c4e028831309b23bb21e2c5c10b8e0ac447d431380a212dc0af8211108e081c0338219082a38ac3fa84830626191c25b82cb85960ed469642cb9c561fd43e883fd05950c4e0af8207042e211c087837d061e086418983c509021bfc25a4313868a197c1c786990626196220ac15f042e211c103812b01a618f4028828306fa084420a84810e1e10145ce4415a1ba17d40e185c9095a37dc75384148b930fb41f987e4899b3c9c27f44339506363a1cbc7291daa433a1bec24902bd0c6e2498183125d0bee7be8b6d1249057e02885a700a2380c32585a9072e4184423837d0cbe0d1418d86510caa0bec0af870b00f601f432b859b048a094c0a083ab16d213943f28409080a0f221cbc0511c0641840af83f9182d0df6126815e8597294c77a8b1b14ad057e02885a700a2380c2d4906105f6195c1a2831b0596093c2cd910f0e0608ec86e828501ae036c0c4819502be13945b4852b18f213fc4a6415f82be305c1f6843886e7148c5bb42cb80a2380c1659061108e0bec6f485a916d2139416b82db0b3608ec17386550cae0dcc232837d07560fa41e4437d87420fec0e1889a86e7099432a82008597418416b80511c06211c6f482e70caa195c60b83ed075610240e180dc824b049402842838b3601420afc64b07e637c2058cbc50102012418d406f85060a342e88e3880a301441a28dfd00dd01460eb805120b241840af82490d320d140ca80b082bf210c02890e100a2417c02883730d020be4716865f13ae22e40af42018b9e170a0afc0511c5a0be41b986810cbe275c82c812b0232418418e84971bc209ec1c88d051c2a159480d846501261aec6028f1b096e09241208365066a06540e98189026e0b2c253886d0876057c3718d571afe314c6ba8d8701ce24d20afc4651142342c6818293040210cc0af837d0f2a3ae4365822f0b0234da1becd0b06fa311c61f8ba918950df61be806305260e5c07386e50fb63a0c6768bf519dd10ce38f848306273aec529420184020c4c63087950f6e34da1cbca7d11020f5c6518ca1175a31c2189c403040101460eb80510ca20d1418a83130d32065412480b0841f13ac33b4051908e01443d5805106e60d146f0821116be0b6c017802d091e192c3fc4051908e014410783450432225a177c02d0cfa233a028c843068a014418a813302560c4c2e4884706e6197c04986bb0cf20e3c4eb81c303a606541cb863d1c2a10ca049c65f0b561ccc6f04051839e0bec17e86550c960bbc32b85c9108e0dcc1a283750cbe378400e87f903ee0c3c12088cf0d7616641c781c303a61bf41a882a1072e245c1d689b516ba12d4852842f0a1206740bd84cd00a223e43718ca710fa314a028c0510aea235453540518f763b9402884630125133626689671546259455285e11781259e2ba87bb1b9634cc71389e0922f1aec1c78481122b195432586571a5a434c25a47f98ff2233a47fc9e515662ac47258aa88b9309242e448d588c601422e4c2e915aa192c1a28373108e3f646f4831b0256235417382d70b320bec80f86550cae070c2fa80dd096a147c22b845b0b920eac1d688ff14a63bd452b85e31cf123fe79784cd954e2ab44b384cd155d23563258657119d22fe2fa85889173022c04880c1019e23fa438c45d01b91f9686e8efa8f4733646b283211a3d189633e86248dfb17d481c814a8cef306c37e43e18cee24541eb83e11b3519de6cb8c5507b636522c3c6950abe309439980308a1b3ee44ac441f8a3a23521b9c3731bfa0dcc1a2831b039e14721b9c917083e075c0e783450d761fbc3258315097219245bd8817220619dc3d1824104920e3c0c4819520da11943f2837309fe22e445f850d109a31aa20fc41f0f46075c2c3857b076e22546f44587839e075c7968345083e015c3d185ab10b6211c6f083a3074a0e8451f82110b0e2a1c1d2802d005e43ac4da45878f46107c0e781d71e5a16ac42d8817108e37841d183a5074228fc12086fd0cbe30bc18785870bee21c41928a81085222fa540c383150128fe37e8a3e950f21c44864a3f95aa192c1a2831b03ae06240ca8503150e173c51f4a878cbe29048508a3f90e2) (ReplayFast.packedGroup 6 0x53c2d084c10ac203340608027068a07dc41a82110a8a1bf20a7c9b706d60e5a002c0670126041400285a9136e0dac1778396800b015c0b186b9000a124c0a783150c96103c3f7853b09f9053e0028493081e0624281400580ae074402b8163005a001418a8bd30ca23914213842f0ef1001602b8163000a019c1b5885f0d72107c17780930b422d7c56a81f70982193c7228249005e09ac232824105720c3c016814f05fa171c18f83170fde19243238661075610a42a581890a1233ac359880b09ea120c48d8b6d12390c5e2d0841f0c9e1a3c18b854508ca0f842e4430f8052102440f42fd80521bf429d8545103e102422e400580ae058c42f86b9083e00b40a7802f05de024c033836b0c960c3c3f7856121d618f46e681d5068a036c29684c1032a151438783e107422c4c6688ceb020e00120b1c2ef01261194033810506d60f12049c0570d2a024c2e78e448127058c177805701260bf434186950cbe1f741d388088127015c04982fd98c63782108c829104617ac410409380ae0bf40b18ad5042e0c5409580290d2a0864049416385de19544468de1003a08441778655111a378400e80570822401c0b1441185de19544468de1112e015c1778655111a378417e85aa842308440b142fd876a173c208912285df0bbc2548b5f15aa164445786ff042e019c1b585990b36092c12083251456139c09c8587020a0bf41df839e8b0f0dac4db86fd11d50bf6014805703aa07144d642ef8cae015c03385910b32166c0e882fd1bc2005c06680cf205a0efc63190e9020a182417742fd8952019c2cc859b06d628ac27382fd0bee04142d742fd8b3212a42cd84e714560bf40a7806706d6162c09c8587020a2e1c4db88eb01621bf22c3c02900ae17fc300881e895312a418a812b15aa085c10385910cfa015c42f80670b36092c2c3808f01220334067885f117e194c56e912c8b0f0dac32f8587012604144db864e8953015c0e886570cfa12a42c4458381b63a5202bc06700ae186a177c08f06d6233441d88d1136e2dd202bc2ef005e1c7c03380570bee09ac08285830b4a165c1b587491eda29da3a4c6751a8d1c7e2cb85a704221eac605458380ce16944db85f7020912d62a7858316ce15c2177c0570bee0bbc25a806706d618946b546758cea29da312ccad196915861088748896b019c26042ef80ce015c2fb81050b3226dc2c8859b064a1b0c1b5865f0ac20e841d1809910c6376421490eb14f20bbc61c84e1096a368c2318ab085df166c2cc801d005a00a431282ef04823f622b0c59b0b32158400e8029005e201469683ab16161c7a402c59b0b3200740168029081e27ec38f83e1048a18923bcc6570ef1188624b89b28c373784097c96b1e39015e033836b100a026402b85d50c36218a02bc805025e015c1d2c59908c9015e2d0880900ae0e942d483be874b00bc01683a5076a1c2c10888cb0c4202ba404c5cf205e2bec333cde105071594139d0eb050504be033836b100a026432f86c3207a10cc4318a2d020a0a9c2328b87206626dc3fc8667075a10bc2148a7910120554457812f1fb2195c17e8c2d17a6378427e8e930a120c9412588ff08c6350c6ac8c9918b209cc302480980ce0772333c667115e04bc32b8655185a0eac6f0466780ce3c746f085611a5a13943334805900a16940488de100ce1044082840f1dd9201603380911bc21044082840f005a11945c3903310121664033836b136e1b0c40288629013109c8128bd2900b1944327824b15a916e606380c90c150b2e23280d30b7a16e406682ca8ff30aac17647e586c226a23d7ca2121a229b218dc47506351cce2f18a788e3f138461c852315063692387c4650dc624fc6888d4704ea326a385c5cf158a238c2e046ff900a053a1cbc465072d1bf66b18d668ccf2da46b3463d81ae03141a245c98dc635aa2e3c8e911ce17ac47245af936e359a25acda11a8a16bc6d344a9835e1bf2219c69510110f164db8397957e35aa1c4c5a509d5058e42c90eb02c50df606b80c505d90d1617690de86370ed425641638caa0a0c42c4067839e019a0afc2650b85045e1b9809880cf075c02885a700a20d1403383150b52057c1089059108e085c42c8655040e045c40b831b06a21c3c2cd828316d213941258c2f02c6243218dc06720b2045c0288345062a16a40af8211108e085c42c82070b36092486e81c3063609ac232837d04820ae21bec4e507110c6e2088396822f0d14033831505fa057c82c8847042e21640288c17022e120418d814b07da245218dc64b0cae06fc596411780a20d140af821700ce416418a884710b20bf460b864b0caa195c18d80d701b6052c08b891486370fb40e181d310e634b2033c0510b4e019a092c5230865019e02880670b5204945b484e510b604ac0af82190422081c18d870f06fa1194254835103ee0dd40458091019e41c46638249078a22c444c86670bd62292254c15f00ce04ac09280510b52139418d836706ca23dc1c4c3b50969058e33186870fe6372c0b18f1511f90df610882070e1e0d9410b837d0422081c387836504010c6e1208b2a824b0e24028815f040e019c18d83650b360d9c3408219061e197c1b984a9024a15a401487dd096b12f4256c24b07f50496254815f06360144103821700ce166c1b983510b520c3c10c81f70cbe))) (q (q (ReplayFast.packedGroup 6 0x3a74813406b83a6070c0eb83a705fa173c2098e9920ce322c0008877148a01ac280818b1add10262e784131d320f846458a4485fb0bf44e343e18826060c28042fb85f63c044a642fb85f6271a1d3c1d7069226c434285a7039e081c1b9c4eb17b90d1e63a857086571afc1a3832a85db39041768cc086ab1ffc3bd87f31b9625ec45d89748633177c18c434d8b363d82195c5dd08262b2c320863f09fa140c74c81b90bfa17ec23f8b3885e33c2c3fa876909063c044c985510ec60bc44968976814f029c1dd8dd086532b2c320863f06273a6459a85df1fbd0bf678587f50ed2308c85a85df04a22e7217dc99516c6264217cc5df218d0bae4bd8f0112710b1e1288db0847b153c78241bb837608f20bec08502f90a9e34a90a084e700143f4423f80860b1a11ec9ef20f908866638220847313945ee421796da26447808952840f1a1479d8f01104906de1a78354828f1a040a384910961063e00b886e826706bc197412f84d60a9c11c40ad85b602b2095c3e907da152a08bc7e5137a0f0c5a8411394e229341e18a2681a3078485980b281331a5408940678abe1632006c74b0ec500261da8de6800b00342cc800d000a0be432f809900ce19f411b83311d9605242be8b890012227c6f04099800a213c00680050cfe0be411b900d004a28f2006c00d00ce04ac42f834d025e378400e802f0cf216942d0865f000a0be456780d1180a16a435086990482026457f83311a6a1cbc6f340d18cbe00342d0812b0cf2019c42f834d025e378400282f916fa2b3c26c8117003a213c06885a5091e090419a83310292129c397837306de385406d84fd090a167479f41178b4a43dc1d08116825700341a6800505f219ec4278b7d159e04ac10b40b1877e40ba006c0670cbe0d34006800505f2213c5be905d159e1a04099812b040e02c42ea81b7025e332408785a709d6034433b8aff1122385404c84b11a6a10dc2388149065502c6058834d000a2b3c0fb905d21c20024033823e81630014058800d869a0024033800521c2213c5be905d159e04cc09581f7040e003411e85d504e604bc6f08eed1616103c28184fd1faa063c813843484e717545be812b069a2b3c42782f916920904322900c847b2afc11e8a1912e62ae45608a8d06ae1e9211ec23d127a284c50a8a1716da09545a790f4847b2afc139823d05d62af45468357175d0bae5b687bb1b963f2a11ec27306ae08f42f58255157909ce55a8969156e0afc3a3423f847e2812058c0b1218108fe4ac8a6d14f2370453b40d1847e03440404219856e009a10bc2412019083e1e184b483fb293c53983c31451015e119823502bd002600490e100090026004821904e50026004859700ad0346397833080af0024002805701a21a040dbc5d505f2019c35e847b15aa2d2440c87650625034600280570d0200242ea82f90d0a019c32f884f16fa0d340958ad51e3a03442d381b710c618a404c41b78496083a04cce1513d9015e00480990d0a019c02b81fd0d7a11ec0e881b683fb169c61c40578012175400282f90d0a019c02b821709ce07f435e847b22523aac5be812b15aa090480041fd80ae026400282f900ce2df456a81331e3a081c17c8ad503ee198c34387f31b961fd43e882fb14ce294c4fe8b0b03fa0baa17dc6630d0e1fd4241876316da0bec5008f2b15550bae54590ff1549085e2d38008836f1a1425b8fbf20de130c7d789eb0a960d5c2f782550a121ad204cc273000a0264058c241036d003600680b08133015c139821700121a5400282f90d0a197c2d3809909ce0ca423d8e0905d506de10b82070d2a0be4033865f0d02105419a83310aca051c0db884a84f7324427f40b181a602c2013ce6f201613fa006c0cb036e22340a6902a8013001417c8067001219fc11b8ecb001a0cc40dd855f0b1a18041b74009800a019c004805704f60be456a82fd0e5233fc4438de1004e288217ec00505f22b540fb82fd1daa29c217ec067000a002402b82f915aa07dc13d86810d0a0bf444790cf1bc2009c2d542fd8bd64194211427b8d0a3efc8378e2109863f2c2f382fc84e743040024057909e0012004c00505f2019c427834d15aa002433f82371d96003419881bb13de1a540db827a8013019c00282f915aa07dc02b8009074e38aa02bc2f915aa081c5be813302560ca42e78c6300ae09ca1d3c7f31b961fec36e89fd074e29aa139c273199100261f0863300110f863438f7d0fea120c5b68a6e878b322c5ce43ab88b629121d3c6251eae3f2c4a943978c260d1622f831886530d34033812f0ccd0c7e5a28a5e86373cbc5314317882637bc4e2431584a205ec883430f9c02104c52242fd9c0a3d5a177c0c70b7207ca176c5090bbe44ba165ce2114f102de2fd80b685732d444db86f7135e39ec33184cb1dfd08460268080800b0d3400241638ace015a0a7d02105d902c613980308133275c1df864704e5024e752843680af034c165808f11b5001603380570cbe001468386bd06d6024c2ea90e7183242dc04c8de10b4a0e8417585a709cd024e00285a700ce015c32f800521e6041442f89b706d6341c35e85d521ce306423d90b70132193c6f084091c3e2c5a013c4d306350016177806706d6024c0828465000a16a41e2400580ae00146f0802706520744060809300ce04141b582ef0162) (ReplayFast.packedGroup 6 0x2f741ba82871a7a3764167c6bf03e6396a143c0e700be0c7404382cf0522424469087510e9e1e645fd878519b60a1c0d08c95031633ca058c0b121990a260eb82888ae3105c27e41e580c6079214cc1d716d107960f282990e7d159620e90288913121c1d584888ac31a542e68cfa8a9b3c242998cbc8a8f178c2a98e3518261f4c3c0817b0e42203c2438cbd16761aba296c5590b850bb624682ec89b738ac3fa87d10ed2136a176c2ed0372419c1a887051e6914a62ef84d90c49124e207849289b72fac2f185090b690826141803104120ef477144d98ab23a62265ce57057e2532263c3b7077a2142249c4931ffe409c27e44a9875a374218bccbf217e16c2100c5cf062d07ce0e18349071e074c1b281f2826704cc254400d8bc200320f5cd51015202bc57d81e9033a084c0f540578b9e080402b8bc7049d0a262718e1c83df0d2419790dd03de062c14441f38b9603742fd8eb503e512a67e98f22892307fc006447f836a133223cc5cf08fe11e40dc43bb877602946e8448f8b9e104c00d80a50e1610d432982f10e0e2cd20fac69505fe08cc0f68c0103e911fe2e7830d08f32cfc0c28162841f07fc10744778a9e381c67185b0884719ec32d841f8ca6195c4dd427b9f9e0cbc0da827a88230c0408483a687e316e43fc41b9966a3a648338b3f143e06e400043ab8b9e2cd42098206874f08dc76543978d0a3cec8238990825b0154111410f891a43ba079c1450d02298426d812d021e12c2033c0671c12374423b80f286df0984110435588f20efa011c1f70232008a12dc1c104b501a634a8068869b40440f783308653093412580ae816308dc33f911f1f9e2bb2014c5e3072d005e00b80290161096e26d814521521a04877836f21b5085e1b280dc816f00ac17f82332019016e05b80a9069e09bc02d806b020a1a5416f80af06d6085c307861d0e82092c5f28bb515b62c1c5e582a3006a2e0a10bc0b700b60b7c05781f70ad639f41d685a70496096c33187c321d902de035810500b602dc78587f50906085c20986950c3a3a64329854d0c7e140c3a08193165e374210bc00500b602dc23d847e816f001410b805b0b4e0fc42b5806b020a02dc02d80050b4e173c12d836b0cc61af430785ad0d0e1fd41aa876905ea2d1c58f88a91aca35840fd87d907b6352c1268c44842f074405b418f81a63a6205bc0b7000a0e9c05b868500b6085c2758d890b2e063a15cc04d077d063e03586850ad60dac12d8d6706520ae205bc05b00d604142b585cf0b4e02dc01480cd019e063c81740b780b601ac08285a70382073405b80050b9e0d3205bc5cf0d46066421a8091081a02da1a6c34d003202947b58435082637321a6c06b020a016c2fd85f70ad60efc03581051c1211fa10bc5a700b5053e0528bb280b70eac0a7805b00d604142b58217069a11d412d880709961d34470434d98c63f7420681c506990eae0a78005042e0eac1f8cfb91e023eea1d5c59b00d6198c34487ff0ef61fcc6e583ab09822fa42f3837b14050eae4ff8b5106f5053e1d5814f01520d3c02d806b020a173c34a8c6317ba37640e28ddf1ade0d321d5c14f00b601ac0828c63038a15147ee840d069b207c607825f1aa1053e03583ab00d60414342805b069a0fc42af85cf13b6001420881c50a8a0754645814f0f362e742068845098242621f8c56b0b550d361a6806b07570dac2608d66869b01ac02d84750a5e04142e786950a8e14ec1a6853d17310d361e88bd917c211041f683f9179e1cf456d418f831e0efa194c36b07a613046b0421783a2016a103c3ab0b81016e002805b00d60d340548685020a081c2098dd11fba0ca41f4841e840f0fc41a68217040d0fc602d806b069a041434283f1083f1a542758bdd0d8637621f8c59b069a0fc40fb848e87e30f44054826f08460fc46878c95189e00fc5d2434d88fe016c1d3849080b7107c02d8329869e01ac3428105042e081c3618328842f1a141a642078d1201ac4e38f250ffe1dec3fa8759177e395a02dc41f040e01fc2cd806b0cc611fc78587f50eb212a4082841310a606146138bc3040e085c18681f700b6034a1a6c669069a3d12254c4bb1ad23b1c3af441f82aa01ac08286950d0a1b0c254826f0152376420f8bdd160e181456d8079171d107e054826f02aa0f4403f8423083d12a623f849180d6041426082ec80b704b402d448f9daa3b444c8447f929a3c04792406b800a01aa110cfc704410d162f18a330fbe0d1440544778b9e103422a8430861f2a3c700810a861b173c187406b8ad601ac23b83490bba02a416d8a411aa207dc1288f0b0fea120c3b18993061a04640ce817b09061da43b18b27132511de1a481cf1f2a11c60e981c30bba02a416d8a411aa2097c06e840d15f63f7423688750bee3ba222ece69152a3a5a21bc01b0d39108e1f683f31cf9107e578879716290bc62ea86bf1c2501ae03581d7039e107c22e842308220bc452589328847075c03581cf083e11740e9884706921a142ea86bf084612041c288830c6211dc21b445d8d0a2c744e482fd05ee3da221bc4eb17be40fa211c3491d9d107e4c98f0112a910464ca8f0112ad0e9e3428b1d1e020bf646e84c913190bee2e785291d4e131a035c1d7074e211c0e181cf00d6157c17d86530b9e104c59a8b3f031640646e884350e0e)) (q (ReplayFast.packedGroup 6 0x10cc03685a10d85008600e86390cba0d3c21986950152176c6ef861f1ade097c40f401d8bb600740e081cd005600b410a834f0152067421a82e5015e20fc20580210d3900b600e816502e6073405485db005610d473e83b71f1a049c10682e516d6232c12e88df038202bc41f84591c9a07442d0900505b500ae2d08329003a07442cf8895005a07340aa80a90bb609bc0db802b015e090c2d18093098e38ec2708c391fb500ae0368105003a07442cf8895005a07040aa80a904de06dc17280af0486164453988770056314c3028c9680572fe4302802a836f02a41a7857b041a2a24874402d876e156c191402b991e160463d401d81520d3c002802b005a007488d82ce805700140db80a9069e176c32e802b08de377c746900e80570854162802b0152176c1a7869c85b7090c1e442c58152176c21a81b716d63e34162840b069e37d422e802103390b160ea81c5069e176c32e8b17216e15047e3820d0e8506de6d9806d1fa20b14054834f0cba168400286c31bb206dc7f48f43005a0b3e09a8bd2858b3f7407d82c4859b361471f42c59fba2bec1dc8484855b0ab408c830b0eae1d6477287750f0622a2156c0a9069e3b0c0ce429186ae02a480187750eb21da41858db920ad0a2e2cf85a70a350a2625e8fdc850f19742b0427b9d9e11946a04263936e016c4d740959f7e0254837420993b6322a05fc0bf19c107d61ca8bad0de2025a0a3c5d70935015e3328f491d9100be03685a30c72001434a81cf00f631941048639000a1a540e7807b0b3e164463286810b42156432e81d7003600bc17f855d046607d413d82630946306c690807d028e015a13dc03110a23e820a3c1c305ce27140eb81470d2a034c17d8dc30c82195c20a82331d021f22132c1cf00f5094e17e87291e022c72117c3bd1dc63d0a116c2550d260c2a10fc1ff0be63c4a10cc2f50559083610f820d006107f61498814834f10d421880a5077d067e7688b9082c3312c62884f7186904de541806b150904be23d86bd0baa0c64318412586a2437208bc3d30e6103b67e885b917fe182a05fccdf017d02e612f828a81630dac32781170dd1026e7e88cd280fb0c7470f824d049632546aa87b91a1d019e0d7847e804f02c403d831d09c6009c2bf85991e5a34840338411026a1f1402780331a1e325403e9087189d01f611680e10f7d019e03e8e1f0172165c2cc8f2d024a2f7433f80b71bb2026c033812f0cea34f204dc04d20f2026c1df808107920a0c5c3407d8b323cb4092867f016e165c65c8c4f006e16645ee8d21063a1b0c6ec807d109241e464a8dd101c2025c09786f50f6e34f203ec24f06fa4452013c4e3016201ec013807d09c602c403d84231bfa19ec25c8d7b21fa35cc1c98d21063a0e7c3d98d9111da086413d4027804e01f679680ec804f19ec21187ef0d46009c70f80b8804f12e409b8b2900fa0cbc6aa82a9004d02c6058868509d223d412282431aaa090411b85ab00f605842eb834f051a065403e416181621a1427488f5048a090412182370b56183c11a8233189e343c01c8d551af6099469e8ff3052239645c1839f07b632542158d88816302c42d282371e5a13a4076c1fd1af502c60588243048202ba05cc6a3033a06b484240b1846e16ac33d807b048a090c12084e309721fbc6aa86a300fa43f41cf893f0e0a3fca03ecb2919b60a240cf81a719fa359a03dc0150b46075c03d80150b420dd42748f2d00fa387c126824b0f9d01f600a807b0bb201f410a833e80fb168479684e9189e15ac03e824f1aaa15ec6b9803b1af60e7c1c983b11bc501f632e83490c1a0e1c162407b802a168c11b8235002a16842738a2b0b3e090c12085d9015e1c1429684650c4a3642036c2db1b3d00560eb80b9049a02c42d484e516d22f7405c806d050e107c00a85a916d213941b3813700fa0d9406e807b06ea092c12987cf079203b425541378a4608ba00acbdd083e0cbc5eb8137036a06bc26680150a4604943308d8f0d0e243c3fe86df02c10a1e12280b9816216a405c82db050e2da42728385058b0cbc6b381b519e60cec69e901f035e20ca143c243017302c42d483d1050e0d941b382cf049e2da42728d55189e02e400f87c519b600ac16640b9989e35541b28375017232e41968037016e378c7b982c4883f192420f42cf850e0d9c1b280b10b520f441ba82330f322da42728d55189e336c05c82cd81ce2f741e88189032a074c6798c9501ba0e0c04281a1006a10ec7c582970522364469e85bb214d02e66278d5501ce336c1448c2f017206a47b78d8f0dda41c4229845b1d6611ac1664287816216a41438f35065e093c0da81af029a07dc2668fcf0a462da427286611b1e2a0c58f8998850f02c42d483d1046a0a1c5b484e51ace35546278cdb01ce0a540d3828903a6062467981c301ba0654042843b21763252144ccdb189e0c746178cb90a16040460142878b5206d40d7814d022a13342918b6909ca08be4888d8e8163075c05842238056006411140b1851213a4796834901620a1c2d5857f0cfe08dc05b8d2106ca0dd418e83851aaa0a4c1178eb90ea60b1470f851d0f9d0b166908d550526313c12780e7058a09bc5e3884918fd0a1e1b3836506ea0ba40e98d5501ba0a1c6278e1f0a3a32546878a2f0f960b3c1488d3c850f10ec6aa86bf0c1e) (q (ReplayFast.packedGroup 6 0x3418f40519e020022010c0051e4a002402c8eed00420c7c2c88f0114a500860028f2500b23bb4004802114ae3b64529859f005e0c6c5b189c68043001479280591dda002413785ad1dea00845dc8f010636174c529402180b23bb402880051e4a002401081ff14a608bc2cf85910b461194312870103a6073c0404059800a3c94004826f0832166452b8ef50b4a1684312849114a501461a4800904de0144776841916ba406c77a84be80a307dc010c0051f8a3c92004c00501760024776809301e601b452980a90bba3c943798ed0801301bc04980f3184e0024320869f015217741a481c300a20b4c1708e010816008426640519d0e0e3a004c06f00a2024c34b80f30bba0d2485b80090ca6195432382a503da0d341c68d508013024c07985dd069242dc613806f0d7e002406d80c901b2102c1448fdd15f6379c1104009812603cc0288697184e01bc004840f00b2019c340886504260a92033c5dd0d2e073c0e183830716019c0f784cc80b317741a486970152123427d819d0706229c86d4009984e01bc02880f3012600243248657092a016483080af014e0b8202cc0f315f61a5c0498891041607a405382e11aa1002657d8fdd0bba0d2485b86bf184e1a5c27e8fd50a560b843408c5f1aa202bc600908900b2031c004813080df024c079806d184e11c2028c0f30bba024c1a481450276104c7ee8c27065601bc22a80510c8218fc7ea8b0510fd01462098fdd0692309c0378455065602a46e880a10d2e177485b816520ce2914130907303060164448813106060ed40284183871a02ba0b2c6550c8e159c2de889105c901be0548dd10142104c34b85dd1d3238dc2e286530caa18fc323825f167e0084448806e828b024c079806d01763bb40358a52827702ec049813b00d629dc07981450176024c03589d30cde17741b090b5068a09446a882e314f105162a8876b0eda1e243c088c68277024c079806d017629b44e5866302761ca434387f50ed21a5c2ee83611982142485a8efd04a205ec6a884ff0c820e2a09dc1cf012503ce05d8093129a256434b80f3126601ac4a885d312ae0d840948f3d12a904a626c85df02e503ce04981cf012602ec07986bf12ae256478587f31b961fec36e869f0d42253458e894f0a9a254c33f810f12aa104c2af82ed054d043e2f190531e1d03ce05d8959129a024c78587f50fe61f446e580f312ae0bc42ea8dd7062625540b2859712a503ce05d8959129a024c1a490490bbe179c2f1895321aa255205dc0930692196c20c86bb017625344aa81870d2e255c30689510aa216644a985e1000a24a417985a90cd63afc3f6848708ee253c231893e8177024c20c8381015b16642d28a2508ca02b2055c19d04a239aa049c0930176085405540bb8276024c05580f30152016c00280bb021e204c76881291315043e28284c50992043c5218a1d04b62402087c8131da23b540a240bb81e6016c05480bb021e07dc7688ed50252051617e8205097504a634687bd033d043e079805b017602bc15d81451406043c346872d0fea117c2418e7d1fba0eb42098dd31401043e5288129021e2d6a0a2c0af057607ac36b8995030637241bf821b021f1a040a2810e8177395c792831b1da202ec106413b812602ac09d8215940a0d3c14881848277024c05580f30152447472b82150cc63c2c3fa84830fa21c9450884131ba217e41d6813b141d08560798e570d2e1774002897f1da207dc05782bb14060d3c36182d51e1a376450885df0c7e3a620cfc5750952067a102c48d028a0e5a0c1c2f30d1a2edc66240f3803a27f407989cb000a060c4c740f3803a29b44fe80f3040a2e7c346420594da294c25b87291436123485c40f3803a221c53681f7000a263c10291010e52286c07987ae841b1b5c0f5c5371811070605782bb20850616002899683070d4c156413196163f9c01840a7814e2bea055c09312b2447449c40a385e60d5c33585ef0aa62fa4608880b0ed21fb484684872195024e0498599127216944a987e712ad02860c28495167d024e10685a5184e16640518005069e1a5c32d801d0bba02a404980a1015639f47ee840b014e303c057820514ca04c42b481850a56067433c810c814f02a41a78183151e06747e681c11f8e2a52050c0a9184e00141a7846d0142035c0c18a8f033a3f340e08e691f8e299409a82e5003609b2050c46d097a303c6a880af04ba02842b283b5030a2992050c0af04262c2c00e834f0d2e196c57d81eb081e0ea45328185021a19e426640938152177461380a3069e196c05382151792409c7e382210126124c53280a0844302a42ee801d069e1a5c20e84fd0c92195c5de843713ad085600e834f1cfa3f743a283a1081629941df82e5015e02847ad81ad107d029e00e8c2701461a5c32d8a8f091a380433c8c0f1aa202bc6008e390426031c2428e7d0e8a232a051c599014e08540518213040a0882051c5d1069e0a3437c80a306dd085661382dd042a194c209912f081211547ee421589fa3ff420b8c0e814f17442098fdd040e114c3298479014e334a106c94d1cae0d5c15681cd800a3c920dbc3570559061e4a685d5216d05ce33783610d62202c3b490b5062a3bf20b2cce720e9049e2068187112500b6428833680572cc47f240219fba0a7427e401d869e0074010859f0cba) (ReplayFast.packedGroup 6 0x1447d44059892e39ca028c0350f8100b607d80f512dd007e0b4801e8043107468e400d8aa202a4370845f062d00260048051001a16940028994801b008418e800d005a04140c2400980a2008418e800d005a0414004806b14e90026036805900a200240168021063a003408286d50ed63864763806714d501b602c802105ee0034016800900fa3da44fe406b8b4a29da033c5a514d901662cf805100420c74006802d020a168453c4051805a008402c835300a1016601082f7001200b403e836100dd00b6010802d00b2294c0e680210cde003472b83530012019c1288fb50bbe388c1388e4280cf00840068e57001238a415f859f0635016600680210012016472b835305ee00143ad8f2480b30084016c4130b9e0d840b985df225e171428482511c4e3ccc85a40218042029c0048067004200b44e882bf138e003403589d3020a016c20989cb112616442ef90c300b101ae035859900b101ae010800905e608ac2d089ca80cf008400689a680b300844e6402d8042167c4e5805b0b4a274a010c00d001209bc0358005005a0084501899500ce29c40518a750b9e104c02c4067800a2654004800d1406019c53a8ffb03fe16445354067800a2654004800d1406157c2c8906714d6094470b4021805a309c004826f0042173c141841300ce08dc2af859120ce1c2c00d81f100da027c21a83551ba101b686a85ff0abe19fc2e78209081206f40df833880cf00b40108413001209bc2e78005001a0166033805905de16a4209800904de0a0c2e781a71bce121422a912e80b302842e7800d0d86024c0b183bb00b201b2049c4130b9e3a641d58207148a19042808455224a10ca033c4130b9e19742ac85a1040e29143618501024e064c2194021801200b4002800d012601f40108067013216645028f0109b627f42c78a50813300344ff4067801209bc0168093000a0084179807d0bc6095434b857f0cd6154c71a8bb908ca019c3e9865b0cf61c846a08487190d024e1ab805180120afc00283790ee6372c5b8809313260954519863500a1024e1bc87750ed200244df88a903fe0954534859114dd00b618d802d1dda0034004826f099600147928e570b42294c0ff89be805b0034004826f099600147928f0d1e02179c016407d801a2802036c00d13fa29b41ab853114b901ae004800d0b4a167c00285970b4e01644fe8a6d131e1ebc523405980120164539821f132d019e0068a0514e6028c4cb405980123c0479d9105004100b65298591063d0086006897a802b19cc1ad85e71c8500360168597012601640068c270d2e001401081cf0029008602c800d184e2a3c700830f00ce1a7c01040678692074c10b838e804300b402c859b001a309c1878e01091a2a3c11b8005012619fc010800904de1a1434b81cf04a613ac0e98d2101ba121403e8365049e43740a7827280b300b42c8800d005a019c86a85df004201ac02c4067804201ac033809300b301644e540678042019c35f806b005a164403640938b2200b2036ca6b0bc629a2033c02100d600b400680090d0a1a5c1a48b33139601642ef90d514d2178c8558a6b1dca16543f987af1c5500b6006802d0d7e0d242ea90b700421a5c42185d3001209bc34281cf0b4e094c1b9402d801a309c049802d000a019c010800900da26447808a6680db002433286890fea1f44363800914d23b644c94067812601b4002800d184e002413786970142019c069830d04c9024e0108093001a14a4611409381260264053c00512e902660048021005e00144ca899113c6264a049c00d0a5200843428093005e11942d184a51b22073c2754093801a14a42ec802113a2026404986630012273c34482550ff61fcc5dc86dd1b96043c4f040998cba003434b800904de194c3238559190e11944e782551a81024e2098663061a419c10385011ad209440bd8e1a80df0954028406d804201ac4e5884700b200b6006800904de00b202cc00d00120d840108d2b02e6202c5348769215500b62ef86250142019c0c7402180420614002800d06921a5c5ae85d90c56106435d80210012264c4ca82550bc6263c7b885990fa226443358ebe8043003434b80210ba6016453c802d14ee04a401789d2805b002412a85ad004201640068c2705e60d2413785e300a20d441b089d30b2229cc13d866b04d618648758547003600b202cc00d0d2e19741a486bb0c1900860108a6d05e60034004826f083229a412a86970c5629ac35d83490bc601441a8838f20460e946a040518bc60cf4608876f0c66204451940218692003434b802116ba00240288c0714ed0146028802103a60162033c3bb091d016600683490d2e2d740508067011e016474c89430776034a033c0a120ce441c32986550c7e191c4a1808d0776026202cc5df001a0d2434b8b5d0826002413782f3011e1c14158871911c627140f880591faa0f8432481bf066205cc4e94059801207fc1048a73091219ac29340518692003434b802116ba002435f82f11bae40b46038a771d3206e42fe861d0401008600481ff0042173c63e8a7680431064010800903fe3c4c3ae87550ec616645374021801207fc2ea86a1069200846998a74804300240ff8b6d0f763b94179825502fe0cf415d8124801b002413780051e4a00842e785d50bb2295c77a831b14a607fc0288eed0b32))))) (q (q (q (ReplayFast.packedGroup 6 0xf747fb86eb0e4e1b9c39186e51d060ff40258d23004232ac27c800f083a0ffc68c8497072638941e584d10766113402b403d807a02be68c8097883a003a01ecd1b1a4202bc0268ccb093a0084655839307aa025c01e800f1a463894383844d0c3a3492026cd21000e00b40b58081009a277468c40af87ee003a01ec03d0621025e6ed8dfb1b55012e61d80e10095016661d824d1a29012e6908d1d004232ac61d8037000e016468f83e50a6a110402540599a4200846558c3b006e001c210841d18f6034c68c400f812e008465580590202332c007802d02d6050204bcc3b004232ac68f80e5007a001c45a40599a3e03940108cab007a001c04b86f50e1a0482007cd1f004232ac01e80071a32231480e8c3b0dea3bac386800f07be348402c8120801f347c68c80070042003c6554059804232ac0808103199633a40b781b500b2346a007d01d0dea1c340728ba3001e0eba025c95b00e1010623a8008804300840ca8c7a804302bc61d8035008234640048007031207140eb8ce90042332c4538497009625bc033404b800e151420e8d211a3a012c68d4021800e068405d853f0a8a348c6908c1d0e2a3a2c85184f7004102ee61d80e100be020c68f80df017610fc68d40df987600d40708a7e8177068400387130f0a1c6c147835f063a0da468b40af80823464004802d03a20502028cd25052e3452020c009008203940708d1f187611d46fe4041801214bc01680411a4202ec6d480af1a3e346c1e8843f00a102ee0038c3b118a151468f40418176332c020804918750106020800701a70f8c03340bb8176127468d40bb80822e9c0038df9027a062467440679fee03843e04049821201240b38066815f05d482040a58b4a379a03ec0070a46243c691406b9506016c542404b87ba046c7fb4007805a055403e8c3b00d634844dc815d035e32ac2fa80a5000e077470e8c1a800f00145c6804b1a3e01ac03e8c3b137234840ae8cab02aa04240cb8b8b031214fc691854919d2001c63d803501c22a5468c81f51f5a3472052c04b1a3e11d401681550096347c0038c7b00fa30ec03589b9035e34840ae8cab014a34542fa810903ba06241ba8ce9015e345c800833b1a2621dc69287c521b233e2057c07d187601ac690815d195600b40aa89b9035e062467481dd0bea001c63d803501c2012c68f8b8b171a0d941c1889b205234746ee8d2303ea10a468c40a58096347c23a807d187601ac4dc8d2102ba32ac45385f50d0206bc0258d1f02aa00b456981891a2e3cd46748259107e0cec689406b8096347c2a2800718f601f461d803501c205545c58b8d014a06240cb8ce9015e34643a0806b07a22eaa035c00718f601f461d803501c2012c68f802d1bce1214691845100d502be002854507ce43f46f583890bb22d7404d40a580fa30ec65581571996012c68f800702aa00b41f980959d460d2404a8111033901f6003804b1a3e0554016807d07ea36a46f980a1803202562a283890136379c2428bc9069211440ce8dcd15fa138a03ec04b1a3e055403e8095195602840168bc519f234840ac8ccb038a020400c814d10be15240038c7b17162e341268d151bb209dc28640a180960fdc68f40958096347c03e815508ea03da03ec04b1a3e055403e8cab07ee03da03ec155023234840ac8ccb005a06bc7238f19000e06740889019036a387424b8bd3183613b424683d11b86346c3018ed71a39001e0258d1f02aa2e340ca818b033232ac03e80a5084210b42158d1d1a320e540038c3b1c3e37cc1e88d211a3605642228b6119961dfc7888e8316ba09f41e340078096347c2108d1d085a01f40c58ce9032a32ac081815517162e340ab815d1996348475180af014e0e0c1c58d231a2e345422384f7052a039c003407d8332012c68f8b8b171a113a025cd1b087e0194025845f02aa00b45c68195031632ac674810300fa30ec4b780e902ae057401b8ccb1a4206bc04a81dd015e028468c8393014e348c05d8d1701a60f1c24b815102661392069c0850f0e3bac7458ef31d6e06041478d2509ee20b422c8d1c817706bc01b81990c42022c0aa8151037601ea053c1af014d02be0aa81af034a348c053cdaf094e045423f8522814330ec0428b8b171a10bc1c1838b1a2e345414a8e0a812b012c0ca8cab00fa30ec297803708be25bc8268d1a80fb055402581951956025403e8ccb02b2348404fc3f91c3d02560eb81550096387c1e881951956062c6748103010a346c2d483f91a4209f4049407d8096055470f83f90096055470f83d1032a32ac0c58ce90206021468d807d092e024e032802d0282092c68c8cf90726011473987870e4639c436483b303f6048a03ecd210096055470f8f190b52062c67481991a3600b45c58fbf028209342cd85a71a32345416582c30c220af469280950322348c2a0806908c9012e0258d1902aa00b40a0804b1a3230ec03e8c7b006a31dc3738bfb159101f622f8155005a05044b7404b80960f4c68d404b98f6012c61d8f630dce2fec80e404b98f6024c025807d19f102667448cca80fb03940aa807d049a34541ce86f50df63bac39a8d1b087e0a0473984671a42125c29784e2812731ec0aa802d010201f61fc8d210502346a036c3f9010101ae0fa8d1c80cf001409a40519e624072016c0f501de31ec61d802d01be) (ReplayFast.packedGroup 6 0x27c2029c0530011019e002898480b30d444444053944e0d5c0298945057e3cdc7b387770bce1fdc51b8f0b0b3228ea029c357144e09bc0298a3b000a0db44c285ed0bc63f146d88f1f1b25014e1ab9007147200142cc8985146e0bcc3358fcb0aa63bdc4068721014613cc51840518a9e179c405880d101e120c3c886dd1cf6189c1e9861280971afc025404d89e2264a022c1ff0aa20bcc12a8f1317fa15cc3ae8757008a164c3c08ee50f4209e42d985b71152038c151844903463bc2025c2e903e5011e26e8008807b179c11e8f530c2500c635c8008805b11ec004400d8bc61774006402583ae0022010c52f001100661a780a901560b92009c665064e1612007c0e7170a00e43f5400b97f2314a003c021005a346c005800f000e004c1fb804c802705ac1fa86d90129001e007800b035e346c5c58b8d1876001c1ee8d031a4205b42a28ec107d6349421480a70706348c3568d16800f00846558037002600f468e8d1b000e089a007c019001e31ec0cc818b0016346c1e8896f009a394c5c740199a3e006407480eb00b100660058007004232ac01e8d1d0026346c134878f0dde3fe461d816b001e31ec0c58ce90206347c04480928027125c00581af007a34740108cab000e004c61d803700323a240b6806d0096045467480670a7615146918d1f12de069427b80e9202d00660098c3b092e002c68d8d2107ba12646918025003232440e8800b035e346c028902718f6347c02980991a31009668d8d210932348c0098c3b092e002c0d78025006207440a88fa7145500c668d8d2107ba002c0d78047001604540108cab006e06bc01e8d1d1a360e640328089000e014463d808b0316409c6748d1f020603a404c80711a321b941d186c503be00c2023cd21005a30e40528523001e02bc26640259a36348424c8d230026125c00581af17162e340128047039e05440da841f00cf133403e4047892e004c68d8d210932348c012800b035e00f4023909716fe140c69084991a46125c2914047801606bc01684970026346c69084991a4600940ee8c3b07ba00846558037007a34741cc80650112001c0a1804700a231ec045818b19d2040c8138d1f07f603a41d1807101aa00c2028c00b035e409c00740479a3634840098c3b07ba00846558037000e011c0338c7a808f008468d8d210932348c0098c3b07ba32ac01b8497007a001c0c58ce90a06040c1ff8d1f01d2101a012cb8b171a14fc2a0800f008e0fea009c497001606bc68d8021005a2e2c5c6816b02a205345be80250032020403d8f190b520fe469084991a4615044fc8013001e011e85e8c7a8027348400581af029a03fc01e8d1d1a360e640328089004232ac0038d19008a2e8c07884ad121a237400985a319f207ec4f5400b9a36332c0058047093a34840bb809f004200b463d80a1001d011e68d803d1a3a332c0238715183e3a44005824b19f2014427a8ce880a3019401e8d1d0112008465581010732010c36480211956010c7388bfb000e062c08f8c7b03f20272023c03d1a3a346c6658399088a002c0108cab020201940448007027e076c09e90d7063a348c6748d17049633e4021804708061e5436681e30f1a344a023c02d011a206c01e878d19e9002e6658d1b007a34740108cab000e30ec01b8097008e002c1344047812e01440108cab187600dc6658101007a347468d8399088a0194044800707a225bc1ee8d2107d634940238d230352076c3da87150e3a077c60f878f08060f3c2d68cf50be22e4c07380e11a2a31ec13f8266808f001c5c58b8d0e0e10ac3a0804718f603845f8818d19d1025e0288c3b1996346c24b849f093a348c69081b30a76025c813896e812f14ec0d98021195600dc01e8d1d1a360e642228007016a347c07480710dca1bbc741877d0e6a426c7488403012e11a205acd1b007a347400383ff09da10ac7488c7b0f2a2aec7fb4051804232ac61d80371996040401e8d1d1a3611140038d191a0602d40288d23092e1274690853b0132347c1ff84ed1d221e5455d8074813306cc01e8d1d088a001c82280e90dca1bbc580877d0e6a37b4311907b012f178427685251a49014602289d900171e2c3c78df90dde002c80a40478c5a1874028403d817631ec2108d1f1a36001c04b8d19008e30ec82286ef0e6a1b947418abb01d2017c069803d10060264665804b035e33a404280df034a348c22b89aa81bf10fc04b8d19012200b4779828f01ba116469285e9022d026621f803d01a601b400380971a32011c61d90450dca1c4c55d80e900be00b40ed8d230a76122c46f8ce9051e02140d08ef280db008465580ff02020262023c0bb18f600f4016804702ee01b2069c0971a3200f400380df0dca411461d817701a5037e24b80971a323a0c7398d1a81a702ec63d809f007902ee01e80bb001e05dc228854507ea0e2466940bb9876008465580971a3201140038d0300cd02866f9817707ea028205ac1db093e1c743c789d8812f109404b8c7a80970444744403d807a31ec02580bb19d2034c69181a5004232ac081803d18f634840038ba30e121c4405a87390302108468f83df0a6a144426740d3807a31ec2138b8b171a14f42a08008817700f4057c18b18f5012e2128d18807b34840108cab007a30ec070804b19d22424057404b807a30ec0038d211a36)) (q (ReplayFast.packedGroup 6 0xa202cc059029200ac32183a680b300ac11b859b00420164033c24d0095016632e86a5002e014e31f863b106e1632015c059012a090c029806700560022054c465157e2f92033c63f0c76190c32d86a5055240841558331136e2afc5f9402b8cb6197402c8249012a00ac03385aa80a7196c32e80590492025401582430b56014c004806789a612bc0338de480a718fc31d86430d4a0aa402940958cb6197402c85ab0d4e197c16b81cf00123e5408e408987e60fb45e88bd91a722f3a033c2dd05a211ca02cc24d15b618b42d3802f805e2f62029d02106620412026c4d7001100be017802080972b6c018cbd9005f0f6c5e8402b8d4e1a9410e84ee8053098c5e5402180b2288c015802f00621f9c49b80210052014c34b89410fce075c49b40318bce183c2bf80210052196c018834f00d21aac2328be6806300c4014402f805e087c033402f800a012c51385e70cd600bc15f9030805f00944bc40218bba00bc0108025011200144bc892706ae02a451382bf06f21dd42e787d10099022604a808881531aa434d86b7005102562ee8025012a24dc2e78c0713e9025634d80290d52025435b8a26812b177404b80290b32251c33580970bba173c4a485e30c6d02362f382188113176401040598b3200a2025c5a5005100be2d0802880570234014c005130628a40178009005600847688f01127e07dc0108f0b0ff61b743fa80291e161ffc3bd80a90bba29045cb89f4805317740148095144d00ae514802f001200ac0eb8005003a249c4c9859f144e25e415f80c300b100be00481d714520014017911d12f100be514802f00423c0402580211da207dc78587f50ed21d64044404b9452447449b402f8ad6019c2cf8a2700960014057802f12f102be5148f0b0fe6372c7e580598b22261a025c59f145201643a6804a80b301643f98dcb0012289c143859113e626f45b84059945215ac7068058812306a424f80de811f07fc6844087811e0244562407b8b02001a02dc879010e31cc642403d800a00f402d89fc807b25ec004811f140603345028f0b0ff61b743fa8759015e00f41d6861703ee3c4a01ec0af01520d3c0668a051e161fd4241803d13fe21742ba8dd303ee280403d807180e2207a066c03d0b3227fa057c03d13fe166402d89fd1272281478080ae80b72c2401ec11f1406179c02d803d1409016e02d8f0b0ff61b743fa87690eb20db408f8a031a7e06ac18e885706c6033449c91091e120b04220800501ca03cc4bd8e611d423f146c982f3209607f40fc827100260d0c2aa810302fa0602066cf0b0fea1da4002897b1f8a07dc028c0851b2500f601e85a113f900f602d811f14060144502803d0b5227a2028c5e70a9e0c7478580131a7e442476a836d0ff607f43b886dd1d72189c784843f01d603da01ec11f1406179c2a78857000a0144049897b197a06ac004803d140a3c2c00991091e021fec14f86dd021e3c2201ec11f1406179c02d800512f61ae45bd84d513ee15bc01e80cd075a117c73e893880b7048c4fe805b13fe04844f4811f140613040494123824616845024123823e280c02d89ff16c6269a02dc599140a164402d41218b4616a4502805b80b627f208fc0090516167c08f85a51409047e00282eb13f9046e31f865d0965020e041823e8233020c395411781060dda088c0830da5043e0418e5081f7020c57940f781062cda079c083046103c60418f4a81df020c3c240e581063c82070c0830d99037e04186ce81ab000c5ee40d3a18a29ca066c671041d02ee0ff8c308173168454d40b58b32268201ac0351919022e4d189631e022a6a044c0850615006608c80190ece2e5a043c879122609d4680400380062c8a022c0830089021608c80188107020c5a58769010a009404487f50ed2021a044cf0b0105021e002881d1079021604280870681020e44e80090cb61ae405a90071bb2022404180870d2e19340548b0301162c4205ac00510820214043882f17fa07fc2d08884811739dc04540af800a25ea056c4eb18362f72055c5d51e2d029e0478091019a033c45540a589a60022051cb23164a1aaa050c57b1779027e0e88008813b1d8c4c94099800a264204bc2f51ee9009e33d86850b52168401386990fdd01a61a78068812b0b7c097407d91a617742d28097012a01f4742409590be16641a888f3012a0ab447840978b4a234c512885f11e6166404a81b711e1025604a87e711dd02560288cbd0bce0f0c2b7803d0a2235fc1d6845f08ca3824480409380a22dc2046c5a5144d022e34b82cc80fb1a54056407b8ba202e2038c5ff1f6101b61e8850c80cf0084015c5a1001228a4297859f00ce16442cf8f0b0fea1fec3f987690dba372c40e8a2700da0db48908e9b06c621544f9910900563c22036ca270bbe179c3718fb5058e27ca033ca2706921b0414385910dc6412202cc04b0041014e1a48b5c8097167c2d08591144e270c4e08f0b1a7e1fec36e804a805703ac220802a8097179c00e89311eae3c244d28533069500860338021009627c41ab80531476198c7e28db10db607dc12882bb04e2051c4a2404b8042169402580210d7e28ec33186891f8a01643fa81f70ed241a420d404b804225140298a3b064a198c34487f50fa2165c51b804b182a28e2025c02110d6012a029c5a50043008451a805303ae) (q (ReplayFast.packedGroup 6 0x3c2c3f987ff1b961dec4518fcb12bd00ae1ab806f0c6a3e4a014c5df0bce034a00cc0190381005e2d480208023167c4cf400f94f6217c54840038cc60db46c98fc50db617b402182710fa9000600780030092003c00b807f002212dc000863b0cb619042cd824517ca2f4425880288007003c00b807f0022000432d8003092e166c1228be517a200a603d84c28007000c0084017802e004432d8257001e004425b849702e2035200bc011096e003c32d8a2b092e37f406a40118022003c1fb865d0cb6005c2d580010d3e00a40558008802f15fc007801104960fdc122801700f237cc5ee4017801e00a470f8b73176a001c1e68b0680230004014869f0d4a18c4007863b0cb62f741fc8245023500060048001004200445ec800f17a20f641e9801717b900060088029176a177c00786a70d3e196c35283f92252152c07a80010a122e845ca824b16e60a141388958802311d4007801100522ed432e865b0042092c2d58b7317a209142bf8007079a2bac58380750e76387c210839307aa1e3c5ea8bdd088a14e40b7802b079d004623d8bd1001e00441fc802117b20f4c00bc3ef179d00465ec8bdd00222f42009c3df004100461ec8010801f003c016800f0b4e012c01040118b4e0082007c02f0052004456d839b002e0084009800f0cba18ec321865f049e166c04f8bd9000e18441498be5007600d437286e70e262fec0188be113aa0cc401f87c5032a088c3c98b06807f1a9c34f86a5014600fc6069093092e0352018c441006100fe003863b0c862cf419a810102ae2bdc5e581b10fad00d6008801715b600a41cd86a70d3e1a9401a403b804200a4353869f0d4a0e3c4ea8be1088200c437280359f5201cc5838037032a028a018c05f0d4e1a7c35287db01de2d640d48189167a028c0da8037092e022406a402f8cb6197c4ca802900222b6c1cd80170042004c007865d049e07dc2cd8007052600bc0aa8f6f0dca1bb47478eb3059209bc0188ab914e600fc2a781df01763712018c30704523c2c71881e6805f197c4ca865d0d4e1a7c352802f014600dc2a18c8d1e0229aa017c65d0cbe015409a8223032a09bc01a8b06802f2b6c0088030802700a45da400f80222f64120802900222b6c1cd80170cba196c2d583d100261c0c5da8b73174200bc0078be50b5a1192009c65d0cb616ac1e88225005208d45da8b7315ce1bbc39a803b002609c45d080090a5e110c5f289030876119a009cae70dde1cd437386d10dca3a0c01c8029176a014c01c8029176a18fc352861117ca3fd42df8bd517a23eac00980570aae080a01dc65d0cb616ac1e88b7315ce1bbc39a86e50efa3a0c01c8029176a08cc11a863f0d3e1a9401d85ad0b860164029861117ca240c2df845b00ce2f545e88be11bda09a45e7849702562a0a02cc63f0d4a09bc0af40539cb202f4234403f8cba1a9432f9079109210e201dc65b0151005e56d8011002d00be01c865f0c22265414b865d1cb207fc53540178b3600ba008c00908ea00ec008865d0cb6008401f85ab0afe014c5788ea9159a2bc40148ad700421974353865b0d4a10ac00b828d1586002413b839d08de11f403686f503923ae406e8aeb05662b42029c011007e0084029805917b900fe32d803e8077196c01d83f3007f151401f816d09d500fe32d87070a8a0174270403b8076166c008802100a62f7401080110052016456b8adf15ca0a5403283d515c610742158ae91586111401f80e304ee1e9c0d5870715e9016601080290d4e196c35283e307ba2fdc5dd842b051a2c3413b860502aa01b2029cacd16f20f745c040418e6629da01dc65d0cb601042d54011848200ec5e78adb000e0fa4008802117a20f741f58bdc807700ec56d8241000e00460148bb501ce2f9432e863f0c76196c8968bd107a2004201dc029048218ec3218bb515b6001c5e880e700760f5c1c980211bc6166c1f986e50dce2f747418dab17c227541988bcb00a6181c5d0879d00ee0c8407f8b3d037a054c24b85f501a9014e5ee8adb00522ed4073864117aa24d424b849d167a2dfc28183fe805301645e8802900420f6c5ec802900d618b42b68053106d01d65e7842b160d01ae014865d0d4a005a015cbe1093e2cf2014c0290c76190c121862f17960cc4260402980d607640e3863b070a05541e880290c8619045e5809515b6090c1248331000e2dcc0f0803900ea1b947478ed3167a2dfc266852300562f8204ac16b07f205c459e8bd117ba127406a406b81f200a415d865b049a01ac2d3859b048609240298adb000e2dcc0ee80ad17ba025416584c322122432056c03907a20fcc1f6853b01122f445ec8bcf17c2127c0748393167a03ec07f8e88812b1a9c34f86a502b6057459e88a7014501ae014865b00d5014e014863b0c8619040d881b3035e06b41998be109fe0714029406b83ae0a6411c40678c8215c2029c65d0cb601aa015c65d0cb604da014c63b0c86014c0158029066101661268ada80530e14014402b80a608dc015405384860934015859b0042016406780d900a6012a02cc02900b2211c08540598056166c010824d00b200a403381d91792012a033c02b0b3600a40e5865b0159016617480298056165c02c865d0cb6025403380fd15b200a2033c02b0b36019c0104095812a01640d882d106e1025602c865d0cb6) (ReplayFast.packedGroup 6 0xfbc6268037007700341f78c4d17b6008c3488035115a324a01ac42f007500ce0028bdb006237f40074031952a43f4006868f0aee00d2011c00d000a01040118033194e02145ed8155032e1a44018800f0af243f2011c00d0046217c0044023835e05540a68c0d022a003433d8bdb0602008c020803300b215dc3a240578212421a019c00d00660c740aa85a90a3a387c122824d1a1a324c00387b91aa500ce00680f502aa015c42f85a9181a14748208e1f0102084466c8d0d196e00cc6b8806102b204046c4853b1b1606a46bc83930896091412680071aa63fc40f082930221015e0068155211600340aa80f500ae00cc2d4808080af015c122800680af00940068f1919b2015c6c48159196e16a40424057804a3c6466c8155210a06c46b28321053e3f4407a8d31133633c408381b31b160fbc6b880571a1a091c7f8807f1af1015e1908117072635e202ac66b0cda2922020c5a9001900f62d0800c805b30ac04e8cb2805706c41b840299492143c4f0401d803a00a462b80931b3900a6048809f18b500766cc8c55012a365200ccc451ace02546b040178b32003200ac5a5001b00240eb800500d20054032800d0b9e010401e8357057e228c7b3877500521da48344015801a01d42e780a7000a01a400e804b05e601ec361801503ee397402b8076802b006401e400d80820174006805d000a010400a831d00ea0194016805f002e154402a40178082178c015806d002e015202fc2f300ba095403b80730aa638d41158c1118261f4c3e8807b1c321e443f08f1303f2168c30a86130582028c577904e80af015c038404180ea017a00ac0af00ea0bcc037805f007a019c337807d069e005415d80b904a202d40208636817322dc48c40b58ba21be4014868a802b3b3471480151e0e017412882f900ed01f60328801057e01f403d40af800a01a203ac03d000a01a41ab81b700ca167c03d81ff0baa3c4c6db875d0eae094403a87551b960d1a056c09d13ce32ca035c06b02c202746be8ced09ee35da043c0ad1961021666c8d8902b637f462640599ae2313404f8d788007021402c8087000621ea035c06b1b0102b6615809f196502ae6498d5304ee3432035cd8b09ee33c2016c02d00d500861e0802081530f4c01040a388c20082050c3d90041027e1eb8020813b0f6c010409587ba0082049c3e3004102461ea802081170f94010408987860082001c51f0005021e2908002810b1234001407f88960242006c01d001a01ea035c05d0012265401581d700d501f600a859100ed01562c8807a80830154020407b80aa29b2014c055005101de02a8a7280eb015433a407380aa2afa037c055136d01b602a886080d701544c0406980aa265a033c05513a5019602a895880bf015453c405d80aa29da016c02d1329016627f800280af157c04380c701ae097c1e24055804a447401e405391ae01f446c400180022d52028c0010141012e000806880930004219404580020a8201fc0011bb100ee000853c806b0004086403180021aaa011c0010cb1005e022822c801f16740104003804a003c0668002801f001400780170046267a00bc005001e000c05a800f0006169400b89a2805b178c4c94011a0760022007c00f002200c40168a59011a2952016c009004600b44ae80030062257c0088963002f005c1ab809280631664001402d80061664007802d0006169452c402d8002000c35c80690c1e1194016800d153900b600085e717ce3762011c5a10005003e00185a1001e06dc4ae400f8012004400180b90006168415f8003002209bc1ba800f002e000c35c8c8914f6000c2cc8a970786353a007c0030a5e16642d4800f152e0fc401083c30bce35fa008c5a50007296c00880031e0200ea001c0030b3e0044016825514b6009450380051b62267a008c03114b63c2c3fa87590006008c01a80050022000a01ac031005a296c78587f50fa2120c33187248063009401a893a805b296c0128031005a447449d402d94b63c2c00180490b3e00fc2e58695004a00247808b490059012652d8025223a282a01fc0251166281a018c03b14b63c2c3fa87590006008e7898023061500b688e897c800700b400e803f005a296c0018f0b0fea1f442418005132600c45b2899e807f296c0168f0b0fea1da43ac8f13061607dc042402d94b60094001802d007e0124025893b12c2178c890404b94b600947808a071e9e2a62024c04914b63c2c3fa87591e2600fa024ca5b005a000c0128f0b0fe6372c3fd86dd0fea1f4433180490b22168c010804b127620c44b0896d12be0af41618a331e1e17940bc8c8306ba0462025c2bf04e2282c7a08a088093296c8848f5f0b222a7201fc02d14b60094001800512fa264c7a7892a806302744cf402d805a00144d1402d8012009452d8003060a022c55081051e161fcc6e587fb0ee21fd43e8831d0a5e168c2c88021153e1d843cf8f410bde413c77384470d960db40d585630a31000e52d8005005a000c04580050006268c0128a0d14b63c2c3fa875905e60c240fb80188007009452d800300763c0401a893b1e161fd43b4803100a100ee0028025006a25f2001c02d000a267c0128a070b5a296c1ab80031b6100c60fb8031006b447452d403194b600b40028025140e3b444be402d805a00be012803c805b296452d801d0b22)))) (q (q (ReplayFast.packedGroup 5 0x5400681d119a5003600c815500820084012816b02e209341258245001a355465c80eb19b6008400b8015079235ec2028903087e359c09c829b1a7900360208021004a09140038063049600640b8816b00f2003401e801301420024023805f039235b466a8cb31a121d14080804303c2020415c8867072235dc070854b087a1e545708400801b003400c4025804a313c04e8d7a804b022c0508c488033006400ec05f001100660208017002a001400e806700fe00947e684b90032032c0d881af004e020411d81391b1e21a401440198082001401c80610182009c606801880cf0074020803d000a01ec60681d50046021487e8211012a30bc037401d813600540208cd300f630343838023038a00641258067049a091404f806910ee02fc5a9894a8033008c01e8005003243f4034801c813f01ec011801700d202fc52487b1000d026e020801519a6011c01b8645007d0066617806f00310206040809a812b025404f808b0142315a04acc591b3602546d1409f98b602746ce409b80460212049c07b0011021603480851b3a368c0548d98810b02146cd80911b2d021600980a11b29020601e8970802300f44b8801b002200ec0118069003a07440ea80808023011c01b400d80220032012c0251a61009e013800c8107009404d407f804a03b203ec025016101ee7d3800c80ef00941f84075804a0df2039c0251bc901c60128b5080df009437b406d804a2d1a034c0250981019e845800c80cb401c0064061804a421202fc85f001901760128af880b31374006405389be0032028c4d50019011e35c800c807719ec0064039804a077201bc7ef001900ce348800c8057011c0064023804a0daa010c00d0b520034010801100650086011824b001a008c0108bdb000a1a3c2d0800f00a21eb47744023804600846868c4d007200ec0074023804205dc0194021801a16646c480331af202540488c4d1ae209346a98021048a092c21280071a1a360401180371aca0adc1578d8d1a76209c2c08512804700946c48095189a00cc011831d02d600ac3d140239b120254626824d1aa6001c01981fd0e6e37e4011816b02e2336465b849d027d00de1cc816b02e233640418cb6804300346c48095189a16941268ff11926354c019824b1a1a02ac1228007052607841e690b3102a02cc0108d8d08ca16b401b82b1056e34ec6b281e506b21fc201bc025063a182c2c1816b0f4500ce00680331b12005c6bc8095012231346b88e1f0422093464985a5048a092c2dc8d53000e34340688d8c806700342d08033001e092c0068033004639f42d2800511ba387c12680ab00a60022019c033196e) (ReplayFast.packedGroup 4 0x12841bd4011805e00f400b80110bce299c04b89528023017c02a8637005d003e001831d195e31b43dc8ca88017000c01d8717008a0cba001c015001a00f4005801b009a029402880130006052c3a28083001d000e00b800d006600f4005801b009a406425380a500a2004c06b80c501b22f2400789710476000c035801107422fbc02580748037003400d80530011006e606800a80270074006800b005605bc841400b8012003402f8059008e001400b801300fa006c01e8971007e41e42a28035004220d401280230016090c381805b00d9002e0028047001a01640298545004200f4009805f002e006c03e803112e200fc83c8835004a008c0ea824f00ba01bc03880ad0015009624088392221008e00680591ac20274622401b801a15140098059001d004e00983ef0019004e126800d0a8a0084011800d00a6016470f80471cfa26745c7851d0092006c135805b00da357c0548d60802301043a283a111160ae4127400d81260024006848101b2032406d8041007a005c00a8005008e017c01b864503a20544008823b002600946b990fd042200fc03982d8804b0034064804108de0084050808b1ada08446244013801a12040208015004a024400980210e0e11546be8d7f0d5a3582012c00d090201a46b3401988560082006c0190082)) (q (ReplayFast.packedGroup 3 0x141c07840018012003402c800b000e00040168019010d000600182b5008e00f400b800d00a600ec002804f0336012400040078012002c0098003007a005c02f800d001e090c03a8077000e006c00f8e7f065d006e6548cbb196607fc2c08a668027000c006805300be00ec05b803d00b200140969079010d003e005824f0e0a016a005c005001a014c02c8e1f049a092c122805b000e002c02b800e8023002401e801700be003402c80130036092c008811314d6023c4ab401b8012004400b805f001a01640898c488027017c00b8055005e00f40068059096e055c008811314e229ac4ab8a4d03fe0bd43ba87a9096a) (q (ReplayFast.packedGroup 2 0x189c25a87c70f2207dc24187e31cf63d5c1d68617125100060008009008e005c03284650c4a2f9c01f4001801200bc01e8017001a014c00089071216241404688d280030024017803d002e017c00680590a5e0044000895312a2255c4a5882b0a9e02243138fb30f9a1e4428b85110a2a1dec3f18e0f224e) (ReplayFast.packedGroup 1 0x15001200f400b805f001a0164002802f0002263c4ca80991312179c02a854f0112)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32847 : (runProg 6 (evenMask 217) (s32847,get4 s32847 0) p32847).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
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
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h42 h46 h63 h64 h78 h80 h84 h92 h93 h99 h102 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s32847 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z885 u20 20),(R (R Z5613 u42 42) u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1893 u38 38),Z6628,(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z2864⟩,⟨⟨Z189,(R (R Z4564 u42 42) u106 106),Z189,Z189⟩,⟨Z1108,Z5793,Z1108,Z1108⟩,⟨Z2073,Z6974,Z2073,Z2073⟩,(R u121 Z3060 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z4860 u42 42) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),Z6052,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2345 u110 110),(R (R Z7512 u28 28) u92 92),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3385⟩,⟨⟨(R Z621 u14 14),Z5350,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1634,Z6386,Z1634,Z1634⟩,⟨Z2632,(R (R Z7754 u28 28) u92 92),Z2632,Z2632⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4028,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z910,(R (R Z5666 u42 42) u106 106),Z910,Z910⟩,⟨(R u102 Z1954 102),Z6700,(R u102 Z1954 102),(R u102 Z1954 102)⟩,Z2914⟩,⟨⟨(R u102 Z289 102),Z4590,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u7 Z1148 7),Z5832,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2214,(R Z7016 u99 99),Z2214,Z2214⟩,(R u126 Z3201 126)⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4886,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1358,Z6128,Z1358,Z1358⟩,⟨Z2440,(R (R Z7593 u28 28) u92 92),Z2440,Z2440⟩,Z3437⟩,⟨⟨(R u7 Z716 7),Z5392,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),(R (R Z6454 u28 28) u92 92),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7783,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4275 u42 42) u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5702,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u7 Z1986 7),(R (R Z6829 u28 28) u92 92),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z318 71),Z4656,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1198,Z5869,Z1198,Z1198⟩,⟨Z2251,Z7167,Z2251,Z2251⟩,(R u126 Z3306 126)⟩,⟨⟨Z519,Z5250,Z519,Z519⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z6200,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R u80 Z2490 80),(R (R Z7651 u28 28) u92 92),(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3521⟩,⟨⟨(R u80 (R u78 Z785 78) 80),Z5449,(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,⟨Z1771,Z6514,Z1771,Z1771⟩,Z2766,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4461,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1056,(R (R Z5770 u42 42) u106 106),Z1056,Z1056⟩,⟨Z2036,Z6859,Z2036,Z2036⟩,Z3018⟩,⟨⟨(R u7 Z335 7),(R (R Z4803 u42 42) u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1222,Z5996,Z1222,Z1222⟩,⟨(R Z2289 u106 106),Z7261,(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3339⟩,⟨⟨(R (R Z571 u16 16) u28 28),Z5288,(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z6268 u99 99),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u121 Z2547 121),(R (R (R Z7734 u28 28) u92 92) u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3572⟩,⟨⟨(R u1 Z814 1),Z5489,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1831,(R (R Z6558 u28 28) u92 92),Z1831,Z1831⟩,Z2826,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3881,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z894 84),Z5627,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u102 Z1898 102),(R Z6642 u99 99),(R u102 Z1898 102),(R u102 Z1898 102)⟩,(R Z2875 u127 127)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4569 u42 42) u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1126,Z5800,Z1126,Z1126⟩,⟨(R u57 Z2095 57),Z6987,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u65 Z415 65),(R (R Z4864 u42 42) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z6064 u28 28) u92 92),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2401,(R (R (R Z7524 u28 28) u92 92) u99 99),Z2401,Z2401⟩,Z3412⟩,⟨⟨(R u80 (R u78 Z679 78) 80),(R (R Z5373 u42 42) u106 106),(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨(R u80 Z1642 80),Z6408,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u116 Z2644 116),(R (R Z7759 u28 28) u92 92),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4040,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z938 u20 20),(R (R Z5670 u42 42) u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1962 102),Z6727,(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u116 Z2921 116)⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z4603,(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R u71 Z1163 71),Z5841,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2225,(R (R Z7085 u28 28) u92 92),Z2225,Z2225⟩,(R u126 Z3208 126)⟩,⟨⟨Z469,(R (R Z5198 u42 42) u106 106),Z469,Z469⟩,⟨Z1379,(R Z6144 u99 99),Z1379,Z1379⟩,⟨(R Z2451 u127 127),Z7623,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3449⟩,⟨⟨(R u7 Z723 7),Z5434,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1704 65),(R Z6468 u99 99),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z7798 u99 99),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4342,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5756 u42 42) u106 106),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u7 Z1993 7),(R (R (R Z6841 u28 28) u92 92) u99 99),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z322 71),Z4688,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1205 u20 20),Z5964,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2261,(R (R Z7205 u28 28) u92 92),Z2261,Z2261⟩,Z3319⟩,⟨⟨Z538,Z5254,Z538,Z538⟩,⟨(R u126 (R u78 Z1542 78) 126),Z6216,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u80 Z2500 80),Z7682,(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3528⟩,⟨⟨(R u80 Z791 80),(R (R Z5466 u42 42) u106 106),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1788,Z6532,Z1788,Z1788⟩,Z2771,Z3787⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4490,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1073 u93 93),(R (R Z5775 u42 42) u106 106),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R Z2053 u38 38),Z6874,(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z341 7),Z4810,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1226 84),Z6006,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2293,(R (R Z7322 u28 28) u92 92),Z2293,Z2293⟩,Z3353⟩,⟨⟨Z576,Z5301,Z576,Z576⟩,⟨(R Z1600 u93 93),Z6284,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2556,(R (R Z7738 u28 28) u92 92),Z2556,Z2556⟩,Z3591⟩,⟨⟨(R u65 Z843 65),(R (R Z5588 u42 42) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u116 Z1856 116),Z6572,(R u116 Z1856 116),(R u116 Z1856 116)⟩,Z2832,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3886,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z901 84),Z5634,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u102 Z1903 102),Z6660,(R u102 Z1903 102),(R u102 Z1903 102)⟩,Z2888⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4577 u42 42) u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),Z5817,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2125 121),(R (R Z6995 u28 28) u92 92),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u116 Z3114 116)⟩,⟨⟨(R u65 Z424 65),Z4869,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1331,Z6080,Z1331,Z1331⟩,⟨(R u63 Z2413 63),Z7538,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3420⟩,⟨⟨(R u78 Z684 78),(R (R Z5377 u42 42) u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1659,Z6420,Z1659,Z1659⟩,⟨(R u116 (R u84 Z2696 84) 116),(R (R Z7765 u28 28) u92 92),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4221,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z943,Z5681,Z943,Z943⟩,⟨(R (R u102 Z1971 102) u110 110),Z6758,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,Z2928⟩,⟨⟨(R u7 Z306 7),Z4624,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1171 71),Z5848,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2239 u99 99),(R (R Z7129 u28 28) u92 92),(R Z2239 u99 99),(R Z2239 u99 99)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z480,Z5210,Z480,Z480⟩,⟨(R Z1389 u92 92),Z6168,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u46 Z2455 46),Z7639,(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3498⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5438,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1735 u38 38),Z6484,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7809,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4362,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,(R (R Z5761 u42 42) u106 106),Z1023,Z1023⟩,⟨(R u71 Z2007 71),(R (R Z6845 u28 28) u92 92),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2960 121)⟩,⟨⟨(R u71 Z327 71),Z4724,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1209 84),Z5978,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2266 u42 42),(R (R Z7248 u28 28) u92 92),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3323⟩,⟨⟨Z544,(R (R Z5271 u42 42) u106 106),Z544,Z544⟩,⟨Z1553,Z6240,Z1553,Z1553⟩,⟨(R u57 Z2512 57),(R (R Z7691 u28 28) u92 92),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3546⟩,⟨⟨(R u80 (R u78 Z797 78) 80),(R (R Z5470 u42 42) u106 106),(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨Z1818,(R (R (R Z6542 u28 28) u92 92) u99 99),Z1818,Z1818⟩,(R u126 Z2807 126),Z3803⟩⟩,⟨⟨⟨Z163,Z4500,Z163,Z163⟩,⟨Z1077,(R (R Z5780 u42 42) u106 106),Z1077,Z1077⟩,⟨(R u102 Z2059 102),(R Z6925 u99 99),(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z363 71),Z4833,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1239 57),Z6014,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u46 Z2299 46),(R (R Z7357 u28 28) u92 92),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3372⟩,⟨⟨(R u80 Z583 80),Z5307,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R Z1604 u127 127),Z6360,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z7743 u28 28) u92 92),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3613⟩,⟨⟨(R u65 Z854 65),Z5592,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u116 Z1860 116),Z6592,(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z2838,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4002,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z905 84),Z5650,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1914,Z6676,Z1914,Z1914⟩,(R u116 Z2905 116)⟩,⟨⟨(R Z270 u38 38),(R (R Z4581 u42 42) u106 106),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u7 Z1141 7),Z5824,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2194,Z7004,Z2194,Z2194⟩,(R u126 Z3195 126)⟩,⟨⟨Z440,Z4876,Z440,Z440⟩,⟨Z1339,Z6100,Z1339,Z1339⟩,⟨Z2423,(R (R Z7589 u28 28) u92 92),Z2423,Z2423⟩,Z3427⟩,⟨⟨(R u80 (R u78 Z692 78) 80),Z5382,(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,⟨(R u1 Z1672 1),Z6436,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7772,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4246,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z958,Z5694,Z958,Z958⟩,⟨(R (R u102 Z1976 102) u110 110),(R (R Z6796 u28 28) u92 92),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u7 Z314 7),Z4636,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1177,Z5860,Z1177,Z1177⟩,⟨Z2247,(R (R Z7133 u28 28) u92 92),Z2247,Z2247⟩,(R u126 Z3302 126)⟩,⟨⟨Z503,(R (R Z5237 u42 42) u106 106),Z503,Z503⟩,⟨Z1393,Z6188,Z1393,Z1393⟩,⟨Z2485,(R (R Z7646 u28 28) u92 92),Z2485,Z2485⟩,Z3505⟩,⟨⟨(R u71 Z746 71),(R (R Z5444 u42 42) u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u102 Z1750 102),Z6500,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2746,(R Z7827 u99 99),Z2746,Z2746⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4430 u42 42) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1041 29),(R (R Z5765 u42 42) u106 106),(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨(R u71 Z2019 71),Z6851,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2964 121)⟩,⟨⟨(R u71 Z331 71),Z4781,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1215 84),Z5988,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2276,(R (R Z7252 u28 28) u92 92),Z2276,Z2276⟩,Z3328⟩,⟨⟨Z550,(R (R Z5275 u42 42) u106 106),Z550,Z550⟩,⟨Z1559,(R (R Z6254 u28 28) u92 92),Z1559,Z1559⟩,⟨(R u121 Z2538 121),Z7700,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3564⟩,⟨⟨(R u80 Z803 80),Z5479,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1823,(R (R Z6550 u28 28) u92 92),Z1823,Z1823⟩,(R u126 (R u102 Z2815 102) 126),Z3821⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4556 u42 42) u106 106),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5786 u42 42) u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u102 Z2069 102),Z6955,(R u102 Z2069 102),(R u102 Z2069 102)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4843,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u121 Z1265 121),Z6028,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2336,(R (R Z7491 u28 28) u92 92),Z2336,Z2336⟩,Z3378⟩,⟨⟨(R Z596 u92 92),Z5340,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6374 u99 99),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2598 116),(R (R (R Z7749 u28 28) u92 92) u99 99),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3617⟩,⟨⟨Z869,(R (R Z5609 u42 42) u106 106),Z869,Z869⟩,⟨(R u116 Z1864 116),(R Z6604 u99 99),(R u116 Z1864 116),(R u116 Z1864 116)⟩,Z2852,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3868,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z887 u20 20),(R (R Z5614 u42 42) u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1894 u38 38),(R Z6632 u99 99),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R Z2872 u127 127)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4566 u42 42) u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1123,Z5794,Z1123,Z1123⟩,⟨Z2074,Z6978,Z2074,Z2074⟩,(R Z3069 u127 127)⟩,⟨⟨(R u1 Z392 1),(R (R Z4861 u42 42) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1282 u93 93),Z6056,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2346 u110 110),Z7513,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3386⟩,⟨⟨(R u78 Z629 78),(R (R Z5353 u42 42) u106 106),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u80 Z1635 80),Z6392,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R Z2634 u52 52),(R (R Z7755 u28 28) u92 92),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4032,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z915,(R (R Z5667 u42 42) u106 106),Z915,Z915⟩,⟨(R u102 Z1956 102),Z6708,(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u116 Z2916 116)⟩,⟨⟨(R u78 Z290 78),Z4594,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u7 Z1149 7),Z5838,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2219,(R Z7019 u99 99),Z2219,Z2219⟩,(R u126 Z3203 126)⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4887,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1361,(R (R Z6130 u28 28) u92 92),Z1361,Z1361⟩,⟨(R Z2448 u127 127),(R (R Z7594 u28 28) u92 92),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3441⟩,⟨⟨(R u7 Z719 7),Z5394,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),(R (R Z6456 u28 28) u92 92),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 (R u84 Z2708 84) 116),Z7787,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4322,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5753 u42 42) u106 106),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u7 Z1987 7),Z6835,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z319 71),Z4664,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1202,Z5954,Z1202,Z1202⟩,⟨Z2252,(R (R Z7178 u28 28) u92 92),Z2252,Z2252⟩,(R Z3315 u127 127)⟩,⟨⟨Z522,Z5251,Z522,Z522⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z6204,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨Z2497,Z7655,Z2497,Z2497⟩,Z3522⟩,⟨⟨(R u80 (R u78 Z787 78) 80),Z5452,(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,⟨Z1773,Z6516,Z1773,Z1773⟩,Z2767,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4464,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1062,(R (R Z5771 u42 42) u106 106),Z1062,Z1062⟩,⟨Z2047,(R Z6863 u99 99),Z2047,Z2047⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u7 Z337 7),Z4804,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1223,Z5998,Z1223,Z1223⟩,⟨(R Z2290 u106 106),Z7262,(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3341⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z5289,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6272,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u121 Z2548 121),(R (R Z7735 u28 28) u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3575⟩,⟨⟨(R u1 Z817 1),Z5490,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1833,(R (R Z6560 u28 28) u92 92),Z1833,Z1833⟩,(R u63 Z2827 63),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3882,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z895,Z5628,Z895,Z895⟩,⟨(R u102 Z1899 102),(R Z6644 u99 99),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R Z2876 u127 127)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4570 u42 42) u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1127,Z5803,Z1127,Z1127⟩,⟨(R Z2105 u42 42),Z6988,(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u65 Z418 65),(R (R Z4865 u42 42) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6068,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2402,(R (R Z7525 u28 28) u92 92),Z2402,Z2402⟩,Z3413⟩,⟨⟨(R u80 (R u78 Z680 78) 80),(R (R Z5374 u42 42) u106 106),(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨(R u80 Z1646 80),(R (R Z6410 u28 28) u92 92),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u116 Z2646 116),(R (R Z7760 u28 28) u92 92),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4213 u42 42) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z940 u20 20),Z5672,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1963 102),(R (R Z6738 u28 28) u92 92),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u116 Z2922 116)⟩,⟨⟨(R u7 Z302 7),Z4604,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1165 71),Z5843,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2236 u99 99),(R (R Z7097 u28 28) u92 92),(R Z2236 u99 99),(R Z2236 u99 99)⟩,(R u126 (R Z3210 u110 110) 126)⟩,⟨⟨(R u78 Z472 78),Z5200,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1384,Z6148,Z1384,Z1384⟩,⟨(R Z2452 u127 127),Z7627,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3488⟩,⟨⟨(R u7 Z725 7),Z5435,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1706 u99 99),Z6472,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u116 Z2713 116),(R Z7799 u99 99),(R u116 Z2713 116),(R u116 Z2713 116)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4346,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5757 u42 42) u106 106),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u7 Z1995 7),(R (R Z6842 u28 28) u92 92),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z324 71),Z4702,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1206,Z5968,Z1206,Z1206⟩,⟨Z2262,(R (R Z7217 u28 28) u92 92),Z2262,Z2262⟩,Z3320⟩,⟨⟨Z540,(R (R Z5268 u42 42) u106 106),Z540,Z540⟩,⟨(R u126 Z1544 126),Z6220,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2501 u110 110),(R (R Z7688 u28 28) u92 92),(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3531⟩,⟨⟨(R u80 Z794 80),(R (R Z5467 u42 42) u106 106),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1789,(R (R Z6534 u28 28) u92 92),Z1789,Z1789⟩,(R u126 Z2800 126),Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4492,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1074 u93 93),(R (R Z5776 u42 42) u106 106),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2055,Z6878,Z2055,Z2055⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u7 Z344 7),Z4811,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1227 84),Z6008,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2294 u106 106),(R (R Z7353 u28 28) u92 92),(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3355⟩,⟨⟨(R u80 Z577 80),Z5303,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R (R Z1601 u93 93) u127 127),Z6292,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2560,(R (R Z7740 u28 28) u92 92),Z2560,Z2560⟩,Z3593⟩,⟨⟨(R u65 Z845 65),Z5589,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1857,(R Z6576 u99 99),Z1857,Z1857⟩,(R u63 Z2833 63),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3915,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z902 84),Z5641,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u102 Z1905 102),Z6664,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨Z247,(R (R Z4578 u42 42) u106 106),Z247,Z247⟩,⟨(R u7 Z1135 7),Z5820,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2126 121),(R (R Z6996 u28 28) u92 92),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3120 u92 92)⟩,⟨⟨(R u65 Z427 65),Z4870,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1336 u92 92),Z6084,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u63 Z2417 63),(R (R Z7568 u28 28) u92 92),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3422⟩,⟨⟨(R u78 Z686 78),(R (R Z5378 u42 42) u106 106),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u1 Z1663 1),(R Z6424 u99 99),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2697 116),(R (R Z7767 u28 28) u92 92),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3663⟩⟩,⟨⟨⟨Z35,Z4236,Z35,Z35⟩,⟨(R u84 Z945 84),Z5685,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R u102 Z1972 102) u110 110),Z6760,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z308 7),Z4630,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1172 71),Z5850,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2240 u99 99),(R (R (R Z7130 u28 28) u92 92) u99 99),(R Z2240 u99 99),(R Z2240 u99 99)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u78 Z483 78),(R (R Z5212 u42 42) u106 106),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R Z1390 u92 92),Z6172,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u46 Z2456 46),(R (R Z7643 u28 28) u92 92),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3500⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5439,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1736 u42 42),Z6492,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7812,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3743⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4364,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1027,(R (R Z5762 u42 42) u106 106),Z1027,Z1027⟩,⟨(R u71 Z2012 71),(R (R Z6847 u28 28) u92 92),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z328 71),(R (R Z4774 u42 42) u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1210,Z5980,Z1210,Z1210⟩,⟨Z2273,(R (R Z7249 u28 28) u92 92),Z2273,Z2273⟩,Z3324⟩,⟨⟨Z545,(R (R Z5272 u42 42) u106 106),Z545,Z545⟩,⟨(R u29 Z1554 29),Z6244,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u57 Z2518 57),(R (R Z7692 u28 28) u92 92),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3547⟩,⟨⟨(R u80 (R u78 Z798 78) 80),(R (R Z5471 u42 42) u106 106),(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,⟨Z1819,(R (R (R Z6544 u28 28) u92 92) u99 99),Z1819,Z1819⟩,(R u126 Z2809 126),Z3805⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4502,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1079,(R (R Z5781 u42 42) u106 106),Z1079,Z1079⟩,⟨Z2061,(R (R Z6949 u28 28) u92 92),Z2061,Z2061⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z364 71),(R (R Z4839 u42 42) u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 (R u29 Z1242 29) 57),Z6016,(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R u46 Z2300 46),(R (R Z7358 u28 28) u92 92),(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3373⟩,⟨⟨(R u80 Z585 80),Z5310,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z6362 u28 28) u92 92),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z7744 u28 28) u92 92),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3614⟩,⟨⟨(R u65 Z856 65),Z5593,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 Z1861 116),Z6598,(R u116 Z1861 116),(R u116 Z1861 116)⟩,(R u63 Z2839 63),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4010 u42 42) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z906 84),(R (R Z5663 u42 42) u106 106),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1923,Z6680,Z1923,Z1923⟩,(R u116 Z2909 116)⟩,⟨⟨(R (R Z271 u14 14) u38 38),(R (R Z4582 u42 42) u106 106),(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨(R u7 Z1143 7),Z5825,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2196,Z7008,Z2196,Z2196⟩,(R u126 Z3197 126)⟩,⟨⟨Z443,Z4877,Z443,Z443⟩,⟨(R Z1340 u92 92),Z6104,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2428,(R (R (R Z7590 u28 28) u92 92) u99 99),Z2428,Z2428⟩,Z3428⟩,⟨⟨(R u78 Z695 78),Z5383,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u1 Z1674 1),Z6440,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z7777 u99 99),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4248,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z969,Z5696,Z969,Z969⟩,⟨Z1977,(R (R Z6808 u28 28) u92 92),Z1977,Z1977⟩,(R u121 Z2949 121)⟩,⟨⟨(R u7 Z315 7),Z4638,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1182,Z5863,Z1182,Z1182⟩,⟨Z2248,(R (R Z7136 u28 28) u92 92),Z2248,Z2248⟩,(R u126 Z3303 126)⟩,⟨⟨Z514,Z5239,Z514,Z514⟩,⟨(R u29 Z1461 29),Z6192,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u80 Z2487 80),(R (R Z7647 u28 28) u92 92),(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3506⟩,⟨⟨(R u71 Z748 71),Z5445,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u102 Z1751 102),(R Z6506 u99 99),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2749,Z7837,Z2749,Z2749⟩,Z3775⟩⟩,⟨⟨⟨Z87,(R (R Z4431 u42 42) u106 106),Z87,Z87⟩,⟨Z1046,(R (R Z5766 u42 42) u106 106),Z1046,Z1046⟩,⟨(R u71 Z2023 71),Z6852,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z332 71),Z4782,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1219 84),(R (R Z5990 u28 28) u92 92),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2277,(R (R Z7253 u28 28) u92 92),Z2277,Z2277⟩,Z3333⟩,⟨⟨Z555,Z5280,Z555,Z555⟩,⟨(R u63 Z1560 63),(R (R Z6256 u28 28) u92 92),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u121 Z2541 121),Z7723,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3566⟩,⟨⟨(R u80 Z804 80),Z5481,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1825,(R (R Z6552 u28 28) u92 92),Z1825,Z1825⟩,(R u126 Z2816 126),Z3823⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4558 u42 42) u106 106),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5790,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u102 Z2070 102),(R (R Z6961 u28 28) u92 92),(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4844,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u121 Z1270 121),Z6036,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2339,(R (R Z7502 u28 28) u92 92),Z2339,Z2339⟩,Z3380⟩,⟨⟨Z599,(R (R Z5342 u42 42) u106 106),Z599,Z599⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z6376 u99 99),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2602 116),(R (R (R Z7750 u28 28) u92 92) u99 99),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3619⟩,⟨⟨Z873,(R (R Z5610 u42 42) u106 106),Z873,Z873⟩,⟨(R Z1866 u99 99),Z6612,(R Z1866 u99 99),(R Z1866 u99 99)⟩,Z2854,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3875,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z891 84),(R (R Z5615 u42 42) u106 106),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1895 u38 38),(R Z6636 u99 99),(R Z1895 u38 38),(R Z1895 u38 38)⟩,(R Z2873 u127 127)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4567 u42 42) u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1124,Z5796,Z1124,Z1124⟩,⟨Z2081,(R (R Z6982 u28 28) u92 92),Z2081,Z2081⟩,Z3071⟩,⟨⟨(R u1 Z396 1),(R (R Z4862 u42 42) u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1288,Z6060,Z1288,Z1288⟩,⟨(R u62 (R u46 Z2351 46) 62),Z7518,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3388⟩,⟨⟨(R u78 Z632 78),Z5357,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u80 Z1640 80),Z6400,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2635 u52 52),(R (R Z7756 u28 28) u92 92),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4036,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,(R (R Z5668 u42 42) u106 106),Z917,Z917⟩,⟨(R u102 Z1957 102),(R (R Z6721 u28 28) u92 92),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u116 Z2917 116)⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z4600,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R u71 Z1158 71),Z5839,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2221,Z7031,Z2221,Z2221⟩,(R u126 Z3204 126)⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4894,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R Z1364 u28 28),(R (R Z6132 u28 28) u92 92),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2449,(R (R Z7596 u28 28) u92 92),Z2449,Z2449⟩,Z3443⟩,⟨⟨(R u7 Z720 7),Z5431,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1695 65),Z6460,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7791,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4330 u42 42) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5754 u42 42) u106 106),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u7 Z1990 7),(R (R Z6839 u28 28) u92 92),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2954 121)⟩,⟨⟨(R u71 Z320 71),Z4666,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1203 u20 20),Z5956,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2259,Z7179,Z2259,Z2259⟩,Z3317⟩,⟨⟨Z529,Z5252,Z529,Z529⟩,⟨(R u126 Z1539 126),(R Z6208 u99 99),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u80 Z2498 80),Z7656,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3524⟩,⟨⟨(R u80 (R u78 Z788 78) 80),(R (R Z5464 u42 42) u106 106),(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨Z1782,Z6520,Z1782,Z1782⟩,Z2769,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4474 u42 42) u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1070 u93 93),(R (R Z5772 u42 42) u106 106),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2048,(R Z6864 u99 99),Z2048,Z2048⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z338 7),Z4807,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1224,(R Z6002 u99 99),Z1224,Z1224⟩,⟨(R Z2291 u106 106),Z7283,(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3351⟩,⟨⟨(R u80 Z573 80),Z5292,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1584,Z6276,Z1584,Z1584⟩,⟨(R u121 Z2550 121),(R (R Z7736 u28 28) u92 92),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3579⟩,⟨⟨(R u1 Z823 1),Z5492,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1836,(R (R Z6566 u28 28) u92 92),Z1836,Z1836⟩,Z2828,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3883,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z897,Z5629,Z897,Z897⟩,⟨(R u102 Z1900 102),(R Z6652 u99 99),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R Z2877 u127 127)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4571 u42 42) u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1128,Z5809,Z1128,Z1128⟩,⟨(R u121 Z2121 121),(R (R Z6992 u28 28) u92 92),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u65 Z421 65),(R (R Z4866 u42 42) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z6074 u99 99),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u63 Z2404 63),(R (R Z7526 u28 28) u92 92),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3415⟩,⟨⟨(R u80 (R u78 Z681 78) 80),(R (R Z5375 u42 42) u106 106),(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,⟨(R u80 Z1652 80),(R (R Z6412 u28 28) u92 92),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R Z2665 u99 99),(R (R Z7762 u28 28) u92 92),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4214 u42 42) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z941 u20 20),Z5673,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 Z1966 102),Z6742,(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u116 Z2923 116)⟩,⟨⟨(R u7 Z303 7),Z4610,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u71 Z1167 71),Z5844,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2237 u99 99),(R (R Z7108 u28 28) u92 92),(R Z2237 u99 99),(R Z2237 u99 99)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u78 Z477 78),Z5205,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1386,Z6152,Z1386,Z1386⟩,⟨(R Z2453 u127 127),(R (R Z7633 u28 28) u92 92),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3489⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5436,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1712,Z6476,Z1712,Z1712⟩,⟨Z2719,(R Z7800 u99 99),Z2719,Z2719⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4350,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5758 u42 42) u106 106),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u7 Z1996 7),(R (R Z6843 u28 28) u92 92),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2958 121)⟩,⟨⟨(R u71 Z325 71),Z4716,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1207 u20 20),Z5974,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2263 u42 42),(R (R Z7228 u28 28) u92 92),(R Z2263 u42 42),(R Z2263 u42 42)⟩,Z3321⟩,⟨⟨Z541,(R (R Z5269 u42 42) u106 106),Z541,Z541⟩,⟨(R u126 (R u78 Z1545 78) 126),Z6224,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2507,(R (R Z7689 u28 28) u92 92),Z2507,Z2507⟩,Z3534⟩,⟨⟨(R u80 (R u78 Z795 78) 80),(R (R Z5468 u42 42) u106 106),(R u80 (R u78 Z795 78) 80),(R u80 (R u78 Z795 78) 80)⟩,⟨Z1790,(R (R Z6536 u28 28) u92 92),Z1790,Z1790⟩,(R u126 Z2803 126),Z3792⟩⟩,⟨⟨⟨Z141,Z4494,Z141,Z141⟩,⟨(R Z1075 u93 93),(R (R Z5777 u42 42) u106 106),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u102 Z2057 102),(R (R Z6891 u28 28) u92 92),(R u102 Z2057 102),(R u102 Z2057 102)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u71 Z361 71),(R (R Z4828 u42 42) u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1232,Z6010,Z1232,Z1232⟩,⟨Z2295,(R (R (R Z7355 u28 28) u92 92) u99 99),Z2295,Z2295⟩,Z3357⟩,⟨⟨(R u80 Z579 80),Z5304,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R (R Z1602 u93 93) u127 127),Z6352,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2570,(R (R (R Z7741 u28 28) u92 92) u99 99),Z2570,Z2570⟩,Z3594⟩,⟨⟨(R u65 Z847 65),Z5590,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 Z1858 116),Z6580,(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u63 Z2834 63),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3939,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z903 84),Z5645,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1909,Z6672,Z1909,Z1909⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨(R Z268 u14 14),(R (R Z4579 u42 42) u106 106),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u7 Z1137 7),Z5821,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2128 121),(R (R Z6997 u28 28) u92 92),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u65 Z428 65),Z4872,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1337 u92 92),Z6086,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u63 Z2418 63),(R (R Z7578 u28 28) u92 92),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3424⟩,⟨⟨(R u80 (R u78 Z689 78) 80),(R (R Z5379 u42 42) u106 106),(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨(R u1 Z1666 1),Z6428,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2698 116),(R Z7769 u99 99),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4240,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z948 84),Z5687,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R u102 Z1974 102) u110 110),(R (R Z6769 u28 28) u92 92),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z309 7),Z4632,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1174 71),Z5855,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2241 u99 99),(R (R Z7131 u28 28) u92 92),(R Z2241 u99 99),(R Z2241 u99 99)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R Z490 u106 106),Z5218,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1391 u92 92),Z6180,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2459,(R (R Z7644 u28 28) u92 92),Z2459,Z2459⟩,Z3501⟩,⟨⟨(R u71 Z742 71),Z5440,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u102 Z1739 102),(R (R Z6494 u28 28) u92 92),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7823 u99 99),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4421,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1032 29),(R (R Z5763 u42 42) u106 106),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u71 Z2013 71),Z6848,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z329 71),Z4775,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1212,Z5984,Z1212,Z1212⟩,⟨Z2274,(R (R (R Z7250 u28 28) u92 92) u99 99),Z2274,Z2274⟩,Z3325⟩,⟨⟨Z546,(R (R Z5273 u42 42) u106 106),Z546,Z546⟩,⟨(R u29 Z1556 29),Z6248,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u57 Z2521 57),(R (R Z7693 u28 28) u92 92),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3550⟩,⟨⟨(R u80 (R u78 Z799 78) 80),Z5473,(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨Z1820,(R (R Z6546 u28 28) u92 92),Z1820,Z1820⟩,(R u126 (R u102 Z2812 102) 126),Z3806⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4506,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1082,(R (R Z5783 u42 42) u106 106),Z1082,Z1082⟩,⟨(R u102 Z2067 102),Z6950,(R u102 Z2067 102),(R u102 Z2067 102)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4840,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u57 Z1244 57),Z6018,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u46 Z2304 46),Z7367,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3375⟩,⟨⟨Z587,(R (R Z5317 u42 42) u106 106),Z587,Z587⟩,⟨Z1606,(R (R Z6364 u28 28) u92 92),Z1606,Z1606⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z7747 u28 28) u92 92),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3615⟩,⟨⟨Z859,Z5594,Z859,Z859⟩,⟨Z1862,Z6600,Z1862,Z1862⟩,(R u63 Z2842 63),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4014,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z908,(R (R Z5664 u42 42) u106 106),Z908,Z908⟩,⟨(R u102 Z1951 102),Z6688,(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u116 Z2910 116)⟩,⟨⟨(R (R Z272 u14 14) u38 38),(R (R Z4583 u42 42) u106 106),(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨(R u7 Z1145 7),Z5828,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2198,Z7010,Z2198,Z2198⟩,(R u126 Z3199 126)⟩,⟨⟨Z454,Z4878,Z454,Z454⟩,⟨Z1341,Z6120,Z1341,Z1341⟩,⟨Z2432,(R (R Z7591 u28 28) u92 92),Z2432,Z2432⟩,Z3430⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5390,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u1 Z1677 1),Z6448,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u116 Z2704 116),(R Z7778 u99 99),(R u116 Z2704 116),(R u116 Z2704 116)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4263,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z997 84),Z5698,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1981 7),Z6814,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2950 121)⟩,⟨⟨(R u7 Z316 7),Z4652,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1191,Z5864,Z1191,Z1191⟩,⟨Z2249,Z7163,Z2249,Z2249⟩,(R u126 Z3304 126)⟩,⟨⟨Z515,Z5245,Z515,Z515⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R Z6194 u28 28) u92 92),(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨Z2488,(R (R Z7648 u28 28) u92 92),Z2488,Z2488⟩,Z3517⟩,⟨⟨(R u71 Z749 71),Z5446,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u102 Z1757 102),(R Z6508 u99 99),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2758,Z7843,Z2758,Z2758⟩,Z3776⟩⟩,⟨⟨⟨Z88,(R (R Z4432 u42 42) u106 106),Z88,Z88⟩,⟨Z1050,(R (R Z5768 u42 42) u106 106),Z1050,Z1050⟩,⟨(R Z2024 u99 99),(R Z6856 u99 99),(R Z2024 u99 99),(R Z2024 u99 99)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z333 71),(R (R Z4789 u42 42) u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1220 84),(R (R Z5992 u28 28) u92 92),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2285,(R (R Z7256 u28 28) u92 92),Z2285,Z2285⟩,Z3335⟩,⟨⟨Z561,Z5286,Z561,Z561⟩,⟨(R u63 Z1563 63),Z6260,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u121 Z2542 121),Z7727,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3568⟩,⟨⟨(R u80 Z809 80),Z5483,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1827,(R (R Z6554 u28 28) u92 92),Z1827,Z1827⟩,(R u126 (R u102 Z2818 102) 126),Z3824⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4560 u42 42) u106 106),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1103,Z5791,Z1103,Z1103⟩,⟨(R u102 Z2071 102),(R (R Z6972 u28 28) u92 92),(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z370 71),Z4846,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1271 121),Z6040,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2342 u110 110),Z7503,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3382⟩,⟨⟨(R u29 Z615 29),Z5344,(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z6380,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2611,(R (R (R Z7751 u28 28) u92 92) u99 99),Z2611,Z2611⟩,Z3620⟩,⟨⟨Z881,(R (R Z5611 u42 42) u106 106),Z881,Z881⟩,⟨Z1871,Z6614,Z1871,Z1871⟩,Z2855,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3880,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z892 84),Z5626,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1897,(R Z6640 u99 99),Z1897,Z1897⟩,Z2874⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4568 u42 42) u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1125,Z5799,Z1125,Z1125⟩,⟨Z2083,Z6983,Z2083,Z2083⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u1 Z398 1),(R (R Z4863 u42 42) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1296,(R (R Z6062 u28 28) u92 92),Z1296,Z1296⟩,⟨(R u46 (R (R (R Z2370 u14 14) u38 38) u42 42) 46),(R (R Z7522 u28 28) u92 92),(R u46 (R (R (R Z2370 u14 14) u38 38) u42 42) 46),(R u46 (R (R (R Z2370 u14 14) u38 38) u42 42) 46)⟩,Z3390⟩,⟨⟨(R Z651 u93 93),Z5358,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1641,Z6404,Z1641,Z1641⟩,⟨(R u116 Z2640 116),(R (R Z7758 u28 28) u92 92),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4038,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z932,(R (R Z5669 u42 42) u106 106),Z932,Z932⟩,⟨(R u102 Z1960 102),Z6725,(R u102 Z1960 102),(R u102 Z1960 102)⟩,Z2920⟩,⟨⟨(R u102 Z292 102),Z4602,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u71 Z1161 71),Z5840,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2222,(R (R Z7043 u28 28) u92 92),Z2222,Z2222⟩,(R u126 Z3206 126)⟩,⟨⟨(R u78 Z467 78),Z5196,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R Z1365 u28 28),Z6136,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2450 u127 127),(R Z7614 u99 99),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3446⟩,⟨⟨(R u7 Z722 7),(R (R Z5433 u42 42) u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),Z6464,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 (R u84 Z2711 84) 116),Z7793,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4332 u42 42) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1008 84),(R (R Z5755 u42 42) u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1992 7),(R (R Z6840 u28 28) u92 92),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z321 71),Z4686,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1204 u20 20),Z5960,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2260,Z7185,Z2260,Z2260⟩,Z3318⟩,⟨⟨Z535,Z5253,Z535,Z535⟩,⟨(R u126 Z1541 126),Z6212,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u80 Z2499 80),Z7659,(R u80 Z2499 80),(R u80 Z2499 80)⟩,Z3527⟩,⟨⟨(R u80 Z790 80),(R (R Z5465 u42 42) u106 106),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨Z1787,Z6524,Z1787,Z1787⟩,Z2770,Z3786⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4482,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1072,(R (R Z5774 u42 42) u106 106),Z1072,Z1072⟩,⟨(R Z2052 u38 38),(R Z6865 u99 99),(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z340 7),Z4808,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1225 84),(R Z6004 u99 99),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2292 u106 106),(R (R Z7310 u28 28) u92 92),(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3352⟩,⟨⟨Z574,Z5295,Z574,Z574⟩,⟨Z1585,Z6280,Z1585,Z1585⟩,⟨(R u121 Z2551 121),(R (R Z7737 u28 28) u92 92),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3589⟩,⟨⟨(R u1 Z825 1),Z5500,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1855,(R (R Z6568 u28 28) u92 92),Z1855,Z1855⟩,(R u63 Z2830 63),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3884,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z899,Z5633,Z899,Z899⟩,⟨(R u102 Z1902 102),Z6656,(R u102 Z1902 102),(R u102 Z1902 102)⟩,Z2878⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4572 u42 42) u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1129,Z5814,Z1129,Z1129⟩,⟨(R u121 Z2123 121),(R (R (R Z6994 u28 28) u92 92) u99 99),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u116 Z3105 116)⟩,⟨⟨(R u65 Z422 65),Z4868,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1322,(R Z6076 u99 99),Z1322,Z1322⟩,⟨(R u63 Z2407 63),(R (R Z7527 u28 28) u92 92),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3417⟩,⟨⟨(R u78 Z683 78),(R (R Z5376 u42 42) u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1654 u92 92),Z6416,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u116 Z2695 116),(R (R Z7763 u28 28) u92 92),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4215 u42 42) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z942 u20 20),Z5680,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u102 Z1969 102),(R (R Z6754 u28 28) u92 92),(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z2924⟩,⟨⟨(R u7 Z304 7),Z4614,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),Z5847,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2238,(R (R Z7118 u28 28) u92 92),Z2238,Z2238⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u78 Z478 78),Z5209,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1388 u92 92),Z6160,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2454,Z7634,Z2454,Z2454⟩,Z3491⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5437,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R (R Z1734 u38 38) u42 42),Z6480,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2735,Z7808,Z2735,Z2735⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4358,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z5759 u42 42) u106 106),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u7 Z1997 7),(R (R Z6844 u28 28) u92 92),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2959 121)⟩,⟨⟨(R u71 Z326 71),Z4722,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1208 u20 20),Z5976,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R Z2264 u42 42),(R (R Z7238 u28 28) u92 92),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3322⟩,⟨⟨Z543,(R (R Z5270 u42 42) u106 106),Z543,Z543⟩,⟨(R u126 (R u78 Z1546 78) 126),Z6232,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u57 Z2509 57),(R (R (R Z7690 u28 28) u92 92) u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3545⟩,⟨⟨(R u80 (R u78 Z796 78) 80),(R (R Z5469 u42 42) u106 106),(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,⟨Z1791,(R (R Z6538 u28 28) u92 92),Z1791,Z1791⟩,(R u126 (R u102 Z2806 102) 126),Z3801⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4498,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1076,(R (R Z5779 u42 42) u106 106),Z1076,Z1076⟩,⟨(R u102 Z2058 102),(R (R Z6907 u28 28) u92 92),(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4829,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1235,Z6012,Z1235,Z1235⟩,⟨(R u46 Z2297 46),(R (R Z7356 u28 28) u92 92),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3359⟩,⟨⟨Z581,Z5305,Z581,Z581⟩,⟨(R (R Z1603 u93 93) u127 127),Z6356,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z7742 u28 28) u92 92),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3596⟩,⟨⟨(R u65 Z849 65),Z5591,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1859,Z6584,Z1859,Z1859⟩,(R u63 Z2836 63),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3990,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z904 84),Z5648,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1911,Z6674,Z1911,Z1911⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R (R Z4580 u42 42) u106 106),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u7 Z1139 7),Z5823,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2189,(R (R Z7000 u28 28) u92 92),Z2189,Z2189⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z436,Z4873,Z436,Z436⟩,⟨(R Z1338 u92 92),Z6092,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u63 Z2420 63),(R (R Z7588 u28 28) u92 92),(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3425⟩,⟨⟨(R u80 (R u78 Z690 78) 80),(R (R Z5380 u42 42) u106 106),(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,⟨(R u1 Z1668 1),Z6432,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7771,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4244,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z952 84),Z5693,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R u102 Z1975 102) u110 110),Z6775,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z311 7),Z4634,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u71 Z1175 71),Z5858,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2242,(R (R Z7132 u28 28) u92 92),Z2242,Z2242⟩,(R u126 Z3301 126)⟩,⟨⟨Z493,Z5235,Z493,Z493⟩,⟨(R Z1392 u92 92),Z6184,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u46 Z2465 46),(R (R (R Z7645 u28 28) u92 92) u99 99),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3503⟩,⟨⟨(R u71 Z745 71),Z5441,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u102 Z1744 102),(R (R Z6496 u28 28) u92 92),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7824 u99 99),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4429 u42 42) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1038 29),(R (R Z5764 u42 42) u106 106),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R u71 Z2018 71),(R Z6849 u99 99),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z330 71),Z4778,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1213 84),Z5986,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2275,(R (R Z7251 u28 28) u92 92),Z2275,Z2275⟩,Z3326⟩,⟨⟨Z548,(R (R Z5274 u42 42) u106 106),Z548,Z548⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6252,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u57 Z2522 57),(R (R Z7696 u28 28) u92 92),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3563⟩,⟨⟨(R u80 (R u78 Z800 78) 80),Z5474,(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨Z1822,(R (R Z6548 u28 28) u92 92),Z1822,Z1822⟩,(R u126 Z2813 126),Z3818⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4554 u42 42) u106 106),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1088,(R (R Z5784 u42 42) u106 106),Z1088,Z1088⟩,⟨(R u102 Z2068 102),Z6953,(R u102 Z2068 102),(R u102 Z2068 102)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z367 71),Z4842,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z6020,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2310,Z7388,Z2310,Z2310⟩,Z3376⟩,⟨⟨(R u80 Z590 80),Z5324,(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),Z6368,(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨(R u116 Z2589 116),(R (R (R Z7748 u28 28) u92 92) u99 99),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3616⟩,⟨⟨Z864,(R (R Z5608 u42 42) u106 106),Z864,Z864⟩,⟨(R u116 Z1863 116),(R Z6602 u99 99),(R u116 Z1863 116),(R u116 Z1863 116)⟩,Z2848,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4022,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z909,(R (R Z5665 u42 42) u106 106),Z909,Z909⟩,⟨(R u102 Z1953 102),Z6692,(R u102 Z1953 102),(R u102 Z1953 102)⟩,(R u116 Z2911 116)⟩,⟨⟨(R u102 (R u78 Z288 78) 102),(R (R Z4584 u42 42) u106 106),(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨(R u7 Z1146 7),Z5829,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2207,Z7015,Z2207,Z2207⟩,(R u126 Z3200 126)⟩,⟨⟨(R Z461 u14 14),Z4884,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1355,Z6124,Z1355,Z1355⟩,⟨Z2438,(R (R Z7592 u28 28) u92 92),Z2438,Z2438⟩,Z3433⟩,⟨⟨Z705,Z5391,Z705,Z705⟩,⟨(R u1 Z1678 1),Z6452,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z7779 u99 99),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4274 u42 42) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z999 84),Z5699,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1984 7),(R (R Z6819 u28 28) u92 92),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z317 7),Z4654,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1197,Z5866,Z1197,Z1197⟩,⟨Z2250,Z7164,Z2250,Z2250⟩,(R u126 Z3305 126)⟩,⟨⟨Z517,(R (R Z5248 u42 42) u106 106),Z517,Z517⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R Z6196 u28 28) u92 92),(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨(R u80 Z2489 80),(R (R Z7649 u28 28) u92 92),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3519⟩,⟨⟨(R u71 Z751 71),Z5447,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1762 u106 106),Z6512,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2761,Z7850,Z2761,Z2761⟩,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4442,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1053,(R (R Z5769 u42 42) u106 106),Z1053,Z1053⟩,⟨Z2030,Z6858,Z2030,Z2030⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z334,Z4800,Z334,Z334⟩,⟨(R u84 Z1221 84),Z5994,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2287,(R Z7258 u99 99),Z2287,Z2287⟩,Z3337⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z5287,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u29 Z1564 29),Z6264,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u121 Z2544 121),(R (R Z7733 u28 28) u92 92),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3570⟩,⟨⟨Z811,Z5484,Z811,Z811⟩,⟨Z1829,(R (R Z6556 u28 28) u92 92),Z1829,Z1829⟩,Z2825,Z3826⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z4562 u42 42) u106 106),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1105,Z5792,Z1105,Z1105⟩,⟨(R u102 Z2072 102),Z6973,(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u121 Z3059 121)⟩,⟨⟨Z387,(R (R Z4859 u42 42) u106 106),Z387,Z387⟩,⟨(R u121 Z1276 121),Z6048,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2344 u110 110),Z7508,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3384⟩,⟨⟨(R u29 Z618 29),Z5345,(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z6384,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2613,(R (R (R Z7753 u28 28) u92 92) u99 99),Z2613,Z2613⟩,Z3632⟩,⟨⟨Z882,(R (R Z5612 u42 42) u106 106),Z882,Z882⟩,⟨Z1885,Z6616,Z1885,Z1885⟩,Z2863,Z3864⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32847 ok32847)
