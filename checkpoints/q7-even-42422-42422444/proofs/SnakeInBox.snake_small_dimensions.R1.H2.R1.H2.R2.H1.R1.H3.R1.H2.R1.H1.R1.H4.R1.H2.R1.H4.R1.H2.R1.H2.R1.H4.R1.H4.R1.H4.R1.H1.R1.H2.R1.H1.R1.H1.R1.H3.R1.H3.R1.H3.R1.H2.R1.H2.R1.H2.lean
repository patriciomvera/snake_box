import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s12396 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 11806208975238779502624) (lf 3441023) (lf 954862084163272756)) (node (lf 3288473609) (lf 1531287650685304852) (lf 123154631229498) (lf 123152148201558)) (node (lf 2214846487) (lf 7584194667) (lf 810731502655930392) (lf 6124985642184786214924)) (node (lf 11879702695) (lf 3522869) (lf 1008892084881113116) (lf 1071939182069088278))) (node (node (lf 9463472261) (lf 113263053914246) (lf 83572212547608) (lf 954868679756480570)) (node (lf 46731190509573) (lf 50033349713947) (lf 116554273030155) (lf 7305577260705321746440)) (node (lf 106113677893777) (lf 7449927727) (lf 7822338305145354944536) (lf 7305586270103599759372)) (node (lf 8855301943827497320592) (lf 3391829) (lf 8855247897879028072492) (lf 891802893152731172))) (node (node (lf 1122313) (lf 44535388921869) (lf 85768752300043) (lf 105559156768832)) (node (lf 2214797335) (lf 15034212558) (lf 6845841419) (lf 6272640657369000624136)) (node (lf 95668720124038) (lf 1666395640378834994) (lf 83569997987864) (lf 7453160227091591118868)) (node (lf 532533) (lf 3440993) (lf 94565114232876) (lf 891817186803892286))) (node (node (lf 7527046286980976582794) (lf 13893198023) (lf 98965375336500) (lf 1080976068271849548)) (node (lf 85772310036618) (lf 1605796) (lf 702645111598841880) (lf 882780299124572168)) (node (lf 24741897609229) (lf 3244303) (lf 810733700605444124) (lf 8191075027137100775446)) (node (lf 4094009373) (lf 3473779) (lf 864790090541957172) (lf 4094009373)))) (node (node (node (lf 1335429) (lf 12953452704) (lf 702645113813434392) (lf 98962892308532)) (node (lf 9731940489) (lf 14295802005) (lf 105562445103168) (lf 1080987063388209242)) (node (lf 6375596059) (lf 7584194605) (lf 83568655548440) (lf 7231790286609372577804)) (node (lf 12819226795) (lf 3473723) (lf 1008892085283848220) (lf 7010528444612839030810))) (node (node (lf 11074117765) (lf 7047094343) (lf 83569729011723) (lf 112156226453562)) (node (lf 7822230220957885309074) (lf 1558295504352788506) (lf 9060434006) (lf 6124994647185017716744)) (node (lf 123708011454617) (lf 16040706222) (lf 918817893713018904) (lf 7010501415318493364236)) (node (lf 1482805) (lf 3539285) (lf 864785693569187884) (lf 7453340380972290916390))) (node (node (lf 1138699) (lf 12249124497688531337228) (lf 864785695783780396) (lf 1080969471202082880)) (node (lf 1677893641) (lf 1843297) (lf 123152148201483) (lf 747672311913824264)) (node (lf 11879620745) (lf 208914994790460) (lf 8855446045267516456984) (lf 7305631310497920057364)) (node (lf 34638576050203) (lf 3408231) (lf 8855446056262632734764) (lf 1071961172301643838))) (node (node (lf 1187975) (lf 16040714439) (lf 98965375467572) (lf 8855446073854818779212)) (node (lf 18143888236557) (lf 61029942616135) (lf 7527046284777389129752) (lf 891787498379329544)) (node (lf 792728653582860428) (lf 3440925) (lf 810733701947621404) (lf 747680008495218710)) (node (lf 532543) (lf 3187075) (lf 8855301945472603127860) (lf 532543)))) (node (node (node (lf 1204363) (lf 1613893) (lf 810731504870522904) (lf 98963160776756)) (node (lf 11879587985) (lf 1540282755446358038) (lf 105562445234240) (lf 855777395541000234)) (node (lf 1318945) (lf 16175177901) (lf 83569997725720) (lf 8191020978444014092300)) (node (lf 11216124835161333678096) (lf 3547567) (lf 810742494819418156) (lf 7305766425083811184672))) (node (node (lf 73735) (lf 5436383241) (lf 810733703893778460) (lf 123151745466426)) (node (lf 1237015) (lf 14832803997) (lf 123151745466379) (lf 675614716265152520)) (node (lf 11208532131) (lf 13577312605488510992464) (lf 954846689926742040) (lf 7010555458514021908492)) (node (lf 93091568025196665124454420) (lf 3490135) (lf 8855355984270085161004) (lf 8191246172719034187814))) (node (node (lf 614411) (lf 1062962225558880396) (lf 94567328825388) (lf 1080969471202115648)) (node (lf 10268893321) (lf 193520556703776) (lf 9329000550) (lf 7305703361494888349704)) (node (lf 11812520072) (lf 25636487230) (lf 774704903854850076) (lf 891794095449096212)) (node (lf 4094124085) (lf 3506539) (lf 864790088797077556) (lf 999906875724660804))) (node (node (lf 1695883) (lf 7583965261) (lf 105562444922938) (lf 1080980466318360660)) (node (lf 10478020865789331144716) (lf 13208364209916567371846) (lf 774702705636900888) (lf 999873890375827464)) (node (lf 1433647) (lf 3244321) (lf 864776896402423836) (lf 8191210135125922136086)) (node (lf 12886466734) (lf 3416479) (lf 8265060178308352278580) (lf 12886466734)))) (node (node (node (lf 1597587) (lf 954875284410613892) (lf 954846692946640920) (lf 8855446060660679245876)) (node (lf 46731190509587) (lf 1745049) (lf 112159515033676) (lf 5534689829625983565832)) (node (lf 53330676293657) (lf 62129856929895) (lf 8265006119719660945432) (lf 5903633720499123699724)) (node (lf 132504104607917) (lf 3440973) (lf 810742496698466348) (lf 8191102056431446442020))) (node (node (lf 1122439) (lf 1477224662940811272) (lf 954848891969896476) (lf 954868679890862144)) (node (lf 10201784454) (lf 6510338139) (lf 7114244107) (lf 7010483398720960593928)) (node (lf 1417381) (lf 132507124990128) (lf 1008889885857857560) (lf 6272568606372032331796)) (node (lf 516135) (lf 3539291) (lf 8855392013067104190508) (lf 7010555475006696325162))) (node (node (lf 1663115) (lf 6376005711) (lf 918833285130780683) (lf 1080969471202213952)) (node (lf 10805780617) (lf 7181492323) (lf 7526974227183351070744) (lf 8191210127429340741640)) (node (lf 95668988559498) (lf 3482023) (lf 810733698726395932) (lf 5903651740395191353366)) (node (lf 4362575917) (lf 3482023) (lf 98963160514612) (lf 999907975907491910))) (node (node (lf 927837190414745734) (lf 5839167571) (lf 5771837451) (lf 1080980466318491732)) (node (lf 990879889489084556) (lf 13355938164705535475754) (lf 7822230218754297856024) (lf 5534689831825006821388)) (node (lf 4228243499) (lf 3457325) (lf 954848888949997596) (lf 8191246163922941165590)) (node (lf 4362592305) (lf 3539325) (lf 954862082821095476) (lf 4362592305))))) (node (node (node (node (lf 1106053) (lf 106115691323553) (lf 3473791) (lf 8855392017465150701620)) (node (lf 5435957257) (lf 12544308434414017740820) (lf 6845579275) (lf 1080987063388209238)) (node (lf 4228128799) (lf 7315742797) (lf 810731502924365848) (lf 6272559594774731063308)) (node (lf 12819243183) (lf 3309881) (lf 85768752775196) (lf 6125039693076896153626))) (node (node (lf 10000343173) (lf 5436399685) (lf 83568923705355) (lf 105558888153146)) (node (lf 46732801187861) (lf 1558297154224275530) (lf 116557293076564) (lf 666607517010395144)) (node (lf 123705863938193) (lf 16108085454) (lf 918817892639277080) (lf 7453160222693544607756)) (node (lf 434227) (lf 3424597) (lf 864785690750566444) (lf 1071946878650286116))) (node (node (lf 9739988966106397196292) (lf 42336231399437) (lf 85771235967004) (lf 1008911876090413120)) (node (lf 1677910025) (lf 1835231) (lf 9329000538) (lf 7010510420318724866056)) (node (lf 11879637157) (lf 958549) (lf 1080947480969560088) (lf 675621313334919188)) (node (lf 434201) (lf 3490145) (lf 1080958476085805100) (lf 8781541996272953114686))) (node (node (lf 7527046286980775231620) (lf 14966972619) (lf 98962086723595) (lf 1008918473160212556)) (node (lf 10403070090) (lf 15839297700) (lf 8855139800492854706200) (lf 8191237149027105013768)) (node (lf 26941055082509) (lf 3293455) (lf 810733700873879580) (lf 8191093041535610290198)) (node (lf 1564735) (lf 3506547) (lf 8265006135112823734324) (lf 1564735)))) (node (node (node (lf 1597573) (lf 5033746499) (lf 702645106632753163) (lf 98963160743988)) (node (lf 11879456909) (lf 120960574849172) (lf 105562445135936) (lf 131948912361562)) (node (lf 4228112407) (lf 7315497005) (lf 83568923983896) (lf 7305577262904345001996)) (node (lf 12819226791) (lf 3506491) (lf 1008892085552283676) (lf 8191210137324945391642))) (node (node (lf 13221601413) (lf 5436399625) (lf 1080947482513244184) (lf 1008918473160097850)) (node (lf 7822230218758660702340) (lf 15101305037) (lf 6040502283) (lf 7010438362724686807048)) (node (lf 1008894837687255184) (lf 1974385) (lf 918817893981454360) (lf 7305649320498383061004)) (node (lf 4094074917) (lf 3359063) (lf 8855301941074556616748) (lf 8191210143922015158310))) (node (node (lf 106507) (lf 130305886822541) (lf 918828887084204043) (lf 1008911876090445888)) (node (lf 2214797321) (lf 53332689952801) (lf 123152416636939) (lf 8781397851398063046664)) (node (lf 96768164659336) (lf 1941725) (lf 6641602571436743295004) (lf 7305658332095684329492)) (node (lf 11584834534455804051498) (lf 3457383) (lf 94565114363948) (lf 891820483728162884))) (node (node (lf 1433745) (lf 16040845519) (lf 98963160465419) (lf 1080976068272013388)) (node (lf 15944730714125) (lf 61029942616103) (lf 7822194189957278826520) (lf 8191246156226359771144)) (node (lf 1062946280693907620) (lf 3490077) (lf 8855247889082935050268) (lf 7010528442413815775254)) (node (lf 516155) (lf 3219847) (lf 7822338320538517733428) (lf 516155)))) (node (node (node (lf 1335435) (lf 5704884293) (lf 83571943882776) (lf 1080962874132348980)) (node (lf 10403094675) (lf 1540278906820018198) (lf 105562445267008) (lf 130849736343632)) (node (lf 35736342732825) (lf 1941709) (lf 7822284261949826400280) (lf 666609717644263436)) (node (lf 11216124835161333661712) (lf 3408201) (lf 7084360466799689891884) (lf 891800692518862880))) (node (node (lf 188423) (lf 7046995977) (lf 810733698323546123) (lf 6845808698)) (node (lf 47830433718291) (lf 14832738461) (lf 123154631229526) (lf 8191029983444245594120)) (node (lf 11476983971) (lf 13577312605488510992432) (lf 954846690732048408) (lf 5682272796012252938260)) (node (lf 1482916) (lf 3391835) (lf 954857684774584364) (lf 891803992664358950))) (node (node (lf 1155211) (lf 1062970472097464460) (lf 94567328858156) (lf 1008911876493148224)) (node (lf 88520954912905) (lf 15101321377) (lf 131950724382822) (lf 7305766411889671651336)) (node (lf 11812503688) (lf 25636356158) (lf 8264916049926136627228) (lf 891794097059708948)) (node (lf 4094124077) (lf 3375473) (lf 954862082686664756) (lf 107759119499332))) (node (node (lf 1433735) (lf 62128917192781) (lf 112159514787898) (lf 116555078385748)) (node (lf 88521223397525) (lf 13208364209916567142438) (lf 810731499703140376) (lf 74773770665992)) (node (lf 3288719403) (lf 3293473) (lf 8265006121918684200988) (lf 855766399552307222)) (node (lf 12886466734) (lf 3441021) (lf 918833286875807796) (lf 12886466734)))) (node (node (node (lf 1597603) (lf 6912925767) (lf 954846689523597323) (lf 98963160875060)) (node (lf 29139004497941) (lf 1843353) (lf 1080976068271767563) (lf 5903624711100845686792)) (node (lf 87045020344130017658339344) (lf 7584211051) (lf 864774698184474648) (lf 6124994649384040972300)) (node (lf 12953460881) (lf 3457357) (lf 810742496966901804) (lf 7010528450110397169700))) (node (node (lf 1237127) (lf 113263322349706) (lf 85771235803164) (lf 954868680964603968)) (node (lf 10134634630) (lf 6510338135) (lf 9329000534) (lf 7305631303900850290696)) (node (lf 1482917) (lf 16175186096) (lf 83569729519640) (lf 6493929535256949604372)) (node (lf 516119) (lf 3318163) (lf 94564040491052) (lf 8781505956480817807402))) (node (node (lf 42334217805837) (lf 7449731147) (lf 954862086109429812) (lf 1080969471202246720)) (node (lf 720660063086346376) (lf 15906414757) (lf 7822122132363240767512) (lf 855758702970912776)) (node (lf 1417261) (lf 3227913) (lf 7084360458003596869660) (lf 7010456384819777716246)) (node (lf 4362575901) (lf 3506545) (lf 7527136372163099492404) (lf 1071965570348154950))) (node (node (lf 2214731789) (lf 6107603027) (lf 9328836666) (lf 1080980466318524500)) (node (lf 990878240020267148) (lf 13355938164705535279146) (lf 810731501582188568) (lf 5682263784414951669772)) (node (lf 7449468967) (lf 3506479) (lf 8265096193911231774748) (lf 891795196571336726)) (node (lf 4362592289) (lf 3359103) (lf 954862083089530932) (lf 4362592289))))) (node (node (node (node (lf 1138821) (lf 12953567408) (lf 3506559) (lf 98962087002164)) (node (lf 3288604689) (lf 1531287650685190164) (lf 9328967738) (lf 131948912361558)) (node (lf 2080595991) (lf 7315742765) (lf 8855247886883911794712) (lf 6493920523659648335884)) (node (lf 16040468655) (lf 3359035) (lf 1080949679992782876) (lf 6272640667264605274138))) (node (node (lf 11074084997) (lf 7047012421) (lf 1008889888475185176) (lf 1008911876090232890)) (node (lf 117110136348821) (lf 1558297154224275482) (lf 116555078336523) (lf 666607518621007880)) (node (lf 123708011454621) (lf 16108085422) (lf 918817892907712536) (lf 675616915288408076)) (node (lf 3959857203) (lf 3473749) (lf 1008900880973905964) (lf 7010528451209908797478))) (node (node (lf 10268778629) (lf 12249124497688531386380) (lf 810742500255236140) (lf 105559962075200)) (node (lf 18143619751945) (lf 15034212558) (lf 131948912263175) (lf 7305658325498614562824)) (node (lf 11208532105) (lf 958517) (lf 1008889886260592664) (lf 675621314945531924)) (node (lf 532505) (lf 3514795) (lf 94564845830188) (lf 104460584615998))) (node (node (lf 81605370723245044590002182) (lf 16040714443) (lf 98965375369268) (lf 1080976068271882316)) (node (lf 1286173) (lf 61029942616163) (lf 6641602569237720039448) (lf 882780300735184904)) (node (lf 90673421238057828838834188) (lf 3195163) (lf 8264952078723155656732) (lf 7305658333195195957270)) (node (lf 4362592315) (lf 3252619) (lf 864790091347263540) (lf 4362592315)))) (node (node (node (lf 1204359) (lf 13356277955) (lf 774702701744422923) (lf 1080962874132316212)) (node (lf 10805715081) (lf 52232641372183) (lf 105562176798784) (lf 1080987063388258400)) (node (lf 6375596055) (lf 1974509) (lf 1008889885857628184) (lf 7453151215494289850380)) (node (lf 1450033) (lf 3522875) (lf 8855446047466539712540) (lf 891797395594592282))) (node (node (lf 11074183301) (lf 7047012361) (lf 774704900767711243) (lf 1008922871206674490)) (node (lf 7822230220957683957892) (lf 15101304989) (lf 9328869462) (lf 7305586267904576503816)) (node (lf 2617548835) (lf 62129856946225) (lf 8855355973274968883224) (lf 7305658327697637818380)) (node (lf 4094074901) (lf 3408215) (lf 918828888023990316) (lf 855775195645329446))) (node (node (lf 221195) (lf 1062970472097464516) (lf 954857688331354156) (lf 105559962107968)) (node (lf 10268893333) (lf 193520556818512) (lf 1080987064931844192) (lf 7010528434717234380808)) (node (lf 11812520100) (lf 1933532) (lf 7822194192156302082076) (lf 7305793440084505690132)) (node (lf 11584825526706189451290) (lf 3359083) (lf 1080958476085936172) (lf 8191246189211708604484))) (node (node (lf 1695889) (lf 6510223439) (lf 98965375500340) (lf 116554273046612)) (node (lf 18143888187405) (lf 57731273252903) (lf 774702704563159064) (lf 891787499989942280)) (node (lf 1062944631225090188) (lf 3522845) (lf 864776894657544220) (lf 7305766419586253045782)) (node (lf 12886466734) (lf 3375485) (lf 918833285802065972) (lf 12886466734)))) (node (node (node (lf 1597579) (lf 14295867589) (lf 83572212318232) (lf 1008905279423381556)) (node (lf 10403111059) (lf 1540282755446259734) (lf 112155958018059) (lf 5460866824533992112136)) (node (lf 53328528777241) (lf 1941677) (lf 864774697110732824) (lf 8781316788803793485836)) (node (lf 12953460909) (lf 3457353) (lf 7527082324569524437036) (lf 891800694129475616))) (node (node (lf 319495) (lf 7047094281) (lf 85771235573788) (lf 123152148201530)) (node (lf 5838675991) (lf 1826911) (lf 9060532310) (lf 675614717875765256)) (node (lf 1351717) (lf 13577312605488510795824) (lf 8855392002071987912728) (lf 5903633724897170210836)) (node (lf 1482900) (lf 3440987) (lf 8265096202707324796972) (lf 91266445082662))) (node (node (lf 1269899) (lf 1695823) (lf 1080958476085461003) (lf 1008911876761583680)) (node (lf 10805780629) (lf 15101304993) (lf 6346382606463792283672) (lf 7453340364479616499720)) (node (lf 58827831877675) (lf 3293443) (lf 774704904660156444) (lf 81370840432660)) (node (lf 4094124061) (lf 3408241) (lf 98961818337332) (lf 999907975236288582))) (node (node (lf 1695879) (lf 7584096337) (lf 116553870163979) (lf 1080980466318393428)) (node (lf 88521223348365) (lf 7584161895) (lf 7084360455804573614104) (lf 999873891047030792)) (node (lf 3288719399) (lf 3227943) (lf 8265060165114212745244) (lf 882787995705966614)) (node (lf 1564846) (lf 3473789) (lf 918833287144243252) (lf 1564846)))) (node (node (node (lf 7158066364012550996100) (lf 13356253318) (lf 83571944112152) (lf 1080962874132447284)) (node (lf 46731190542357) (lf 15034122392) (lf 116554004594699) (lf 7010429355525432049672)) (node (lf 87046201075363972919787536) (lf 7584211047) (lf 864774698452910104) (lf 6272568601973985820684)) (node (lf 16174817457) (lf 3490125) (lf 8264952087519248678956) (lf 7010555471708161441828))) (node (node (lf 1368199) (lf 1679437) (lf 85767946993675) (lf 954868681233039424)) (node (lf 1253401) (lf 6376087639) (lf 123151745499147) (lf 720650712538939400)) (node (lf 1351813) (lf 16175169712) (lf 1008889885857890328) (lf 7010438369321756573716)) (node (lf 319511) (lf 3375457) (lf 1008900880974135340) (lf 7305766433879904206896))) (node (node (lf 6346382602072256233604) (lf 6375989319) (lf 954862082686615563) (lf 8855392030659290234956)) (node (lf 50031738724379) (lf 1933508) (lf 702645110525100056) (lf 8781505937789120135176)) (node (lf 26941055131685) (lf 3162383) (lf 7527082315773431414812) (lf 8191048005539336503318)) (node (lf 4094074925) (lf 3359091) (lf 7822284277342989189172) (lf 122052770775120))) (node (node (lf 5435957261) (lf 6107619411) (lf 6040272907) (lf 123151745499222)) (node (lf 990879889489035404) (lf 13355929156955920744490) (lf 810731501850624024) (lf 5903624713299868942348)) (node (lf 91277957943850287122169894) (lf 3178801) (lf 954848889755303964) (lf 999881586957221910)) (node (lf 35738356162593) (lf 3383707) (lf 8265096207105371308084) (lf 35738356162593))))) (node (node (node (node (lf 1204357) (lf 12953567392) (lf 9328607239) (lf 1008905279020646452)) (node (lf 5436088337) (lf 14832804037) (lf 7114014731) (lf 123152148201562)) (node (lf 4228112411) (lf 7584194637) (lf 864774695634288664) (lf 7010429357724455305228)) (node (lf 11745452199) (lf 3391803) (lf 1008892084881145884) (lf 8191102050933888303130))) (node (node (lf 13221568645) (lf 4765294601) (lf 83571944243224) (lf 105559961894970)) (node (lf 7822122132367603810436) (lf 1558297154224209946) (lf 116555346771979) (lf 5903633718300100444168)) (node (lf 106113677861009) (lf 131957436039342) (lf 8265060162915189489688) (lf 6125012663782550487052)) (node (lf 483379) (lf 3490133) (lf 7822284272944942678060) (lf 7305766428382346068006))) (node (node (lf 684626317392527492) (lf 12249124496039062568972) (lf 94567328596012) (lf 105560230510656)) (node (lf 2214797333) (lf 1827022) (lf 123154362843232) (lf 7453232278088559411208)) (node (lf 11879637129) (lf 892989) (lf 1008889886529028120) (lf 6125012668180596998164)) (node (lf 171528109326360) (lf 3539297) (lf 1008900881376870444) (lf 999903577860980798))) (node (node (lf 1187979) (lf 14966972615) (lf 98965107032116) (lf 1008918473562914892)) (node (lf 18143888236565) (lf 57731273482279) (lf 7084324427007554584600) (lf 7453376393276635529224)) (node (lf 130304007577741) (lf 3391773) (lf 810733701679185948) (lf 7453232285785140805654)) (node (lf 4362592315) (lf 3449251) (lf 864790091615698996) (lf 4362592315)))) (node (node (node (lf 1597575) (lf 13624729795) (lf 774702708119928856) (lf 98962892341300)) (node (lf 11879456905) (lf 1540282755446358086) (lf 105559961894923) (lf 131948912394342)) (node (lf 6375858207) (lf 16175177933) (lf 83569729290264) (lf 666609716033650700)) (node (lf 62126769446957) (lf 3522881) (lf 1080949679992913948) (lf 7305703374689027883040))) (node (node (lf 13221666949) (lf 7047094341) (lf 774704907143184412) (lf 1080980466318344250)) (node (lf 7822230220957885309060) (lf 14832804045) (lf 123154362794070) (lf 7453160220494521352200)) (node (lf 2886000675) (lf 62129454063665) (lf 954846689658306584) (lf 7010528436916257636364)) (node (lf 3557072917) (lf 3424599) (lf 918828889097732140) (lf 8781505954281794551846))) (node (node (lf 352267) (lf 990904631520952460) (lf 94563771711499) (lf 105560230543424)) (node (lf 10805780631) (lf 193520556818464) (lf 7114375179) (lf 7305676339897124077576)) (node (lf 11141415048) (lf 25636487262) (lf 774704903586414620) (lf 882786896194338836)) (node (lf 4362575931) (lf 3457387) (lf 1080958476085968940) (lf 891820485338775620))) (node (node (lf 1433739) (lf 6510223437) (lf 1080962874132037643) (lf 116555078352980)) (node (lf 10478020867438799962124) (lf 61029808136231) (lf 774702704831594520) (lf 8781541966586139164680)) (node (lf 1062946280693858444) (lf 3178785) (lf 1008892084880883740) (lf 7453340372176197894166)) (node (lf 1573055) (lf 3391869) (lf 918833286070501428) (lf 1573055)))) (node (node (node (lf 1335443) (lf 14295801989) (lf 918817891967762443) (lf 1008905279691817012)) (node (lf 1220629) (lf 1843413) (lf 112157300195339) (lf 7305541231908302716936)) (node (lf 53330676293661) (lf 15906480301) (lf 864774697379168280) (lf 5682272791614206427148)) (node (lf 16174686381) (lf 3375437) (lf 7822230229749414133804) (lf 87967910199328))) (node (node (lf 581639) (lf 1477237857751449668) (lf 918820090991050763) (lf 123152416636986)) (node (lf 83573018345606) (lf 53332690034775) (lf 6845808651) (lf 7305604282303086018568)) (node (lf 1351843) (lf 16175186156) (lf 83568924213272) (lf 6124994653782087483412)) (node (lf 516147) (lf 3490139) (lf 954857685848326188) (lf 999890383721447462))) (node (node (lf 1400971) (lf 5436465227) (lf 98965375107124) (lf 8855446067257749012544)) (node (lf 10268876937) (lf 123709958095008) (lf 6641530511643681980440) (lf 855758701360300040)) (node (lf 783720904639398026) (lf 3318163) (lf 8855211860285916020764) (lf 1071938082557460500)) (node (lf 4362575925) (lf 3457393) (lf 1008905279020417076) (lf 108858631127110))) (node (node (lf 1695919) (lf 6510223377) (lf 116557561364538) (lf 1008922871877861460)) (node (lf 720662262378037388) (lf 61030076604459) (lf 7527082313574408159256) (lf 1071931485487693832)) (node (lf 4228259887) (lf 3309863) (lf 8855355975473992138780) (lf 8191237156723686408214)) (node (lf 1581121) (lf 3506557) (lf 8855355988668131672116) (lf 1581121)))) (node (node (node (lf 1409359877) (lf 13826056326) (lf 83568655269899) (lf 1080962874132480052)) (node (lf 46732801155093) (lf 52232909840411) (lf 116557561380948) (lf 7231790284410349322248)) (node (lf 106113677893785) (lf 7449960551) (lf 8855301930079440338968) (lf 7231799293808627335180)) (node (lf 16174686353) (lf 3375445) (lf 810742498040643628) (lf 891802891542118436))) (node (node (lf 1630343) (lf 44535388921925) (lf 85770967498780) (lf 8855392024062220468288)) (node (lf 1677910037) (lf 6376054815) (lf 123154631229530) (lf 720650714149552136)) (node (lf 10847144907794593103878) (lf 958563) (lf 83569729552408) (lf 7305586274501646270484)) (node (lf 4228177943) (lf 3408225) (lf 94564845797420) (lf 891817185193279550))) (node (node (lf 7527046280383705464964) (lf 7449731143) (lf 98961818288139) (lf 112156226535500)) (node (lf 85231410240267290920763402) (lf 1933476) (lf 702645110793535512) (lf 7305793433487435923464)) (node (lf 26941055131661) (lf 3211535) (lf 7822230220953321111580) (lf 7010483406417541988374)) (node (lf 4094074909) (lf 3391859) (lf 864790090273521716) (lf 130849266532432))) (node (node (lf 2214731785) (lf 1531287650685304900) (lf 9328869434) (lf 131948912263254)) (node (lf 2214846491) (lf 1941613) (lf 8264952076524132401176) (lf 6051198665889813790732)) (node (lf 11879702699) (lf 3309873) (lf 8855392004271011168284) (lf 82470352060438)) (node (lf 4362477601) (lf 3408255) (lf 954862083894837300) (lf 4362477601))))))
set_option maxRecDepth 524288 in
private def p12396 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x90a38fc2710661090e25682b90965090625f87aa847f0904392823f0e3d090612082430ee91eae401842900e201bc0fa82c50f55200e037801302811eae0f587718ee206f43d54761816a1d8406586b28f0f03743aec75d037a1e1a25fc2bb057a12fa3d4c26f05991e761db82ce8e4f1f841a847178e2e06f4393434186820e9c13f4499861612623acc13902d11c6607480e701d61c62398c05300aa1ea2076c0ed0eb105760b0815d0e611ca6394815f0f391ea6156812501f11266182849881d31ccc37c80e90e691e0e05a809d0ecf0a443f8828087030e041d4474780a601543c1874701da1c9a1e6c37b06b20cc21c4c3cd07110e160e9838489931114182846c898307d410344b782920822252c13b029d123e08f82068907070422b43f987f20fca220c76704fd10a600880ba87eb0c1418f83f187220ffc1a84385860a05541c242d385a60b121e3c269043d00b601680aa876f0f0c1f0436b84ce087a0b3c1670116017a1b3c1e310150bf615687a8854f09e414040af84f202ba08ac2bb07ca0b3c086c3c3080902be1f2828107461002054c1950411001e0578007015103be153844107e2043407783d0821b0edc08680ef86d6012c1538441009a03bc07883c307620e9c17e84c9022a10a414c836709490bf61538441052e0a6c252809d0851043617e84a5068604341db83e0821b0bf42528405068e0a9c220804d00960434264829b085212dc04e827901e21fd4140410d868e0a9c220804d00960f1c08680ef1012123a1e3c36906da0e8c1d783c706cf12dc19fc2bb04f2098440882cc85fb0a9c220804d00960bf41a382970532132425b84290576045440180ef06ce0efa17ec3b707c20144027833f05f90ede1fa82a7898201340288483091e205c26482b9054e0edc1d98405077e0b3c404c111096e20241f248178982120c247804d00a2049414b84b7094a0af408583b7080a20241a94483809a014440b84c9052e12dc25282bd02160edc202835303ce120a40bc04d00a20ae415383b507660e8c1d783bf059e0b3408c84290532129425b827b04c22046111828e8f530c541a6478b86861d9c142476f861a0cf23b3c3a707c10bee180831b05f51d6e0928206899f0e8415d83bf05990a9e15c82a687fb0134028810b04f60ed41fcc3a305010bf617e84ce87ef067410443f588820fc60ea848286ff0eec1bf43ef861a0d321aac0a301e107360d281cc821f0144025827304890436026804b03b6045c07740f381e61d9c0de87a8821709ec154410987960d52082c10b020a0422085c10b0eb604343c5410b8216041c087875c82130424083877082f30ab407e40f38ece1dba070c09301e6038206fc04f02f2037a08dc2b302350f9e157834c870b072c1c2837e86930e3c1a4404387620d0200fc0ff01ce007c0214025804a20421f1c3fb069d0f761f083d987860b321e7c025008d0dde01a8376878b008c02341fd82ee07f209fc035027d06c61a281b085070d0c141428586860a12140c343050109fe1a1827e875f0f9c1d7439187e20f721b3c3f106cd0e3e1c8838e871b0e441c6438187220e021b6c39106d90f0e1e283c2876f0f141db43b1878a0ec21d3c3c5074d0e761e2839c86d70f141b543cd87b20f3a1e5c3d907950e6e1ec839a872b0f641ca417d87fa05f21ddc3fd07990e0e1dd838286930fe41a443e187ee0d221eec3ef06910dee1fa834886830f8c1a0435587c20d020bec3dd068101fe1bd817c80030d54000404380fe00c4021415780ae055a031c05300c5017e029805e828300f40a040bb807602ea02ec05300b901860298060816f00ec05b40e180aa038210ec03f0439087e01f821e902b009c3f5481380420224023411b86260d32021c11b00850de61ec8378844300fc1104767837206ec3b342a185421f9a408c08d008d02e601d80b8901f01dc0fa43e983d206421bec05702fe01e2048c09102550d760ce833c80cb01941ae83e906fa07fc0c8437786ee04fa1efc3f107be0d020fec1fd03210dbe032836f02390d7e0c181f48393061419440df839201941af80de86b7061419b415980ae056208dc35b0235203613e82b705490e1e0eb81cf0bb1061e1f8838682b304cc0c3815890170444103480983c6081a1d9c3f107650d8e1b1806487db0ec41e2840487430fc41d043e585760d4a1bfc3ed06910dd6044837e86e30f941ba435b86e20f941ad438587fa0e123f3c34106921f9c1ee480786a60fee1a487e707f50fce1f9834887d70494104416b827205aa1bfc053004201721b0c36100c9034e01180d286af0d5c1bf4189831207d21b2c18b03e9011e01c804686bf0d941f5835e900b060c10181f087af046c032836f87ae0dba1bbc37700ca0d5c1b140e380aa025407143d787d20d721acc35907ad06ce09d81b290070454167480185fe0d323ffc21b051d1ff603b82c48ff70b3c1a1827907820e8c14047f9859a1fde1d083f1077d1fd61b483a387ce0e8a3f9c28f0fe30e7c1d5c3fd07551fbe05a82908fdb0fec1fe83d284c30d0c13c827e8477001c00c821882af06240ab420f80b20984107823a81a700e404680d3008d0076038807500391fae046803901b2011a3f4c2b306991f9e1fe83ec8fcb0c5c3f1c2ab06991f861fe83fa83cb069c0f281cf03950a8e15b827d0545) (ReplayFast.packedGroup 6 0x5743dc872f02c61e6a240c1dd03a21692133c267044111fe3ec82430fb911ee35a828d0dd911de13782d088e713f415e84fa8887110c29e82bd0a7111be0f5862088d7079c0ea443f857210fa233c1c109f1116e156834c88b3083410e445582a20f3c0a64453857a114613e87ee848f0c6412342a584fa0a921ddc19d07750fb61f68290889b1e640de876288330ebc14842a5816a1064152444b8e4e0f4a223c1c30a6d110e15c82bb0a6d106620c82908883133c130443f842609bc3fc827e87b70aec1bf43c387860f6a21dc21307d1089618d822488730704327443583c6123a218c21304c10b8e08f83f68433002400d8218827b04f4171442f83ba0fd2212c27907d110760e081c30a310c0e20e8303060a0c042d8441d883a19ac18585ce883b0c1c18485ae88330ebc1da441583d20f92209c13705bd0d6e1868336869f0c7c1a7427b84f60fa2132c35b04c9104615d834e82fb068c0be435b86b60cf20e4c1c906790cfe1e183b1074e0cfa207c13505bd0fa61a1844080c700a403143d183ae07742d343bb83c608121cec2bb0f39099613283288737028c1fe4399857a201a0b7c19502dd0e5e09c82e286ff0c741a7437b81b204aa1bcc31b063e18721a4c2bd0ee10bee1a48200848f086c17841d5863a0d42083c1070ba207542ad424583a2077c0eb856c820f076c0e7855881bf041c06f416982ee0fa20aec15d0e5103161168168803f031400f41fd810a07f20e6c1e906a505960e8804d009e0732087c397021e0c341a2837f048a0c5417f845506f60144025804f06f20e6c0b28247026a0844170424583ba0c541868454821f0e5c17d839905f60dfc17f810f048a132a1ccc39b05fe121c1a281d106f5091617d837f05fe0a5c2538051009609c4109824507320e8c13084b885f70dfc17f80510096013c17d83d1073a09c4122437f868a0bfc028804f062a0c3418984970936112c0ee837f05f50e5e1cb831308b10e5e028804b05fe0c342378271048a0e5c1dd846b061a11bc028804f05f50c9611583d6826304c40a04323864601dc192440980560172013c027008d0abe157828a84ff09ec13f44078436131a1dbc3b705a10f5e1eb823104661f5a1ebc7cb046a1f3a0b4c22902d10dde1d0828283cb05540f24249863a08960f48350825f04bc1bb400f801e000c189821882d3089437040db8222036a03ac16900ea09221c1c30d05b90b0613c87fe856702fc356429f807e0a7c11582310e990a7e01f80390d42088c34f4203807600e41014249807e00e412187d9046a1baa121c22b04521bd211fc09f050905a603a8168840706d410180c70417030434c4203807606d401c81c78d4e02fc34d41b581960324061873480eb01d41624169807205a401d877d01861bc20b4c16900ea0b14039803d0076071c0da81f30ee2080c10d820a840707a424641b580ea0b140e382990406082c10d84c709460b341df82070742047c06a82a7087e06d40518466841701d4162803d095e12d416683bd0fc20d3c17782e90f6d080e0f182030436057c257420382be131a0e3c03f007a00ec3bc81bd0f6105a603a8425058a05a40f1815e82d300f401d877103d6104a0afc353014f0f6420240a5814a029a09fc42704361072021c0430ffd04b613c87ff059a03ee1d583bc81ef034405b40ed825a05ec09f401d803a0882075c06d00d60ca2074c10303f60f5a053c4090832028c20840a5814a10c404f8438814b027404d845a81430ab416b409983c20c2c02d837b07360922024c00100a6015c024819502d1012609c8001814a200c1218001085201bc161847b03ea12fc0dd87708003029423d80a504861204214807100ce014c00a800500aa0004024811f0142026423b82b10582088402380fb0ef21acc14482270eed028615b847e813309e4029805505220eb41d083b3050209fc23f809704220a8c07d823f056611ca024c05300aa03dc07c8097056211dc23f8279054e0adc1cf83ab052100060528243090210a40388067000a000414c847f058210540958047056e1d82000c0a5048610d44018447085201c4037801508ee029c110800101aa1302000c0bd00a6015c07480010e6e1be439c81b902be1cf4101873a8003120420381f700e20164029804900ae015405080a301320004075847f05820adc3ae40018e3a1c6c3908723025e082c0008383038d03a602980550e3203b2053c477086a019c0298011000a015420a812b014e0274074424388520164008800500aa1cc421a847b052e0a6c23b80a7082a09e404e80b50f061ccc3a0829f08fd029621480a50e62090c228842f00b200440028055052e0a6c053844d081e09e404e80b50f061ccc3a0829f08a5090e4018731085201bc02b843b088605540fa81eb048510ee401842900e201bc02a843b01ba07d4163875d0932055415e84ba8933015c02a878503721e2221dc1eb08760554261443b900610a4037805703ea090a210c09d054d090e3d281bd0ed5090616c87e6814b0904121843b014a1144259849f03a61264210827b0959126617f87e9093110861a1805300aa1e741f08111074e03dc04b8280814b014c02a82b101f203ec08f80a50842070c230443b848210ec1218241100610a40388055095a0b043c340ed80aa014c38b8747037a03b439942438482)) (q (ReplayFast.packedGroup 6 0x5c2002c50302ae17d430582ab068604bc30f8279000a15a404e8281074605ac0b8c59f062e0d320b5c1e106120fca002c0490b3e04bc30f82ab05ae04942f3818f061204441a185d903ce00120abc12f04e2187a097c12f0536140a097c12f0bea182c05a82970c36180410d8279086204ce3f88292825f0aac187834c823b04dc1704103861a0d6c13581c882030c540ca816a81ff112c198409b893e0862037c06f013602740518500813714cc04d85fe81ef0be41c481ca81db09cc19840958622066419e408f860e10ea043c2710799020e041809d013e15aa041c57f0136180a03cc0590af2026c2fd4059813a027c2b1403780b2098c03c4033806600dc39f408181021d0c06486b0810302fc06186a280cb086c179404f83a6175a01ac1e903d6141a000c70f0002083434a40018106013c38281470e021c4c000817b00690006389804f0e0a000401ac71504b6019438740018e26000402787050102023c12a81470e0200d40a486ff03da1bf417580ed06e2021c04a8360810f1c4c38082eb01dd02060278705028e1c0438981ed0dfa05c40c2818302fe1c54383870305d6040c07f812e809f1c3c38981ed0dfa013c38081ff01ee1be408080c100ca1c4c197808103da1bf4043811d06e60d5c0b981fd03261c0c383815b0266055a043c1ed0dfa0b2c043871081ef073c07b404f839e013c07b86f8809f1c4c027806584521c2a027c1ed0dfa04040ba80350e260cbc040804f00ca095c0e3404f809e1c0c0df81890e0d07c60c08140839f07c403b8019039e088438541cf839e1c3a0f8c1f103ea1c1a0f8c1f1002e0502041c0830e1d096e1348185011e0004389420d846a1c4a043c71304ce083412d40838106021c12f40858016011a040c0850102097e37e81ed0d29096e384822f0e1d07c60dc870083db1c4c3878815045e1c2207fc25f04b6071c385408f8072023c03c4095820203fc37c86fb01a20252097c04f025d073e1148712838f083c38641b580e2074c0ec85d0832307a41bd416d83d618920aec13102a503ce079815d0a9a027c2a5415d813602742cb40f389d6135405184e480e3075c0ee81d10b4501be270857d013e159a033c27d051d015e0da8191038d007611582230dc90056378822d0fa9004e108849a802309cc1684005839e0bea000c001002a004400280130039012618b87e8800301bc02480130282000402084a48093012402b847100de07c40388013085207ac0a082c709120d24245405780de01240f880710026070422b81e70852050416384610692119202ac22d07ad014e17686ee8003014c0f68055000201c4037832901e605742514053862a014c02b80668003014c02b8001062a019e09c816c80030524037806700020a1c0d0405580aa12b40f6405580aa12bc15080f309210a8602a807100de0ca40798339054103ce03780710652004c0a080f3094d0a8603780710652134c268831b03d21b720aec48509a203ce17682f680ab112424181cf0852016402b805503ce11140ad81a7036605740a281c101e611b4264815508ca11a43c4869105b20a820aec05300ae0572222c449036612b40e08444890711240d98482889312bc23884af095a124c2248155092601c4037805703d612a424844af80a6015c3ac8000895b014c02b875883db01bc00081ec89530ca418f87ba85ef01bc038832900de004c0a080590d8e015c17b86cb05d21342242c42900de004c0a0807100ae0ca425484ad05ee0bb40f5848485ef1b0417b86ca895b1b3417b86dc895301bc009814100b21b5435781bf0d8d129e37782eb0d89128e02b86cf00b21b9c37782f709a1127e18982de89370c4c16e442f82720c5416f408d811a04aa123c2f5048d00c60188033006e1ab21f6c34b01f1017e13c83e505760fb2010c02100bd101e13082790fe50fee1a1834509f10dee0f5862686ef0d0c1c8420b84561cfa0c8c0c7022206d4105417382e606421b1c1bd06c502de27f82bb09f5025604a80b68047008c055414b9026052a1aec2b7059d0bc61d6821106ed0a1e18682de827715cc143813b06ba0bc42c6435d833a0fdc0a9808d06f50bc62c482f1032a154c18e82ff036615941a281dd07f60d440f5856e85e308240a9881505c104ee09d830d0b1904ee2c4813b0aca0d1417881e3062a154c217858a85e315cc10282ff080e15ba143c2df050e04ec2b2428785be15cc143835d0b19042608482f087d309e41f444078b120c740c681eb06670754201835905ea0cca143c34d0b020d1409c85530612077416e83f304220a1c1d182610af50e5e1e58402829b05640a6439387420e4a1b1c1bb0f4d094611387d280eb094403a82bb057212a2146c0a305090946128828d095d0946128803f007a00ec01c86a90eca08b43b4428d84a201d4039803f007a00e414681bb0f4e131c0a887b303e60bd40ce84cc84a306f41288407095d094601e803902a201cc01f803b0ef606e43b681f3033a131c17a84cc849f0c541cb417784a20d2c127416982ee0d8c1ab816886730c3419c4499822e0b3a0e4c1c9066d0fa61f4821105b90226186835c80bf022402f44138fd603f210bc153029e06042098140827b0c3410b813c892f0484104448d82420fda016c0fd01f2024c016402f805e02aa1eec2bb07b9121e0e7859082bb) (ReplayFast.packedGroup 6 0x6a413c82c105e20152011c297055a204c01280d30366008a012c039102605e401282e0816f0c3c3f1808909f613d427f80b7082a05ec1ff84d7030e012427984e503ca00120d3c1e7053905560aa842f0b690556316867703d606cc2fe81a3068a0e12062c2d9063e0c140aa81a70189097613a825c814f0aec053841084c714140e0851e805f0a2401740f985ea180a06cc3f701b203b2011c0fd01f2024c011408f84f2023a101c23504521b4a042c21f043a01b4042415981060c740374065863a09e410d8261074a0e7c1e583ab00ca06f4149415384061632086c213084900ee18a803a810f0aec02ec275021900ee09c810102b200ea014c05d0052127a031c2f5063a021a01bc375006e018c0a9425f863e0c141f14185863e001200ac01508fd04b613a80c681d30aec19f8185025a10141d683af04ee09b420883e507420f0419082a7059e028c074425d8572043212dc2bb0219052e22c82dc821b0b34086837e81e7052c2d483090cb5031e17a8252818303cc1848082817f09e415d80bf018e03043b340bf84f20b3c3fd83c1017e106212bc2790149095613a811684a70c741e6425184360aec203424f84de11020c2c27905761ffa035c06b0309039e073880c849b0de4002417782ee03d415742478f820bbc3d642438486077c12181dd0aa10916005821c839f16640f08560809f120402740ab863a073a03cc0370156018202cc28504fe016403c84de83e3035c0f8404f809e1672120c2410b420c2c2fb42438b3607842b14241860e0c242ca42218442077c0ee854c8443165c0f0855e802319e410d8670801f003c008420b8fea1082101c27504e215d20b6c1e902d9080603b814083ff0f1c19b41c98f2207fc3de41c78392071a0f9c07703e50086010841283eb0bac17487a680d701ac036832683e3008406c80fc830b06140d041ed83d607a43114015802a08d412186ea83b31b6c0d8c7c504561f020d4c1e908dd066e0a981f1029d02c603b80b08197066c06580c10d55066e3af80c30d71060e1af83ea82fb097412c86e882df05bc2a482710a4d05be13782750a59014e02986c505d21b2a029c2eb00a501ee03d836e825701ac095405580aa07b2064c0c90186082a0b3c5e103be15c20adc26f0bed052e18283010b55020e0d880830a6904fe1a2817c81330e8404c413187a2165c0ec85dc82270c6c2084107848a041a07bc15d02a103b60ce815302a204c40c5820480e301c40ad84870b2503160f580f680ab015406286df045e1ba2034c069041103ae0fa80eb03c215aa03ac1df00e902c603681a0815f02c405740eb835207740fa40db832a0faa058c3010612172a057c68f060a1732055c0eb0675022e045830f04ca066a052c1df0146044a02fc0af00be045404b80b101b50266108826081170c3c19b407584f2028c0c1828080e7076c1bb403f84e6026201ec30f0679003600683ea807706540a5816e805700ac0b34039902a204c0bc403781160182001c003006d00b6001837c801f0f0c076400d86be1d6a001c20100e606cc110800d000601d4055802d014a00f401d82d50072003c1a6403b844200fc1018427027e10ac17a8752805b088401d800308b60ab409283eb005a0c4c0b34221853601d210cc2d9048d085618987e2841b047c1044039807e00e414f87510e9e089c351406986be081a01ec03b00d200f40ce829b08a907f63e487af05da1f0a0dac305048101ce14b8074807701cc0f9803f007a00ec0fe81b5041a08b41b1876c841b00f401d80390d8606f435541fd807e00f401d803903fa06ec0dc86a9045a1d92100c03d0072053a0fec03d007606ec0dc8768836b00f401d81b50f5907d62ab81df0b4107b600e86f304a21f5a00ec325003a1bb20f3c31307cd072e0ef81ca839f0c1c38f41cd80b600020e5c28d0146060a0e4c0c3017e1a720e3c73d01921aaa0dac1bd0ee506c604184e3014614120cdc2ab067a094c0458253081209320ccc3bd0599010e13e82b70085065e0cb876e83270c04002418f86360c041e6400b8032002c056407980f214c405184fc83130d0c1a285dc82f705ec0e64183870206c200ec2290039057e06b83c482b7056c0da412f86860d0208cc1df06a9045e15d815e800b046430080050c2e045c2fa843f0c21046630581190532140a08cc1170bea001430b812f0bce046423b83c1075e184415b8450822f046c08b417f842a093a08bc12f0bce001430b8569022e182c09785e7000a185c0f4811482f7043424c412f8c16001430b82bb011204bc30f41758336125a0b9c2ff0f1505c615d81eb100d03fe18e80fe825f001430b8275025e10141ed861a825f00141ec861681db0c1c07640058c160014097861f0646186c1b5831d05ea086c3ed411386860fe2002c2970c02001408985e70c160d0c1c385d90c22079c1cc415786a21fb419a4113800a179c30582970c020a6c281812f0c3e0d1c17f83070bea17640f387e90ad2044c04e82a7073e0ea43f0838f02e1001630582970c02055c0bd800482af04bc30f83d507a60e843f0843102ea17d41a882ab03c61d6c0ab8172800b04bc30f8183000a05fa0c1c2f50c3505fe0ba833082f704bc30f830710020aac2fa4175863a186a0b9c80106ed05c61a8832d0401001614d8005052e18020abc56903c2))) (q (q (ReplayFast.packedGroup 6 0x3c233404b82060052023c05300a900c604b81fc802b1dbc0ce81ef061a07fc3b7819d007a005414c8287070605241088030802b1dbc0cf803d061a0a7409e804703fe06cc0258014806300e401881a9032209440b6409f839207e40fd878e813b027432281b30382182204ec1b30c120d1404f829b0d020274342827500da16fc0ee8309076e0444034409d813e0a64337809d036618241c18287042204d40e582e30b05027e011853a813b06cc30481a50c65025e0fa8246812b06cc0078513012a18fc14d863902aa09d402b863c812b06cc04a81550c720aec0c4863b0c7a065c2d3813104bd02560d9800f0536144a00fc01f0f1901260388049020d024e13a815a811b07cc1624013802603a2045c1d702cd01f60e1853080cb070c29240558d921bb417786f6805f092c1f680fd012600ba028c3010721013601181c10049012e00784428077003c0124013802606cc028801303660a6c032803b004a10cc04e83fd08c500ee01d829b00961f9402a808a80970134025842d081a01f4227405580aa102c1cd842280ab0134025809f07fa015421e83a906da0462045c04d009610dc20b849500fb082c08c406580260a6c14b81b300c900ee0d98297053600ec032c00f083500ee14d81b30076008c2058051821e116a01dc1e100760da41d1805101460a0413c800f083d0146012842108bd00ee026804b023203c404e80248027004c0d9804d00760144007841f04fa0adc40683b5075e1ffc07740518076003c211403b8076118c14c84a109560cfc1c5816508f900ee14c803b07720e34028816500c9014601d83b5075e117c028845c80cb00ec1da83af08ea11e4028c2b7058203ba01dc04d00a2042c151849c8027013402884bd096209f40d982a900c60ee41c681650025008e0d9800f8386003c01d8095000a008c304859900ca1752011c0230076003c15d807d011610141dd83528117070c1d884530c1d01f601182bb016a070c002834f08020ebc10d82948077070c01181c50bca177c05a82bb0076022c0f385da8077008c0e181c50bbe02fc2ee400f8046070c0e2800f0bd2179402e82b90bc1003e01182c9038602f401d81a70482023413a800f010e17cc01182c9038601f2007c6090bda0c7417a80ff06ce003a046c0230386187430682bb016a17dc045c21b0f5203ec14a4023817a008a044c08d04110216184812c8037087410f801b040102060e781dd03be153a03ec06304e601ee195824d014d01e6073835c808706cc01283450a1e00f400985090346144416c80430a1501de109824e80e7012c03d406583a60312031c06300ca01b60ca810102720532032c61500ca018c0cb82f50c3101962f180650c3201b4235801280db100c1ac83ff00da055403286190bc6018c05585f1009215940c9807280db019430c85e30492100c1ac8063015605fc2f84065832e018e2ce8005009e1854062801280b30d140ee830907c1004e0118631053205540d985d70c6a01641cf843104c2004c31540598c62055413c813f05b218da02bc31b014d009628080570a0a009427f827504b613ea012c29709f213ec13c83fb09f6140402b8505000a009410c82d9079206dc1ef4057816e13dc02b826f09f6029c0c2850080af00f427f4055842608fa01ec29b000d00e60f781ed0061008e0038023005b070c01681eb0a1900b60038023083a070c2a285390a8e00940448548804b07541cb8218804706cc00384ff038a178c0448007036613fc30a8619063a181c05a821b05ea02e43bd83c70f01001e0128023000e00e424d8211085e138426e829709b600b404584e280730094011800709c2137410d829709b613641098407057a137a003c025000e0a5c10a85290a4614841a18279085e13a40f0852b07ea06dc0da4037826a127a003c42f000d00b617a8064800f0094003829709da13ac278821b0426101c15e84ee800f008c11e803703660c2c02d81e1004a0a5c1fd8007000201bc01c84f9038206bc2898063005900e601181b3052e001c02d80010616078401280a3021a13ea016c2970366016c11e8025004600b429785330a6a086c076807901720214390872b037a0514396402d805a13ec2808213043611cc203402d8346084c0e540258386008c14b80250366001c01686090ac217e404e80390c1a0bd418e83230ead00e60d980230ac20a5c003819d012a03b401e8599102607342f64035873e1f841d283cb05ea0c741a881b905e500b601182970366070c016855f0bf60af415280dd0ba500b605a8023052e06cc003802d043601bc05c874504521d0a016c279016a008c14b81b303860a4c1d683a1084210c42ae801300b1009601182970366070c0e2855b0bba177c2f28279084202d410d81328047008c0368077004a03dc042815f007200b2012c80f0eb60092016c055079e0b82012c06d00ee0ab41f782fd0341008e011818303dd008e3ad8023043e02e40128035006100963ad8023043e009404081c703da064410d80c905661a82012c297043e008c012812305a61d6c072809701ea03840828015006200b40c8403183b2080c3df822d0dad00b602a8211006207b40d4827904360a0c1cf83ab0526030c059847b0d2e05f437486b705ea012c03e816901be1b4401686ce804b1d6c050805701960ad404b81ed0322) (ReplayFast.packedGroup 6 0xc108822f0462007412286a4801300f40018155000e036401781b30082010c0058009043a066c09a80730422084c24d86670cd20bd40064073805e07dc01e813b00060554037c0050346072a021c06f0eaa1a8c22c82330e9d010606c80d7008202a401e8073074a010c1ca86830d1a017410d8211047101ce01e800302aa001c142821100b9010e01781f7007a04ec0038005068a0e8c01982f50ea900ce0b585c680230344001803d005e00141a281f700860174108801104ea055409d828503be0e8c01984b705bd00ce17f83f28023035c068804301b2017422c8033042200bc0548375000202f4001803d000a07dc008815502761a0c34685c904f20a140d1821b025e0e9c03a84070e7e1d243a982e705ca058c0b08259057e06ec03f807280230174108802f000a000c13780110b0a19c433081a3062601a620781ca80bb12dc170401184de010c001845900ba004432e873f062606f416f81450e9501761538279007e0e7a021c209000e09d400281ad005e02a40018345036606740a4814700760aec02180a300ba19e4033c25f0cf5010e003802f04ea00ec15d8005035e000c2c7857f04361134203836b045e1e8201fc3ab0fc20aec041403b800600142c280a30ce1001e003802f000a000c0fb8155014604ea004c1b30006002400b80ac806b0c6416c821b021100be03481250006047c14e402b8336009e04d811c800b00ac0d98003004e0a6c03180d9012600142fc85ed013a1834017834305ea0c1c036803f01fe10d42b040058366009c14d8063005603640498003000a00d42fb85eb00ee17ca01ac1b3004e0a6c0318005000600d430182510c3900d6013829b0366018c13781b3004e0a6c031800500060aec12d82cd00fa17fa002c1b3004e0a6c03180030056012c0498005006a084c2ff825b0c0500d60d980630056015c2fb402f805606cc00185f9042617b2015c11b036600ac10a8063002600bc12e809c805f09d40d9807a805700ac0d9804b042a18342b5861d00c60aec0098067075a0ebc1d083b3078201e4153402b8366000c2fc85ff0096085401a8602804f06cc01d4003800608241af82070007000c14c829701220a6400182970256022407b401d803a08d411782290dbd00363eb82270de5000e01382b103660a6414b828b00860034034812102ee004c1078003005600ba021c04300d20ac4013828b03660a6414b80d300260b0c007808502de1f443ee82330de1010e158802705160a6424683c501d900be01786e30de2088c375402f805e08c411587cc805f1f4411387d4804f0ac4013834c8057003c042402785620a6405c8289036611640ba8027005e00ac102814303660a6400780250086025c11682350ea206bc3cf4097811e06ec0d8402b83160574402802a80870a640d9800f0086028404b81eb0db5028635681bb0da5025e11481eb0dad00be14c8175004e0b6c0a7402b81fa00bc0154085857a0212047c77b04561dfa045c7b504561eca042c2b90a71000e3fe800280cf086c033408381420f9203ec7f704c101de130839304360bd411b406f8d461d541168750801b05d40af4007801a04a4003400d801a0a5c14d81b300de02a41fb8209040e056404180c1031a078c199406580ca1e4c3cb822d0d790196032822b04521afa032c6bb046a1e52030c00f04c500a60148060807f17b401f859880bb168405185b8802b008c28a829b013a005402582f50c91005632180150366177c0e88622802b012c32481b30bbe0d1413a818f0c8d004e009805d002a004c02e80650536192a032c01300ba012c3288641010e193200ac0230a2d004e025808500fa019400a8013053a047c247820d03c60634045808f0cea01dc33f408f860e0c740ab408b802601f4032829d091e078c02580850d0e045c04e407d8366003c14c807c810b0194042801480fb0054032823d00f901de032801500ee0fdc344408584de09c434440658366003c009812507ee036c14b829b002a06cc27780250a8614c429b81dd011d00560d98015053602140324015802a021608d8012802b012c0d985ef0c52198c332834503a201b400a81710cbd019603285ee80fb012c29e85370a86149413980570a8101760d981c10096184c302804d0c1e0a6c01ac08700c5004e009829b0069004e0d98013004600940e08516806b012c00981b3006a192c028c1c100c500d600981b3006a178430981e904aa181201ac035002610e201ac013011600d41a281c10ca201441ff81130c8100d60d9801301161784309803500a20ffc1124035868617ec0f3824d0646025a00ac309060e16b2009c01500260a6c011804b0a85005601a801305360a5c2238014806b004c14d8297002a01f4009808b011e0a6c14b8015042a019200ac1b3011617ec302808f042a17ba009c1b3006a004c302804b0c26021c3074013806a005405e805d010a012c33f84c500261a2a042c015006a01741a2808b00da029c04e80850b75029e19f808700b2171202ec2990cda012c33a80870ce500d600a82990366018c2c381550cfa028c15386870436012c01a8688802b00540d984470c09005605382c30576008c29f805d002a150a053c1b3001e14f2045c1b30116077c0ed85e100da090a045c2430ac601b404540a183760a4204bc3450d260156049806280a7)) (q (ReplayFast.packedGroup 5 0xf4025800e802b005402581b3005a008c13a8004804700f40d98050801f06cc00780048017002c031400d806a07040068275004500d603182750c39002e0e0800a805b00540e0860c804b054c13782750aed003e0078035004a09d40164039800615f2013c137004d00060008048806f0004046403580020182019c001007100be000806a805700040794029800201c2011c0010ca5005600080148023000404a400d80021962005c0010cad002600080b0800f000c2bf4005800a001c0e0804b036607a414d8063022e183404e831d05ea0c8c3ef40078002002400280150532025413c80068013000400280150532025413c81b303120a6c02580630cae194c0d182f5006a1952003c03f05760662002c04b000206cc0308023004a0d14026851b000a031c00083010a39001600081b300c2008c02680250a360c740d581dd000a04e4273400586461e8a001c003000a055400082bb02f60252002c29b000206cc02980948007000404a81c1036617e2000c003007a0a7401e80030002055406c800902220014338811503d618ba002c06d007a000c000800d02a9000600480d5019e00f40178005068a06cc03680010016027404082f5063a004400385bd0e8a0c240dd83f080230004005809d05ea00bc0d9806d010200240888005068a09d41db818f06121702005c00100da00240888005001609d4043802b00ae07742e5400b84f20004036800901aa00f40178005068a07dc003813b050202941d182ff0066052c005400180da0024093802f0052035408880d9007a00140d981f701d6004401580070276172400081a300b601d401b8668805700141a282bb073a0b3c17f83bf01320b72008c06d005e00142c2803b0b8600040d1805b0cc200ac189821100d1002e17a821b0ea5002606c80a9001608440088213001200ae0178005093615dc330830304ad002600580110422002405480d904ea126c02e83030412081c0c681e302ae017c18e809c80230024054802b001b09d400181b3005e08840028345001a0042015c0030081002e01580030016010606c8005068a02a42dc81b3005e088433c80090ce20aec033402b800602a40d9802f001608840048005068a09d40158011813a00442d9402b8012002c054800d84ea000c0d9802f044200141a2808707ba0c242db400b801202a406c802f001600342c782510b0900360178005068a06cc13a800d013a02042a7801185ea0c24129400d805e00141308077074e01642aa400b80de04d400281ab035e05cc16f4009800600f4017800503ee001c0aa813b00120044005800d039604d4015400d83460012005c02f0366) (q (ReplayFast.packedGroup 4 0x406780cd053600240d9800500ca00340a8814f002a038c1af8139005e011c018822b046a07ec00f875280030d94001800f019e0a6c14c8009000e06cc00d80bb002e05040c08033000a007400682110476086c000809f002609ec00840098012000a003c0030012001c09c800a802b087400c80ba80170bfc10b40078006001c14d80b8800f000c0158009000e033c05c400981a202e2003c1b300a2001c005800906be0b14002806503f60b2c3e382350db1002e0a8800706ca02bc04f821b0065001e17f814a8007000c09c8015007a003c010800b0532012c0d9814b000a0bfc1a58313002607c402a802504fa0294003400b800a003c0108003028a00f414c8015009606cc006821b00460bd4117800b0576101c00881c101f1008e3bd81bd0f6500860078299000604dc09c8015009600f40d98021000a007416d800d0436008c11a808f004e050407b808b005e0d7c0df8030804f00f40018139002a012c0d987fd0fb20aec031804f02aa0fa40e0802a8047005410d803d009606cc37682f500160aec37580370141008600181390096006c10f800902a1000e00182de800f055401c8087000d000e00a803d009606cc17f834b062a0c4c014800505c201541088345001e0a6401383e103360e9c06b8045004209840018024801f) (ReplayFast.packedGroup 0 0x12c001800f002a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12396 : (runProg 6 (evenMask 217) (s12396,get4 s12396 0) p12396).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h36 h46 h63 h64 h79 h84 h93 h94 h100 h104 h109 h114 h117 h124 h127 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u91 := (R u27 Z1341 27)
  have u92 := (R u28 Z1394 28)
  have u116 := (R u124 (R u114 (R u84 Z2707 84) 114) 124)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u123 := (R (R u124 (R (R (R Z3119 u92 92) u116 116) u122 122) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3123 u92 92) u116 116) u122 122) 124) u128 128)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u44 := (R u108 Z2242 108)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u115 := (R u124 (R u123 (R u121 Z3046 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3047 121) 123) 124)
  have good : Claims4 f s12396 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z1630 u64 64),Z3883,(R Z5378 u117 117)⟩,⟨(R u7 Z340 7),(R (R Z2159 u44 44) u46 46),(R Z4396 u93 93),(R (R Z5797 u107 107) u115 115)⟩,⟨(R u7 Z710 7),(R u62 Z2774 62),(R Z4794 u115 115),Z6888⟩,⟨(R u71 Z1161 71),Z3570,(R Z5022 u107 107),(R Z7292 u116 116)⟩⟩,⟨⟨(R u65 Z62 65),(R (R Z1817 u107 107) u115 115),(R Z4016 u107 107),(R Z5511 u93 93)⟩,⟨Z458,Z2313,(R Z4559 u109 109),Z6741⟩,⟨Z798,(R u63 Z2843 63),Z4849,Z6910⟩,⟨Z1232,Z3708,Z5205,(R Z7550 u116 116)⟩⟩,⟨⟨Z141,Z1928,(R Z4103 u115 115),(R (R Z5617 u107 107) u109 109)⟩,⟨(R u28 Z552 28),(R (R (R Z2449 u79 79) u107 107) u109 109),(R (R Z4631 u109 109) u115 115),Z6806⟩,⟨(R (R Z969 u91 91) u115 115),(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R Z4879 u109 109) u117 117),Z7047⟩,⟨(R u28 (R u27 Z1395 27) 28),Z3760,(R (R Z5281 u107 107) u117 117),(R Z7780 u116 116)⟩⟩,⟨⟨Z297,(R u71 Z2016 71),(R Z4280 u107 107),(R Z5722 u107 107)⟩,⟨(R (R Z650 u93 93) u109 109),(R (R (R u114 (R Z2610 u113 113) 114) u116 116) u122 122),(R Z4746 u115 115),(R Z6858 u104 104)⟩,⟨Z1082,Z3385,(R Z4943 u107 107),Z7199⟩,⟨(R u62 Z1520 62),Z3839,(R Z5344 u109 109),(R u62 Z1520 62)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R Z1658 u92 92) u94 94) u128 128),Z3974,(R (R Z5385 u107 107) u115 115)⟩,⟨(R u71 Z361 71),(R u108 Z2177 108),(R Z4436 u107 107),(R Z5820 u109 109)⟩,⟨(R u7 Z720 7),(R u62 Z2787 62),(R (R Z4817 u93 93) u107 107),Z6893⟩,⟨(R u71 Z1169 71),Z3594,(R Z5037 u115 115),Z7334⟩⟩,⟨⟨(R u65 Z67 65),(R u36 Z1824 36),(R Z4031 u115 115),(R (R Z5534 u93 93) u109 109)⟩,⟨Z489,(R (R Z2320 u46 46) u61 61),(R (R Z4590 u107 107) u109 109),Z6751⟩,⟨Z803,(R (R (R Z2877 u115 115) u117 117) u127 127),(R Z4854 u115 115),Z6950⟩,⟨Z1288,Z3715,(R Z5243 u117 117),Z7599⟩⟩,⟨⟨Z194,(R Z1950 u46 46),Z4204,(R Z5622 u107 107)⟩,⟨(R u28 Z560 28),Z2454,(R Z4655 u115 115),(R Z6816 u116 116)⟩,⟨(R u84 Z1008 84),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),Z4886,Z7075⟩,⟨Z1461,Z3786,Z5295,(R Z7796 u116 116)⟩⟩,⟨⟨(R u71 Z319 71),(R u71 Z2022 71),(R Z4296 u115 115),Z5735⟩,⟨Z654,Z2619,Z4773,(R Z6864 u104 104)⟩,⟨(R Z1123 u94 94),Z3454,(R Z4948 u117 117),(R Z7225 u116 116)⟩,⟨(R u63 (R u27 Z1560 27) 63),Z3866,Z5349,(R u63 (R u27 Z1560 27) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1712,Z3986,(R (R Z5393 u109 109) u117 117)⟩,⟨(R u71 Z368 71),(R (R Z2212 u44 44) u59 59),(R Z4452 u115 115),Z6457⟩,⟨Z758,(R u126 Z2813 126),(R (R Z4822 u93 93) u117 117),Z6898⟩,⟨(R Z1207 u20 20),Z3620,(R Z5194 u93 93),Z7454⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u36 Z1831 36),Z4058,(R (R Z5552 u93 93) u107 107)⟩,⟨Z493,(R u126 Z2393 126),(R Z4595 u107 107),(R Z6759 u104 104)⟩,⟨(R u65 Z840 65),(R Z2899 u64 64),(R Z4860 u109 109),Z6983⟩,⟨Z1313,Z3722,Z5265,Z7615⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z1973 u104 104),(R Z4220 u107 107),(R Z5629 u109 109)⟩,⟨(R u108 Z581 108),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z4696 u115 115) u117 117),Z6832⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R Z4929 u109 109),(R Z7153 u104 104)⟩,⟨(R u62 Z1507 62),Z3808,(R Z5327 u93 93),(R Z7809 u104 104)⟩⟩,⟨⟨(R u71 Z326 71),(R u36 Z2042 36),(R Z4372 u93 93),(R Z5758 u107 107)⟩,⟨(R Z677 u46 46),(R Z2634 u59 59),(R Z4779 u115 115),(R Z6875 u104 104)⟩,⟨Z1129,Z3471,(R Z4983 u109 109),Z7262⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z3875,Z5366,(R (R (R Z1603 u79 79) u93 93) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1760 u100 100),Z4010,Z5400⟩,⟨Z447,(R u124 (R u108 Z2284 108) 124),(R Z4540 u117 117),Z6731⟩,⟨Z777,Z2826,Z4831,Z6902⟩,⟨Z1223,Z3674,(R Z5199 u107 107),Z7498⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R u36 Z1840 36) u44 44),Z4082,(R Z5608 u107 107)⟩,⟨(R (R (R Z544 u79 79) u91 91) u107 107),(R u63 Z2404 63),(R (R Z4607 u107 107) u117 117),Z6784⟩,⟨(R u114 (R u84 Z903 84) 114),(R (R Z2926 u116 116) u128 128),(R Z4869 u107 107),Z7041⟩,⟨(R u28 (R u27 Z1346 27) 28),Z3741,Z5274,Z7634⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u7 Z1986 7),Z4271,(R Z5644 u115 115)⟩,⟨(R u108 Z590 108),(R u57 Z2518 57),Z4740,Z6853⟩,⟨(R (R Z1075 u93 93) u117 117),Z3335,(R Z4938 u93 93),Z7173⟩,⟨(R u62 Z1515 62),Z3830,(R (R Z5336 u93 93) u117 117),(R Z7830 u116 116)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R u57 Z2086 57),(R (R Z4387 u93 93) u107 107),(R Z5780 u115 115)⟩,⟨(R Z702 u94 94),(R Z2741 u61 61),Z4789,Z6884⟩,⟨(R u7 Z1143 7),Z3531,(R Z5013 u109 109),Z7275⟩,⟨(R u28 Z1611 28),Z3879,(R Z5373 u107 107),(R u28 Z1611 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1640,Z3884,Z5379⟩,⟨(R u7 Z341 7),(R Z2160 u44 44),(R (R Z4403 u93 93) u115 115),(R Z5799 u107 107)⟩,⟨(R u7 Z713 7),(R u62 Z2780 62),(R Z4795 u117 117),Z6889⟩,⟨(R u71 Z1163 71),Z3586,(R (R Z5024 u107 107) u115 115),Z7294⟩⟩,⟨⟨(R u65 Z63 65),(R u36 Z1819 36),(R Z4019 u109 109),(R (R Z5512 u93 93) u107 107)⟩,⟨Z459,(R (R Z2316 u46 46) u61 61),(R Z4570 u115 115),(R Z6743 u104 104)⟩,⟨Z799,(R (R (R Z2872 u115 115) u117 117) u127 127),(R Z4850 u107 107),Z6911⟩,⟨(R u57 (R u27 Z1239 27) 57),Z3710,(R Z5222 u93 93),(R Z7560 u104 104)⟩⟩,⟨⟨(R Z162 u20 20),Z1931,(R Z4108 u117 117),(R Z5618 u107 107)⟩,⟨(R u28 Z554 28),(R (R (R (R Z2450 u79 79) u107 107) u109 109) u127 127),(R (R Z4636 u109 109) u117 117),Z6809⟩,⟨(R u84 Z997 84),(R u62 (R u57 Z2971 57) 62),(R Z4880 u109 109),(R Z7048 u104 104)⟩,⟨(R u28 (R u27 Z1397 27) 28),Z3762,(R Z5282 u107 107),Z7781⟩⟩,⟨⟨Z298,(R u71 Z2018 71),(R Z4283 u109 109),(R Z5725 u109 109)⟩,⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R u114 Z2612 114) u116 116) u122 122),Z4748,Z6860⟩,⟨Z1088,Z3388,(R Z4944 u109 109),Z7212⟩,⟨Z1553,Z3840,Z5345,Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u1 Z1672 1),Z3975,(R (R Z5386 u107 107) u117 117)⟩,⟨(R u71 Z363 71),(R (R Z2187 u105 105) u122 122),(R Z4440 u109 109),(R (R Z5829 u109 109) u115 115)⟩,⟨(R u7 Z722 7),(R u62 Z2792 62),(R (R Z4818 u93 93) u109 109),Z6894⟩,⟨(R u71 Z1172 71),Z3595,(R Z5038 u117 117),Z7367⟩⟩,⟨⟨(R u65 Z68 65),(R u36 Z1825 36),Z4038,(R Z5535 u93 93)⟩,⟨Z490,(R u126 Z2388 126),(R (R Z4591 u107 107) u109 109),Z6755⟩,⟨(R Z806 u79 79),Z2878,(R Z4855 u117 117),Z6952⟩,⟨(R u28 Z1299 28),Z3716,Z5244,Z7602⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1969,Z4211,(R Z5625 u109 109)⟩,⟨(R u28 Z563 28),Z2463,(R Z4659 u117 117),Z6817⟩,⟨(R (R u84 Z1017 84) u92 92),(R u126 Z3207 126),Z4921,Z7100⟩,⟨(R Z1469 u61 61),Z3789,(R (R Z5303 u115 115) u117 117),(R Z7798 u104 104)⟩⟩,⟨⟨(R u71 Z321 71),(R u71 Z2023 71),(R Z4299 u117 117),(R Z5747 u117 117)⟩,⟨Z657,Z2620,Z4774,Z6866⟩,⟨(R Z1124 u94 94),Z3456,Z4949,Z7229⟩,⟨(R u63 (R u27 Z1566 27) 63),Z3868,Z5363,(R u63 (R u27 Z1566 27) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u36 Z1723 36),(R Z3994 u93 93),(R Z5394 u109 109)⟩,⟨(R u65 Z418 65),(R (R Z2213 u44 44) u59 59),(R Z4456 u117 117),(R Z6685 u104 104)⟩,⟨Z770,(R u126 (R u114 Z2815 114) 126),Z4828,(R Z6899 u116 116)⟩,⟨(R Z1208 u20 20),Z3653,Z5195,(R Z7469 u104 104)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u36 Z1834 36),Z4059,(R (R (R Z5554 u93 93) u107 107) u115 115)⟩,⟨Z497,(R u126 Z2394 126),(R Z4596 u107 107),Z6761⟩,⟨(R u65 Z849 65),(R Z2900 u64 64),(R Z4863 u115 115),Z7037⟩,⟨(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),Z3735,(R Z5268 u107 107),(R Z7616 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z1974 u104 104),(R Z4224 u109 109),(R Z5633 u115 115)⟩,⟨Z583,(R u108 Z2487 108),(R Z4700 u115 115),Z6849⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z4930,(R Z7156 u116 116)⟩,⟨(R u62 Z1509 62),Z3826,(R Z5330 u93 93),(R (R Z7810 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z328 71),Z2044,(R Z4380 u93 93),(R (R Z5763 u109 109) u115 115)⟩,⟨Z679,(R Z2638 u59 59),(R Z4785 u93 93),(R (R Z6876 u104 104) u116 116)⟩,⟨(R u7 Z1132 7),Z3473,Z4984,(R Z7263 u116 116)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u127 127),Z3876,(R Z5368 u115 115),(R (R (R Z1604 u79 79) u91 91) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u36 Z1773 36),Z4011,(R (R Z5408 u115 115) u117 117)⟩,⟨Z452,(R u124 (R u108 Z2287 108) 124),Z4543,Z6733⟩,⟨Z779,(R u63 Z2827 63),(R Z4833 u115 115),Z6904⟩,⟨(R u84 Z1225 84),Z3675,(R Z5200 u109 109),Z7503⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1923 u109 109) u117 117),(R Z4088 u107 107),(R Z5612 u115 115)⟩,⟨(R (R (R Z545 u79 79) u91 91) u107 107),(R u63 Z2407 63),(R (R Z4608 u107 107) u117 117),Z6786⟩,⟨(R u114 (R u84 Z905 84) 114),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R Z4871 u107 107) u115 115),Z7042⟩,⟨(R u28 (R u27 Z1347 27) 28),Z3756,(R (R Z5277 u107 107) u109 109),Z7659⟩⟩,⟨⟨Z267,(R u7 Z1993 7),Z4274,(R Z5647 u117 117)⟩,⟨(R Z593 u92 92),(R u114 Z2605 114),Z4741,(R Z6854 u116 116)⟩,⟨Z1076,Z3353,Z4939,Z7179⟩,⟨(R u62 Z1516 62),Z3831,Z5341,(R Z7832 u116 116)⟩⟩,⟨⟨(R u7 Z336 7),(R u57 Z2089 57),(R (R Z4388 u93 93) u107 107),(R Z5783 u117 117)⟩,⟨(R Z703 u94 94),(R Z2743 u61 61),(R Z4790 u107 107),Z6885⟩,⟨(R u7 Z1148 7),Z3542,Z5014,(R Z7276 u116 116)⟩,⟨(R u28 Z1612 28),Z3880,(R Z5374 u109 109),(R u28 Z1612 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z1654 u92 92) u94 94) u128 128),Z3885,(R (R Z5382 u107 107) u109 109)⟩,⟨(R u7 Z342 7),(R (R Z2162 u44 44) u46 46),(R (R Z4404 u93 93) u115 115),(R (R Z5808 u107 107) u115 115)⟩,⟨(R u7 Z716 7),(R u62 Z2781 62),Z4796,Z6890⟩,⟨(R u71 Z1165 71),Z3589,(R Z5026 u107 107),Z7320⟩⟩,⟨⟨(R u65 Z64 65),(R u36 Z1821 36),Z4022,(R Z5514 u93 93)⟩,⟨Z485,(R (R Z2318 u46 46) u61 61),(R Z4571 u115 115),(R Z6746 u116 116)⟩,⟨Z800,(R (R (R Z2873 u115 115) u117 117) u127 127),(R Z4851 u109 109),(R Z6912 u104 104)⟩,⟨(R u57 Z1242 57),Z3712,(R Z5228 u93 93),Z7569⟩⟩,⟨⟨(R u84 Z181 84),(R Z1948 u46 46),Z4192,(R (R Z5620 u107 107) u115 115)⟩,⟨Z557,(R (R (R Z2452 u79 79) u107 107) u127 127),(R Z4637 u109 109),Z6811⟩,⟨(R u84 Z999 84),(R u62 (R u57 Z2972 57) 62),(R Z4884 u115 115),(R Z7051 u116 116)⟩,⟨(R u28 (R u27 Z1400 27) 28),Z3763,(R (R Z5287 u109 109) u115 115),(R (R Z7789 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z317 7),(R u71 Z2019 71),(R Z4284 u109 109),(R Z5729 u109 109)⟩,⟨Z652,Z2614,Z4768,(R Z6861 u116 116)⟩,⟨Z1101,Z3443,Z4945,Z7220⟩,⟨(R u27 Z1554 27),Z3854,(R Z5347 u115 115),(R u27 Z1554 27)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u65 Z1689 65),Z3983,(R Z5387 u107 107)⟩,⟨(R u71 Z365 71),Z2207,(R Z4450 u115 115),(R Z5844 u115 115)⟩,⟨(R u7 Z723 7),(R u126 (R u114 Z2809 114) 126),(R Z4819 u93 93),Z6895⟩,⟨Z1182,Z3596,Z5039,(R Z7381 u116 116)⟩⟩,⟨⟨(R u65 Z69 65),(R u36 Z1828 36),Z4055,(R Z5544 u93 93)⟩,⟨Z491,(R u126 Z2390 126),(R (R Z4592 u107 107) u109 109),Z6757⟩,⟨(R u1 Z814 1),Z2882,Z4856,Z6964⟩,⟨(R u28 Z1300 28),Z3718,(R Z5260 u109 109),(R Z7603 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z1971 u104 104),Z4216,(R (R Z5627 u109 109) u115 115)⟩,⟨(R u108 Z576 108),(R (R (R Z2475 u44 44) u46 46) u64 64),Z4662,Z6820⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z4927,Z7145⟩,⟨(R Z1472 u61 61),Z3801,(R Z5304 u115 115),Z7800⟩⟩,⟨⟨(R u71 Z322 71),(R u36 Z2035 36),(R Z4300 u117 117),(R (R Z5753 u107 107) u109 109)⟩,⟨Z663,Z2623,(R Z4775 u107 107),(R Z6867 u116 116)⟩,⟨(R Z1127 u94 94),Z3458,(R Z4966 u93 93),Z7258⟩,⟨(R (R (R Z1600 u79 79) u91 91) u93 93),Z3873,(R Z5364 u107 107),(R (R (R Z1600 u79 79) u91 91) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u114 Z1755 114),(R Z3996 u93 93),(R Z5398 u115 115)⟩,⟨(R u65 Z424 65),(R (R Z2214 u44 44) u59 59),(R Z4519 u107 107),Z6713⟩,⟨Z771,(R u126 (R u114 Z2816 114) 126),(R Z4829 u107 107),Z6900⟩,⟨(R u84 Z1219 84),Z3656,Z5197,(R Z7472 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u36 Z1837 36),(R Z4068 u93 93),(R (R Z5567 u93 93) u115 115)⟩,⟨(R u27 Z503 27),Z2401,(R (R Z4602 u107 107) u115 115),(R Z6762 u116 116)⟩,⟨Z864,(R Z2902 u64 64),Z4865,Z7038⟩,⟨(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z3737,Z5270,(R (R Z7625 u104 104) u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1977,Z4243,(R Z5634 u117 117)⟩,⟨(R u108 Z585 108),(R u108 Z2493 108),Z4734,Z6850⟩,⟨Z1032,Z3325,(R Z4932 u115 115),(R (R Z7165 u104 104) u116 116)⟩,⟨(R u62 Z1510 62),Z3827,(R (R Z5331 u93 93) u107 107),(R Z7824 u104 104)⟩⟩,⟨⟨(R u71 Z329 71),(R u36 Z2047 36),(R Z4383 u93 93),(R Z5765 u109 109)⟩,⟨Z689,(R u36 Z2672 36),Z4786,(R Z6881 u116 116)⟩,⟨(R u7 Z1135 7),Z3501,Z5005,(R Z7267 u104 104)⟩,⟨(R (R (R (R Z1605 u79 79) u91 91) u93 93) u127 127),Z3877,(R Z5369 u117 117),(R (R (R (R Z1605 u79 79) u91 91) u93 93) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z1815 u100 100) u107 107) u115 115),(R Z4014 u107 107),(R Z5409 u115 115)⟩,⟨Z453,(R u108 (R (R Z2290 u100 100) u107 107) 108),(R Z4555 u107 107),Z6739⟩,⟨Z783,(R u63 Z2830 63),(R Z4834 u117 117),Z6905⟩,⟨(R u84 Z1226 84),Z3677,Z5201,Z7513⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1924,(R Z4091 u109 109),(R Z5613 u117 117)⟩,⟨Z546,(R u63 Z2413 63),(R Z4623 u109 109),(R Z6788 u104 104)⟩,⟨(R u114 (R u84 Z906 84) 114),(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z4876 u109 109),Z7044⟩,⟨(R u28 (R u27 Z1349 27) 28),Z3758,(R Z5278 u107 107),Z7698⟩⟩,⟨⟨Z294,(R u7 Z1995 7),Z4275,Z5714⟩,⟨Z609,(R (R (R u114 (R Z2607 u113 113) 114) u116 116) u122 122),(R Z4742 u107 107),Z6855⟩,⟨Z1077,Z3382,Z4941,Z7185⟩,⟨(R u62 Z1518 62),Z3833,Z5342,(R (R Z7846 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z338 7),(R u57 Z2095 57),(R (R Z4391 u93 93) u109 109),(R (R Z5789 u107 107) u109 109)⟩,⟨(R Z704 u94 94),(R Z2744 u61 61),(R Z4791 u109 109),Z6886⟩,⟨Z1151,Z3545,(R Z5016 u115 115),(R Z7284 u104 104)⟩,⟨Z1614,Z3881,Z5375,Z1614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z3918 u93 93),(R Z5383 u107 107)⟩,⟨(R u7 Z343 7),(R u108 Z2173 108),(R (R Z4407 u93 93) u117 117),(R (R Z5818 u109 109) u115 115)⟩,⟨(R u7 Z719 7),(R u62 Z2786 62),(R Z4813 u93 93),Z6892⟩,⟨(R u71 Z1167 71),Z3591,(R Z5029 u109 109),Z7329⟩⟩,⟨⟨(R u65 Z65 65),(R u36 Z1822 36),(R Z4030 u115 115),(R (R Z5516 u93 93) u115 115)⟩,⟨Z488,(R (R Z2319 u46 46) u61 61),(R Z4575 u117 117),Z6749⟩,⟨Z801,(R (R Z2876 u115 115) u127 127),Z4852,Z6919⟩,⟨(R u57 (R u27 Z1248 27) 57),Z3713,Z5237,Z7598⟩⟩,⟨⟨(R Z189 u100 100),(R Z1949 u46 46),(R Z4200 u93 93),(R (R Z5621 u107 107) u117 117)⟩,⟨(R u28 Z558 28),(R (R (R (R Z2453 u79 79) u107 107) u109 109) u127 127),(R Z4654 u115 115),Z6812⟩,⟨(R u84 Z1002 84),(R u62 Z3192 62),(R Z4885 u117 117),Z7055⟩,⟨(R (R u28 (R Z1420 u20 20) 28) u60 60),Z3764,(R Z5293 u115 115),(R Z7794 u116 116)⟩⟩,⟨⟨(R u71 Z318 71),(R u71 Z2021 71),(R Z4294 u115 115),(R Z5733 u115 115)⟩,⟨Z653,Z2617,Z4771,Z6863⟩,⟨Z1118,Z3452,(R Z4947 u115 115),Z7221⟩,⟨(R u63 Z1557 63),Z3861,(R Z5348 u117 117),(R u63 Z1557 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u65 Z1698 65),Z3984,(R (R Z5392 u109 109) u115 115)⟩,⟨(R u71 Z366 71),(R (R Z2210 u44 44) u59 59),(R Z4451 u115 115),(R (R Z5863 u115 115) u117 117)⟩,⟨(R u7 Z725 7),(R u126 Z2812 126),(R (R Z4821 u93 93) u115 115),(R Z6896 u104 104)⟩,⟨Z1197,Z3619,(R Z5048 u115 115),Z7437⟩⟩,⟨⟨(R u65 Z70 65),(R u36 Z1830 36),Z4056,(R Z5548 u93 93)⟩,⟨Z492,(R u126 Z2391 126),(R Z4594 u107 107),Z6758⟩,⟨(R u1 Z823 1),Z2897,(R Z4859 u107 107),Z6973⟩,⟨(R u28 Z1302 28),Z3719,(R Z5264 u117 117),Z7604⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z1972 u104 104),(R Z4219 u107 107),(R (R Z5628 u109 109) u117 117)⟩,⟨(R u108 Z579 108),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z4695 u115 115) u117 117),Z6822⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R Z4928 u107 107),(R Z7147 u104 104)⟩,⟨(R u62 Z1504 62),Z3806,(R Z5307 u117 117),(R Z7801 u116 116)⟩⟩,⟨⟨(R u71 Z325 71),(R u36 Z2041 36),Z4303,(R (R Z5756 u107 107) u115 115)⟩,⟨(R Z676 u46 46),Z2632,(R Z4776 u109 109),Z6868⟩,⟨(R Z1128 u94 94),Z3469,(R Z4972 u93 93),Z7259⟩,⟨(R (R (R (R Z1602 u79 79) u91 91) u93 93) u127 127),Z3874,(R Z5365 u109 109),(R (R (R (R Z1602 u79 79) u91 91) u93 93) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u114 Z1758 114),Z4007,(R Z5399 u117 117)⟩,⟨Z440,(R u124 (R u108 Z2280 108) 124),(R Z4539 u117 117),Z6724⟩,⟨Z774,(R u126 Z2818 126),(R Z4830 u109 109),Z6901⟩,⟨(R u84 Z1221 84),Z3671,Z5198,(R (R Z7481 u104 104) u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R u36 Z1839 36) u44 44),Z4079,(R (R Z5568 u93 93) u117 117)⟩,⟨(R (R Z541 u79 79) u107 107),Z2402,(R (R Z4603 u107 107) u115 115),Z6772⟩,⟨(R u114 (R u84 Z894 84) 114),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R Z4868 u107 107) u109 109),Z7040⟩,⟨(R u28 (R u27 Z1342 27) 28),Z3739,(R Z5272 u115 115),(R Z7630 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u7 Z1981 7),(R Z4260 u93 93),Z5635⟩,⟨(R u108 Z587 108),(R (R Z2504 u104 104) u128 128),Z4735,(R Z6851 u104 104)⟩,⟨(R Z1072 u117 117),Z3326,Z4934,(R Z7172 u116 116)⟩,⟨(R u62 Z1513 62),Z3829,(R Z5333 u93 93),(R (R Z7825 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z332 71),(R u36 Z2048 36),(R Z4384 u93 93),(R Z5770 u117 117)⟩,⟨(R Z699 u94 94),Z2735,Z4788,(R Z6883 u116 116)⟩,⟨(R u7 Z1137 7),Z3505,Z5009,Z7269⟩,⟨Z1606,Z3878,Z5370,Z1606⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z1816 u100 100) u107 107) u115 115),(R Z4015 u107 107),(R Z5412 u117 117)⟩,⟨Z456,Z2310,(R Z4556 u107 107),Z6740⟩,⟨Z796,(R u63 Z2836 63),Z4835,Z6909⟩,⟨(R u84 Z1227 84),Z3707,(R Z5204 u117 117),(R Z7547 u104 104)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1925,(R Z4102 u115 115),Z5614⟩,⟨(R u28 Z549 28),(R u63 Z2420 63),(R Z4624 u109 109),(R Z6791 u116 116)⟩,⟨(R Z940 u20 20),(R u57 Z2935 57),(R (R Z4878 u109 109) u115 115),Z7046⟩,⟨(R u27 Z1358 27),Z3759,(R (R Z5280 u107 107) u115 115),(R Z7777 u104 104)⟩⟩,⟨⟨Z296,(R u7 Z1996 7),(R Z4279 u107 107),(R (R Z5717 u107 107) u109 109)⟩,⟨Z620,(R (R (R u114 (R Z2608 u113 113) 114) u116 116) u122 122),(R Z4743 u109 109),Z6856⟩,⟨Z1079,Z3384,Z4942,Z7193⟩,⟨(R u62 Z1519 62),Z3835,(R Z5343 u107 107),(R (R Z7848 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z2157 u44 44) u46 46),(R (R Z4392 u93 93) u109 109),(R (R Z5793 u107 107) u109 109)⟩,⟨(R u7 Z707 7),Z2772,Z4792,Z6887⟩,⟨(R u71 Z1158 71),Z3550,Z5018,(R (R Z7285 u104 104) u116 116)⟩,⟨(R u28 Z1623 28),Z3882,(R Z5377 u115 115),(R u28 Z1623 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12396 ok12396)
