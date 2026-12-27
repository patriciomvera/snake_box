import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s23431 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 109955995090984) (lf 90117) (lf 90117)) (node (lf 1958079) (lf 126458065109050) (lf 1958079) (lf 1958079)) (node (lf 1099008066820014244) (lf 134701181108260) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3252619)) (node (node (lf 2214731785) (lf 94565113954348) (lf 2214731785) (lf 2214731785)) (node (lf 69823350956087) (lf 9150620994035402981440) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056419) (lf 828752500516749320) (lf 2056419) (lf 2056419)) (lf 139646432870411)) (node (node (lf 120407060603027) (lf 109955995090996) (lf 120407060603027) (lf 120407060603027)) (node (lf 48933166964805) (lf 139652607492182) (lf 48933166964805) (lf 48933166964805)) (node (lf 3449251) (lf 6494019608349008805910) (lf 3449251) (lf 3449251)) (lf 126454307012648)) (node (node (lf 1368103) (lf 100062672142390) (lf 1368103) (lf 1368103)) (node (lf 52232641470487) (lf 1130493675819008012) (lf 52232641470487) (lf 52232641470487)) (node (lf 3522869) (lf 909828291610361904) (lf 3522869) (lf 3522869)) (lf 15034122396))) (node (node (node (lf 872488965) (lf 1144019866924613672) (lf 872488965) (lf 872488965)) (node (lf 3557187603) (lf 139653010145338) (lf 3557187603) (lf 3557187603)) (node (lf 1108016365720617126) (lf 1130514568553513002) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3539327)) (node (node (lf 14161240211) (lf 954868685662060588) (lf 14161240211) (lf 14161240211)) (node (lf 106115557171377) (lf 109958277021768) (lf 106115557171377) (lf 106115557171377)) (node (lf 8523800663) (lf 7969876220142187741192) (lf 8523800663) (lf 8523800663)) (lf 116561117970443)) (node (node (lf 846763051944411276) (lf 109956934729780) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14564270279) (lf 126458467795046) (lf 14564270279) (lf 14564270279)) (node (lf 3244303) (lf 972862188887408666) (lf 3244303) (lf 3244303)) (lf 15033663540)) (node (node (lf 57727649128485) (lf 8486403093894271664182) (lf 57727649128485) (lf 57727649128485)) (node (lf 15101272265) (lf 1130488178931875862) (lf 15101272265) (lf 15101272265)) (node (lf 3440961) (lf 130854232637544) (lf 3440961) (lf 3440961)) (lf 136354072854648))) (node (node (node (lf 11074183301) (lf 14630436904) (lf 11074183301) (lf 11074183301)) (node (lf 105015777091763) (lf 8486403099391829803072) (lf 105015777091763) (lf 105015777091763)) (node (lf 1630363545428901930) (lf 134703329247300) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3489988619)) (node (node (lf 84023517546408279781031942) (lf 1026937274816561196) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 13624729795) (lf 1035937872572366920) (lf 13624729795) (lf 13624729795)) (node (lf 206716307046488) (lf 7231871351402665394188) (lf 206716307046488) (lf 206716307046488)) (lf 136347495612427)) (node (node (lf 12953329821) (lf 14630436916) (lf 12953329821) (lf 12953329821)) (node (lf 565261) (lf 9372063007504822370404) (lf 565261) (lf 565261)) (node (lf 3244315) (lf 855785095276511268) (lf 3244315) (lf 3244315)) (lf 1116992773615976502)) (node (node (lf 24741897609229) (lf 1144034164334379062) (lf 24741897609229) (lf 24741897609229)) (node (lf 140202833862875) (lf 1130496975293464602) (lf 140202833862875) (lf 140202833862875)) (node (lf 3359063) (lf 999917871512141912) (lf 3359063) (lf 3359063)) (lf 94561892663336))) (node (node (node (lf 352267) (lf 1144039658134208552) (lf 352267) (lf 352267)) (node (lf 136352328261814) (lf 1116998268757917760) (lf 136352328261814) (lf 136352328261814)) (node (lf 1958065) (lf 1130514570432561222) (lf 1958065) (lf 1958065)) (lf 123156845395979)) (node (node (lf 14563844233) (lf 9150611975841031946284) (lf 14563844233) (lf 14563844233)) (node (lf 1026937276696404162) (lf 136354073313400) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1720444884563640414) (lf 891789699013197836) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 1117018059967332363)) (node (node (lf 55528894275619) (lf 1035953265466703924) (lf 55528894275619) (lf 55528894275619)) (node (lf 14295916691) (lf 134702523547656) (lf 14295916691) (lf 14295916691)) (node (lf 3244331) (lf 972878685722574886) (lf 3244331) (lf 3244331)) (lf 123158188490816)) (node (node (lf 130303739076749) (lf 1035933474257109050) (lf 130303739076749) (lf 130303739076749)) (node (lf 15504023779) (lf 1130511269347491872) (lf 15504023779) (lf 15504023779)) (lf 3408231) (lf 15032811560)))) (node (node (node (node (lf 548871) (lf 125351036928040) (lf 548871) (lf 548871)) (node (lf 35737416605713) (lf 15033090106) (lf 35737416605713) (lf 35737416605713)) (node (lf 57731273252903) (lf 134702523793446) (lf 57731273252903) (lf 57731273252903)) (lf 3449251)) (node (node (lf 1543675923) (lf 1008906383632285740) (lf 1543675923) (lf 1543675923)) (node (lf 11732417495893935570974) (lf 9372062987713613070400) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1859763) (lf 828753600028393480) (lf 1859763) (lf 1859763)) (lf 1026920777309929483)) (node (node (lf 119857237680274) (lf 15032860724) (lf 119857237680274) (lf 119857237680274)) (node (lf 48933166964745) (lf 139653010145366) (lf 48933166964745) (lf 48933166964745)) (node (lf 3211529) (lf 8191210135125922136086) (lf 3211529) (lf 3211529)) (lf 94568469397548)) (node (node (lf 10847144904496058220550) (lf 954868686333149238) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 103367511405016791359471638) (lf 1130534357749841932) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3473719) (lf 891809490222497840) (lf 3473719) (lf 3473719)) (lf 136353670201464))) (node (node (node (lf 1409392645) (lf 123158724673576) (lf 1409392645) (lf 1409392645)) (node (lf 100067571941522) (lf 1144039658134208570) (lf 100067571941522) (lf 100067571941522)) (node (lf 57731273498665) (lf 134702523875376) (lf 57731273498665) (lf 57731273498665)) (lf 100066027552779)) (node (node (lf 151734014066692) (lf 8486367059599694495788) (lf 151734014066692) (lf 151734014066692)) (node (lf 869299194305118368) (lf 1026940575230492744) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7986667575) (lf 972852293282758664) (lf 7986667575) (lf 7986667575)) (lf 105560230330375)) (node (node (lf 4228128799) (lf 1035937872303685684) (lf 4228128799) (lf 4228128799)) (node (lf 14564270217) (lf 139652607492202) (lf 14564270217) (lf 14564270217)) (node (lf 3178773) (lf 909828290536620064) (lf 3178773) (lf 3178773)) (lf 136349911810100)) (node (node (lf 10920940888539839889416) (lf 123159530881078) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 122610245066907) (lf 1130494776001740822) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195205) (lf 7969885257028256448574) (lf 3195205) (lf 3195205)) (lf 15033663594))) (node (node (node (lf 188423) (lf 125358956118056) (lf 188423) (lf 188423)) (node (lf 101717107859607) (lf 116561118150720) (lf 101717107859607) (lf 101717107859607)) (node (lf 1941677) (lf 1130511271360757822) (lf 1941677) (lf 1941677)) (lf 14630060043)) (node (node (lf 10134659209) (lf 1035922479141011500) (lf 10134659209) (lf 10134659209)) (node (lf 15235375299) (lf 1144024264971468872) (lf 15235375299) (lf 15235375299)) (node (lf 1121531563521802424) (lf 7305676342096147333132) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 126458467762187)) (node (node (lf 2617548835) (lf 7114244148) (lf 2617548835) (lf 2617548835)) (node (lf 7449731147) (lf 1130480481410842632) (lf 7449731147) (lf 7449731147)) (node (lf 3211553) (lf 855774096133701668) (lf 3211553) (lf 3211553)) (lf 14228357178)) (node (node (lf 1351104630041640972) (lf 8486529194683838267446) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 17047486687) (lf 1130511268944838682) (lf 17047486687) (lf 17047486687)) (lf 3342681) (lf 119858310512680))) (node (node (node (lf 95118293049477) (lf 136347495776296) (lf 95118293049477) (lf 95118293049477)) (node (lf 1414164371814629418) (lf 1035947773948379200) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 974899) (lf 138001997692998) (lf 974899) (lf 974899)) (lf 94565113888779)) (node (node (lf 14564139169) (lf 9371981911925203976236) (lf 14564139169) (lf 14564139169)) (node (lf 1630279) (lf 15034122346) (lf 1630279) (lf 1630279)) (node (lf 1148555360443678942) (lf 8781650055176219508748) (lf 1148555360443678942) (lf 1148555360443678942)) (lf 1144040757645852683)) (node (node (lf 29140078338053) (lf 126450951569460) (lf 29140078338053) (lf 29140078338053)) (node (lf 119311307530437) (lf 1130511267736879112) (lf 119311307530437) (lf 119311307530437)) (node (lf 3391789) (lf 7305766428382346068006) (lf 3391789) (lf 3391789)) (lf 1116998271174115392)) (node (node (lf 8707709976289488486540) (lf 109956934729786) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15504007331) (lf 1130525562998865952) (lf 15504007331) (lf 15504007331)) (lf 3359083) (lf 136347495333928)))) (node (node (node (node (lf 1204357) (lf 139646432919592) (lf 1204357) (lf 1204357)) (node (lf 1369129474381381648) (lf 126458467762234) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 108203214782563847118798886) (lf 1130514568285077542) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3187075)) (node (node (lf 5570224147) (lf 900814488306401324) (lf 5570224147) (lf 5570224147)) (node (lf 17114341567) (lf 1026937276695609416) (lf 17114341567) (lf 17114341567)) (node (lf 2007269) (lf 7305703361494888349704) (lf 2007269) (lf 2007269)) (lf 14227554315)) (node (node (lf 103914654638235) (lf 116561117970484) (lf 103914654638235) (lf 103914654638235)) (node (lf 57729259970569) (lf 125359359737956) (lf 57729259970569) (lf 57729259970569)) (node (lf 3326217) (lf 7453223280784909303834) (lf 3326217) (lf 3326217)) (lf 1116987276057837612)) (node (node (lf 126456052375714) (lf 8412580088802280210486) (lf 126456052375714) (lf 126456052375714)) (node (lf 1549304248486510664) (lf 1130494775867523092) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3440955) (lf 909831590682116158) (lf 3440955) (lf 3440955)) (lf 126454307012694))) (node (node (node (lf 4630814725) (lf 1117002666804314152) (lf 4630814725) (lf 4630814725)) (node (lf 169328347742228) (lf 136347495776314) (lf 169328347742228) (lf 169328347742228)) (node (lf 66527500738633) (lf 1130512369932877872) (lf 66527500738633) (lf 66527500738633)) (lf 14228357131)) (node (node (lf 14295474325) (lf 900814489246040108) (lf 14295474325) (lf 14295474325)) (node (lf 4765294659) (lf 1035951073020133448) (lf 4765294659) (lf 4765294659)) (node (lf 17114783975) (lf 8781325796003048243212) (lf 17114783975) (lf 17114783975)) (lf 1035937872303685643)) (node (node (lf 6375596059) (lf 14227783732) (lf 6375596059) (lf 6375596059)) (node (lf 14631395522) (lf 1144039664711090276) (lf 14631395522) (lf 14631395522)) (node (lf 3162391) (lf 972865487422292000) (lf 3162391) (lf 3162391)) (lf 900819991501799478)) (node (node (lf 10994520700901422022666) (lf 1144030865799495734) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1126021967331868826) (lf 1130512368188047382) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3260743) (lf 972881980096708670) (lf 3260743) (lf 3260743)) (lf 1117018062383415396))) (node (node (node (lf 40134926016521) (lf 125359358771240) (lf 40134926016521) (lf 40134926016521)) (node (lf 9076653869361651925158) (lf 1035944475413495872) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 61030076833871) (lf 1130525565012131902) (lf 61030076833871) (lf 61030076833871)) (lf 126450682626055)) (node (node (lf 12416458903) (lf 119858311020588) (lf 12416458903) (lf 12416458903)) (node (lf 11953940559313576148996) (lf 125358553464918) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2056429) (lf 909828289194442764) (lf 2056429) (lf 2056429)) (lf 125359358771211)) (node (node (lf 11476967587) (lf 14630600756) (lf 11476967587) (lf 11476967587)) (node (lf 1843401) (lf 1130485978969063432) (lf 1843401) (lf 1843401)) (node (lf 3227943) (lf 828755801064947750) (lf 3227943) (lf 3227943)) (lf 125354795368506)) (node (node (lf 103915460059301) (lf 1144014369366818870) (lf 103915460059301) (lf 103915460059301)) (node (lf 15101321377) (lf 1130525562596212762) (lf 15101321377) (lf 15101321377)) (lf 3514795) (lf 94565113888808))) (node (node (node (lf 139275) (lf 94561892728876) (lf 139275) (lf 139275)) (node (lf 12953559213) (lf 1026943873228505152) (lf 12953559213) (lf 12953559213)) (node (lf 2023669) (lf 1130534361910591562) (lf 2023669) (lf 2023669)) (lf 105557411659787)) (node (node (lf 972878685320429716) (lf 900819985864507444) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 98531217785703672605851654) (lf 1117018066141511780) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 3187075) (lf 7453340371076686266388) (lf 3187075) (lf 3187075)) (lf 10469408808)) (node (node (lf 125905692565667) (lf 1144050653250650164) (lf 125905692565667) (lf 125905692565667)) (node (lf 9002984002601856041108) (lf 1103500665089097736) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3211569) (lf 891803992664358950) (lf 3211569) (lf 3211569)) (lf 119860190478408)) (node (node (lf 1450151) (lf 1035937872303685690) (lf 1450151) (lf 1450151)) (node (lf 1603338648727339076) (lf 1130496975964553252) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3539307) (lf 900819985864507432)))) (node (node (node (node (lf 1597587) (lf 119859652853800) (lf 1597587) (lf 1597587)) (node (lf 1466419) (lf 125359358771258) (lf 1466419) (lf 1466419)) (node (lf 1108016365720846534) (lf 1130534359494672422) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3383707)) (node (node (lf 10403111059) (lf 1026915279751823404) (lf 10403111059) (lf 10403111059)) (node (lf 35738356162593) (lf 1144030867007455304) (lf 35738356162593) (lf 35738356162593)) (node (lf 8121147495) (lf 7305766411889671651336) (lf 8121147495) (lf 8121147495)) (lf 7114014731)) (node (node (lf 103914654638221) (lf 1026926274868150324) (lf 103914654638221) (lf 103914654638221)) (node (lf 12101532535098123534344) (lf 139653010899070) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 3260685) (lf 909828290133966874) (lf 3260685) (lf 3260685)) (lf 109961632350260)) (node (node (lf 26940786663433) (lf 954873084379725878) (lf 26940786663433) (lf 26940786663433)) (node (lf 15101272277) (lf 1130514567077117972) (lf 15101272277) (lf 15101272277)) (node (lf 3277119) (lf 108864000032838) (lf 3277119) (lf 3277119)) (lf 15034171548))) (node (node (node (lf 13221568645) (lf 125358553464872) (lf 13221568645) (lf 13221568645)) (node (lf 11437512784544503578662) (lf 900825484362317888) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 61030076801067) (lf 134701986414640) (lf 61030076801067) (lf 61030076801067)) (lf 126454307012619)) (node (node (lf 47832447049751) (lf 9150485875051465343020) (lf 47832447049751) (lf 47832447049751)) (node (lf 13356277955) (lf 8486529204579442917448) (lf 13356277955) (lf 13356277955)) (node (lf 2039929) (lf 7231862344203410636812) (lf 2039929) (lf 2039929)) (lf 14227947531)) (node (node (lf 1318945) (lf 126458065109044) (lf 1318945) (lf 1318945)) (node (lf 14631395522) (lf 1035953265735155812) (lf 14631395522) (lf 14631395522)) (node (lf 3293463) (lf 828755800930730020) (lf 3293463) (lf 3293463)) (lf 123157517402166)) (node (node (lf 11544125602) (lf 1144014369366655030) (lf 11544125602) (lf 11544125602)) (node (lf 69825364418639) (lf 1130534358420930582) (lf 69825364418639) (lf 69825364418639)) (node (lf 3490121) (lf 972885278631592004) (lf 3490121) (lf 3490121)) (lf 139648446742634))) (node (node (node (lf 9740205152082650513412) (lf 139653010145320) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12953526455) (lf 123158187917376) (lf 12953526455) (lf 12953526455)) (node (lf 17114718439) (lf 1103492972534120516) (lf 17114718439) (lf 17114718439)) (lf 94561490010123)) (node (node (lf 14564139159) (lf 1117015864433901612) (lf 14564139159) (lf 14564139159)) (node (lf 125908377215173) (lf 139652204838998) (lf 125908377215173) (lf 125908377215173)) (node (lf 1941693) (lf 8781505939988143390732) (lf 1941693) (lf 1941693)) (lf 139653010145291)) (node (node (lf 15235113123) (lf 126458870415412) (lf 15235113123) (lf 15235113123)) (node (lf 5839151123) (lf 1130493675550572552) (lf 5839151123) (lf 5839151123)) (node (lf 3457321) (lf 855785095410728998) (lf 3457321) (lf 3457321)) (lf 139648446742586)) (node (node (lf 97318390243469) (lf 105558888153146) (lf 97318390243469) (lf 97318390243469)) (node (lf 6913040483) (lf 1130496975696117792) (lf 6913040483) (lf 6913040483)) (lf 3457381) (lf 105557411659816))) (node (node (node (lf 9961593097067841011718) (lf 119858310578220) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 1564735) (lf 1026926275271098432) (lf 1564735) (lf 1564735)) (node (lf 2056439) (lf 1130534363252768862) (lf 2056439) (lf 2056439)) (lf 14630158343)) (node (node (lf 1269787) (lf 123157516566580) (lf 1269787) (lf 1269787)) (node (lf 126457260597442) (lf 136353669906538) (lf 126457260597442) (lf 126457260597442)) (node (lf 3260675) (lf 6272631657866327261206) (lf 3260675) (lf 3260675)) (lf 10469687336)) (node (node (lf 1026915284114751620) (lf 119858981716022) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48934106587159) (lf 134699302060040) (lf 48934106587159) (lf 48934106587159)) (node (lf 3375413) (lf 999900283755282474) (lf 3375413) (lf 3375413)) (lf 1117002669220626504)) (node (node (lf 1564843) (lf 14227783738) (lf 1564843) (lf 1564843)) (node (lf 1603338648727093284) (lf 1130507971080994852) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3482023) (lf 1035927976698888232))))) (node (node (node (node (node (lf 155653) (lf 14227554344) (lf 155653) (lf 155653)) (node (lf 1071961176731369638) (lf 14227947578) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1892455) (lf 1130534359360454692) (lf 1892455) (lf 1892455)) (lf 3375481)) (node (node (lf 3288473609) (lf 1116987273641361452) (lf 3288473609) (lf 3288473609)) (node (lf 69823350956063) (lf 9371981922920320254016) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056403) (lf 7231862342004387381256) (lf 2056403) (lf 2056403)) (lf 100059450884107)) (node (node (lf 10470252690) (lf 14227554356) (lf 10470252690) (lf 10470252690)) (node (lf 57729259987013) (lf 125359358771286) (lf 57729259987013) (lf 57729259987013)) (node (lf 3547567) (lf 101165136936982) (lf 3547567) (lf 3547567)) (lf 10469851176)) (node (node (lf 56628540153895) (lf 1116992771199549494) (lf 56628540153895) (lf 56628540153895)) (node (lf 47834326425623) (lf 1130494775330652172) (lf 47834326425623) (lf 47834326425623)) (node (lf 3359031) (lf 101166881767472) (lf 3359031) (lf 3359031)) (lf 125358553923684))) (node (node (node (lf 1409359877) (lf 116561654906920) (lf 1409359877) (lf 1409359877)) (node (lf 3959873587) (lf 1035953265466703930) (lf 3959873587) (lf 3959873587)) (node (lf 9076870067985174806694) (lf 1130525563669954602) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 10469310475)) (node (node (lf 7748434236364146507923) (lf 981890283426283564) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115557171361) (lf 1117002666804428872) (lf 106115557171361) (lf 106115557171361)) (node (lf 8523800631) (lf 882780300735184904) (lf 8523800631) (lf 8523800631)) (lf 105558888153099)) (node (node (lf 846764701413179532) (lf 119860189790260) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 13490512009) (lf 1117019166055792742) (lf 13490512009) (lf 13490512009)) (node (lf 3260687) (lf 7231862355198526914592) (lf 3260687) (lf 3260687)) (lf 125354795368500)) (node (node (lf 57727112224777) (lf 900819988146356278) (lf 57727112224777) (lf 57727112224777)) (node (lf 16711950553) (lf 1130491477466808342) (lf 16711950553) (lf 16711950553)) (node (lf 3522881) (lf 7305793463174249873470) (lf 3522881) (lf 3522881)) (lf 139652607737982))) (node (node (node (lf 13221666949) (lf 125351037157416) (lf 13221666949) (lf 13221666949)) (node (lf 101717107957927) (lf 900825485704495168) (lf 101717107957927) (lf 101717107957927)) (node (lf 1630361895557480490) (lf 138002266783818) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3892641803)) (node (node (lf 12282159251) (lf 1117009267364134956) (lf 12282159251) (lf 12282159251)) (node (lf 14161600707) (lf 9150620998433449492552) (lf 14161600707) (lf 14161600707)) (node (lf 136905708437720) (lf 8191102043237306908684) (lf 136905708437720) (lf 136905708437720)) (lf 15034171399)) (node (node (lf 15100813469) (lf 15033090100) (lf 15100813469) (lf 15100813469)) (node (lf 182523896823820) (lf 1117019159479009382) (lf 182523896823820) (lf 182523896823820)) (node (lf 3277083) (lf 882806693040783396) (lf 3277083) (lf 3277083)) (lf 1144014371380248630)) (node (node (lf 26941055082509) (lf 1026943872557416502) (lf 26941055082509) (lf 26941055082509)) (node (lf 15034212570) (lf 1130500273828397082) (lf 15034212570) (lf 15034212570)) (lf 3178841) (lf 864785690750451752))) (node (node (node (lf 614411) (lf 126450951569448) (lf 614411) (lf 614411)) (node (lf 34638576115755) (lf 1144019866924793920) (lf 34638576115755) (lf 34638576115755)) (node (lf 1941681) (lf 1103500669249847366) (lf 1941681) (lf 1941681)) (lf 1026915279751708679)) (node (node (lf 14564139157) (lf 9371972904725949218860) (lf 14564139157) (lf 14564139157)) (node (lf 954873085387358340) (lf 139652608196734) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1720444884563640382) (lf 8781541968785162420236) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 1144039658134208523)) (node (node (lf 29140078370853) (lf 125351439925300) (lf 29140078370853) (lf 29140078370853)) (node (lf 14698569923) (lf 138001058430984) (lf 14698569923) (lf 14698569923)) (node (lf 3309867) (lf 999900283486847014) (lf 3309867) (lf 3309867)) (lf 1026926278626541632)) (node (node (lf 6936768500368374268044) (lf 105560230330426) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15369789635) (lf 1130512368859136032) (lf 15369789635) (lf 15369789635)) (lf 3424615) (lf 125351036878888)))) (node (node (node (node (lf 286739) (lf 126450682773544) (lf 286739) (lf 286739)) (node (lf 35737416572945) (lf 139646433148986) (lf 35737416572945) (lf 35737416572945)) (node (lf 61029808365607) (lf 138001058676774) (lf 61029808365607) (lf 61029808365607)) (lf 3473785)) (node (node (lf 1812111379) (lf 8412535047308448284716) (lf 1812111379) (lf 1812111379)) (node (lf 11732696719620923899934) (lf 116561655021640) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 1728691) (lf 7305658325498614562824) (lf 1728691) (lf 1728691)) (lf 1035927976698888203)) (node (node (lf 14631002258) (lf 125351036928052) (lf 14631002258) (lf 14631002258)) (node (lf 57729259986953) (lf 1035953265466703958) (lf 57729259986953) (lf 57729259986953)) (node (lf 3227913) (lf 855766399552307222) (lf 3227913) (lf 3227913)) (lf 116559776546860)) (node (node (lf 10847144912192706764806) (lf 864791189785149494) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1777753) (lf 1130485979774369812) (lf 1777753) (lf 1777753)) (node (lf 3522871) (lf 972874283515314224) (lf 3522871) (lf 3522871)) (lf 139652205084798))) (node (node (node (lf 4630618117) (lf 1026930672914726952) (lf 4630618117) (lf 4630618117)) (node (lf 169328347856932) (lf 126450951569466) (lf 169328347856932) (lf 169328347856932)) (node (lf 66527500755017) (lf 138001058758704) (lf 66527500755017) (lf 66527500755017)) (lf 10469457931)) (node (node (lf 1243022085866012676) (lf 864785693569187884) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 869299194305052832) (lf 1117012567778066504) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 17114800375) (lf 6051207673089068548108) (lf 17114800375) (lf 17114800375)) (lf 1116998268757737483)) (node (node (lf 6375612447) (lf 109958276907060) (lf 6375612447) (lf 6375612447)) (node (lf 972888033719779464) (lf 1144050659424714872) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 3195157) (lf 101165808025632) (lf 3195157) (lf 3195157)) (lf 139648446742580)) (node (node (lf 10920940892388331913224) (lf 1026937275487649846) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 122610245001371) (lf 1130496975025029142) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162439) (lf 8191246185913173721150) (lf 3162439) (lf 3162439)) (lf 136354475507832))) (node (node (node (lf 319495) (lf 14630600744) (lf 319495) (lf 319495)) (node (lf 135802102669463) (lf 119860996079680) (lf 135802102669463) (lf 135802102669463)) (node (lf 15906676909) (lf 1130512370872401982) (lf 15906676909) (lf 15906676909)) (lf 15032713227)) (node (node (lf 12416376981) (lf 123159933452332) (lf 12416376981) (lf 12416376981)) (node (lf 8338874188302428700867) (lf 9372062992111659581512) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136905573990584) (lf 7453250294686092181516) (lf 136905573990584) (lf 136905573990584)) (lf 14630600715)) (node (node (lf 2885984291) (lf 15034171444) (lf 2885984291) (lf 2885984291)) (node (lf 6375989319) (lf 1103463281693196296) (lf 6375989319) (lf 6375989319)) (node (lf 3244321) (lf 882795693897973796) (lf 3244321) (lf 3244321)) (lf 10469687354)) (node (node (lf 1351106279510409228) (lf 1026920777712959542) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 17047478490) (lf 1130512368456482842) (lf 17047478490) (lf 17047478490)) (lf 3211615) (lf 123156845396008))) (node (node (node (lf 94568470126724) (lf 139646433312808) (lf 94568470126724) (lf 94568470126724)) (node (lf 1414164371814629402) (lf 119859653197888) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 811059) (lf 1130534361642156102) (lf 811059) (lf 811059)) (lf 1116987273641295883)) (node (node (lf 14564139145) (lf 1116987273641803820) (lf 14564139145) (lf 14564139145)) (node (lf 56630687899719) (lf 136354475966584) (lf 56630687899719) (lf 56630687899719)) (node (lf 1148555360443678910) (lf 7231862348601457147924) (lf 1148555360443678910) (lf 1148555360443678910)) (lf 136347495776267)) (node (node (lf 55528894341157) (lf 1117019159478976564) (lf 55528894341157) (lf 55528894341157)) (node (lf 119311307415701) (lf 1103490769484300296) (lf 119311307415701) (lf 119311307415701)) (node (lf 3457325) (lf 7969849215037097885734) (lf 3457325) (lf 3457325)) (lf 1144019868938387520)) (node (node (lf 8707709974640019669132) (lf 119860189790266) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1876069) (lf 137999447556128) (lf 1876069) (lf 1876069)) (lf 3391851) (lf 139646432870440)))) (node (node (node (node (lf 1335429) (lf 900825483422728232) (lf 1335429) (lf 1335429)) (node (lf 1450157) (lf 14630600762) (lf 1450157) (lf 1450157)) (node (lf 108203214755541699262988326) (lf 1130525563401519142) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3219847)) (node (node (lf 10134659219) (lf 116559775744044) (lf 10134659219) (lf 10134659219)) (node (lf 17114325175) (lf 1035944475950366792) (lf 17114325175) (lf 17114325175)) (node (lf 2007253) (lf 792708308187611144) (lf 2007253) (lf 2007253)) (lf 15032860683)) (node (node (lf 86322065875085) (lf 105558888153140) (lf 86322065875085) (lf 86322065875085)) (node (lf 57730333745161) (lf 126458871365734) (lf 57730333745161) (lf 57730333745161)) (node (lf 3178765) (lf 828753601236353050) (lf 3178765) (lf 3178765)) (lf 1144008873822109740)) (node (node (lf 26940786663461) (lf 8486367065097252634678) (lf 26940786663461) (lf 26940786663461)) (node (lf 1549304248486510664) (lf 1130496974890811412) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3473723) (lf 972881985465417790) (lf 3473723) (lf 3473723)) (lf 10469851222))) (node (node (node (lf 9463472261) (lf 1144024264971190312) (lf 9463472261) (lf 9463472261)) (node (lf 1499191) (lf 139646433312826) (lf 1499191) (lf 1499191)) (node (lf 66527500738601) (lf 1130514568956166192) (lf 66527500738601) (lf 66527500738601)) (lf 14631010315)) (node (node (lf 14295408773) (lf 1008916279237083180) (lf 14295408773) (lf 14295408773)) (node (lf 5033730115) (lf 123158724952136) (lf 5033730115) (lf 5033730115)) (node (lf 17114783927) (lf 6272586616372495335436) (lf 17114783927) (lf 17114783927)) (lf 14227783691)) (node (node (lf 4228112407) (lf 14631469108) (lf 4228112407) (lf 4228112407)) (node (lf 1663170) (lf 126458870448230) (lf 1663170) (lf 1663170)) (node (lf 3211543) (lf 6494001601647080685604) (lf 3211543) (lf 3211543)) (lf 116560447635510)) (node (node (lf 10994736873683535806474) (lf 123157516828726) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1126021967331803290) (lf 1130514567211335702) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3293511) (lf 7969885260326791331908) (lf 3293511) (lf 3293511)) (lf 1144039660147687524))) (node (node (node (lf 9740061023700435124228) (lf 126458870415400) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 9076653869361651925142) (lf 116561118314560) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69826438324303) (lf 138001460822078) (lf 69826438324303) (lf 69826438324303)) (lf 126450682626059)) (node (node (lf 14563942551) (lf 1117012565899018284) (lf 14563942551) (lf 14563942551)) (node (lf 117111478853827) (lf 126458065109078) (lf 117111478853827) (lf 117111478853827)) (node (lf 2056381) (lf 101164465848332) (lf 2056381) (lf 2056381)) (lf 126458870415371)) (node (node (lf 12013838499) (lf 136354072559668) (lf 12013838499) (lf 12013838499)) (node (lf 1835208) (lf 1130488177992351752) (lf 1835208) (lf 1835208)) (node (lf 3260711) (lf 828759099599880230) (lf 3260711) (lf 3260711)) (lf 126454307012666)) (node (node (lf 95119232770189) (lf 9372062982216054931510) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101272225) (lf 137999044902938) (lf 15101272225) (lf 15101272225)) (lf 3375461) (lf 1116987273641295912))) (node (node (node (lf 253969) (lf 864785690750517292) (lf 253969) (lf 253969)) (node (lf 12953559197) (lf 123158188081216) (lf 12953559197) (lf 12953559197)) (node (lf 2056437) (lf 134704670769240) (lf 2056437) (lf 2056437)) (lf 109955995041803)) (node (node (lf 972878684649324680) (lf 116560446799924) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 98531217821732469624815622) (lf 1144039663905783908) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 3195139) (lf 7010456384819777716246) (lf 3195139) (lf 3195139)) (lf 100066027552808)) (node (node (lf 125905692565637) (lf 900819985864540214) (lf 125905692565637) (lf 125905692565637)) (node (lf 1098995421161226388) (lf 1130522262853320712) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3244337) (lf 972868785957175334) (lf 3244337) (lf 3244337)) (lf 123158725361736)) (node (node (lf 1564849) (lf 109958276907066) (lf 1564849) (lf 1564849)) (node (lf 1603338648727339044) (lf 1130500274499485732) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3285391) (lf 116560446799912)))) (node (node (node (node (lf 1597603) (lf 1026926274868150312) (lf 1597603) (lf 1597603)) (node (lf 3691421747) (lf 126458870415418) (lf 3691421747) (lf 3691421747)) (node (lf 1108016365720846502) (lf 1130500274902138922) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3408255)) (node (node (lf 12013723795) (lf 1035922479140782124) (lf 12013723795) (lf 12013723795)) (node (lf 175926223028272) (lf 123158724788296) (lf 175926223028272) (lf 175926223028272)) (node (lf 8121147479) (lf 7969849198544423469064) (lf 8121147479) (lf 8121147479)) (lf 136347495383051)) (node (node (lf 720662262378037388) (lf 1035933474257109044) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12101532535098123517960) (lf 1035953273251348580) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 3293453) (lf 101165405372442) (lf 3293453) (lf 3293453)) (lf 14228357172)) (node (node (lf 57727649128487) (lf 900819986804178998) (lf 57727649128487) (lf 57727649128487)) (node (lf 136903762026697) (lf 134700107366420) (lf 136903762026697) (lf 136903762026697)) (node (lf 3350935) (lf 1071965575314260038) (lf 3350935) (lf 3350935)) (lf 125358956576868))) (node (node (node (lf 10000375941) (lf 126458065109032) (lf 10000375941) (lf 10000375941)) (node (lf 11437512784544503578646) (lf 981894682815037504) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 61030076604459) (lf 138000521297968) (lf 61030076604459) (lf 61030076604459)) (lf 10469851143)) (node (node (lf 10256632915856606773254) (lf 9371846803936382615596) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 13624713411) (lf 1026930673317609544) (lf 13624713411) (lf 13624713411)) (node (lf 1693419988264484952) (lf 6272640659568023879692) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 136353669906443)) (node (node (lf 1297071879269629968) (lf 14227947572) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 614469) (lf 9150621013826612281444) (lf 614469) (lf 614469)) (node (lf 3326231) (lf 7231889378995314442276) (lf 3326231) (lf 3326231)) (lf 1026920781068402742)) (node (node (lf 1417261) (lf 123159933534262) (lf 1417261) (lf 1417261)) (node (lf 1576312102153994270) (lf 1130491477735243802) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3195211) (lf 8781650085962545086532) (lf 3195211) (lf 3195211)) (lf 1144050655263965304))) (node (node (node (lf 13422895236) (lf 1035953265466703912) (lf 13422895236) (lf 13422895236)) (node (lf 136902151184567) (lf 1026926274868330560) (lf 136902151184567) (lf 136902151184567)) (node (lf 1958119) (lf 1103500669115629636) (lf 1958119) (lf 1958119)) (lf 94561892663307)) (node (node (lf 10805747849) (lf 1144037462198173740) (lf 10805747849) (lf 10805747849)) (node (lf 117111478853765) (lf 15034171604) (lf 117111478853765) (lf 117111478853765)) (node (lf 137455329968316) (lf 7305793435686459179020) (lf 137455329968316) (lf 137455329968316)) (lf 1035953265466703879)) (node (node (lf 8338730055520019054755) (lf 15033253940) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1522263958621798418) (lf 1130494775062216712) (lf 1522263958621798418) (lf 1522263958621798418)) (node (lf 3522857) (lf 882806693175001126) (lf 3522857) (lf 3522857)) (lf 900825489059938368)) (node (node (lf 130304007577765) (lf 119859652853818) (lf 130304007577765) (lf 130304007577765)) (node (lf 7181475939) (lf 1130500274231050272) (lf 7181475939) (lf 7181475939)) (lf 3506533) (lf 109955995041832))) (node (node (node (lf 1140957193) (lf 123156845461548) (lf 1140957193) (lf 1140957193)) (node (lf 35738356244535) (lf 9150611986836148224064) (lf 35738356244535) (lf 35738356244535)) (node (lf 2023651) (lf 138004682096744) (lf 2023651) (lf 2023651)) (lf 125351036878859)) (node (node (lf 1270031589404983306) (lf 1026920777309929524) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 15436677319) (lf 1144050659022061688) (lf 15436677319) (lf 15436677319)) (node (lf 3285391) (lf 6493992586751244533782) (lf 3285391) (lf 3285391)) (lf 14631010344)) (node (node (lf 125355399856260) (lf 123157516599350) (lf 125355399856260) (lf 125355399856260)) (node (lf 52232775721031) (lf 137997836943368) (lf 52232775721031) (lf 52232775721031)) (node (lf 3391797) (lf 101166479114282) (lf 3391797) (lf 3391797)) (lf 1144024266984898632)) (node (node (lf 1958059) (lf 14631469114) (lf 1958059) (lf 1958059)) (node (lf 1099008066820260036) (lf 1103489671851704356) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3359091) (lf 100062672109608))))) (node (node (node (node (node (lf 286725) (lf 14630207528) (lf 286725) (lf 286725)) (node (lf 1450033) (lf 136353669906490) (lf 1450033) (lf 1450033)) (node (lf 61029942616135) (lf 1130496976098770982) (lf 61029942616135) (lf 61029942616135)) (lf 3408249)) (node (node (lf 3288604689) (lf 1144008871808237612) (lf 3288604689) (lf 3288604689)) (node (lf 69823216705591) (lf 1116998268758081600) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056371) (lf 738665112659066888) (lf 2056371) (lf 2056371)) (lf 116560446799883)) (node (node (lf 119857237680274) (lf 5771837492) (lf 119857237680274) (lf 119857237680274)) (node (lf 40136939708425) (lf 126458870415446) (lf 40136939708425) (lf 40136939708425)) (node (lf 3383707) (lf 7305766419586253045782) (lf 3383707) (lf 3383707)) (lf 136349911810088)) (node (node (lf 56628540137507) (lf 1144014369366425654) (lf 56628540137507) (lf 56628540137507)) (node (lf 52232641372183) (lf 1130496974353940492) (lf 52232641372183) (lf 52232641372183)) (node (lf 3408183) (lf 7969849220534656024624) (lf 3408183) (lf 3408183)) (lf 126458065551462))) (node (node (node (lf 2483101701) (lf 109956934729768) (lf 2483101701) (lf 2483101701)) (node (lf 12282388643) (lf 125351439925306) (lf 12282388643) (lf 12282388643)) (node (lf 66527500755045) (lf 138000118644778) (lf 66527500755045) (lf 66527500755045)) (lf 94568469331979)) (node (node (lf 1220629) (lf 1008911881190506540) (lf 1220629) (lf 1220629)) (node (lf 106115288670369) (lf 1144024264971305032) (lf 106115288670369) (lf 106115288670369)) (node (lf 7986798679) (lf 7969885227341442498568) (lf 7986798679) (lf 7986798679)) (lf 123158187737099)) (node (node (lf 2214846491) (lf 123158724673588) (lf 2214846491) (lf 2214846491)) (node (lf 14564270277) (lf 1144040763820064870) (lf 14564270277) (lf 14564270277)) (node (lf 3293455) (lf 828753601639006240) (lf 3293455) (lf 3293455)) (lf 126454307012660)) (node (node (lf 57727649128457) (lf 9371846809433940754486) (lf 57727649128457) (lf 57727649128457)) (node (lf 16711885001) (lf 1103472078725873686) (lf 16711885001) (lf 16711885001)) (node (lf 3547567) (lf 7969876249829001691198) (lf 3547567) (lf 3547567)) (lf 125359359230052))) (node (node (node (lf 13221798021) (lf 126450683002920) (lf 13221798021) (lf 13221798021)) (node (lf 101717107957911) (lf 9150485886046581620800) (lf 101717107957911) (lf 101717107957911)) (node (lf 13355938164155175485482) (lf 16443179112) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 105557411561483)) (node (node (lf 12215050386) (lf 1144030865128407084) (lf 12215050386) (lf 12215050386)) (node (lf 15235342531) (lf 9371981927318366765128) (lf 15235342531) (lf 15235342531)) (node (lf 136905708437688) (lf 828755799320117260) (lf 136905708437688) (lf 136905708437688)) (lf 15034171403)) (node (node (lf 123708011454621) (lf 125351037157428) (lf 123708011454621) (lf 123708011454621)) (node (lf 5302214727) (lf 9372063008604333998182) (lf 5302214727) (lf 5302214727)) (node (lf 3293467) (lf 891813892295540772) (lf 3293467) (lf 3293467)) (lf 105563585773626)) (node (node (lf 11068262641749675245580) (lf 123157516992566) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 139653010940122) (lf 138001058578458) (lf 139653010940122) (lf 139653010940122)) (lf 3227993) (lf 900814488306286632))) (node (node (node (lf 1155085) (lf 1117019159478976552) (lf 1155085) (lf 1155085)) (node (lf 34638576050203) (lf 123159933616192) (lf 34638576050203) (lf 34638576050203)) (node (lf 15973843120) (lf 1130525565549002822) (lf 15973843120) (lf 15973843120)) (lf 1026915279751708683)) (node (node (lf 12416458889) (lf 1035922479409578028) (lf 12416458889) (lf 12416458889)) (node (lf 1026930679425286276) (lf 125359359688804) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1720444884563509310) (lf 909804097522712588) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 126450951569419)) (node (node (lf 55528357437477) (lf 1117018059967332404) (lf 55528357437477) (lf 55528357437477)) (node (lf 14698569875) (lf 1130507969201946632) (lf 14698569875) (lf 14698569875)) (node (lf 3326251) (lf 101166210678822) (lf 3326251) (lf 3326251)) (lf 1035933477881299008)) (node (node (lf 8707709976289488486564) (lf 1116998268757737530) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15369789603) (lf 1130514567882424352) (lf 15369789603) (lf 15369789603)) (lf 3457383) (lf 126450682724392)))) (node (node (node (node (lf 548883) (lf 7114014760) (lf 548883) (lf 548883)) (node (lf 1369121227708629008) (lf 15034171450) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 61029808136231) (lf 1130507971215212582) (lf 61029808136231) (lf 61029808136231)) (lf 3506553)) (node (node (lf 5570207763) (lf 8486322023603420708908) (lf 5570207763) (lf 5570207763)) (node (lf 12953575607) (lf 119860996145224) (lf 12953575607) (lf 12953575607)) (node (lf 9224480056518695862450) (lf 747672311913824264) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1144014369366392843)) (node (node (lf 88521223397525) (lf 7114014772) (lf 88521223397525) (lf 88521223397525)) (node (lf 57730333745221) (lf 126450951569494) (lf 57730333745221) (lf 57730333745221)) (node (lf 3260681) (lf 891795196571336726) (lf 3260681) (lf 3260681)) (lf 123156846313516)) (node (node (lf 127005875298467) (lf 981890284097372214) (lf 127005875298467) (lf 127005875298467)) (node (lf 66526426882121) (lf 1130488178797658132) (lf 66526426882121) (lf 66526426882121)) (node (lf 3359035) (lf 882809992917844030) (lf 3359035) (lf 3359035)) (lf 14631010390))) (node (node (node (lf 2483200005) (lf 1035937872303685672) (lf 2483200005) (lf 2483200005)) (node (lf 169328347856916) (lf 1117019159478976570) (lf 169328347856916) (lf 169328347856916)) (node (lf 66527500754985) (lf 1130507971886301232) (lf 66527500754985) (lf 66527500754985)) (lf 105563585773579)) (node (node (lf 14295408787) (lf 9150449846254446313516) (lf 14295408787) (lf 14295408787)) (node (lf 869298094524989600) (lf 1144034165542338632) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 16712130791) (lf 6272568601973985820684) (lf 16712130791) (lf 16712130791)) (lf 1144019866924613643)) (node (node (lf 2080595991) (lf 1117002666804314164) (lf 2080595991) (lf 2080595991)) (node (lf 1663051) (lf 1035953273654001764) (lf 1663051) (lf 1663051)) (node (lf 3227925) (lf 7453340377673756033056) (lf 3227925) (lf 3227925)) (lf 100066027585590)) (node (node (lf 1400875) (lf 1035944474742407222) (lf 1400875) (lf 1400875)) (node (lf 120410684874907) (lf 1130500273559961622) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211591) (lf 891817186803892286) (lf 3211591) (lf 3211591)) (lf 139653010391166))) (node (node (node (lf 581639) (lf 136354072559656) (lf 581639) (lf 581639)) (node (lf 105015642841239) (lf 123159530963008) (lf 105015642841239) (lf 105015642841239)) (node (lf 1957999) (lf 1130514569895690302) (lf 1957999) (lf 1957999)) (lf 125351036780551)) (node (node (lf 14563860629) (lf 1026940573351444524) (lf 14563860629) (lf 14563860629)) (node (lf 1613893) (lf 14631469142) (lf 1613893) (lf 1613893)) (node (lf 2089211) (lf 8191120057635816423436) (lf 2089211) (lf 2089211)) (lf 136354072559627)) (node (node (lf 2886000675) (lf 125358956118068) (lf 2886000675) (lf 2886000675)) (node (lf 7449731143) (lf 1130484879457419272) (lf 7449731143) (lf 7449731143)) (node (lf 3277089) (lf 891802893152731172) (lf 3277089) (lf 3277089)) (lf 14631010362)) (node (node (lf 97318390292645) (lf 9371972910223507357750) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101321433) (lf 1130514567479771162) (lf 15101321433) (lf 15101321433)) (lf 3277151) (lf 1026915279751708712))) (node (node (node (lf 10470137988) (lf 1144050653250650152) (lf 10470137988) (lf 10470137988)) (node (lf 1414164371814563866) (lf 1117012567241195584) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 679987) (lf 1130522267282505802) (lf 679987) (lf 679987)) (lf 1144008871808172043)) (node (node (lf 828750302433935496) (lf 1144008871808679980) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 56630687948871) (lf 139653010849918) (lf 56630687948871) (lf 56630687948871)) (node (lf 1148555360443547838) (lf 828753600833699860) (lf 1148555360443547838) (lf 1148555360443547838)) (lf 139646433312779)) (node (node (lf 55528894275589) (lf 136347495776308) (lf 55528894275589) (lf 55528894275589)) (node (lf 1098997070630109380) (lf 1130512367248523272) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3522861) (lf 855775195645329446) (lf 3522861) (lf 3522861)) (lf 116561655595080)) (node (node (lf 8707709976289488437388) (lf 123158724673594) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 55531981545509) (lf 1130534359092019232) (lf 55531981545509) (lf 55531981545509)) (lf 3441003) (lf 100059450884136)))) (node (node (node (node (lf 1597573) (lf 116561117970472) (lf 1597573) (lf 1597573)) (node (lf 1581233) (lf 136354072559674) (lf 1581233) (lf 1581233)) (node (lf 131407143526567) (lf 134701315325990) (lf 131407143526567) (lf 131407143526567)) (lf 3416479)) (node (node (lf 10403094675) (lf 119858310627372) (lf 10403094675) (lf 10403094675)) (node (lf 139650863194294) (lf 116561655185480) (lf 139650863194294) (lf 139650863194294)) (node (lf 2023543) (lf 101164197412872) (lf 2023543) (lf 2023543)) (lf 125351036928011)) (node (node (lf 103914386186389) (lf 119859652853812) (lf 103914386186389) (lf 103914386186389)) (node (lf 12101532526851584983048) (lf 15034171498) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 3195149) (lf 828755800259641370) (lf 3195149) (lf 3195149)) (lf 10469457972)) (node (node (lf 22542605918217) (lf 864791191127326774) (lf 22542605918217) (lf 22542605918217)) (node (lf 123709622493385) (lf 1130500273425743892) (lf 123709622493385) (lf 123709622493385)) (node (lf 3522875) (lf 104465953521726) (lf 3522875) (lf 3522875)) (lf 136349911810134))) (node (node (node (lf 10000343173) (lf 14227783720) (lf 10000343173) (lf 10000343173)) (node (lf 34638307581975) (lf 1144050653250650170) (lf 34638307581975) (lf 34638307581975)) (node (lf 57731139051561) (lf 1130522265537675312) (lf 57731139051561) (lf 57731139051561)) (lf 15033663499)) (node (node (lf 117108525670533) (lf 8412616112101741101100) (lf 117108525670533) (lf 117108525670533)) (node (lf 5570601027) (lf 1117015866312949832) (lf 5570601027) (lf 5570601027)) (node (lf 16577781943) (lf 7453178237092054122508) (lf 16577781943) (lf 16577781943)) (lf 125358553464843)) (node (node (lf 6375596055) (lf 15034122292) (lf 6375596055) (lf 6375596055)) (node (lf 1786059) (lf 1117019166458445926) (lf 1786059) (lf 1786059)) (node (lf 3227927) (lf 828753601907441700) (lf 3227927) (lf 3227927)) (lf 100066027814966)) (node (node (lf 10994736881380184383498) (lf 1026920777310191670) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1126020317460381850) (lf 1130525562327777302) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3342663) (lf 8191246189211708604484) (lf 3342663) (lf 3342663)) (lf 1117019161895043174))) (node (node (node (lf 9740205138888510980100) (lf 15033253928) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 9076626847213796245654) (lf 1117009268706312256) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69826438291535) (lf 1130534361105285182) (lf 69826438291535) (lf 69826438291535)) (lf 136347495235595)) (node (node (lf 12416376969) (lf 1144034163663290412) (lf 12416376969) (lf 12416376969)) (node (lf 125907571876035) (lf 14227947606) (lf 125907571876035) (lf 125907571876035)) (node (lf 2007277) (lf 7305766414088694906892) (lf 2007277) (lf 2007277)) (lf 15033253899)) (node (node (lf 15235063971) (lf 139652607492148) (lf 15235063971) (lf 15235063971)) (node (lf 1728595) (lf 1130491476527284232) (lf 1728595) (lf 1728595)) (node (lf 3309863) (lf 7305703377987562766374) (lf 3309863) (lf 3309863)) (lf 10469851194)) (node (node (lf 130303739125901) (lf 900825483422728250) (lf 130303739125901) (lf 130303739125901)) (node (lf 123709958062240) (lf 1130534358689366042) (lf 123709958062240) (lf 123709958062240)) (lf 3391845) (lf 1144008871808172072))) (node (node (node (lf 647185) (lf 900814488306352172) (lf 647185) (lf 647185)) (node (lf 12684992669) (lf 1144037463540351040) (lf 12684992669) (lf 12684992669)) (node (lf 2007267) (lf 134705073422430) (lf 2007267) (lf 2007267)) (lf 14227505159)) (node (node (lf 972878685320429704) (lf 100061329932340) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 13423403202) (lf 1117019165653139558) (lf 13423403202) (lf 13423403202)) (node (lf 3227907) (lf 8191048005539336503318) (lf 3227907) (lf 3227907)) (lf 109961632350248)) (node (node (lf 94569074278532) (lf 116560446832694) (lf 94569074278532) (lf 94569074278532)) (node (lf 1098997070629994644) (lf 1103503963624030216) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3260721) (lf 7453277332776530870314) (lf 3260721) (lf 3260721)) (lf 1026930676673052744)) (node (node (lf 1958065) (lf 1117002666804314170) (lf 1958065) (lf 1958065)) (node (lf 13134550210374361710628) (lf 134702523777060) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3309935) (lf 123157516566568)))) (node (node (node (node (lf 106663500726404) (lf 1035933474257109032) (lf 106663500726404) (lf 106663500726404)) (node (lf 3959857203) (lf 15033253946) (lf 3959857203) (lf 3959857203)) (node (lf 1071983720075411622) (lf 1130507971483648042) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3441023)) (node (node (lf 14161207443) (lf 94565114003500) (lf 14161207443) (lf 14161207443)) (node (lf 175926223028256) (lf 1026930672914841672) (lf 175926223028256) (lf 175926223028256)) (node (lf 8121147447) (lf 855758702970912776) (lf 8121147447) (lf 8121147447)) (lf 139646432919563)) (node (node (lf 846764701413228692) (lf 105560230330420) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 13490512069) (lf 125358956167268) (lf 13490512069) (lf 13490512069)) (node (lf 3162383) (lf 7453340374375221149722) (lf 3162383) (lf 3162383)) (lf 10469687348)) (node (node (lf 57727112241161) (lf 1008916279908171830) (lf 57727112241161) (lf 57727112241161)) (node (lf 14564368585) (lf 137998642249748) (lf 14564368585) (lf 14564368585)) (node (lf 3375425) (lf 118759604682840) (lf 3375425) (lf 3375425)) (lf 126458468204646))) (node (node (node (lf 11074117765) (lf 136353669906472) (lf 11074117765) (lf 11074117765)) (node (lf 11437512780695877238806) (lf 1008916280579260480) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1630363545429098570) (lf 1130534360165761072) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 10469851147)) (node (node (lf 10256777031044682629126) (lf 116559775973420) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 14161584323) (lf 9150611991234194735176) (lf 14161584323) (lf 14161584323)) (node (lf 206716307161192) (lf 828753600296828940) (lf 206716307161192) (lf 206716307161192)) (lf 126450683002891)) (node (node (lf 158331889238032) (lf 136353669906484) (lf 158331889238032) (lf 158331889238032)) (node (lf 5033730061) (lf 9371981942711529554020) (lf 5033730061) (lf 5033730061)) (node (lf 3162395) (lf 828759099465662500) (lf 3162395) (lf 3162395)) (lf 1035927980323160118)) (node (node (lf 26941055131685) (lf 1026940574022533174) (lf 26941055131685) (lf 26941055131685)) (node (lf 1576329145188204574) (lf 1130493676758532122) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3391821) (lf 972886378143219782) (lf 3391821) (lf 3391821)) (lf 94561490010152))) (node (node (node (lf 106507) (lf 125351439925288) (lf 106507) (lf 106507)) (node (lf 16711622839) (lf 1035933474257289280) (lf 16711622839) (lf 16711622839)) (node (lf 2089199) (lf 1103503967650562116) (lf 2089199) (lf 2089199)) (lf 864785690750451723)) (node (node (lf 12416458901) (lf 8486529189186280128556) (lf 12416458901) (lf 12416458901)) (node (lf 125907571875973) (lf 125358957035620) (lf 125907571875973) (lf 125907571875973)) (node (lf 2089087) (lf 8781532961585907662860) (lf 2089087) (lf 2089087)) (lf 1035953265466703883)) (node (node (lf 1351717) (lf 136354475212852) (lf 1351717) (lf 1351717)) (node (lf 14698586323) (lf 1130496974085505032) (lf 14698586323) (lf 14698586323)) (node (lf 3162411) (lf 891813892429758502) (lf 3162411) (lf 3162411)) (lf 116561118724160)) (node (node (lf 130304007577741) (lf 123158187737146) (lf 130304007577741) (lf 130304007577741)) (node (lf 6778806307) (lf 1130507970812559392) (lf 6778806307) (lf 6778806307)) (lf 3539301) (lf 14227505192))) (node (node (node (lf 2214731789) (lf 1026915279751774252) (lf 2214731789) (lf 2214731789)) (node (lf 69823350956091) (lf 9371972915721065496640) (lf 69823350956091) (lf 69823350956091)) (node (lf 2023635) (lf 6125057697579801018376) (lf 2023635) (lf 2023635)) (lf 126450682724363)) (node (node (lf 1270046982769172490) (lf 100062672109620) (lf 1270046982769172490) (lf 1270046982769172490)) (node (lf 15436669122) (lf 125358956118102) (lf 15436669122) (lf 15436669122)) (node (lf 3318163) (lf 7231862349700968775702) (lf 3318163) (lf 3318163)) (lf 15033663528)) (node (node (lf 1026915284114751620) (lf 1026920777309962294) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 52232775720983) (lf 1130534357481406472) (lf 52232775720983) (lf 52232775720983)) (node (lf 3424565) (lf 8191210146121038413866) (lf 3424565) (lf 3424565)) (lf 14228357206)) (node (node (lf 1564839) (lf 15034122298) (lf 1564839) (lf 1564839)) (node (lf 1099008066820260004) (lf 1103490771363348516) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3391859) (lf 1144014369366392872))))) (node (node (node (node (node (lf 548869) (lf 15032860712) (lf 548869) (lf 548869)) (node (lf 35737416605737) (lf 139652204838970) (lf 35737416605737) (lf 35737416605737)) (node (lf 61029942616103) (lf 1130500274633703462) (lf 61029942616103) (lf 61029942616103)) (lf 3424633)) (node (node (lf 1204243) (lf 819749695953223724) (lf 1204243) (lf 1204243)) (node (lf 69823216672799) (lf 1144019866924957760) (lf 69823216672799) (lf 69823216672799)) (node (lf 1859795) (lf 6494001586253917896712) (lf 1859795) (lf 1859795)) (lf 123157516566539)) (node (node (lf 14631010459) (lf 14630207540) (lf 14631010459) (lf 14631010459)) (node (lf 57730333745223) (lf 15033253974) (lf 57730333745223) (lf 57730333745223)) (node (lf 3178761) (lf 7969849206241004863510) (lf 3178761) (lf 3178761)) (lf 139648446742568)) (node (node (lf 10846928731713944436742) (lf 7379562420672666271798) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 103367511432038939215151174) (lf 1130500272888872972) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3424567) (lf 7305793455477668479024) (lf 3424567) (lf 3424567)) (lf 14228357226))) (node (node (node (lf 4630585349) (lf 119860189790248) (lf 4630585349) (lf 4630585349)) (node (lf 12282388627) (lf 1117018059967332410) (lf 12282388627) (lf 12282388627)) (node (lf 57731273498697) (lf 1130534359763107882) (lf 57731273498697) (lf 57731273498697)) (lf 10469408779)) (node (node (lf 1243022085866012676) (lf 8412580083304722071596) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 869299194305118384) (lf 123159933681736) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7986798647) (lf 891787499989942280) (lf 7986798647) (lf 7986798647)) (lf 1035933474257109003)) (node (node (lf 2214846487) (lf 1026930672914726964) (lf 2214846487) (lf 2214846487)) (node (lf 13490495625) (lf 136354072559722) (lf 13490495625) (lf 13490495625)) (node (lf 3326223) (lf 7231916398394055458848) (lf 3326223) (lf 3326223)) (lf 10469851188)) (node (node (lf 10920940892388331929636) (lf 119860995997750) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1117015867454554312) (lf 1130493676490096662) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3178821) (lf 882809987549134910) (lf 3178821) (lf 3178821)) (lf 126458870857830))) (node (node (node (lf 73735) (lf 15034171432) (lf 73735) (lf 73735)) (node (lf 105015777091751) (lf 9371846814931498893376) (lf 105015777091751) (lf 105015777091751)) (node (lf 1941733) (lf 138004682702958) (lf 1941733) (lf 1941733)) (lf 5771689991)) (node (node (lf 10805764245) (lf 1026915279752052780) (lf 10805764245) (lf 10805764245)) (node (lf 14161633475) (lf 1117002666804592712) (lf 14161633475) (lf 14161633475)) (node (lf 1121531563521802424) (lf 7010528436916257636364) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 125358956118027)) (node (node (lf 15101075617) (lf 126450683002932) (lf 15101075617) (lf 15101075617)) (node (lf 6375989323) (lf 1144050653250650218) (lf 6375989323) (lf 6375989323)) (node (lf 3178785) (lf 101166076461092) (lf 3178785) (lf 3178785)) (lf 109961632350266)) (node (node (lf 1351106279510458404) (lf 1144037462869262390) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 139653010940122) (lf 1130507970409906202) (lf 139653010940122) (lf 139653010940122)) (lf 3277145) (lf 116559775629352))) (node (node (node (lf 9887652990688889487364) (lf 1144040757645852712) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 32439015923739) (lf 1026940574693621824) (lf 32439015923739) (lf 32439015923739)) (node (lf 974947) (lf 134703462809670) (lf 974947) (lf 974947)) (lf 1035922479140667403)) (node (node (lf 14563942537) (lf 9150620983040286703660) (lf 14563942537) (lf 14563942537)) (node (lf 1026937276696404100) (lf 126458871316582) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 140203773386943) (lf 972854492306014220) (lf 140203773386943) (lf 140203773386943)) (lf 1117019159478976523)) (node (node (lf 55528894308389) (lf 1144039658134208564) (lf 55528894308389) (lf 55528894308389)) (node (lf 981901281160872082) (lf 1103489669972656136) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3375405) (lf 1071957877524906022) (lf 3375405) (lf 3375405)) (lf 105563586117696)) (node (node (lf 8707655931444491223180) (lf 116561654906938) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15504007363) (lf 1130522264463933472) (lf 15504007363) (lf 15504007363)) (lf 3539303) (lf 7113965608)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136347495383080) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1369129474381414416) (lf 125358956118074) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 108203214782563847118798918) (lf 1130512369261789222) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3539321)) (node (node (lf 1812127763) (lf 9371765739143089799212) (lf 1812127763) (lf 1812127763)) (node (lf 140200686117047) (lf 123159531028552) (lf 140200686117047) (lf 140200686117047)) (node (lf 2040053) (lf 828759097586614280) (lf 2040053) (lf 2040053)) (lf 105557411708939)) (node (node (lf 88521223397517) (lf 900825483422728244) (lf 88521223397517) (lf 88521223397517)) (node (lf 48933166948361) (lf 1144040757645852758) (lf 48933166948361) (lf 48933166948361)) (node (lf 3293449) (lf 972859989864153110) (lf 3293449) (lf 3293449)) (lf 1026915283510263852)) (node (node (lf 15503646887) (lf 1008911881861595190) (lf 15503646887) (lf 15503646887)) (node (lf 189121973370952) (lf 1130493676355878932) (lf 189121973370952) (lf 189121973370952)) (node (lf 3391803) (lf 891817192172601406) (lf 3391803) (lf 3391803)) (lf 15033663574))) (node (node (node (lf 4630683653) (lf 109958276907048) (lf 4630683653) (lf 4630683653)) (node (lf 1387137825643986964) (lf 1144040757645852730) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 57731273269289) (lf 1103489672657010736) (lf 57731273269289) (lf 57731273269289)) (lf 14228357127)) (node (node (lf 117108525670547) (lf 954873083708637228) (lf 117108525670547) (lf 117108525670547)) (node (lf 1597507) (lf 1026943873765376072) (lf 1597507) (lf 1597507)) (node (lf 16712130743) (lf 6493929530858903093260) (lf 16712130743) (lf 16712130743)) (lf 116561654906887)) (node (node (lf 4228112411) (lf 1144024264971190324) (lf 4228112411) (lf 4228112411)) (node (lf 12175328513094792527882) (lf 1117018066946818148) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 3277077) (lf 855771897110446112) (lf 3277077) (lf 3277077)) (lf 864791194482769974)) (node (node (lf 58827831877675) (lf 116560447225910) (lf 58827831877675) (lf 58827831877675)) (node (lf 1126021967331868874) (lf 1130507970141470742) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3227975) (lf 8191327250706466537534) (lf 3227975) (lf 3227975)) (lf 1035953269090599012))) (node (node (node (lf 1122313) (lf 139652607492136) (lf 1122313) (lf 1122313)) (node (lf 100617327796375) (lf 1026937276158738496) (lf 100617327796375) (lf 100617327796375)) (node (lf 69826438324327) (lf 1130522266477199422) (lf 69826438324327) (lf 69826438324327)) (lf 125351036780555)) (node (node (lf 10805764233) (lf 1035947772606201900) (lf 10805764233) (lf 10805764233)) (node (lf 6778593349) (lf 15034122326) (lf 6778593349) (lf 6778593349)) (node (lf 2056411) (lf 765688909446594572) (lf 2056411) (lf 2056411)) (lf 139652607492107)) (node (node (lf 11208532131) (lf 126458467762228) (lf 11208532131) (lf 11208532131)) (node (lf 7449862223) (lf 1103464381204840456) (lf 7449862223) (lf 7449862223)) (node (lf 3260709) (lf 972867686445547556) (lf 3260709) (lf 3260709)) (lf 15033663546)) (node (node (lf 97318390292621) (lf 9371981917422762115126) (lf 97318390292621) (lf 97318390292621)) (node (lf 123710025179297) (lf 1130522264061280282) (lf 123710025179297) (lf 123710025179297)) (lf 3318163) (lf 1035922479140667432))) (node (node (node (lf 11543879812) (lf 819749693805723692) (lf 11543879812) (lf 11543879812)) (node (lf 1414162721943142426) (lf 1144034165005467712) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1666396739890462770) (lf 1130525565817438282) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 3892740107)) (node (node (lf 972865490509791368) (lf 9372062976718496792620) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 98530627489893313900199942) (lf 1035953272848695396) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1148555359906676926) (lf 101165002719252) (lf 1148555359906676926) (lf 1148555359906676926)) (lf 94568469332008)) (node (node (lf 88255274378863047984037892) (lf 139646433312820) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1098997070630109332) (lf 1130514566271811592) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3178801) (lf 8191237165519779430438) (lf 3178801) (lf 3178801)) (lf 109961632464968)) (node (node (lf 1450155) (lf 1026930672914726970) (lf 1450155) (lf 1450155)) (node (lf 57731139018789) (lf 1130494776941264932) (lf 57731139018789) (lf 57731139018789)) (lf 3457387) (lf 864791188308672552)))) (node (node (node (node (lf 1335443) (lf 105558888153128) (lf 1335443) (lf 1335443)) (node (lf 12953460909) (lf 139652607492154) (lf 12953460909) (lf 12953460909)) (node (lf 135805726941351) (lf 137999850209318) (lf 135805726941351) (lf 135805726941351)) (lf 3359103)) (node (node (lf 14161191059) (lf 123156845510700) (lf 14161191059) (lf 14161191059)) (node (lf 1581121) (lf 1117009269243183176) (lf 1581121) (lf 1581121)) (node (lf 8523817079) (lf 7231979435594699227144) (lf 8523817079) (lf 8523817079)) (lf 126450682773515)) (node (node (lf 103914386186381) (lf 123158187737140) (lf 103914386186381) (lf 103914386186381)) (node (lf 99135754527523827993837576) (lf 136354476015736) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 3244301) (lf 7453250302382673575962) (lf 3244301) (lf 3244301)) (lf 105563585773620)) (node (node (lf 57727112241189) (lf 9150449851752004452406) (lf 57727112241189) (lf 57727112241189)) (node (lf 136904298930389) (lf 1130507970007253012) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244351) (lf 107764488405060) (lf 3244351) (lf 3244351)) (lf 139648446742614))) (node (node (node (lf 11074084997) (lf 15034122280) (lf 11074084997) (lf 11074084997)) (node (lf 11437260579116744491030) (lf 954873085050814528) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 66527500509225) (lf 1130525564072607792) (lf 66527500509225) (lf 66527500509225)) (lf 125354795368459)) (node (node (lf 954848892909928580) (lf 8486403088396713525292) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 5033746499) (lf 1144037464077221960) (lf 5033746499) (lf 5033746499)) (node (lf 1144050661371723958) (lf 7231844329804901122060) (lf 1144050661371723958) (lf 1144050661371723958)) (lf 126458065109003)) (node (node (lf 6375858207) (lf 125358553464884) (lf 6375858207) (lf 6375858207)) (node (lf 14631395522) (lf 136354475212906) (lf 14631395522) (lf 14631395522)) (node (lf 3277079) (lf 747687705076613156) (lf 3277079) (lf 3277079)) (lf 119858982518838)) (node (node (lf 10994736881380117200906) (lf 1035927976699150390) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1826911) (lf 137998776467478) (lf 1826911) (lf 1826911)) (node (lf 3457353) (lf 891820485338775620) (lf 3457353) (lf 3457353)) (lf 1144040759659315302))) (node (node (node (lf 79791760605864921497911300) (lf 136354475212840) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 9076653868811560468630) (lf 1144030866470584384) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1648378493627318350) (lf 1103490773510832196) (lf 1648378493627318350) (lf 1648378493627318350)) (lf 139646432772107)) (node (node (lf 14563860617) (lf 1026943871886327852) (lf 14563860617) (lf 14563860617)) (node (lf 125908377182403) (lf 136353669906518) (lf 125908377182403) (lf 125908377182403)) (node (lf 2007229) (lf 7453340366678639755276) (lf 2007229) (lf 2007229)) (lf 136354475212811)) (node (node (lf 12013887651) (lf 125359358771252) (lf 12013887651) (lf 12013887651)) (node (lf 5839151171) (lf 1103472077786349576) (lf 5839151171) (lf 5839151171)) (node (lf 3408169) (lf 792724800862027814) (lf 3408169) (lf 3408169)) (lf 136349911810106)) (node (node (lf 103915728511141) (lf 116561117970490) (lf 103915728511141) (lf 103915728511141)) (node (lf 1859683) (lf 1130493677161185312) (lf 1859683) (lf 1859683)) (lf 3424613) (lf 100059182432296))) (node (node (node (lf 647199) (lf 116559775694892) (lf 647199) (lf 647199)) (node (lf 105565801250972) (lf 8486529200181396406336) (lf 105565801250972) (lf 105565801250972)) (node (lf 2007219) (lf 138003608305758) (lf 2007219) (lf 2007219)) (lf 14227505163)) (node (node (lf 972878685320413320) (lf 119858981683252) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 126457260597442) (lf 1144040763417411686) (lf 126457260597442) (lf 126457260597442)) (node (lf 3252619) (lf 720658410730946582) (lf 3252619) (lf 3252619)) (lf 14228357160)) (node (node (lf 125355869642914) (lf 100061329965110) (lf 125355869642914) (lf 125355869642914)) (node (lf 48934106587207) (lf 1130525561388253192) (lf 48934106587207) (lf 48934106587207)) (node (lf 3309873) (lf 909828291207708714) (lf 3309873) (lf 3309873)) (lf 1035937875927810120)) (node (node (lf 1400999) (lf 1144024264971190330) (lf 1400999) (lf 1400999)) (node (lf 1603336999258325028) (lf 138001058660388) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3342703) (lf 1026920777309929512)))) (node (node (node (node (lf 1089541) (lf 105560230330408) (lf 1089541) (lf 1089541)) (node (lf 3557187619) (lf 136354475212858) (lf 3557187619) (lf 3557187619)) (node (lf 1108012517094375590) (lf 1130512369530224682) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3473791)) (node (node (lf 12013756563) (lf 1116987273641410604) (lf 12013756563) (lf 12013756563)) (node (lf 175926222913568) (lf 1035937872303800392) (lf 175926222913568) (lf 175926222913568)) (node (lf 8523800679) (lf 7305793433487435923464) (lf 8523800679) (lf 8523800679)) (lf 116561117970439)) (node (node (lf 846764701413228684) (lf 116561654906932) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 119310502125765) (lf 1144039664308437092) (lf 119310502125765) (lf 119310502125765)) (node (lf 3211535) (lf 8191210137324945391642) (lf 3211535) (lf 3211535)) (lf 14631010356)) (node (node (lf 26940786647049) (lf 8412616117599299239990) (lf 26940786647049) (lf 26940786647049)) (node (lf 16711885013) (lf 1130534358286712852) (lf 16711885013) (lf 16711885013)) (node (lf 3408193) (lf 122058139566174) (lf 3408193) (lf 3408193)) (lf 14631010410))) (node (node (node (lf 13221601413) (lf 139652204838952) (lf 13221601413) (lf 13221601413)) (node (lf 11437512784544503480342) (lf 8412616123096857378880) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1630363545429098538) (lf 138001461477438) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 139648446742539)) (node (node (lf 10256777044239291965446) (lf 123159530799148) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 15235326147) (lf 9371972920119112007752) (lf 15235326147) (lf 15235326147)) (node (lf 206716307161176) (lf 7010510422517748121612) (lf 206716307161176) (lf 206716307161176)) (lf 7114244107)) (node (node (lf 1297071879269629968) (lf 139652204838964) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 614413) (lf 1144039658134257764) (lf 614413) (lf 614413)) (node (lf 3195163) (lf 792723701350400036) (lf 3195163) (lf 3195163)) (lf 100066027978806)) (node (node (lf 26941055131661) (lf 119858982109238) (lf 26941055131661) (lf 26941055131661)) (node (lf 12913288357382309134366) (lf 1130494776270176282) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3277139) (lf 972888577166475338) (lf 3277139) (lf 3277139)) (lf 819749693805658152))) (node (node (node (lf 221195) (lf 1117018059967332392) (lf 221195) (lf 221195)) (node (lf 16711688377) (lf 105560230510656) (lf 16711688377) (lf 16711688377)) (node (lf 1958125) (lf 134703328591940) (lf 1958125) (lf 1958125)) (lf 94563771711499)) (node (node (lf 12416360585) (lf 1026915280154820652) (lf 12416360585) (lf 12416360585)) (node (lf 125908377182341) (lf 14631469162) (lf 125908377182341) (lf 125908377182341)) (node (lf 69826438225983) (lf 8191246158425383026700) (lf 69826438225983) (lf 69826438225983)) (lf 125351439925259)) (node (node (lf 29139809902627) (lf 139653010145332) (lf 29139809902627) (lf 29139809902627)) (node (lf 14295916739) (lf 1130500272620437512) (lf 14295916739) (lf 14295916739)) (node (lf 3195179) (lf 909828290939273254) (lf 3195179) (lf 3195179)) (lf 105563585953856)) (node (node (lf 103915460010125) (lf 1026926274868150330) (lf 103915460010125) (lf 103915460010125)) (node (lf 7181492323) (lf 1103489671583268896) (lf 7181492323) (lf 7181492323)) (lf 3359079) (lf 14630158376))) (node (node (node (lf 3288473613) (lf 1035922479140732972) (lf 3288473613) (lf 3288473613)) (node (lf 35738356211743) (lf 1035933474525855808) (lf 35738356211743) (lf 35738356211743)) (node (lf 2023603) (lf 6493992579054663139336) (lf 2023603) (lf 2023603)) (lf 136347495333899)) (node (node (lf 10404224882845061103626) (lf 1144014369366392884) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1646665) (lf 126458467762262) (lf 1646665) (lf 1646665)) (node (lf 3416479) (lf 828753600967917590) (lf 3416479) (lf 3416479)) (lf 125354795368488)) (node (node (lf 125355869642884) (lf 1035927976698921014) (lf 125355869642884) (lf 125355869642884)) (node (lf 48934106488855) (lf 1130488178260787212) (lf 48934106488855) (lf 48934106488855)) (node (lf 3473717) (lf 891806191687614506) (lf 3473717) (lf 3473717)) (lf 14631469212)) (node (node (lf 1958055) (lf 125358553464890) (lf 1958055) (lf 1958055)) (node (lf 9003074083391570215076) (lf 1103500666968145956) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424627) (lf 105557411708968))))))
set_option maxRecDepth 524288 in
private def p23431 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3a645dd8b7f178239a4040802100aa141c30885310aba02ec00581b28eab13fc7708bc504b21d5406880e516a63b644e88eb703e22f0a76dc31317a53b6612381f31db11d5677584d3014a04745e284ff04b2133439387670f721d5410e827d1db53bae26980a5023a2eec27f8bc504b23b8439387670eaa0a647588bc70326091c5df4e8b83b23a2a772cee30b413b665df819917853a8e2bf8e578bf215622c6c01100660426091810889ff13fc72b84cf099a16341428b2889ff13fc72bc4cf1425163626789be89ff13fc47e84ff1dc211cc24084d1043a09ac2c686190af208ac0ae816707fa272a728c497097913fe76c82231dca057427f8ea3123913fe77284ff187e39445e281f31c56397400b80111cae05d2543c2011d2913fe54384a31dc2133c12f8eeb09fe2542776c4cf0216041c26980170022025477681749ddf0df41db83d5160d3bb60ec81229dcb088c7708c2b04d6163430c85790456059c239848109a20ff42678b1c9857133c4a844ff844613fa543c2231dc213345438b47093a13fc4b74a8784463b642668a871dc209ac2c686190af2097c61f81fd03e625bc6058c2b032608aa76ccee108e6120426684d1052e0a54772822304d6163430c85791db225bc115815d02ce0ff459f4ed9844609ac2c886090b0e3b8476c8df50336314a775c4cf164d15862bb85609dd30814773c44d08c93b962668297052a3b8447e821d04d6163430c85790b3a08ac14d81a118a5383e707858c9dc7182430345258a4a01e25d7cbc71c762eba770c4cf10953b7e10e822c9dbb133444e88ed04fa22aa4e8cbbf178e121423c8ba104ae08d44c084cd13a209ec1428a8693a313344e8827d13293b6e709826a9db33b0c709c29b1c26163276bc14505553b5671e828104213b4e10e822a9da331341a48c549d9f06e4766c0171c553b2e188802700ad3b260d682a51cba2e045c381c117e53b1e2128dda9d8b133c04a811302113b0e111828504d53b0630c86171c3d14ae29586130a113afe5e0843b1799303e1a58347181d3af60cf8bee9d7702547154eb9840238ca75bc1a517a53ad6266825f04ba0a52759cbe5024e2eca758c21d1d45157e0d980791caa157a755c6110ab92e067558b8117093abe2678c211be2307a756c08300fe2d225acc19303322d62755c1c3037e2fc2754c54b0a1718042854e93809606647494c0f982237c460740c1809201e427e80c09d4f03945ad4ea5899e13341c283cb18253a8e1158e0704d53a8630c858c9d3f02140418b549d3b08ac74dce1d097939b673685149d33049c0968bba9d2f157c736ce6d04193a562688464970306f45c04e938046014a748c57b04553a3e608840d18c13a3630985149c7338e41064e4388de390c2e94e8b807a01aa744c6130abd3a1e0258e7e9d0b134c0678e83819204722d7c4d3006600d409044f786920d3463044f18a4201e2003c0790a3a148427884f70a0e16bc00380569d0318042d74e7f829a062273ec4cf066939ee26784cd079539e672e8bda9cef133c1a4834d1ceb30cc6f88c309ce737c46324e71979637c45e64e6f80a6000c05d4e6d8c2615c2735c4fd00f113ee27d80788aef180429a44fd8a6a180429044fb89f6148a107c0790a4a083c27e8576800f001c1784e6980be01845e04e67889e21fa732c6110a61398e0298e3780f238dc28345438be6150a730cc2b033e2d8a72fc1f31cbd13ee27d85370175397e0fc81e484ab07f412a4e5d821e394a72dc1f31cad392672485309cb3184c29f4e5789a613440fc81e88b5718442d54e558c26147a729c4cf020d394626984cd052a393e0f982ac9c9b13c428380529c9701e428e8e4989e2151c09e45538a6e17cc2a94e478176014c29886110a0d3916309852a9c8718642fd4e4181ca2df22f5c6150bd538fe2aa807909fa149271dc4cf1c7505de0bb801302fd38f60a681869c7702640854e3980f215bc71bc6110a3938d6267834b068e31ac6f88c709c671344718c1f308c938be00d81749c5b00e46f14e2b899e042a6ebc3cb18f1162e24b8dd68a0b116427545038a06162a27fc26b0b1a163c28284ff0af2180c2c2822b097a065c11c4e079c0e1632714c4ab1c4f123c12f84c49c4b123c12f84c69c47123c1cd84c29c43124c26d4e1f892e1392700ce010b1938763028e1b8c2a15ea280c6070a02168414d4e19895e385e247825d09890e1e25282eb070d3856257848f04b6131a0aac1550039384e282859c9c23128c2724e0f8a0a167414e4e0d8b3a160e30c85829c170e946ff457d8afa0a7428085a09c13185c703c6190af1381610d8183047117fe2ff846e9c07133425584ea9c0318643014dff891e130a6fec5010b0e08ea2e0c6190b8137ee304857c9bf309cc26d4df789220db26fac4a3050208e26f9c01100320b8a6f8c2c1067137be13884da9bdb17cc29b415582a605542464deb898612b417e44c9895a13226f4c019016d132e24784ca9bcf0aec1984de5863a0bde15c82f69bc70c9c02d43c787a20f1a6f0c32305ed377e19182f49bbb09d426d4ddb897a0fcc6ecc6050bab18542ea4dd7897a37562718dd38c06374630c86169b9f02840824dcd890e11f420f8dcb83fe10626e4c49d097d371e1af836100393716111827b04d1370e52c838d147926764d9838d1339) (q (ReplayFast.packedGroup 6 0x84c0d788ce839b133c26681cd07960ef25bfc4cf066a13da1dec4cf08c228c463c834d06923a4477b41cd9cf6133c2668461039a304c60c84df142e099430341cd825e017c023846100f2148c2f985cd099e13340e68df11df60ef41328a1316fe285a1decefd025e0ef20e6c4cf090211e426684231dee07342068a11164a099426f8efd83de308a0e6c51f0c2614fc097805f03993bee097805f008e01e428f86130a7e073672381cc9df3184c2dd4ef7899e13346328c6b09be285c13281ef183d3bd660c840918f53bce0f78c1c98ef006419b4bb7976e1024609838517512ede63b8385176d13f603c84fd01793bc626784cd078e2f725edc4cf099a0f1c5ed4eed899e13341e381ef17b13bae0f78c26974f011c2018ba703113b76097805f1db9073628e86110a0e309c0fb8c19171e073229cc2350a713b861a281fb18413b760478235018128ae6098c79090211e46328423081a28aa62ace3318a93b6e12b80d104a12e1e041807b170d001e041834b0812001a76cc19903113b3663c838517713b26190835296ff137c5bf4ec58a4e01e275fcbb906922eca75dc3bd18453ade0f58e999d7e2f52003c1a50616011c0034e919be231ba27bc4f718d60d146384e738a3a01e2738c29904ca276a5fcc0791c721474308856f148630740de8bf89cdf133c1a3834b1ce139ae26783470696313472fcdf11895395603c851f0c2614fc723c26501f938fe7398c6e94df137c14c8a6e877b137c1de4c0f8876303a71ac4cf099a137c1328a1698770994615c43b1425062671f8188981f0cbc00680fa9807133c4bc45fd8c2a17f42374bf384fa1fb2512c4cf099a289413d8bf18502285a5f5c4cf099a2634537828513b52f5e15c836b05c52e9e0cc8b91833a30ea5c7c047032a00940294b8d842e0aaa0e6cc27039a300a5c0c06100c639f46104b7f887631ba594c02100462e0c7628b90950f011c013831100a92a162678c0e94870a641084539808e143c2e78555030e002c0028e468a1f011c28785391cdd28c61a78e34944b133c26689c104fa25e24f1c19d18a527466168235175923b600780791caa13ca2b1c5cf0ac507360a881cc8c2f05440f4460783de30122dac59b0b6915ee01e81d30ac305440ba45598a3e01e2298cc1b04ca30b214fcee5053d07360e681b8854b011c03d806700aa142c28b41b184ca06c2131c061036107ae0278ee109fe09241528b2904c607ac2988b8d13a209642b0857b1dda15640ce8c068af73b8427f82a51652092413181eb1d9a14c45c6804f13a209642b088ed02f611cc268848107f6125c71d81810c2e10dc2bd84bf071603bc04a801d05aa27cc5218b7f125515ee30286070c2a18242bd85a113c60a6c267827d1425185e72881a71cae182a2b0c1a50332305c7288beb048e18146298615053215ec4f14559849207ac27f82630a6238ec24284791dda156454382568ab3098c0f58ee109fe09241528b290a62134c26781071c56025409181d3010e013c4e88259171a394430286150af6278c30585f90ab206ec71d8233008e060412381a70106185c5d18bd917ba0184099827d017615840da46179ca2180c30c861705322ebc60e858b1c3e049c05d8061069e39aa4f1c9e31da62472298ce3b09a6121423c84d11cba396c12b81f703e207a20f5c263049207ac72e8e6083d70a941248e3b174e098c59484ff04663b84023804f09a6121423c84d1171a2f5c24b8081024e289412b818103ee07ac0f28ec5040a03bc5c7838b0046022425f80bb0c1614c42fc86110ab2141c0d3843700a9289626984d11cbd098e59482a5049213fc770804f144a28c45c089d104b22a147678bf11c76121423c825717f23b740f88bf3034a081c72889e3123a18141318bf78c2a3a425f7ce2b012a048a5c0c2491c760a945128ecf1dc213fc267848508f2041c72e8bf702822a1412b8bf91dba2e040f88bf2950b07cc1238bf303322fba518ca25054a2fdc1248b8d099e041c59484ff1dc209740a08a8514622dfc4b64a25849223b47668174921b081c14f48ed899e004408542a5965223b477081a3033e092427f804f1ca2181c30485a1054a28944e88259121a24745d0c27d05350a9677081a311da394430386090b42067c0ae82491c7613fc0278139174239747308ecf1856058c14f891d1d920a9460d4c2b8492057472e8e61009e3b8427f8e3b1742220444e8b7f04b222aa476cee102ba092471d84ff009e13345c68e5d174230ac0b18e6111da22744758b7f04b622aa730c4d309a22f3e0f681ef03d52e86242847904a607cc7304b8d849213fc0278b8d13a209744b64b8d965213fc124804f13a2097412c8ee1150a28c45bfc27d16fd289677081a309fe092402789d11652394430386090b42059c0cf815d04b211cc24084d1171a0a6c13e83fd14492e36239848109a20ff453c4b29899a133c5944b7f843a3ac4135819f1c25274671d8ebb01d91d5630d858f8c2a163a124c755171a09244e88b5284933b841248eb71785274606f8bc484931d545c684ff090a11e412480df019207cc129424996a609243aa8b8d01c62f12124cbcf1db609222aec2b905e909261248bd28a37158c2e7851a8493011c3aa8b8d09fe08cc77081a3033a2f145de8bbf0082053c1248175174203740dd81d9039a) (ReplayFast.packedGroup 6 0x3065f884cf099a0f2c0c3888f039a38ec4bc84cf0216021c17484f7008e14e403c85210c0214d45c58187111e073471d8539099e042c043848508f2095c4bc82e909ee08440608ecf0a1f06ec287453988f20ba4240842300c631c45d98c6f1d1e0e1435e450f8332011c71c40c1986627445d68e5f00c60302108c1cd1c7625e417484f7008e084442589e3186601840a68e8f1db1073617484790902108c02b8bd5177e103402b8bc30332133473d8bd109be219a0c3c1ff17e2133c26683cb111e14fc4bc81fb008e061c6038c051652304c0308a8500f2305c28e81a51c99061e44781870a7e38ec4bc84cf021607ec00c81cd03322f042aa82fd0a1e14e45d945558a722ec2287c14d00c2011c2018ba71cfe0d1c2aa8bb50b9e08d428741cd911e30cc6188063039a0bf25e0c5391755073660d81cd029a2e9a29fc057099e13345e68bbf0796015c0fd8bc103d6018c5e181990106011c26784cd01fa2f44737853f1c7206bc50b418783fe061c71d8bf1111e25e40fd82111866303e6088bb3033214e25f8c057172b133c2668b87879603f24bcc081010639e45c34211856e0d1403184cf0216021c71d804700f2147428f85210c22184c300850709e614d42a8821112f22e2e5d48ea5017925e6267810b012a021c71d8047029a003c0118b951716066411a8e3c8423133c085809518362e4c7498c04830f015c5e681ff111e015c5e184cf099a0f2c02b8bbf033207ec5e0814d068a018c04181eb008e133c26680fd00f2147429086110c0215bc2a8820d0422061c0d78bf0911f015c0f584cf08c2223c5e38c55021600644bc843b06630cc462649799de6223e0f88057099e25e44478df106722f2c00c810a911f25e423084cf090a11e42668c0f1c76095c1e581ef1c76015c0f584cd01fa278c5f58eaf1c7e30445d984df046a26140d78213111d2fae267810b010e38ec02b81eb008e018c1a4843b180a2eac11a80bb0a6e17cc2918079010201ec5ec8e5d1709278e02b80fd099e042c0438e3b008e309c63c8beb00c228c429b85f30a46278c03c4979899e13341e58e7d08f2118424082e90846015c0f58485099a13dc6078e3b04ae07bc4258061184a10ec7478c6f1766137c4bc4c25899e042c0438e3b00ae03f45dc8ecd183208d406089e3810201ec4f14c0f83de2fb602b8eb692f30e14587484b88f212041748423184625e44254beb808e2ee45c48c1897b704cc5dc8bb3172310ec5d54b89846a02ea4f1cbed1cba2e224bccc27081a3012425c4cd184e30145d584df046a273a298c5ab0a0d03f60998137176a38ec5e840579d72015c041808101fa14c44258bdb185630da425c1f10a6203f4267897918aa303473e8c4d0876278c4254b7f981a3154267848108f2108c625840d164125e629881ad00ae03f404084cf099a0994509897905d237c45bf8e350876303c1e38be496ff133c298826501fa306440280fd033a31ea4bcc4cf0a62099407e848108f2108c508880501fa133c50984cd142e113c60c805701022fb424284790306311c4bc860781a2095a298c057010603f404084cf099a181c5ed8c2d187a306c61b81f709be301c298884e8c0f3bcc0f880570c0e020477680fd1dd6133c2668efd09be07bc427819d184903f602b8083099e118407e8c2d04ca07fc60388050a63015c0418b9080af015c719820100ad07366198347186d015e02b81cd09a6133c266853117d628c47238b7f04ca284c50b845318f20f1c1558bed0532276a5bfc05717d6133c7688df116fd2fae0ff8057099e13345f58e6b119d2fae73d8e77099e14c41328beb182606644024e7780ae2fac54281990a620994267880497d7073402b8e771cea0d1c7484a25944a2faa73bc057039a0d1477d453180ae07342988a311c8e39541a683491cf638fe2678e3e9cab134c26784cd18aa309c63c81f7078e30641558bed03320a6440c4e479cee30f2298c05703f614c475783471cf6308a298ce7d1dc103f60fd8c1a80af015c719820100af03f40ff805701fb073474a4057877a03f40e6805f008e015c29880790a3a18442838e47189630340cc814d174e37946248ecb18a5391e02f80471ca914fe02380790a4218042a8851d0c2215bc0cc8ed48a6314c40fd8c1c8a630ef407e805f008e121423c80790a3a18442b781fb180a06641088a43144a3b6c5ec43bd825e049477883bc80af015c07e805f008e01e428f86130a7e14c47238c0c8a63148430085510a3a18442b78047033238f473f8233081208445128c5280af03f40fd8c1d025e015c1858c2481fb03f42988e329dff125c74d4efb9cfa30ca298c20101fb073474a81cd185a04bc02f804700f2147c309853f03f614c407e4ef784ca08d44bc4e75899e39d2748ce7b186d015e02f804700f2148430085510a3e184c29f851d0c2215bc2838c05183a066402b8003000a03fc0c3827b0421397e61b8385175931962da82ee985730b471a8c3c839b07c40e64c0f899e31946118c791be209946158c6e8b770e1405e43bd825e04c462841cd83e6133c0e685bb08c23b441de8e5e8b77073426784cd0b76233e1e58c508b77073402f8047099e04c42308c5500f2147c309853f0b760ef46258df1189a07bc6078c1c877b315460684cf090211e4174840d08462c8450881ef183a))) (q (ReplayFast.packedGroup 6 0x7fc19184f6839b056c099804900c6074c05d81f7186a07fc0e68eef1d21056e03180bb09a60aac0c38e3b17462eb414c824902b607fc75f424983ee1aa40ff853883d738ec00f8b5f1d3e2d445aa81330532007c71d8b510092018c26784cd027615342f9852300f20d1c1e58b7682ff061c07c801f02fe2ebc5b280fd01be03ac239848306de313c606801f16ca120423c805b0646314c625841f08120dfc569417f830e02ec71d872c82b738ec5d18bad0252074a05dc1f1030e02ec71d848508f2095c00f82491ca605045124109803e2d8a05dc187017631340f780f91c76121423c825709fe307421d846118a902ee0f781871c76121423c825708c2134c05d81ea81fb00d407e40bb866211cc242848108f2134406f80eb0212056c07e8de307f6130c1308297042e02ea07ec4d3099e163205dc0f909fe38ec2678481099a120c02d8de306460d4416583c5003a03f4043817f051230445d9823501750a260bf85390876108c05d417f9096307a084c33101be11cc24084d1006e378c1fd84d3099e05ec0bf801703b2042205dc48108f2107c1de80bb0a6a18042cb8289035e223444387bf11162edc2148c688a1f059c6ed43bd8092012c5d4433181f213fc00f8b6f08c22df421d81ef16b9074e04280790a3a18442a3853e830f061c0e981ff1d29084606180a283a707c40c3c18703a62f1400f80e516a5061e73d818703a62f1c5df8bc3177602145e680630252012c5e88e6f00f21474308856f1486066c5e941d383a60cc40e98187189a3a546068e7b04210a2e01b805a84232f74092805f18a20d1c0fd801f16ca30b4042804b00f214843008551183a314c0cd8e7f17f2102401b850f1895074e26784cd0b760f1c0e985bb030e121423c83bd0c0e28920e9c5bb030e007c26982a703a603945b741d3830e134c15385bb0a26007c0e98ea7111e233c14b804b0422039400f8b7709be133c266884f0af62d62108c349119e04bc02f80e5003e2ddc75684df00f2148c2f98599051608cc0688210919f007c0728b5e911f007c720472d890a11e412b84d3055628922ddc1870b7639ec26981870556144c396801f099e13345be8b5514de2dda2ddc4d30556007c2dd8b5e8a2707ec0e9450f8646016a0e9c1870a26223c287818703a603441de488f877a007c0728b5c90cf148c03c451389a6061c15585bb0a251cb626982ab0b77121423c83bd144a035412b4513803e133c5ae8b5f1ce22d52287c0e5077b134c242847904a20a9c5124331803e09265b280e5187d084600f84cf099a2d6c5a88b7d16ee08d428741eb855228920c3c1ef030e07d41de8248830f061c23082490a2607ac1088c4d18aa10ec00f8b65099e0c8c02d85af0f3d0846242847904ae133c2668265066230445d98c71046a261426f821086630994242847904ae133c1988a130a7210ec211c23518310cc61328c0283d7144c23081eb066231320f5c47908c212042118513049212140c3825704ca07ac6088bb318e23a3c11a897e83d7144c23082491cf607aa2aac72d05021d12289c461090a11e40c38257099e133460e8c051756309c11a83cb0a2514be019805a8a27133c2668c230a1f137c4e041d3890a11e412b801f099e2d6c5a88ef716c9061e0c384610492074c267850f189a315421d8e850f3d143e1248265099e3a143a641eb84ca13340f5843b1466137c51541eb88f212042118c6b03d631e2124ce9904910cc65bf843b18a907ae26782651c6a3bd450841d3803e133c5b28b6f18762df20c3c01f16ba033c6108461184e0d24602804b003e2d7473484d317b2061c03c807d170a00cc741806c830f133c26683cb0a4617cc2e68c2706923aec60e40c18be614ba02bc1410559007e75c8057099e007c5e3810b00320cc402b801f03d6030460681f7183a10ec0ff8c548183015c00f8baf018204d40938ef118a10306447801f185a015c5e384cf021602545cb89791d26141c308851d00c6011c2668079068e233a00fce7d003d014e63b810a803f015c0f58187003e07dc5f68e3b17b6061c00f81f717da133c08580950032223c4bc80c1008e13340298c6117323084011806103a601e45188211879631ba0e9c0470a3a184428381d280a7061c00f81f717da133c08580950032223c4bc805703d607340608047099a018c0298079068e0d246eb405380ae07ac0fb80470a3a184428380530876307c5c9802303a7015417f82f480a714743088507008e2e7c0118053034a31ea00fc057099e13345c3888f030e030400f89791c76074c6078e7483a7061c44780c1003e08440d681d31c8e0d1c1a48e5483a73b3c0dd8063099e042c04389791c76011c03c851d0a42184430085130a0e14d42aa850f1652019c5c1805303a63af2287c0630a1d15560238bad1712301a108cbeb1cf6278a00fc05717aa2fb45e18bcd17962efc0318349172a020c02380790a3a1844283856f0332020c00f8017037206ec106401f80ae011c5c78053177a007c0138151003a0ae45e440c1830e223c02b81eb018207dc5f68e3b12f22f6c73d82108a7f0a6409d421197da133c08580871c760ba427b805703d6011c108806300f2148430085350a7214fc21d8ecd017914fe02385bb184514e65c88bb88423011c6108bb318de01841c284fc839b30cc60d843b1879) (q (ReplayFast.packedGroup 6 0x12c42624b9582ca0fe25c9c4ab07792e4625683bc971f0e8c1984b8b828e0ab25c4c6051c363b7a5c3c22d170b149c30784be97070e541b64b7f87e62df6282857e96f7086c1164b778c0a386c7694b7387b60fca5b7c51d0b252db66fe861c855305041544b698ada18725b2c839059e208a0abc15702b212325b1c06f04ea01b20e7c1cf00dd2d7e24f84e284cf099c2fe4b5d9d82180a5adcdd90979146e1ed83f6847f13d42884237846e11a411f4263837e019c28d826296ab00bc054452b861e015429580a896a7112403744fd809213f25a8c04500392d361f38b49896a1232594c14b037a06ca178c34d080a0bc2542c09901891b9e6fd85a08dcb0a146e48dd309c91b761d184ca8d930f641f9469789f2174a33ec3a307a918e604a810285cf0b9c31c4667890e0fea173c2e70d9118461ae836c85cf184426782e68c23017c031805d00c2136413a86670cfa1a5c10e826f0b2604ec28e81c902ba05ac36e83fd0dca0f5c2214601872e1862173c6110dce123c26d8449088e180433386dd0be2148c1734a6f8ab617b2519c44709b528c6247860984ea112426d42e780ba018430442e185c200541734a2b8902136a4f1c03f0dd30aec17146b79bfe11ec1fe465382720f5230cc35d06dd184635b86050c221ba472886190ca61b7235bc6190dba17ac30986e48d630d741b946a784fa09b230cc6a70c0a163c30c46a793c61ac435386b7144b0b641ba46a78c221ba424b86a68d7b086c140823a8d63184437484970d621af425f4a11890e0ff41fd8045057a0b8a35ec38d0d79278e4f186b68ca710cc32949e3816218e230cc69700be018430c49d1828a0aa24c2c2cd06d925e616c8df6919f125c25f488f8c0a12fa396c3e507c60072369c35d075d1846369872d0c2211f434546118c221ada354cee505391846369872d0c221a2e22e84228c2312ac37384b30d16133430886388d4f0e2c25f461189260174030888f0d4e136c22384490c021b7430886668d4f09cc35486a704f61a5a447c5911dc637241c5884b81620dba396c3c10d911aa602f806104da1a5a30cc67d0c2b0874137461380c601842ff46118be2148c304c1c902ca194a303cee3097d18060318061088e1b7437285ff87b6110a2fdc063069214e22fcc01102e917de01f806c8beb17dc09685f48bef17dc67981351a3d17de099812f026e33d22fac131025e34222f9c027060a0bc429880548b93019c2e4813c8bdf040c08380a1075d17a601f806e858b0b14161848c8bcb0afc17141dd83ba01ba2f1c15b038d0a8615084da8bbf0f641fb45d988c6136a2ebc03b00d9174601e81d900dd173e15882ee8b9b024c06245c99d1a15222e3ce450151171629680a88b7f087413445bd9da6381c13445bb80862f5a2dcc22b1c36167c14d41e1817a37b400741df83c2077c26d45b780360b922d4c48f09b5169675880a68b4702a42cdc0c1001d079e237857883c700cc036411983ce13640f1406b807a077c08c806a8b3300f403645978232136a15fc2bf057a12322cac5830af116360de814b1d2e06ca2c3ce6d00cd062602581888b03010c6f441b180c206c2152c05d054915be2478dea80b3011c02c4055808e01520d9c061036503ee02f80fa81ff017c07f42f3809a0bca178c04d05e1019e02e806685df0134177418b8096062a05ec049017902fe02480be836f01840db432f80c60cba0dac061036915b630485fe8ad718242f145698c12161a2adc6090bad154630a85bc8a9b18542b444c98c02132229ec6010b8914b6300852c8a73184473945378b4a168a29ac5a50b29149e2d285808a4716942b645218b4a156a28fc5d10b7114762fc85ee8a2b17e42f245138bf216da282c5f90bb111be30c846e89ff18642f444f98c32177a27bc59b0bed13d62cd85c889e7173c2fa435b8be60d6a277c5f30b9913b62f985c689d717cc2a644c78c26131a274c6130b5111be2fd846e86b716fc1ad400f89f2003a264c4f5001d131e279800e898b133428244c3891e13221fec49107f9121626684ee88e713342754423899a13a2200c4cd09d90dbe249836e8763133c1d843b3899e0eca1dac4cf07690ebe26783ae87f712441fd43ff892210021e3c49107fd0dd6249837486e3124c1b8436d89260db21b9c49306e50ef624784c48663123c26342cb895a37fa144c2c105e9007e00f8b728493007c5b641eb803e2da20e9c01f16bd073600f8b5a830f007c5b2417f803e2dea0adc57f027717e42b540fd84e2079205dc3d10785021e308853c80f3061c05d8079090a11e471d825309a60a9c5128c3e80f302ec0c3801f010e03945b78b6500c6394c0868e5d1c76007c26784cd16be2d447568b49169a0124099802901fa019c28a86130a3e01e41a383c716ed03f600f81bb037e3b3c5ae4087803e05fc0438b6501d6313c0c380f9175e2f7405d8c2d010a3134031801f16ca03f4093804900b6378c19182ff03a63124625807905660dfc6328526810f02ec0c3801f010e2dbc6198be501be021414c80eb18da38ec5d98b99011201245f28eb30276152c3008535017a0df473d8c6e810f02ec0bf818703d603ac0c380bb03d6056c099804901fa133c085808700b60bfc0e981cd049202f429b85f30b62378c1918be117c60acc177424997ce0df473d8be883a7) (ReplayFast.packedGroup 6 0x219c27783ba83cf086c0f34ea582d63a923e4c1670f913cae07c811c9d4b3a944424e17895a385a76cced906d23c9a794cc931c1338245e54f2781620e7c1b748a9889e22a2792c3db087d3c7e0b38f1e9e47148c2ee4f21889a380a78fcbcb16fa2dca78ecbdb16e53c6e0c184109e330e7c5e04f179bf62f2c0b1882a9e2b0fec02281749e270e945e04dd59baa12fa2b1c44d0ac53c461d28ed69c5f011471782e29e1f127c54f4f0d8412219a71ac1631c693c2e2238bf89e1303e408d4f07888e0ffa651c44719453c16009801b05c52d2624883e116913c0e781842b085a208a781ca93086e20ea780c49d093226b277fc21b093a08e277ec20705353bee5678aeb071a2a3a77bc2f5083923d624e849b11e93bd615d83329de702c41ce83749cd30d542368e689de3111c2d4436988fa0da46ff4bd797ae138a777c16304553bb61aa836c9dd70bd420f4e699cd20dca76cc39f1db13b860b18bca91cb2f0c4724edb9ca22fde6ed860508d62fda234c46917b53b6605883749daf097c2654ed582d6059c3e54ed183e21192766c16b02ce1f4a765c43110253b1e24b8ec68f9305ac3e44ec789362c02760c49909362c3a75fcdd909753af61ae836d0c320aec02182e48593111c1644ebb871a2c0a75bc16310a13a4e749851a9d670e344a14eb1873a0dba0a4c0850291140628084bc8b730a042dc4b5b96b62ee23e1c16b02ce1f0a2d9c4f30b65156e2ad85a0911f086c2fe888e9d5f05946ed4ead88e211d420c4ea782c620e2752c1670fa9389e2568e269d3f0f6424c8ec69d33086c253846e9d2f05943f34dd787be113c6eb4e9582ce1f1a749cb7d04612fa65f48dc89ccf399c4424e918956108a747c20508c939d624c8e7485930b241994e8582d62f2e10d822a858f0b1c5e54ca382ba2fe2164c01b002a0b2221ec3df089e10f2625c1ef19450b2616482bb18953a0e10281e49cff064c14d4e7b892e126c3cb4e798b0608e273bc1670d9139d621284bc9c7738ec4b74e7385820cca738c7e50fd61f9c2278b5e97d3086c5f44e6f886e10ac42d4deb9bd612fa303c591092e181a736c2710b5126161c58984960f0e3458346a984f61aa2735c2810d5139a6052822c845f086c117429f853e12fa72fc4a30502138a72ec49d097939561ef84990bfa387a703ce070b7d393613e8e511c8f38042df4e419dfe3b7a0acc2c905760fea0a8c15902a20ff268fcd1f0c3938fe70484e29c7b02640824e3b850223f271acbe90981387e30284bc9bfb0f846fbc4ad083137c62bc822a9bd71084302450f8866143a6f4c01502f5379e23884da8b9b173407a4de38c2a381c7694dd785d6103a222c3df089e11126dcc27d144d1aa63548dc89b6705cc1e34d1f9dc6394267ac4971bb533ce30284ba994707ec2324c9f86421072609c4ab080123fe24b849d11fd1b9625186e48b9301f42e44bc3884a2f0a5cfc42d173d06260c48c128cfb050c33e4a43810a290a152c0210549324e1408e1083ab0754646cc7b00dd31fe19a833306ba0aec1b94c7b802a0cca63cc05f00c2185263bc01b066531c6058837298df05ac0e44c6d872a1842635c1650c81319614781b098c710a40b286c898c3005c008817a98af053c0c842f385620bca2e6c5cd01ed2d1602080b6894b129424d84a1168903fe1678ac48143028407f40bf8aa602fa62ac35d0761314e1f4801c98a302841d6810a989f313c628870902ce1c3a628c16302ca1c8a627c6ef0dfe05ac3784bc389320f645e184bc980b13846e984be829305246024c4d87560412625c175078d3126249848f074d311e23e8dfe987f11f42458256987b007c26d4c3b826a0e1405e4c2b9856379a61bc31118ad30d604481270b8b04f42e2854a986709f46064c31810204f2616c127027930ae30c82e2984f14b42a04c2588fa0dba610c4471761307e087806c983b06bc6e24c1b897a38741164c19860e0c3464f4c1789b60a8c1ea4c13982636cc1898db698270c3c1888dbc98230624631830f18ad0626182830b061236e20a6c14d0311303e5be83f8981b2d747284c07994e0c046514c0583260622601ce9b16f52e165c28ede97f30f841fe4bd397a63232306c51f0c192fc61ec83f08843386c118441d884211ec20e4a33892228ca5f6c49709c12fae13e8e1e97d32fdc3024be782ce3b4a5c4cb8909812f9622383fa97c713a42844be184e2085c15643bd895e096e12d83bc97bb112c26d45b9843616e22f9c2b10be5079e0f3822a97b72df41154bd9850238445ebc29b17ab14dc3104bd38326324a5e8c19b18fd158e13c8e028a8b06640ca8d3c8a87112c1ff451987c2107a1d4c2b106020bba131c0150036371c1b841b1896611ca07fc3a90215001613281bf000a03fc001800b04c500162a285430ac614640d8800500cd2f3602481350a492f2e164848c9793027406245658366159427b8456978f0b241994bc589fe15e25e1c6050baa0fc25e0c4ab1bfd2efe22c84b108452ef624c84ba97770d7c1724bb987b60fc25dbc2cf08620fc25dac4d91dad2ece24b84ba97630f841fd46e987fa0fec02286e885ab0b5416e801c975f059410381ca975b0a0414e4bab873218625d4cc891ab60c146ae4ba78bba14840d34ba39aa2357c21d8d66973f060c6b24b99873e0cc25cbc279098b)))) (q (q (ReplayFast.packedGroup 6 0xd847c841119f1e0444248844706a606dc1c5824b14ae0b2457184cf09b63d1445e8f031d82050c30283d50a9a386c2c785eb140e06bc12282bd02ba0f1c24383b501f2185449f42bd9da638cc0e34245899e12446f98e2d057a09141eb83e50372333c19f8442857b010c08a82e3057a0ed2122c11b01de03dc0508245018904461a981111f4606dc1c5835307963e02436c1af038d178e1db86530539171626d85c509060db2088c491088e0d4c0db838b1f1e04441a981b71f1e292c781838b10da39443078537112a0edc1ea81391efe178a44ac89515bd044626784db05923d145248f03112a0edc1d9811107a922566068bed04fa113c500486d871630cc44a814304fa3e341ea4805816218622f1c90d100917162418bef06de3e5406e8108836f06dc610844717f238bc16b804502ea053c22d8ef683970e641ea41b786a606dc7c7843d039617142f18f8f06a606dc21e81cb05923dcc1ae86d3076a04541e686188bc73c0c7d045c59f46231221eca8911de21b44b88a3513a6081c0b185e31ed1072e46a8955142e08745928aad109e10ac71a41b79f1e0d4c0db81cb113e3e8c1104283835e3da45e2843e844329b450a827d109a3d1c4a941cb9f1e0d4c16481b7088e092c21e8fa3119e183c29b889b1266233c30785370c0a386c2a68497100a081c77e890d0506241c0b18deb0456072c110807d0052171244dc8cf0c0a386c4ed88191ed2245221ec8cf0c1e14dc302858f1866226c1db86d3114610f444a41b79f1e06dc5a3c89f14aa281449e827d1e8e20f2499c27d180a3ba414d443d84fa3dfc6028139087a399c4a8443d9c8208740528f091f3906de7c7824b1e060b2424b84bf0c1e14dc3018dd1126606dc48188771cfe09f45a341b7892e12fc30785370c0a17ac70d854d1f4a39fc7b68803040e058c0e581b7067e10f45004fa5892e12fc302858f113622841db83b301f2224c7c4c21d1f393dce22384911f1124ce4998497097e183c29b86051c363dcc73f8f6d13f53dce24b84bf0c1e14dc302858f1142224c720821d1efe3dcc7ce4fa381622eaa7d0ca070982181470d893f1ed220fa7bbc0a5175506de728860f0a6e181470d854d1da608ac401821f040e243477e81cb038e04a40db4f4782c63dda0dbc07d036e3d1c09e4f6d84fa3b4c7268f63837a0a6a73fc8cf0c0a386c7b6891091d70b5c1af8372915b3bf43f0489f9ec6227c45688830fa6239c475827d093e0f7c22784e30c3618743108e1b0ad614dc7698e7f08213e7e13e8efc9eeb111c1fe4f7381f202947cf4c3398663dcc7ba4f9f8272046a7cec27d04d53e6e5f784da9f3306bc1344f97888e30847178bf89f2b00e402d4f93808a0fea78acab1085a20a20a9c48902a63c527c8c10b023517e60d78de2802f005c2fc4f8f84e6092c223849109b605045f7cbef023d3e361db8c0c9f17022405e41ed842e07b27c4c4db1d733ae403c4f87866a01e27c2c21703ca07e415545498a92396407d41b3887606ca7c1cdc718e115f62be822a9f03050c1ea4e7184a2036412b4b479dfa39c24e9cb4711dd1af625186bc915328d413d89d28497092c01e88a900dd3dfe13e829c9eef3bf43738ed29c671fac10388849153111c24882751eee136c2678337115238cc03c4ca586063292125c24b1e0d3df61b281011ef70ccc1da4f7986660eba2cacbcb0b2a1af27bbc44707c6092c1fd4f7598661f127b9c42d116d381e0d78e069ee311f47754f55896a089424649979eaa265a7b7c27d12e5323e011805497e71ff4408827b10411ffe0b18de28fdf1ffc5f987ee8a8b323c64085451a693db64eb8f6910293dae0b181a69ed3058c7694b47968e06bc51a4c33986610dc21587ce9ec722e4619c8e7085e1f4a44dc89b13c908961128f689153375426d424b9ec617a2122c24b048a123244dc8a91866226c227889c915322a445540c3818603ba7b2c21d1ca9323e7b28c8e9ec73bd47b14f69844e00727b1cf6303b209d422384911ed11ffe14082850ffd3da626d84651bab080403c4c05892e37524f2c4971809265e4f28285132d3d9e17183e307f91d5613e84e50eaa09b24cac995089e264a7b2c19f032632227b1c2751457111c2488a2b07f93d8664a8d83033235927afcdc7003a02bc1b74121821604827aeca071da624fa4bbc27d050225da7adc27d04d1323e6a98545191d3d6611482be9eaf275c14289889eab0a0413e89829ea715a430e4d1f9a3e354c0ce8c8e9ea309741284e079da609f47034f4f843a086c4bd4f4d96ee3942704ce091cbd3d2e0c18df49d8312f47288ec09e9312645874d1f833606946444bed9a3e2fb27a3ceab0a8d3d161a88ad49e870d8c19941e7893a079a45ec8bd071a22ba56aca95071a2b52524ca37071a2922566cacd071a2a327a0cc0f04552ede1ed8bb69db705ac76d4f3f88fa212a79ec3a31bfd3cee1d182ca9d2b05ac74a4f239e46072a79ccbd509c538961d18e249ddb0b3c21a8b949d5f0e8c5e042ad842a0ab2234c46907e5314e1f38c52930b0b3477643f787b63aba0f3c16b03ce0d540b5849d043608ac2bf85270a0a183c1fb8985097d3cde5ed851a9d5f10cc7574f358a9a167a799c4591c6137666ec84c09e6310942198852911f12744474f2f897637666ec8b729e5b128c2548b0890cf) (q (ReplayFast.packedGroup 6 0x126c4208fc512813f9613a811c9fc72df41fa42659b2a35ec1328d1a9083126c42049d184e62742153c217054d3f861ae84970c320dcc1c582cd1f8d07160e2815b04553f7e0428e389fbb06bc7c84fdb85023bf27ecc2751f6711247d44de188620fe2128c48908f609426dcc08509e133ee13982aa93bf0f3c7e04417829e277a20ac2ff05110bc618582f086730eac19c43bf882a105a0c5c08100a902fe11a80bf03150d9e1bd8e67077e13bc2d842bf86420a2204ec24f091a0afc04e8dc706cd23ee19188fb1bc1139e2738b51879a0f22517c2c11bbd277e15f8b50829b01840a6413f853204a409f46e79dfa1b9c77749cf86de212c31c49979b7229ea4c9c993145e09ec4e74991939a29f413d8a2892fb25f44c8828513bd25f6140827d12f925fe4c9828104fa25fa2e2c9970b8932be5e88f569957263c14289dc980330040e081bd195d300665581bf19f51636042858c8a9f0ac417844fb811213ea060c0c10a9d2ffe54884331045010e02180b697fb0d447db4ad786fa2b5a5d2cc01174a2ffc5fe837f1f653f5e0718b609fab04ac09e4fd3862231127b7c0eb18893d86248849305c1325600682ee832b065c6a38d65032a32520cbcf61033a065c6404f619a6a068c6444d1f9a3e3d82699c25702a7054c0bb4bd381d606825e8c27d050225ea04fc09f020506865e981a11a662f42643c3ef1521298e1408f6e940f26c4503827b14ad282e50589b904f6298a3ecc7d90f86206a0d0cbd30342068c0cb8c869e1f12847874fd1863a0fea700cdc91c023712333c2d90cce2e0a7e7c39514492eb65d68c929f9b11fc24484189a6706740d281a31a653f2e13a87aa98fb111c2324bd197a231f2114c01b003208a27e4c4490b513f1e75f8bb89f8b10cc69b4fc3899a136a6d9c44b05be36ca79cc27d1e723dfa7e0c3ab07853efe24e8e9b17953b563f0895702ca21ea75bced51d6e235a7ddc46b04552b5e7d98fbf0922123c2498ad715a23eec2334fbf892624c27dec5030bcd3eee2488493106a2b440b389309f7316ac2e14fb78922124c572883702ce24d2298c5311cb53ed60a283d49c87390c1f84fb3891e124c56b849109262b4421988349f6308740d7826e9ed7059c7a64f1b894e3c6a768c1ff1da13a8e7518f6a9f5f02546264e8384f6371414d81ad1d0537762498ddc9aaf05945b94d3f82d6119a2dbc0130b6d34de0b38466994b112c1fe4c85830632925e9cd3717a6321269bcd370332065469f4d379a6e067c6ab4edb892e3b6a7d6c28f1f5711740d84fa989263e9e26784da9f4b0e641ba4fa1806601ba438c03d00dd1f0644c887102ce1f027cec04306d93e46142822304d115ce2b9820c9507363c2048d5893272a0c4f0828513252f1625381831789384e6e2827b1c2534f669e8d471b06064c6b24d3d9a7a06840cb8d529a7b34f40cd8d3497ab0b3c1f84bad97aa2eb27c7c3971bfd3e3617a88fb802a016a445c85f0fd205ac3e9486f82c605944b245758aea23ec0b1888a8aeb059c0b2886e827f04fc2758574804300840334f83811e02f27c0c08f01f53db61bf838e9ecf008402a4f59873203dc077836f04b22f22135c22304d532ce030805f19653d2600d80191eb13d1616082fc8b6716cc22b4bf78092012c11e40fd889203f2264c57709920d5c7c5446987820ec2233cbf708ce11a25fbcbf7097905f6022817c9e7f0114775818d02e93cce2438bc707692da65b484e49e13133c2d445cb877603ec72c85ca9dd3371c1b6461f8a2a187a760c1691da52ece1ed85050a3a2ecc1f94b8d84e22e322cac4a30b2939fe20684071b312db62518b6d1c211296011808b010203ec25280549ccf0d2c1d440ab8a6639140554e5b868a0adc1774e3f863a157271ac08b024a03ea719c12b1861026604c8c4c8a57008c2954e2f865237ae1e68352970b126c5c24ccf81623ac2654c21d04d53296111823899430e746b04c3d85b22f92619c58f04d1000e00180bc9827397c7a98df497df0e146b14bed843a11ba5e7ce1b043a39a42374bc5844609ec11c4bb39e4a05740d681e49763112410b8464971f111c5aec2d917612d1e2668a32912b112c44a4a89895e09745c744fb809213ea51ac1271f15285e1f382f4940312ac21182011825276e0d6811893a7111c4b8cf33098924ce02182e2921b0e641b748ef88ba121246acb5d176522f601f8043023522a60c48ca1194a32a2451c3e305ae0fea002c07f0009227e7b383fe913709f448044a59cb2142220bc41709190cfe139814502450cde1db83d4849712d420f417186ba0d8408541118222092c13a8337067e05c425281731f050cde252811104ea092c223849105ae136c2678e5b066e01e244ac3e502e20ff230ac227021517164548a88894b044413a824b088e124425281431f351296125811104ea0cfc2238491074e3bec1458c3c887b0f947ba433f888e2f3a122c4a51e9106de058814307320f5408d80a106dd04460888c21048a0b5c2238bf9008a0f840db8175029e0e2c79f8eea848b3e5c088422184fa38fc76941118922111c1258f8f036e0e2c12285c502220b2421e889f067e0882122c1111f1e10f47c78b47022306dc1c5824b088e124408885c50592091419fc35d0c320af608a83b4848b0d4c0a181b70222092c1c580b106de) (ReplayFast.packedGroup 6 0x3af60b587c49bb33af43694c33818a03ca0dbcdd9027d02860db85b701620e640a1837507aa00fc0508d0892e311244b84bb5878211a47a183b2951f2a345da8c33151d3ea6415821d0dce22d2619c4ab177f0f043454bb593ce2a34548876d176a118c5474bb58eda2a5c51b8a95151e13341e08fa9177e3f2c3048a93133222bc111827b1cea06bc619860488c709cc7d48fc308c60a445da4fcb89661a2a7d4c3c108e21a2a7c2c5ef076537c60b383d904363a646f84b7d96fa318a154c28f05513e0e13c8ca888e707ec0fc8472849f093c5b94f7798c60594103824f849e1772416c433084a20b27b8ca11075d3dae1e083990579108e1e084228a1f143c4004f6387820f524e7c9cf08d13b5610d8c1b814a306a763c60900dd30967c78397184937762258ddc9b9f09ec7b18dc49a1304745b1811a9a0f09d40f2437d86fa342259dc3d91d8d0a7e0408083053d2b0e1be8d06957b0d746e7447f88fe2af459d843515852af62178429157911fe418885f084e219220fc48908fe107c0ff8fcc9d6f039c7ca837492f311f41cd8978996b0f940a783fc8a473adc76a424f8a4621b204ec24f1d4a02720bdc05d00c632d201bc14f03fe00dc0bd81f102ea112c23249b9893626e2665c06100ba018c6654f67872a0dd26d5cdc706e50df66d5838506fa36a26d5cdab06fe36ba7acce3b06e10b4601782d09d4b133c2468b9986ca2e626e9c1431fc92e661b1801c8eb309742578b988e5f0df44b745558aaa1cbc3ac4b7796ee12ea67bcdc91ba6397a664c12b026a33da442cea50fd605940b3888498af018402e8cc885ab112c62b889505a92bf6103816515f934161bd837d1a091eee1e08bbe8e8309d43a087888f2b0574769476987320db23a0c27504e23f2c3ab87a10ed21ca43ca87bb0af21d047ac47bb8e523ddc76f474184f61eec3a04881884e22023ddc27904fa1eec25983c108013d667508dd106ba32a407c846918aa1eec1db84a109c9089e11382109c1b383414e4e0f84f6383c0994f2b85720db278eca6313ed3b9624c842d09793a1e13e8e868abf02142af4ecb8eee10b437a4e9784c203c2743c29d1dca394262bcc5707f502de00c8015016d39be7378433086e28fa737cecb1035315e396817307fd080e62b82028e871d0c2a545558e5e15523a1c57712dd1cbe3a1872f0ed5010e6f980428e5f0a14397433782720cda099c27b04d502fe09980be8e8709f413d87429ccf37445af42538912094a5e3c21d1323059c78e46078c0e3e222b2c34f0ac925f65e383ae8aa725f44c8426984d609a44b785531d0d026e04d80c49c9f040c1da49b9893a125c4dc4e3b815a02cc00e49d1824a2742252c125094938ce0138e329bc310cc7b54db7828e3d62634c48718d1001609780049a630c8412a42c588ea0b12198c25d0661338603d8f6681fb085c07e4cb386f6399a122c4b9048907b622481ec995b01746594c8588923e12634c3631ee1091624b824483db09c40f64bdd886239ba5eac31d06a50556020815493a301f409e496f825a3e0a010c1bf0041161e03f85868a9f0c0c2a742c588f6122424082c4816b02d40578c5292b707f4262413f827e256a4b6c4491bb925a62b4823892c710d425482eb07b225460c184129293129c642493b984224ae23281f1123b38fc20e48fd88b2319230bc449042e185c0f648d5895a37f40ff851891030f645ea42a984e60aa23f3ca8901891c9e1398e4f13a116de1cc884a879f029479542bd8c223bd436942a187b23c6a0bec49117b904fe09f8399127504fe09f83d502861c9a09fc93b0e4e04fc1e6835102fa32b408883cb1f5218641ae8ebd057905f646a817d178225ba0bec2cb12d2252409f84dd06a224ac17d82eb054205f421787e6854337fc25788fd059625a417581ff0fce070e21781831ae105f624784651bfe132c63482a103e612bc48e8e3b1b5904fe1db84470892258c4408cad079e252409f896d06a224ac16788d50596118c4b482fb084e0bac6db8d890bd216dc670817d0386353246ac397127504fe4a4896f089222042238963027e23544958395127523561c5896f129212841678e971bc104fe250844712c61124440835108c624ac167838d0862378446a8d8b1a620594042813e879f0f3c4a8893b0e4e18441ae8619021a3bd41da4cad87822542153c271054d300671680ee97872f0c1668e750c0a2f3c301411983f604622afc0610abd09561e9835280cb01946008cac84a709541294ff3876e31527f8c3970995383670682388353155c0d44fbb844617f27a0c56b1e353a760b585d51c363eec1f94d3b84a2106a521c21519f5185e0bb817b0892185a09fc13f1485340610e8f4099f3109424c8e9c80cb01946008cf90386340229ec1c3037e34ea0a8c44702a10aa612c82a880eb0e3c2e1853d0b56152c177807700ea04f27f7c34b06f60bbc7dccfb9071d16b62d6850905de01d402a4be384f60a1452341a383460fbc02c8be305a138ce1878e331d52062a7f6c08b0a553fae08f803b02393ef66428fbd1e353fa621f8b6f04d13ece1388fb29fcf025408242c5858a0be27f1c83308662afa791c977131537866f084311d7d3b1e0b38fe304612bf679183f29283059c10e8e9c86630e94257833090833b1c24d849915fe21044e98afc9083))) (q (ReplayFast.packedGroup 6 0x504521442b852213121e2c01f0aa612fc21983c5085609ec3fe44bf803e1fbc2198552885720442198a28829f02740a78b8f03cf0d443c0414f829e1bbc219870e829f02740a7843306a21e920a7c14f0dfe1c0c37881e70ded053e00f86f2813b053c21580a10139053624e84bf13e1027604e814d1e2910ae04e814d1d9502760a7842b0142053404e442b885610dc0a6870083cb07a40f244bf958222dc25f8a408a1f2d1c08844bf835e086c6e2827b1c2616442c782091bf615a42cf8edf1d8208ec61a829c829f3c0c0a6c14f029a233c25f8275092612e4287844b1f86044225fc14f029a233c25f83e1089622546d988a31b8e06343b9493b9ce218620a7c14d097e274c4678c211e1612e408882c905be05d400b814f18aa1dc225fc50f029b233c25f84491276053444a88a302aa2d220a6c4bf12e2100c5cb814c88630c1c64c414d886210dc77d8f6b154e39bc69d814c972f233c22484931f662ec46f783351ba924ee25f8f19172e25c444a88cf07c236cc6e38f0b1276007c226815d0892228c44a84371c760dbc1c58c051f3924ee224893a972f3cfc25fc4bf088e308422d892a8b7f32d40ba44bf919e12fc7ac80a118d112fe7ac84bf0142233a25fcdab1e62127425f86050b1e10c421b87cd10ba2a9c72381af1ed62e5c2df4f59886210dc37f4f3188623bea5ffc49709c526665df810a919f2ffc00f89d31e16057479888cf1ebe28dc54c8999123e208c7ac821b1fc616e27afc4371069233e00f8f971ebe233c21b86051c363d627f1c19b1f5715e42c18df49f3b1ff45f487ea9f2f24fc5f489b09ebf1f745f487f2980b1fbc6024f319e7e3cc27acc9991796247a79fc45b176120d61c688349e633e5c5ff4ad1871a2b426c9c2950aa6364a735c1af1c01052646786031ba2324c67b834f0502183c29b85830c0a386c3f1864f17961af477f8e6b0536049c0a44efb803e1fdc21b899e9c8f143c21b8431154e3bec3f1885d0f9a0a140d78e47119d3bee00f87f108621fda4bec487078225f20bec27502f908960fb822497bb00f402081228a330f8428c82b91dd5007e00f858185263eaa172ce2d01ed08960f881e4803f007c1a8801f05ca111c11288a302aa160444a8b499b8e063671d890c82ab004416f81550319160625c82e5022208945a485811d950556451849107f6121c240847b02a92d2622388a3096a308478583e11e7d08961128f028b0310dc2158700815f02bc1b9401f8b02007c1728b49170f0b647794b49844a090a2c0c01f05ca111c3c0821185b20e74108424395ce10b441b422585ca063e1f084b508b6063c20d41e98b3207a2108c8a307f6121c1f28f58803f0b9400f84b9022202743b9418d87fe0ff416f872c81e72ec410082a6813b10dc2158852803f12e41728111088e3084785804507c212d400f88a31dd608940c68b87003a371c71d8e530421007e02283e1096a124478282e314220e9c77d82b90a3200dc00f8b490b02027412180f295730b4c7af42e585ca20ac1a88ab882f3006c00a817895730b94416cf3110a210b4596482b97ba20b45ee8ab910553cae07880f51e3b00d402d4aa79f3a2002172c2e5051a0b9422d8259031e2a9a738c35d1bb3393c04a83b49b931f243ef461784e2185a69dc38d1085279624984cf06ba12321f3c0df06e90b9617289e508b60e7425a818f07ce106a63fc6fd08661e9205ac487016a3ac25c3c4931b8e3d52553c4b51a752796172882186a21b4e41b843315c90ece224846486cb1364232436386c60d94199810307650f16410843314f90b961728f1d08b20f241e282191e3a11647b58497089a0b945ff8e6f1bb20e2c6028aa704fa1b4c6e48b87014a31fa1e2cf1d08b23dac22682e517fe124c25a8e71076e0f144f284cf06ba0e2c1f3848c9ce33c7422c8f6b089a0b945ff8493096a37641c58c05154e09e4267835d077e39c21f3c3e907cd3c7625a818f142d37665ff82e51bb22a9a1f3c48707ce38ec1b742e597fe0e645ff82e508b612d420c82f506be3caa172c48707ce3c74172836c954f2a9c78cc4370862214250bc41d142e106a5ffcf1917fd3e7621888089ed73f8c21b843110c13c767ce836e9e3310dc218883882ab05541b94dc9920210c44854dab924a10c44ab4c6988623aea62acc691c9d092e0c6824a97c702bc6d54a63814a2dec09f49f38a1e2ad4287877901422a5c287c50f13e61dd43a387191bc21bd24f9c50f13e5194e1cc865293e72a3c3bd450f94c631545f18c5513de27cc1ed84970a1d31565478ab697c72f8c5574a638142298c4f38a91123e37844114be3924a37844144a63951e2a62372c2851ba23a8470883b704d603e462a46a9828a33ea0a6c2850446125c67b8dc90d521814301860f0dca04ac2c785830a6e0d3c7c88239174202140a64727828a1c9a4c3ca63130e298c5f189d494c73c7413d8a631349055e0ab81b8951f3dac78c8a8e9fff31bc19e84429ffb059474f4ff988923882287c50f12013fde10d8cf89ed73fdc5478ab51ed62aaa7fbcff71ff23fee4928fc510512f0e1ec849917853fe654780a10732273c3b84ff78eea2a3c0508aae957310b455c41e787b6079a7fac5d309fe3c924e7c35d139d17fe0d785fe9fcb18641b7836102413af675e87da9f9b0b347a1ce69111d) (q (ReplayFast.packedGroup 6 0x4cc70088730476023c0a5816f018202a213fc09d1f7e057424e84bd0c0a386c5bd80a50d62134c16f81498e5a3dd2007c09d0292003c13f835992620e3448f8351126909fe24e84bd0c0a386c25c859b16f62b94052803117a61e0a018cad11521003e0a480310e36027400787828063052413f893704fe00c40a48351093a027425e86050baa0d621cac8771cd6240a1accbb7123d09fe24e85b7013a12f43028fbf02ba003c0a4860f0a6e163c1ca827508923a0c4ff40318062052457240318292027449a800f893a3cbc7e38031097a18142f5861307b6180c2c18e1b04362dec0b0888f17ee003c1ab83590b4501a60588bd300d102e613f80b90475052624e809d097a181470d814907da11bc05089450fb202844a8446f893a027425e86051c3611bc46b88511dc2255a237c49d07b6148c6ed43ed8972098404e87c3029216dc04e83ed08de148c7df895688df12746278f2e87db02743b08395872a21f4735890a872b127425e86030b06181470d8fbf072a39ac13d88730f990e563e08ee11011052625c8261093a16dc04e84bd0c0a386c0a4839507da11bc38a87d9814a1f6238ac35105c911be1c5849d097a18142ea86030b3611bc4828223071a0d4448043ed813a16dc0a48821072b0e2c24e84bd0c06160c3028e1b0162028455f8375059a2d6c428895710e60a0459841498972098404e8149073202841ca8d93139e1e6a1cac49d097a18142ea860308de233c1118714829316dc04e81490f4a02742db8149093a12f43028e1b1f8e0fb43904149893a12f430185830c0a386c55f876112ae2cc4140839510e605224a2c399093a027425e86050baa2d6c2cd82cd0c220d44491838d128925465d5879a920b127425e86050baa180c2cd846f04462412410c7a50b361c823b0c49d097a18141ed8fc7119e0b3463883551f76242238bc4cf09621bc6410848c8ccf0f7c4a842e587320dd43788eb705c916de2db809d0ec21c5c25c82610cce1d72452c3a11b39199e22386670eb61f0c1c6875e8f870e646ce47178e2e16dc3ae46f187321bc41b747178ec216dc38b446f87b60fc44c2846e8e2f027424e83990e2e02941ba82cd16b61d8a38bc49d097a181470d8b7b0e2d1d863b085b7813a22942db849d0f8612e4050850f1222292413a89d711422ddc0b188148f87127425c8b8717a63b5448845b7813a22945a384b917a616dc0508a488b6f12745a384b917a616dc25d86050baa386c3e145b780d2292475f8ad880d3050c13a812300d216dc1cc8bbb06e92b6656c8a4e97a7050c1d08b979d2e2a1408e811b16c600440624b47893a02940588c03122122964528a4c95b32edc51b48a5893a02744528dc315b2387a452cb47013a127425d80b1097223ac302858f14ca2d7407c89dd044609bc0d782d511492d761ae8f7a968f027424e84bb0c0a17545a38a3d176e29c25a3ccf315b33bcc16685d517722e1c53847f3935623cc7e287f28b37127425e86051c362dec7df86030b06086c5fb802d097a18142f583db0c262d6c0b085fd011a0ad42cd8b5492572f2c04e8ad910e63b844954ad98fa2373c40649b582ce2f2a439c49d179614040c98efe85ab09d428783c505aa0b6444a817317c51f665bd87228f871f0c40d88a71dc224623e1cb730f861f640b2887288a306bc2278f2486b72424735887a801f00c430983db093a086c5bd8161111e2fdc15a808d06b6003a176c3df08a20bb42074887936a34fc4434abf899a25b24a2cbb7128920ae3028e1b0c0639a474c43ed97d20b341f68f428b5f0be4161836c88ff20ac23f402180f60082269c0191ef909365478abe82f7017c0bd409b849a026a090c5af0022394c26984cf006600d409044c981221322553c4a71f792a660238e62834700940d14941886625022e5c1310b95264e1388c8486cf0d2c1b3497f97a634f2495c27b1139233e26086051c3617541ed8fcd177120b61998e709043122c04f846890230b345dc47fd95320e3456c44839de6107e0588e2d1b6d0e562278cf684870e54308893b05a60cca0f3c019066502d605286b0813b02d404e81e70892084404e8351048620b21e2c2d91e0d090e04e80b503ce090c13a8ff90906333a121c0b503ce112404e8b5d06a231fa0f3c1e7016a090c1dfcbb1028208045c64243816a1ff400f809d06a212e41308243078a12441a8844907c230847e88e2d083e37344088461077e347c41b4811889224aa3fec821013907a6138844903d203f2381c271168d079e0f3809c8da711242a9c21308ba11920aac97f132502d604e86d3016a2e1c2a940af987a0b640aa8487015e1cb22a9c09d06a2154a05ac09d06a202d441646d3813a0d4463f809d0f020b647838c3d07ca111c0aa81748aa702d412143c5890204247168be4829f38b478340b5813a053c2a983c508b212c44ad80b508350f1604e8351013a154c5c786d3003e0f12369c09d0aa61b4c0a746f381620e7466786f186c230ca369c2731de602c40a085e90245154e04e83510aa6274c3694553813a0d442a9814f003e2bb456d89a9099e24d410d8837117e1bbc65786e714991bbe22384911bf1154e04e8351003e154c1e2c295078a007c25c817704c2148c6a04553829e2b6c37783c908b639cc1d7847d090e154c20d46ef88b610742a9c1fd097f) (ReplayFast.packedGroup 6 0x2a605683c51e0e042c05682dd01523dd421e848908f62b6c24884d30f8502b60a685810159053638580a882170d4408580a10151042e78380a90286053422380ad09662efc6f9810b117a227a0a6c0a909720532054c0ad0b0202a20c6cb07156502a6054838b031a0a3438687a2831b0274728860b0a2a0a341e280a907161c343fe40a9831a1eb40c6828d078a027418b82450976182c28a87b901520d6218bc447078e121c3b4425187321c320c6c251013a091425d860b0a2a0a341e283171eea063425d86050b1e1e643908f3301f23e243a7418d87c60f94243818c8ffb0d643cf4317848a0c5c3b3428d851a0cde4118780851b1e041228251013a0a3425e86030c1e374429b838b0ffa20b419b8351018120b61a88a488ffb0d443fe433797d60cdc7bf428d9e0e091404e84bb0c1e14dc128875d0f161d241468ba1040a17dc4ed809d1c9a1c6a411c2e50efd0a36128844709221dfc13b8fa680af09cc12c805684a302b414680ad04b2111c7ba8ed104a11c3649d86190c220aec41640b381662ada385c4b9022104ce12c8b8a81670e3458440ad815a28ac1398132815b02b43998f0b015a10f40c88447001e124405981ed03c61bdc3c28def03060732059c0b31e1602b4780809d0dee21cc3854149906a208a059c71b015b003c05980ad1f661e62059c0b3015a0274390870d0292127439c4149897a38740a448879dc2387477248739d363b820a4cee10e7102ce37e80ad878a02b47ca805b073221ca056c00f1b6e02cc056814890e702cc1ba47f3897a181470d87f2905716dc4c382eb02a920860b18fbe8fe71cdc5bd871e8fb3394430186e58f361d443c186e50e751f0e3968ea4838f071c79a8efc8f833fd45b9471786ba25f438b478f87b60f7c42d477d85d6070a3b2c59b152d079e0f3810288230f642084761869e3f7a333c66717a232aa3afcda3060e369239ac3031b191c666d883031b511c5620384051ad1199e5108a7504f6271a2dbc5b71415181e25184e312d218722dbcf23050a25dc4ec45a38632183425d459b859e2bc2289ca071eae09f41408974872b0f241d841899152062460c8394815702240558f8a8a1f2d640e6446f88de101c2048d9a88df35742028d66838334d465e81c11aa10fb656a8af8872b0624603435b9b36359c2048da086b31dc442087a30f1a375c3ce43178ed61d6c3af8dd70ec90b961e08f8506662ed400c810285ab12cc211419f969a314c7aa4069833e2a62007c00f00d21cfc099c13300d2003c4df8fa3135d04ce00789c500d301a416a800f0e6501a616a80690266003c25c89a705ca134c1a8811105db0f041648bb5075e11f44cc42e5934e0b7e267817c85ab04cc007806901420e6439b861101532eac16b882c80d301a400789ab00d2003c099873b1f4626f2034c133001e027403480a90c0a17545dc82cd0fe60e64308837501621cda034c7f309720e6403482d509361cd216acb5b059a184439b4133801e027409989a90e7226ec5c380b111d62d7407c899d1366126c25d86050b1e1ce44d4898f11f225ec3038fb1138e2afc4444133801e02744d48739016226cc24d89bb0c321ac41c582cd1f8e270a054c4bd0936221c47a400f801e02a409f849d013a12f43028e1b0c1e14dc30185830b1e24ac4558ee1103d02a600780a90f0e04cc24e809d097a181470d800f027e2dec05280a917561e7a099c0a9001e1ea2054c0a9001e0b5424e809d097a181470d8a631ba6028424e809d097a18142c780f90266003c50140a9801e0b5424e809d097a112430785370c0a163c13a813f0152003c50e42d5801e0b540508a5285ab003c539427f978a1f82054c0a91f7d08962978c8882df0f7c2278f1a829b0d4408840a982ba3a0a016c91f071a24c2007c0a9005a003c0a6835901420d4438e838d0e31053649a8eb3124a2e1c39040c193ce0e344fc40a98182027401680a9029a0d443b6838d0ef9030604e800f005a02a40a6849d097a181470d8b7b014a12e4060414d893a12f43028e1b16f602943c0838b0c321e62054c49d0b6e027425e86051c362dec0528fbf02ba00b41c5800f097202a40a68143172d053604e8fbf02ba3c2c24e84bd0c0a386c5bd80a50b1e053445f8c1d13f9053610d838b013a212c51283551caa05341c68b048153029425c827505aa02a45e9850e81533c2c22384b904c220dc1128b9f15cd00b601680a90e360274054816f005a003c7df815d1e1612e413088a5093a12f430585150f0a1bdc14f8666815305bc016800f0b6e02a425c83510a1e09d41ca40a982de00b4007849d013a12f43028e1b09722dec0528bd30b6e02741f584b90a1e09d424e84bd0c0a386c13f80a91dc2200a14fc77d0f0a0bac3b6427f8152224a0b7c16f005a24d20b7c00f005a16dc04e83eb015227f2016c02d0732027425c82611b3900b60168721005a003c2db84b9170e044455f835a805b003c24e809d097a181470d84b916f6029401680c19f9e0984172402d818212742db809d097a003c7df815d078a3c2c3b987a707be20ac166878f093a12f4305851507be3efc3028e1b16f600b410d86030b06144c05c82eb05da104c18b8183053e188c54c40c1813a16dc00783eb015209fc50640a99f7e127425e86051c362dec016821b0c06160c2c78e6b04f6))))) (q (q (q (ReplayFast.packedGroup 6 0x3f845df88848e1704fc7e2870a836f119c0db4793877e003a38bc7171d791dae0ca81d71a3d1d9e14a80788bbf05ac2ef476381623e923b0c03d16c62d4c7d3475d9cca16ac1c2834b192a30ea1becd0506f91d463f78bf2838f081c0e3474d988e0dc23a4c7c31a851d166ae834b1ac51cfe00f858a85af0e645a48dc705ae0db2395cabd1fce2432108c44704211c8e16c8934858b0b1417b83fa8e2f059c0b288748e272a3c523470f9b921f240b288788e1704fc0b587d08e130e5c70a439586ba0e52146c28d106d1b9655c8ee88c770e740588fe48c63386c2c783ce8c5f11e46f3401b803637a21e7cedf079e32a21dfc19f07d60efc264455f84022ec2287c3eb0991140669f8892899305dc07e43f5859a0fd225fcdad081a35b219bc3d91d3109463648e670ba508be14b800e833f02740cf80b502ba119a0cfc19f0e561c6c3908493016a057474f87250e2e1c7a0cfc497016a057404e8e511bb618141ed85d51c3604fc39f83f9045e0b3405287870d621e7a05ac0b5015a1e9405a80ad04a2132400f87830f360b943d9819f1ca108ee61a823a84a303f405680b50ec5067e3018dd10c0a163c39187511f122fac07c8ff30f3502d6264801f0dca02d426684b304a2143c0cf87990f521c341c584c11712181405285d5097d067e00f82e510821e7c25e8b5b07b6067a128c337016b1b94264801f01fa18bc3188d3f08ce058412880b50a0239ec5ad4501803e1ee431d84971c9a09f47438793181a140409583b90abd09463a682510e9d18c607e84c90dca18bc00f876b0ece1d1424b80b516b518be00f875d1f8a34fc3c587490c5e18c424b827d1d0e1bc6606858b0a0204ac3b046e58e361c84128871e8a1f124c3a6874f06ba25f437840b5859a0b3c28787ad0f3202d4720450f843a143c3b8884118363d9a287c35d0c221ac45c1838b014a2e143b744c981fa003a25fc8110d61120e1678a92854310a4150443d92f2388a134c22304d10f1602484c883d3085c0f441a38622068a07ec0fd078a0a4425f435986b2211a0e9c45d0522074a1e3c1671f7d0f161e383c5087a0f1c390443d9f8a1bf21e3c0fd05220f1a1f3c21b043a1fb21e3c0fd08ba074e10a836503a50f1605687a5015a03f4172879a855b0d4454741d3828e0aaa07ec09d03a602b415680fd16623f1442c419f8c0a180c1668bce81fb03f40cf8145132503f61568707033e03f43c582ad833e0ab410b844902822e3413c8ee70b150ab60cf82ad03a60f1c1e28fb306b21bf21e3c2ad015a1e92156c2ad033d0f167e286f6855b051c4c941d3855a257c0e982ad014224fa0e9c2ad0e5503f61388449042e03f40f68e2103ee078c28781d2855b02740cf82ad1ca2182c1388449042e04fc7738bb285bb085c02b42ad815a255c05682ad01421c8a156c0ad126d067e1e2819f055a0b7400f8d3f1f8a1f5216ec2ad12be0ab41e2819f05ba08a4156872a85bb24fc00f8d3f11890ab60cf83c5055a0b7400f8edb0f96007c76d8e510c0a17546f0816716e6227216ec01f1db6394430285d51f8a0d443e28bb70fa10ab61e383c5033e0b741f382ad0fc10f9e0cf83c5078e007c72886050baa10f41a883e70fb510f616e82ad803e0ab216ec87b003e394430285d505ba120c1f3887485bb0b743de43e7976e04fa1e3c3c5003e067c05683c71db61f1c00f8edb07cd0f1e43b801f0e120ab672886050baa355c09f419f833e02b41e288e312ce21840b1801f04b2351a0cfc3c5003e02b472886051c360f1c372870b033e0ab43ec8850855b02b4114843c833f1b94385843d003e255c2498e510c0a163c4a6835d1216133c0a2827314860ab409f84d304f209040d7819f04da03e47f5443d803e39443028e1b08791c2e38586e590fa1c3c46b801f1ca218142c78e1b028a09cc44c8edf014a047407c8f8314850f1e1e280ad078e1c4c05686e5003e39443028e1b045221444ab87d99ed22862389c0ad078a0f1c385c01f1ca2181470d86ff0e463da43a846e5803e39443028e1b015a10f641c89ff1ed224da1e3c8c1078e235c241870e878f007c46e88b511be39443058515092e375c46343c5813a10f4056870b0dca0f141e387ca8dcb02b421e870b0dca236c69f88ff07ef0fdc09f46e5815a10f437287130e16394430285d5172a0b3476d8eed124a3bcc3904713815a10f4385852308ce21ea385c8510fd639443028e1b0a46255c5e589c28dcb10f405686e5078a394441c86050f8e3a743f046e5815a0a3421ec43d015a1c4c1e282291ca21c2c3028603059a17543728c4f07f11c4e41f870990721f1c76d87dc887b10f43f987d904521c4c3848e9d0e551c2630287088e2708a438947f3887a02b43f5c967139a208447147d9887a02b457988c51a7e24fa384c4bd1a7e23fa21ec43d04521c2472886050baa02b43ec8b95059a1c2a3e1cc81060a3512385c497073218441ba80a50fe51c2611480ad05ba08a4387443d815a394430285d5087a1c2476d83511dda247a384ce510c0a386c4d58ee1126d10f646083e79f8a21da1e3cedb0fc10f163ea88611a7e1faa1accfc512950c5e71683e685bb3f14384422981621c9c1148db6858f050467d428d95ca3f1449a424582ce3fda114cfa101be0cfa0a6c229058d004e0098190821709cc7d340ad9e16) (q (ReplayFast.packedGroup 6 0xac161836d016d02561a8887c804f009c0c540938086356c01d8d6100560c04049836d012e025467f837f1eda170c2d58e650eba396c4b78d63105a357a04ac093008600ec3088d5b1ac20c0401580c71c7a349468980c91912009c04080550a1a13ac4e888888127010c6ad802b0bae32f4408802b0bae32f4174803b1ac221f404a8cff06fe024c3a283d11a4a02647d78d1281331d0c4e84095807635840218d5b060200ac0648c8919c2141c2d58cb31ac6026444d4093805600ec6b080431ab60c041bf85cf0b6237b4276896f0726344c05a80951689010e01d8d61005621f471f8d5d0bee32f40218d5f0126036c6448ce110f214341bd84eb1ac60f4469289d10c72344a049ce3f1aba00ec6b08309011d010e71f8d5d007635847168c89061238b4644802b0bee32f471f8d5d19c2143427584ed007635840158f6d071e33fc1bd8093018e358c6268d1313a2349201dc043007603d42dd8d5a81eb03d465e8811008600ec14440f58056175a021c03b005603d46ad836b008503d643e83d31a4a0f346b180e1191202046ae8305004e0154411850680770e8443e402b981630240158cbd00763b1a047ce2d191100ae0478d13022a043469280f5191200ac6ad8c0b0aee35841b583250b9115de03d8e3f1aba0c2467085090a1a3a34275813d025200866ac81f903e635440108d52811f043469280f5191200ac6ad89d10a96142c2bb8ce105fe023c41a8d60811f21f41b583cd1266358c06682b919fe35740478c3a821b21f40868d1310ca04b41e883d31ac6358439787eb0a6503d60158d5b01b7038419380c901b603d22e4ca3305c100ae015807b00fa21b4644402b90fa00ac6b085c919fe038464483d31a4a30b42a588838a162a1c6b245c9911600ae0158cff0b92220c44dcd13061e338428684eb13a2031c69245c9805633fc0868d25067a357c0648c891c66358c19ac3ab066900ae015837f1aba172443e4899828634922e4c33d1abe0bbe1a88288805721f417785b10056357419e8e731abd0bbe6f684eb12de30b4689810d1a4900ae1588301005632cc1778d6300ee0d341e88d671a4a17242308d53037e07ec6a8488f94ba10a452d488b819a358205ecc8900b2338468f81951d1632f2006c5ab1cca0bbc00680bc90fb21f414648898bae32f2443c21b1f562dea07acf9501e9220e0648c8890fb21f46ad88831abe02c42eb8885867a32f2441c353194221f41c58611066921f65ea8353064e0dac6b2809d099621f42308d1f01621c1243ecd6509961074237809d045121e6184853090e70c241bf85318a623382437ce3f1ab921b606d8d2490cb031c67f48479c9228d241cc30b1ac920d61898d64905b31346894825867a356a273c12b0252358c2738d5890471d740668cfe90230cf46af45bd973a2e6c26d455b8ab6318a146c28d0b7a293441b8ae913fa056c49a45bd8b7a2b6c267828d0f021bbc57283bf003e34fc49a45bd8b7a24d23f9cba718c516f63c08adb099e1bbc5728aeb077a26a410d89fd0b7a09e41428aed08ba380a2decae9051a05ac0d785bc8c2f007c69f428d93fa185c3f98811051a1812408caeb097a126c567428d9c362bac49a8ed302ba02b414647fd9f8a201a3f9c09d15d51fbe2578f508c2f22fc3c08a31099e2b6a114ca2d0c2e239c4b58229150221940ad8b428c2f2bd42498617099e2c8a3dacf8709b5185e30487b484532c8c1148fb315e908a63da8b3504522bd20e3c27d038d07b60a2827303da2f7430b437d86fa2b0a3f6c06109e11fae72c8f808fb3222c3ec886f1d9a220a3ecc85f10de23823e8ce7d1d7110660ae80ac851f128c11c8f531c210a0e10381630b7109661f084ad1dd607fc17a8dfc837b3b841038ea2835b24840d68a39037a1f444cd8c65089a0a3c20c8a9f15420f7c4128259054e22c414189e884b306b451c87d104b2266a3e8c8250fb22a8c3e888b10832221c54f47d9837a06b47148a388fab057407e47d1837a06b451c87d10e062a723b7c285129106f60de876e89c7057405441bd835a28e43e88a9d022206f412f80f2837b1f4454e81ad147204441de899b04362a9420c8a9f11622a841ef844f13d206bc1428fe8835b1f4454e81ad154a13340de88b1151637743b741bd954227a4412815b840e056a0d6c9e908323c3c3e88a9d043a09f43ea822109c6057430d86210b1e14dc7ad8ba10ede06b410281bd1162112c68347d588322a7c2278aa08de309f44a084251d0e34fc37847d18fa2059c41247d193d2106454f83d91da615fc282882508520fca2dfc01f1db5106622d88250b7e248420c8a9d15420f6c0b38a8f154a1f2470b8aa28f93027467a44198b7e12d41f08c211c7e10622dfc9210f92274c61084471e162a94022815d0fa22ec42df891c8fa3266c51c8e8f0b711f2654e8793154612b479e8a9a82b7058c436815b1ed11f1e1bd83851a1d1f0e1cf82ca8f7b24bc76989f68f7312f4728849915891eb644d890e8f530bac0ce41a5888e0562003cd6b193636a46d78db1000e36120cec19d034a329c0cd8c8a834b06940cc8d70833b3624648819d1aa905660ac833283cb09c40f247a5809a018c1a284f08e172304753893686b302743c984b5016202843858fd901420d62385c70b071618641ac470b836e0fac38585230e1e) (ReplayFast.packedGroup 6 0xd1c0958063008632f403680291912011c44184f080db020411240438076356c01088108053009c0108d5f0a5e32f406b8092804f358401d8d5b005633b400580431a26009c0368073005206b2013c0211abe018c01d8d5b00160d1c095802719120acc17f83231fde3572039c3b700423024605837b150a357417a82fb05862d341d786148087022c5aa8c271c6900ee01d8e2d19123594185886e8077002c095802b19da023c011818b1d5230c2005c03b0042357c00583451aba0d246b38043005633b40398c890046062c28684eb00ee0322039c03b0042357c00583451aba010c01583230aba01b417d82f5098600641318d65152e007c062406d805604e407840439ac20bfc2ae80291ab5002e01d8d61001620d464480431c5a356a021c03b1ac2002c014c30d1ac9002e0218d59025200846af8063005633b40058c890046020403d400b8016359c014806d007601346ae802b1c7e01ca014c085005101b60058d670086356409480211abe018c29c8547012a00a62308d528017010c6ac81290042357c031802b19da002c6ad806d197a00a403e8099011e01ee023807a8133002c6ad803b1ac238fc6ae8087860e359203dce37031501b60058d5b1812302c2f486090bed002e0218d59025200ec6b080211abe018c01582cd004e3224005804d1aba0cf465e806d00e70dd419186ae801700846af8063007635840218d590252009c644800b110a01b617f852e801700846af8063007635840218d590252009c644802b059a002c03e8085197a354c01981dd1aca01b42d385ab0a9e3574191828b1a6a0ffc1ba8c8680db00846af82b3005633b416883ef0ba234d2005c0211abe018c0948027191200ac67684f10ab217ec2968e890a8e0cf465e80331f4206ec04a8b551aa6002c0e781b31aa1009e023830f010238dc0134043807604e401580f7008608046b340678116344a021c04303f200ec6a880211abe10ec0158d611ab6359418680671aba0c8c1ba8a9480cf153c20285b28087023c01d8d6100860c244374043810200ac676802303f2062c2848e8d008632f403381c1037e3592021c5091c8a141c755850b010200ac6768023008e07e46a882790042357c2f4820103e606ec6b38ba31aa606cc3f681b51652002c09285a48077358c6f583250042357c01d8d5d068a01340318d5b065232246b280810be62a1c237850709ce14e201dc3cd1d91008601d8d2500420afc021403b805633b40368d5b005e00846048c0b007632f469882551aba0bfc194804d191235940438d67193e11bc2a7834d05ce17cc039807a810f117c2cb813680f7322474085b509e2144404180591aa617440cb403b804201b401d80e7025d00ee02e8021005633b40698cff0112277c6b18135010e35743a2838509fa01ec01d4087857e008203acc3b070a14ec2da85ce80db00840f183250261008677a8d5b005633b40108d13011635845aa8529010e01b469280fb00e604b42958cff019e3222036c02b19da0084689808b16aa14b406d4021804232f403a806d0022040a03ac021197a0cd46b18d61021e349419982af05760b046ad8d5d06020dec03a409786023fba010c0211a4a025c6b18099066a344a04cc0211a4a036c2968098804335840558c89018e35741848ce1004202ac19682a51ac60eac05d40c7865a02ac1528d6319120b0420a81f4815728bc01580f51aba35840678cff060235946ae82b1005633b4026802900ba02241bf8fb907520bcc03b846f1f1602ac0f081fb0a6614ec10f8d5109d213d40a582d119f20e4204bc32d054a00ac6b0807d025604f4063854b1ab63a046598096854b322403d8d5f005633b46448023054a0d4c17f80550a0e16ac77a8d611ab632cc7398d5c854b322477a8d61005633b40118d5b061e015428385ab19660bbc6ae41bf811e338415285070b5606fc6a984611ace3bd46af82f11aba0c7415c8ef71bc90bc615b82f0837f06ec02281bf0ac235420facce1067200860108d1283c70c7c1444131808609546924021805633b40458020825f00ac6768d13191201ec0458d5b1fda358415f8ba919c200862838509010e3a3407d812f0041024e67f80930272209467f802b1c7e03c46ae8e2f17dd024e093802b19da01f442340439aba3024605804319120ca471783531ac6024c65e810d806601bc30481e28087010c6ae8081021a141c28685ab09d604c209bcc7b00d904c60988d5b1aca153c6b384e7019104c615d83391faa358a086c081005633b40118d5d10720152021c02b19da344c04581250a9204e46ae80431912020468981250279010e689802b065238bc1a98d63008632f40198d0900d902660158ced0116358404c8b55191203d60638d5a81b700ac676808b024a150407d40c983ea08046a980951ab1031e15d8039064e30aa04cc02b19da02047f68d5b1c7e357418484a4812f28bc6ae4095810a14fa049c02b19da00a40498d2507a6025403981371ab207e40f98d511aa606fc0338d610a2e3a046598096812b358402e809500fe354c0fa81f31ace356426f8367012f3bd46ad409586f60d2c0268866812701741a5804d025601f47254043805633b40458131008635841e98d250a922742021c02b19da022c1a5837b0b9500ee0738c888057024c6ae809505ea024c6ae80430076))) (q (ReplayFast.packedGroup 6 0xd44223801d07f6001401e81fd0a320e6402c82e3057228441d18039007e05fc12481cd013a1024591403f892212341208260807b011c1cc8351088e00743748079008610045088491091a011c1d1844707fa0e641a883fb1e0a01640ba811102ba28cc3a082190716027426086051c3608ac38f4005888e00741fd804707320d4402c8df31e0a1ba41fe83a30072010c0038491007a01e42008111168a03b471e81751466077c0eb81d1000a02743a0403d888e00741fd804707320d4402c82e307fa28441d183511be600e40038491007a2d1408480ed0136123201ec351008612440888fcb099a3d2200ec04707320d44223848107ca00f444f801d02fa05d200ec03f020e0072020c399088e227c2488def02e900fe0238399088e0d4401e889f07ca001c071803f008e038c066804104a6003a020c04707320e8c570401d808e0e642238351007a0f941f18a110746001c020801d044e003c3c440418912111c44f83e514221cb405180d9007f2f840ba403d808e0e8c008803f088e0ffc020803d008a0e643bf404586a2001c033403f80220f8c023839907460d440038933007e0114033c1111332046a022c0470746011405687a080b33e4c1fe40478086001c1ea403986a2010c00384470922011c1fe8f070902122423d803903961792023c3510515010e02184470aa60f2a021c0431d5e0f2a021c047008629b442688d312a62c9c0ad8a14808f074c1e54043815a011c1e584471896274c10a8042808f003c2c083ca808711741488c65040500ee0d781c6800f0f4c1e8844702b23dcc0038201088e05647b98e31000f00ec00381470286111c1a8806d034a010c033828b04ee05cc44a81d10bde011c768876b1099011e00f82651b3a0b5c060403b828e050c2238067007611940eb82768077010c223835100da051c003806708c2003c14581ff1a3e2132003c44706a201b401d8351000e0f8461085191c7e372a003c03b01a20a8c0338043088e001c0f881d71a660982003c44706a20bec01d84010546019c03581a50086119422681fb199607fc13080dd01a2050c15180e500d6057461f825706de027c0a985f5000d00ee06e80d102860a8c03380e506a201ac0d2804302ba111c23e847b075e0dbc1fd80771be638fc2328105089a07ec2fa8cad04ee117422d84b71da2001e003803b00b22aac00f804680b301643c8871d0e821d2c3cb842f1e9900ee4268149003e00ea02cc19d05d608a400f80588087019c223849100ea0fec1a883d307a2056471f8bc10596132c6ff80e508f212bc3178c1700d601dc23281fb040207fc665814301a217bc2fa800702aa16dc3a887a9130d001e1be8007008606b203bc1d7028609da03ac47b07a637fa033c44700ce0e8c35b4073893e2f5a033c44707a20f4c1a8806700db0af40ac8f7080cf111c0a1806706a21cac0828011113d019e056814300ce0f441b183b080cf050c3d040598ea61c947a687b6808f2aac3dc86050c06386c6e887bd17fe261c51d802713d5010e0218313061236b2021c431193900ee6908d8b1b7e339c6b98d0f1b7a370403f83450f8e3b72002cd951a3635ec6c1800519a500ce2ba87d70f7e05ac3fb402f801e09843ec85450e9220c2015c11f1fd62d4a014c09d16b5009e13e873e80471f4c434880f0fb217e43f4400d845217140064021805239fc1ad400d95063652005c00b005e356a005c00d05fe00ac67680291912008c0058d250042357c6048c0b056635940d18d35006614246708059017a32f468f803d004d00ce0158ced005232240108d5f056635940d18d3500163494722833d197a1664087806716a9003600682f5002a00bc6ad80211abe3024605833d008632f2017ce3f001900a67168d5b0042357c00683230a5e2212006c00b1a4a0034067800b1a4a32240148d5d061200bc6b04029805633b40118033005200846af8d5d056e01340058d2500c6302460585311cb616b465e85b51c8a043c2888d1300b2323c0458083098e029c6a9815f0b2e34d401e81dc806700a40058d25001a00846af8d5d019e32240698d6110f20c2465e8e5b0b6213b41c88599016900a60058d251aba00ac01480331ac20dec6b1803b017618643c0403b9aba00cc6b0837b1ac6002c1e88d248067002c692802f81a60032014c00b1a4a00340698d5d001a00840148bc9150a0ed46b0837b1ac6002c05d8d24805300a46ae8d6106f6358c2c083c88053002c44c400d805633b467f80890042357c6ae83450016349460480291ab60cf465e800d175201d46b183d107860f245c987611a6a3c1c6b2819507de027442f400d805633b404480211abe0d140058d250066307c0738d131ac204b4180837f16aa0034294402999fe35740058d25005232f40178c89064e011c6b181350075011e1e883528077002c692802f1912039c6b0837f005633b40108d5f1f1614ec2da80871cb500be0108d5f005e21cc6b0402f801600ec692402999fe00846af8d5d068a002c692802b19da302460585f7021e344c09680291aa638b46448023010600bc6b0803b864a0952017c30906fe01540068506805317dc01f802783ba165a005c00b025600846af802b19da00ec6ad802f004e00a417f8329064232246ae808100aa142c3d2404396a62d8c26d40298076356c0108d5f0016) (q (ReplayFast.packedGroup 6 0x1c9a015c8290dea00ac4198039151d00ae37a81430fb6200437a8093151219f41d187f1076e0a1404c802b04e609d440987c51e5205ac04a402b87462a2408f802b0a5e16a42e68eb5030d02663f88801012603e45428ec31e5614d412f86211926204a04ac0050115024e3ed809502ba024c4184095905e20c404e8095001e02b4547808b10660f6c24b808f16b6181430182cd16ca1f6c5e78800812b1f6c41880fd02ba024e400809d1e9a20cc41380071051023e00f8e50811727bc49389f3049a022c51f827d1f521dd422482751e122aa2045c08b04e227cc7e484cf1551022e4f988b50116267c55d824d1fba3c5c2c8408b95221c2455740878faa3d3203dc2170abe0b1c03ccbb103f607a203bc06d12ba027400c803d042e11245d8844d00ee0b1c0fd81e480ef01b44ae803d04f20a442c5895e80eb09e44a4403d851a01b401e895900ea255c4e980650e4101d6036895d007a25641ac872080db1c8400c844904ea3c244a5403d807a01b400f895d0fc210bc198892480db00f4036807512b901b6036803d09561f84705842f124901d621687e080db257c47c8917002e01b472f861d0ad209fa036c95f00cf113c09f403d80ce25740078067007a25744af8917027e113c013801680cf3864036892512860bac47c80190892100c17d80670fc101b601e895f122e0cc43f088f9003a04fa01ec28d00322afc39040198032256401e805912b90066201813f10f61f840368925085e00642238017035e0a3445182f912860bac6bf81510371006600c813e80db04fc036801992ae006400b406d807a257421e828c803321ec0d783eb07be00f44ae87e10a4610a46318f770f82174c48b844d089e160c27c895f0032319447c40578852318c34b816e807b1c8402b8959007a01b4266805712b2126443d813f013a0f7c25e80170c0a183c0d785eb0a6e10fc22686ef122e003c0d88279115901b639084b900ae25641468065007b00f44ab4065888e02bc088405780ae255c3c9801f00ae255c43d87e10a46019447e8917040e005c127813e80cb015c3f0887b12ae257c24b83f680af274c61084b90e421c8c088403d8a463a7a017c16b07b608740d78ed31e6e15fc09d851d1ffd006678d85631291005e00b8807003200bc50f803d14322e3c146403d807a25ec4848433078d00be02c8019900e00f44848a1b003200bc146403d851a005c01e8211143100f600b803d143e1ff4484404382ba02d201ec4af1c45005e146803d00da287c20c806d143e01d401e80a9002e1d3c55f806d022200f200bc90900da287c4f6880700ca010c03a8a1b112e005c03b8205040e277402180571f5a040c1ca8a0c80ef10dc24c84bb0c0a386c44b8eef08da11ac11886030b82182c28a8e5704661a4c0d5805114120bac1c3840f07120d3c09a84fa80eb01b450f89ed100e10dc03284c10c0a386c484806d143e00f41f080ad02ba010c25a822b04322794506404380da287c4f68807086e019401e897b093a12ec3028e1b008602b2036c03d088e228c70c8259005d01960368a1f1c3201b450f803d00ca00ba036c9ed071a282201ec03d143e01b43ac828c80db27b450c890912f6201c035c2cf086a059c60789b4807b24243fe8a18803300640078a1e8033287c216897b0032208444b4019943e10b41df8a1908061c0c00c402f943601ac50c8807085200bc788803c805f01ac50c839f005d00f601e8908805f25ec50d880703062f0433382951ada00bc2248ed080d7286c4bd8447087a27b41628a0905d6201c033ced1038501961658c2111aa0c7c15c825880b30b2c022c39f0519010e0ae8bcb121100f64f6842f12f6129c0c18f4f02ce33e450f80410b0a178411c841104f23c8401e40419c3626d201ec97b04f2199c017825f054d00be484889716fa26d200cca1f077e28645108e510c0a386c4bd890909c62f2a003c7bb08ba00141e084850082108c23e846900b2011400c81fd05aa07cc7b183a1175607e454283af1e8a3a44017812304ea003c1148ef506661d940bc800711860194033803d009201f429e80431b0d019e693853d196d00be1e0842308fa11a47b183a1075e11c416a8e91099e045c4f1862f00ce04340174019884611f423481030032019e1e0847d1ef1016602c8045177e3d8c1e0847d075e0ccc1cc80b680b301147b180e107822efc23e84ab09660ebc2348f45022a18bc77a833307421174002802f80820f0424281f303fa11240bc802e808f319c1828c5e808b011c1008044808f0f04211847d075e11a40a181e6808b0f044774043826a0d2c1c286c110cd010623182e4807f0a8434b8bf0807b336c66e840d1981001e6b78dbb081a36d2002c351000a111c01e81a5007e001c00c8e4e800f001c00281a5088e00f41d78041079a011417a83b5150a00fc021876d031224cc60040458516053a021c03f000a111c01e81a5075e0f343864041800a111c01e803f000e05641d78e4f1bb20f34008805b018500fe2488447007200147d384d305be001c1a88111059200f41d783b5079a1f9c08a86b7051603ba01ec35d142100e600284d305be0bb200ec44f02de187c72f400586a2011c00284790732111c23d83fb1e0a01641fe849102ea18243bf400586a2111c0238399003a0fec02c8f05000a1f440204005808e) (ReplayFast.packedGroup 6 0x1bb2057c05d0002032407083bf0d12127402980ae81c3014c0648001011e034c070868101db23f407740d38002014c047801f00ba032406986e281c3059c0008053011e160432b405d80a6000407880e100ba014c07686ce81e3017432440ed8002125c07640ef9cea0b9a076c0af0001034e47e8029177a0b9a02ec0530002034c02e808f0c96001c32b405d81a6032400083bf0c9e000402e80ac81a7032400080d304660efc07e80ed00bb027402e40ed8002032407e81771f661ad2069c0d30192000407e815d01da017c03085810d02378c34e405d80c601742488447021616640d28ce481db014c0648001077e1a3434480e193a63b9417340d38002014c04e8e5080a7032430280d301da153402e806101c23ecc077867b0cca014c0e440ef8bd6153402e80610c2619a46378c6b039103b630286c70bd6163c30980ce81c719ec63c869481c3163c3488c790ced034e06980db800a005a069c0050c0a163c63c8076819f04fc63c86988193031c302858f01c1031e00080c5813a01c601484c080db2dcc537861280a7058c3274001819200040298e190c51014e000862700da18b402986250c46086c02e8061040e058c0e2405380a60004319405380a6000431f80070c69014e000805f00c60184315863d00a611242c9851d0c26111431b82e717f205746f1862680a70004036805f00c218ac353862c8003000402980710ace13fc00280c680e30004038866b00a601b4355805d000a1b845d7865480e3000435d80010d9a133c3a08ff880a71b5c000c06d019e0314000805301da034c038825d00be018c02e80611886334468c8d7703f2364413e80da80e3000402980d300c60174030865b00e2038c12e8cd11aee043c694829903de3602071c05f00c601840bd8d170af619bc32181631a2101c6031806100e207cc0fc8d75040e190a038c06304ba3642000c01701da014c35282950ece017c031805d00021a3413d826b1a3a335c2c981170a3a28cc37186130dd9000607680530d4a0a5402f806300ba09f468e8cd70226043c6788d2d0d0e017c03086a70b2215a413e84a3044601c4000823a818b034c32e868f00be018407a405381da0f240308053018a03c402e8ccd184603b406980db00c2014c06280ed01c61a3c07782950d060a046be40ef84ba35e2071c0d301da031403080e300be03bc250875501eb19c46f181630c8903be35180c500c2017c35387550b26127c28e80ef05cd038e02f80610cba196c33687550942197a062c0d30cc2005c07180c505ce017c02e806104da164c09d851d0daa184c0e48ca30da103be256806300c21afc221844107ae0a342268df71c460a22071c0ed01a603bc07140db822e036a077c4df01dd038e336869d00be018434087ff0cad031607680c501dd036e02f80610cda1a743408de302d63bc437140c580a603c407684031e8a031408980d30bd231441b9828c818b01740308c57081a32ec06281fd198d031607180fa80a703c407680d3091e017476781f703f607e40298101075a055c25784ad018a3d1417380f501b603dc07d8cbf081a335207dc4df0d5a1a7413d868c81ef33646718cb1070a16da07ac0d31d9e075408b85a881e3034c0788c77037103c665680d3191903be02f806300c21a9436c80170daa1a9c5b7844081db03bc07684ab091e017c03080f101ea097468a40f5899a053419940f1895611ca077c0ed1f822802076c0ed051a05c479340ed8956017c031806108e6345a071c05d00c2097466240e18d1e31e433840cf819e034e0698a3081b7330c674840d19bd034e2678b8103f23e1a067c06d06a20e8c06786710ce6196402e80050cf60b2c17383d9084e2bf432040cf80e2000402f8a8901421a4463c821d0b2237ec2b486850d421acc254827b1c1e08ec5bd406d80da0324066c3a31dad0326375867f01921b8430985f10a6a31e434d40c9800a01b603686c4808b011476b40c78dc2184c375406d8dae18d403680c70cc2017c03080171bc6058c32540c7899e28c2061c0770186185c1df40c3801e185c03b400b806e002a060c22b00ed02fe090805a816709c47e4404386da0a32018c201055500b607e800502ed00a6059804300520d4401640298166010c25c80c30182125c05f80b300860d4401880291f8a2d92061c35107d9030605f8043016603040038af3127e3f1441f40c18182010e05980a10085030605983511599010e06180c1013a031c24d84bd0c0a1754021879e818f030c38e8fc50df1030e060878d01820e343b8879b04221dfa060c38b0e1a02cc06080050f0503060598007016a1e1c3c5815d07b61f2205fc005016702cc3cc80b307161c3414640b3851a0e2c402828d09260e2c04e80bf031a02cc42580b1099a0d5423e848709160d7c1b0837500ee0b344208029018202b420b8eeb002e3d9458940c19d76022a05fc28d170e3bcc58a8841059a00a458840b38f320a341c5818d016602c41ba8497059a00a404e8b11015a057403b8f4d002d02f610d8f2905022f640c9828e81773b4c00b40b9827e02745b940b7893a3b8c057c09d097902ae1ec89b502ce10a45bf404380862dca054c429040e05943f940a78ab63bf2051c00506a5027e1f4824a80d302fc1344025804a01a204dc0eb062d026625480b8812b107c3b1403984be)))) (q (q (ReplayFast.packedGroup 6 0xac487811501161eb40338429093e2d7c1288bd70c3a064c2b584108153015c05480b30e8e014c51884cf13d502ce08a808b043a00ac02e816717b502a608a808b11220874015871717b6017202bc057014e0454045802b18c6174c27f811501162404228813e814f014c08a808b0056318c2ee85271ed225cc25780a704b62752053cc630bba149c777821900a6029c054827903021fba02bc02b00ae024e08a808a80af318c05585d30b061dbc480403b89b2014c2688fc900ae024c487803b012621d201dc093027e00ac059808b02ca2a3c0498901007624ba059c4d900a61344778409389b213440298093025a0fac54780b3117603fc4d28e850af23a8402b8713159230744fb40ff9c32014a059c02b025a1c5c02b8053016603fc1cb82cb00560fac5478053035a30947c780b1095e041a07fc057115e010454a8e0713cd02ce4598ab3147a00ec4f64057805613642688053012602cc02b811100a6268c0558e27158102ce09f8057822213440298137022a02cc547808b0e2e00ac7138057043a2f1c79b842901fe268445b8f690af23a847ee405780ae23c209bc137005604e44f884d909a2014c21480928273389c029413780a6045404584d101661c5c0bb825f1a8d04b626c805309a23f22088c3bd00a5024e778808a80a7014c088809d025a022c3c980710c0a175404980b9027e05745dc80d7014202d2049c053025a024c045412d800a044609b808b00a6044403886051c362494056879513d9044609b808b00a604b40888772826f3fec02941319d0e04e409840939f8a024a098c27d079d014e555892d156a04c445c8115011605ac4fa8ed31c36167c2bc8ea1043a2a3c5658779026e014c0494137826222e40a28ac7148609e47cc41318892133c3bc82751c422a5a097c5810259018e0758062825b003c087c115021d047e0ec80fc8237148c05d410f8da61322006c00d02e601e4007810f112a001458b8b99034a0eba006c07904c2003c08788951e1632940c8847b07c61a2c14a82fd0019043e00283c90896154a05dc0bb00ed01e65d8820100f209c422584910f6901e616f8078811f023c56987911fb22bfa047c115161623244a3816b021e211404781ad160a2a2408d408f811e29744228207128e023c52e83a51c322f044db85b9161d043e4a381151616043c114408f811e038676b83a30089023e4a3808f16160384114808f16160efc03886050baa007c5b98b0c823701ac4db40e182ce2112047c0051609014638a84be80830a3440a8005149e01040b389108083010452a8051131201c430285d5000a293c08f8a51084a1b22028c04114aa0014527811f14a20914488404180820d4451b4041800a293c40a811f025a2a245288989030624440b384a7085206ec1ec869f0236023c0208a5700a2155c2c285e1034e381478d828708aa0382096c005149e2284488812514aa047c528881518c617742938ee115122622092ca4f1142047c5288ffd1029047e0928a55051a0014527891114a6003c04e80710c0a175408f8b72825318140388792824b3cec146411f82ce205208dc3d9085e129c02085850bc238142b18f1a822f086c3734115800a044e14680a38422028a087cfc5108901c600f8070821705dc05a41098a02240a083c75b0ef61ddc39880bd0b2a0e046f8400180020782082c0010de100960008024820700047254101800236e207dc001078903de00088ec81eb000478640f180022f32077c00109f903b60008ec481cf000429240e3800238e2070c001041d015e43a892f00ae24a206bc2cf123d034e0b58b7f1795033e2558459142d032626e807505fe3abc1a9407d872e3b5a03ac06d00ea01f45478f1306a22c5a03ec07d15562f041cf8a8c80fb001403e80051c162c5a03ec4ab162d01d603e8075099a1bbc064879880eb03243cc809d055205041df8849137a39744a6821b0c0a180c70d85831dde23344b88b8d163601d450740c9800a0ab2063c0050f3502be4a68097800a252a044ca0f000a283203ec581001d01b658c806d06a22ab2036c84f00da2cac21b807d163e34dc4aa407d80da0bfc08887a280db01b41cf8ae280db0b2c03e806d138101f6427807d163e2c944aa80410bc20222047c183085e01040b381a88113258c580407d964a213c17f84471c323b444e08b01058a1df2036ca891631018e000852f19a6016c7ca80351b2e33bc0318d9f1f1a36641a5806d1b3a035c0738d03199234ac044838500fa13f2036c2b1012d018e02d801500c60bd46cc406385163e5402d80351b2e351c031838b06020dd4015891f02c6059c45785430115018e7178d9c80c32cb442881831385017e5a08007165d01762148e7680a727d47cf8a448003017406386050d72014c02e8001013a017c03085d50b1e018c16683f108d609bc34c406380da1da4031406d80ba0d7436540638daa01760298001013a0174309405380a61b7c00286d480a7000404e805300bb17b4771807080a700040298297001e017403182e700be018403686e3011e18142c786a70d2901b60008053052e063c007406380c60184036405d80c6018406386050b1e17ac02e82e7019e01b61ef844280bb031c302858f13a6038a029c00100a6017404e806d01a63974344406d80020274057805301920efc036808f01da) (q (ReplayFast.packedGroup 6 0x25c1848167086a353a04bc02b02ce10d41678d4d1c7e352a032ca591226045404b8f3b0132181402080650146296a032c91300ca205a04cc0c514c101962ea806500ba023a04bc097102d01960538a61095a026421a80648133059c2ea8098814f059c2ea843301332dcc52f409794b6059c047809714c233e410d898b00e218142ea805c812f223c0478a5b003a025c02083970c220b3459d4097814a18040204093800e0072005c00b0219022e0058fa68113002c304406d80163e6a02cc00b0bb1011e3028e1b0235003601e84b9001900f601e800e808b0214071403d80f6132201dc00508fd007608a8045003a299c00e80451032010401e801d008a263401d8047073e3c9c48a82cb06aa37c4534404580b2011401d4059807600e4023403d80760ef400e803b1512299200ec01d00b202ba00ec01d0076016447b8a8900790076044803b019201b4045801d00b204fa045c08b00b2253a045c03b1e7600f602c829700790076214801c81131f7c02cc08b011200ec02c80c900da1c3c03a8e090b723ca42ca808502560d3c0248102811700ec064806d01120a041198297008e09d42248a310c5e0a5470580bf030d022601d8e19008e26ec05089a6810f014c742407584360a042be40659c1600aa02cc115008e022c588403b807601b40978058807701d402c800f00b200ec03285bf120e016401d8065010e01c430285d5003e2ee42f5833b0bfd019626e804701120014032828c811300ec0438089035e016400f807514ce39344a6408b81422b7201dc047007627ec0508a0c8077011c03a803b14960284532403b80b2011c01d8275010e01c430785370c063744302858f1c36007c7438ba1004e2fac098812b010a114c33c810280770164465800500762332043c087163a2b7c02c804706b201c430285d501162c8444083510055022e0458adf00b2011c1ac849700ea005c58986c3020a00f2045c07514d5021e02c80710c0a0014056815d1296386c7698a1281070cbc1a140758106016403a83bf05ba011a041c0590a1e01d201dc0710c0a175400f83eb0e1e2dcc01d80b880eb01d402c810f00da02740418087012d020e06d807580b2043c036804704e62c440a28075013a39443028b8d141e09e4318894c80eb132402cc04715c2028458b4053850215e470d8dd10b3e178c64940478f3200143cd871f0df6011c3d0879907460b2c3ce8799151202ac39b40478efe1e64023819f00e2007c30280b502ba1c7c70d85d5084208ac052846b07ea3e92027c60f0a6e18142c78f7f174216347ad4047818e1e6201dc8d10b7e2c7201bc4f709e603b4078804b046d00c604280258256038a005c0b3004a002c01d80df01aa039401b847108ee080412b8030807700ec0128329008e00ec005802501aa2ff45d2404780760c8c012403b804a14bc012800b01be011c01d84d7091e124c0918788808f002c07280248077002c01280e500760294018800b004a03542388477040207fc12b4031804a002c06a80eb009e135c24780311d2d00ee005802509ae135406f809d0b79002e01d8c45009e30a40128493106e3edc0cd800b17e900ee248848f09260d440158c4505c2310404e859a804b124c01d802500a6011a012c0250132011e012802b0922123c2498f6116ce00a42cd4025808e00945b8404780a6011c012855d18b5009601283cd1891011e2498491091e00ac2cd812f004a2d4402340538056124424982e11822009424783cd074d0096248849300b2014c015802500ea0b8460840478922124c1708047005501d601280530056016471f8047811601d2012c0530922124c17080a700a602a402c8025092612440158311009e1354023846516ca06640ff8c14808f013c61c4025808e00941a38e7318b100960748bdf008e04ac0278c2f01061244012809317f5011e023802a8153014c02c8c75005612442498311015102ce02784d508c9029e02980590922124c05340a985c23172053c2e100563f4c620405996ea029c5a7805915ae2dc202ccb75014e2d3c09a805905fe0c841928b6b16ce0e141a585cf0b6237b47c58fd7169501662478493074e0164249848f09220b845b38765025e00ac1c582e9015226e404e85a28153007c038860d06310166248849306a200ac170805916f1029e5b0849301b203441ea828c813300ac2ae808a8127006c17a404f88c2013c029802b0922123c049847f16f23e5402d8c5f002a0be463383011ede31ca049c04f00a612442478ead1f1a2de404e821302ee1f645ab404f809e014c23a847105f611840f8841a809f014c015849109260b84023c04f00b2011a045c313061e317a03acc5b062231ca02cc059186e2daa02cc30306162d9a029c49300770d44146402b80a600ec066805900562904549808b00ea014c01d802b072e024c23e8495095e0dbc4d080a505022dec2bc8e1b1ba2167c272829d076e194a049c0531f1e00ea045c02b00b2024c5624075805624a402cc0531e7600ee01d805900a5015e14085850b3e186c04c829b192602141dc810280772ac4015c057005601d4049803b00a6133c2d482750ef500ae049802b00ae22ec4978233014d00ae02b802b01262692015c02b00ae022c049c115151d022e49780ab0125015e05480570076014c43a808b1cda133c491408b8152) (ReplayFast.packedGroup 6 0xd4401d8ff100fa3e3c61284af1db203740e5808b000a024c00780570fed024e3fc80491391022e1db8eaf000a022c00780570dfd022e0458a7712c22cf405e885a81170124380405585fe0152038c2ff015d00ae182802a80d70c240154063861e00aa02bc42f0055012621a802a807b0c04015403585d600aa00ec3b1003900060248000805b0a042cf80570539007e00f80ac80433cdc00c401f8172133c05a80b1011602a4002800702ca00f4121802b059e10d4680801e802b36c41bf8d0a802700d470c8015002600b470c8035002a004c26580df1c5a038447d8dff08fa0dc400685130056003414a8070802723ec19480eb00b6004c0104035859603ac5c84015802a00d41a88852806b038400a8e1911f638b402d852f006a214c1d186dd01ca024a00ac8fb01c2005470c8e2d022a003403183510056016c14583a3006a0dd4035809b00e202cc53b89c905022cf2059c02b086a120c0b28d4a8137003414a406b911a21fc03588dc81270dd4015800d0f0a048c1b281f30a2601c60598db11b5a0c046d34063851a0e7c04d84ca802b005407980eb1dad005600a8329005b37fc1a88e2d0059005670c8e2d001a016c145852f002a00d46ef8e6100e211840f880630e9a0302031c41d052a018c075809308de0552060c1f1052a144c01580b31b5a1074044829e81671d7c1868718812700ac03180eb0e6a363a038c44902321192021c9c911ba29dc08b8960807f1cec37f81830f5d00362c0800c805b11f40214027885200fa006c00d0956382c060400d822a003401380ba801b001c00680bf012600b42bf85050d9201b6214809c805b024c03b800700da26d4016406d81260272016ced300e100362158459016631f41d9800c804f024c266828d12da02c2006c0b3098a05dc0368b91017607f40fc8d3d1a72003401381af00590306049835280db13142588459018201b41308247142d03061498f1304c102ce0f984c4811702cc7fc404f8166013a02fc08b0039001e003805e8047001c01140bf800e08a205dc0070fb102e600387a0816f001c3b240b5800e1e22059c0070e8102c600387aa815f001c1c840ad800e1c12054c0070e21029e003893c813b001c42b4095800e230a03fc00711b101e60038afa80e3001c4c14047800e281201ec0070ead00b6003880e804f001c3e9401f800e1ca200dc0071079006600e8007014e001c59b8005000e00640bb805f027e2cdc1a8807e8033001c434400f884e00aa006c00701262cda003c00d0226001a006c005000f001c05a800f18c2006c006833306ba393a007c0190f05003600c879a800f007400c8007025e003c2678089003e09cc006803d004e02844ff402780e2183c29b86031ba2181470d8019005a2e840138f7f17d63e7c105834f0256198c081400d967e238c514800d14f9007e00780a1003d00b600c88a71ed2246200fc4cf011200f403886050b1e386c0978019013a007c4ff8af3003204940988936803f133c04484c8801f003c04a828c801f011c264800e801b056c4b3400780f2001c00c86fe800f003400c802d00f21f8c054881b003201c4302858f10ba001c13a88090f9a08740d78f5b01262182003c01900e218142c78e1b003e0074003886102622022054c079005a00e42644079800a00b600c8851001a01c43028e1b015a057405d400d801e043c006802d00ee1f2c3fa801710b20f9c14280b70b223e6442a401980f20064014c35d003900663c98079015e02d4058802900f2006405780b504ea02a403886050b1e386c2ea801f06e60b345dc813f02ce207c42a801d000e21ac098880c815f0574014c01f005206da054c07901fa007c03886050baa05741fc82cd059e00ac5c183f308d6386c06040978d62007204ac7d112d901e63c9801f00e218142ea809502ba2dcc03c80190b1e386c0978041012e09d47ae80b90262280a04bc09502ba007c233871a812b007400c80b5011709d404b407980f60062027c4490116007200cc50f003100be1d7801c8033025405980191126006414681290f26007c038802f003202cc02085d506a200ac03c82cf1772013a00cc3590f26007c0948e1b0baa02cc05782cd003a1ac405280a9002e3b7c00c40a9825217543c9801f06b202cc05480ae816700bc3c9801f0252030c74e8078815f2ee4472402f87d612e4017801c809f386c10e8ed317ce013c4628bc306b223a203cc0a1127e010405785a11dc601c403c88f2815f1e4c43b801f00e2181430185d51ba2042433a8beb1742009c743834f041204ac1a880e7005613cc4408bb708ad011e023807081530b34167802b18da007204ac3eb021501e6119822e80db256c067402f800e04bc00b8019166e2364017805e807305141398039012a0d4403c80a90eca00f407e8133023e076c03640a980f20d4404a82e1011207b429781ea80bf00743d8805f015e02a453d40af965e025457840a990be25945138297132e3d1c47084cf01121ec2053c741012f1124045407f805610d40b382cf07f2176c28f809706360c542ee85210356029c6a18c8301be14bc06a8ceb01ca32e467e8d2300fe0dfc0938846814f00ac21a8167059e0fe42ed851f012e0c6c1c585dd0a4e0fac1708231014a026630c801c812f025c0b3802b086a0b3c1f58d4b05c20e641a940978056))) (q (q (ReplayFast.packedGroup 6 0x5941a0851a80570a04005821b136a059c05e857900ea16e41a78583025602146fa80370336264422b40298fca01ec3e78e850176214a009c4490052004c01e802b005a1f9403d80870f9d00b6024802d00fe3c7c04a402d807a014c4da893901421c92015c96110b601f414188dc8027214c015807d0502004a015c04912b2086c4c88b3280530d44146804f0f4d0086005801f002300440158042803f26b401480af0e79002e0118001089e002c08a87fb0852272a005c001089e002c1a889c480170454000840309ba0bec045800b02ee00cc6a680bf1a91002e26e808b08060bec0058001089e1124768805104fa260200dc09d00360302005c0230002100c058400180ce007c0108407081a0004005804106aa100c032802d059a2fc42ee852716f6029402c836e805b0d54734837306da15e4003809d1ba20bec686823507023842005c3d90436127c19b8e430af20b345bd80a5012e0102000c0210306012c005801f07b2086c22a849f050200c435e8083008a167c2fe838100010086005801f0436115401682811bea013401085850ad210a470d85a11796002414d402d8082007c016800f07b2086c24f840300ca00d420985e10bce17f4281823d06f20bec02c8dbc805b007c1ec821b093e00b40318041015211f404e836d059a390a031c0650082027404c8063000e02346de83791a1902361c183771a1d00ee0038098805b100c020809d015211f401d836c8017007c10d8e8502d615fc2bc85050b060cdc2ef86c906aa0b34203800f1bea002c020401f889e00b408a801f0436115424f80930096102c0c2808d0d7a030c6fd856d17962dec0b480c517b20e0409a80911f16171c29940c5803e127c22a8093018637ec5e581690096102c0c2808d0d7a086c2b6809116f608240628bad026a0e0407740c5824e03ec08040c388aa007c02582810b42187414e829b1926082404dc12b02050236140821b0b0a140c2b48e1b0bfa18842d08bcb16f60234649829d053605a4095820901ea03dc27783570775024e140821b0dce37d4010828f0ad204ac2d0829b04121934081401f8436113c226801f005a0a047a585690b420a6c10281150766237a016c1150135007e00f81150125007e016801e808b0a74022829a805b0a0410d8455093e045432680311bea1af42058083070217f40164083975a01145ec4001843601941408455093e020c0008429080e08e432380308003019424f828101060f6410d8455009a012c0c1818500621af406185b917b20a6c0b681350b3e175470d85fd045a023400040c388aa019424f828101060134025818300621af40228bad026a086c14e859f1c3608b41ec85fd011a01d42ea816d030a000600082b507e1011609380448063140c2b486210b42139414e8031053501361ec821b0502127c0108239051e04ac2c285890ad2386c28a85a1136a104c14d804d0089020e1ec821b1d0a034c2bc84071cf1001e0658006804b0374003400987b2030c0b0816d010a03140b582810436128c012804b001201345fb86070b0a162422785510a2a08342c384130ae20fbc77c8082804b021401280c2818b04ac10d84a3069e397c30d861d1c3617f42b48b7b0d7a03ec2a58c2c81870f64140821b09463ca46498b6d16d22eb40b0816b02da186c09380851c362dec07d85728183018419540bb807a014a021c0590519001e003805901760a3200dc2fd1bca0d7c1b640138036010a002c013000902fe00d882a81771b7400240b98036199a05bcc25000902d600d85548167006c0aa40b180362652057cf27000902b670580048153388c00240a78cfa0012051cdff0009027e2568004813b0e6c002409b803629e204ac01b14fd024e00d881a8083006c020408b80360a5203fc01b123501f600d8a7680f7006c40e4079803629f2037c397000901b600d89e080cb006c032405580aa08fc0384047801a011a031c00500520db4169856e80b30e7c002404f9db20012023c0050e0e3b6441f403d8746001201cc2f70b5d00be3e1800480573cec00240239c32001200fc1151085006e07080048033006400d8c9900c636a200dc03d0056326a00ccda5192e01ac6d1401185960012003c4cb000b0014051800680170e741b64007800a00a4003804f003e31c41668010800f0014050801e800b0a34002806d0036002c00380a700323a4c1a880b680370104006801f008e01e4053821d04fa017c04a86e70035008610d84a31c19004603f800700ee005c0b5821d0041002e066801f014a0514139811d01f200e419f8005005e0854354801100160f344388ed703fa068401140119c560044037402f814a0514139811d00720cfc0378011005e38ac02c402f828a029419f803910e232347da800504e6047407c86a903fa00bc4bf847d1c4a008a030c0610f8600ea030c061003d01b602780ba80c300ec030832505b60c7471686e5013e01b413086f280db01ec13985e90c75018603080070092027405080ac80c3001401d8b8f06a500ee03080bf007601f416c806d000d01f603080bf0076015c04e40618076018476c86fd08521e9a030c08b064a3b5c1b4811500fa00ec030800d166101861198a7100ee018444380a506dd022e01d808b0126003c4294093822a2142045c11500ae0124596407d8eb200ec76c87388077) (ReplayFast.packedGroup 4 0x181c30e846b1e810016000800d127e008c1f580050002002400880d71272009c479400986a201da003c0010519000e0208001801a008c00080b9014202d2000c115005e000c00a808b011e0bec000806f016e006478e8061193a36c40358dac8003019400b89b3161201dc5818f2d00020f6400780731e72088455380088007022c00a809d014611f4758836d000e009403083271b62342c64e8d2f00e2020409385c300aa399400140158116006c04e803b013a028c23e836d063a018400a401b81160164051847d013e0db41b7803900c2006a00ac0151b59006e6d680070029006678e80188027059c0158e08800b0044010800b000a258442d8b39001601f436d8a23017a0d3c14080130b3e0a6c14e80850135004e1db84a30b1e3e247c880f9087200741aa8266800b0084251800b003606ec00286510fca01ec10d828110c61e3c22980310d7a37d402280831016167c2ce8bed0b1e0e0403440058036002c010801300160014140802b09ba022c3928275011218bc0c38121015a016a002c1bb00161374226807f043626d40b3857f0af214146e88ea1000a26441f980b300da0f7470885651f21006e0058021005200b403f821b001611340028991012900160248351000a006c146402d801600ac43f8fdb0b3e17542a68baf027e)) (q (ReplayFast.packedGroup 3 0x3400480230016004c00f400180022bba005c001107500260008af6800f00040208115004600140038403001200fc39d821b001600343d9400b8016304a004c05f004600240238007000a045400688e300f227340c181bd00ae0d445984009800e00140048001000e0454385400980020104005849f044204544ff40078002010400780170852002400a800f0016001424f801700ba001c2e98dd109c20edc05340178002003c00286f7002e017c74a401780020104005849f0442200a00ac0230e65003e0008005008e003405580231361001600080050fb90026005818305020022002c001000a045449b40099cbe) (ReplayFast.packedGroup 0 0x1150022001400180070002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23431 : (runProg 6 (evenMask 217) (s23431,get4 s23431 0) p23431).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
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
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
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
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h38 h46 h64 h76 h84 h87 h90 h93 h102 h104 h107 h116 h117 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u38 Z2356 38) 46) 62)
  have u48 := (R u62 (R u46 (R u38 Z2362 38) 46) 62)
  have u42 := (R u62 (R u46 (R u38 Z2365 38) 46) 62)
  have u14 := (R u62 (R u46 (R u38 Z2368 38) 46) 62)
  have good : Claims4 f s23431 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5103 u84 84) u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R (R Z5546 u42 42) u93 93),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R Z2612 u116 116),(R Z6394 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3854⟩,⟨⟨(R u7 Z339 7),(R (R Z5204 u90 90) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1560,Z5645,Z1560,Z1560⟩,⟨(R u121 Z2958 121),(R Z6796 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4311 u90 90)⟩,⟨⟨Z632,(R (R Z5328 u90 90) u93 93),Z632,Z632⟩,⟨Z1820,(R (R Z5795 u45 45) u107 107),Z1820,Z1820⟩,⟨Z3333,Z7227,Z3333,Z3333⟩,(R (R Z4916 u14 14) u84 84)⟩,⟨⟨Z917,(R (R Z5427 u93 93) u117 117),Z917,Z917⟩,⟨Z2202,Z6048,Z2202,Z2202⟩,⟨Z3570,(R Z7691 u28 28),Z3570,Z3570⟩,(R (R (R Z5014 u14 14) u42 42) u48 48)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5126 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u57 Z1245 57),(R (R Z5571 u48 48) u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2664 u116 116),Z6472,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3886⟩,⟨⟨(R u65 Z431 65),(R Z5237 u42 42),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1643,(R (R Z5676 u107 107) u117 117),Z1643,Z1643⟩,⟨(R u57 Z3030 57),Z6859,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4431 u42 42)⟩,⟨⟨(R Z703 u110 110),(R (R Z5354 u90 90) u107 107),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u104 Z1849 104),(R (R Z5828 u45 45) u117 117),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z3385,(R Z7393 u116 116),Z3385,Z3385⟩,(R (R (R Z4945 u14 14) u48 48) u90 90)⟩,⟨⟨Z983,Z5449,Z983,Z983⟩,⟨(R u76 Z2286 76),Z6172,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3616,(R (R Z7768 u28 28) u116 116),Z3616,Z3616⟩,(R (R Z5034 u14 14) u45 45)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5157 u45 45) u84 84) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1368,Z5593,Z1368,Z1368⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6538 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨Z519,(R Z5271 u42 42),Z519,Z519⟩,⟨(R u65 Z1698 65),(R Z5698 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6963,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,(R Z4615 u107 107)⟩,⟨⟨(R u76 Z796 76),(R (R (R Z5382 u45 45) u90 90) u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u46 (R u38 Z1942 38) 46),Z5862,(R u46 (R u38 Z1942 38) 46),(R u46 (R u38 Z1942 38) 46)⟩,⟨Z3445,(R Z7522 u28 28),Z3445,Z3445⟩,(R Z4964 u14 14)⟩,⟨⟨Z1082,(R Z5487 u45 45),Z1082,Z1082⟩,⟨Z2430,Z6248,Z2430,Z2430⟩,⟨Z3716,(R Z7849 u116 116),Z3716,Z3716⟩,(R (R Z5059 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5182 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5623 u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6632,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,(R Z4227 u48 48)⟩,⟨⟨(R u76 Z587 76),Z5301,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1759 u102 102),(R (R Z5766 u42 42) u45 45),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7020 u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,Z4687⟩,⟨⟨Z873,(R Z5403 u90 90),Z873,Z873⟩,⟨(R u121 Z2119 121),(R Z5990 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3521,(R Z7593 u28 28),Z3521,Z3521⟩,(R (R Z4984 u14 14) u48 48)⟩,⟨⟨Z1121,(R Z5516 u93 93),Z1121,Z1121⟩,⟨(R u121 Z2535 121),Z6320,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3786,(R (R (R Z5081 u48 48) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5109 u84 84) u93 93),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1196,(R (R (R Z5552 u48 48) u93 93) u107 107),Z1196,Z1196⟩,⟨Z2623,(R Z6410 u28 28),Z2623,Z2623⟩,Z3861⟩,⟨⟨(R u1 Z389 1),(R Z5215 u48 48),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1574 u23 23),Z5652,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u121 Z2962 121),(R Z6808 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4347⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R (R (R Z5333 u48 48) u90 90) u93 93),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1827,(R (R Z5801 u48 48) u107 107),Z1827,Z1827⟩,⟨Z3352,Z7262,Z3352,Z3352⟩,(R (R Z4921 u14 14) u90 90)⟩,⟨⟨(R Z940 u23 23),(R Z5433 u42 42),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z2213,Z6100,Z2213,Z2213⟩,⟨Z3577,(R Z7716 u116 116),Z3577,Z3577⟩,(R (R Z5019 u14 14) u42 42)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5131 u48 48) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5576 u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2670,(R Z6494 u28 28),Z2670,Z2670⟩,(R Z4063 u14 14)⟩,⟨⟨(R (R (R Z462 u12 12) u14 14) u42 42),Z5242,(R (R (R Z462 u12 12) u14 14) u42 42),(R (R (R Z462 u12 12) u14 14) u42 42)⟩,⟨(R Z1655 u128 128),(R Z5681 u45 45),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u57 Z3034 57),(R Z6879 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4453 u117 117)⟩,⟨⟨(R u7 Z713 7),(R Z5358 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u104 Z1862 104),(R (R Z5834 u45 45) u117 117),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z3412,(R Z7447 u28 28),Z3412,Z3412⟩,(R (R Z4950 u14 14) u90 90)⟩,⟨⟨(R Z994 u28 28),(R (R Z5466 u42 42) u48 48),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z2334,Z6184,Z2334,Z2334⟩,⟨Z3633,Z7778,Z3633,Z3633⟩,(R (R (R Z5038 u14 14) u48 48) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5166 u45 45) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1375,(R (R Z5608 u42 42) u107 107),Z1375,Z1375⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6572,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R (R Z4159 u45 45) u84 84)⟩,⟨⟨(R u76 Z574 76),(R Z5280 u107 107),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u65 Z1704 65),(R Z5704 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z3121 u116 116),Z6975,(R Z3121 u116 116),(R Z3121 u116 116)⟩,(R Z4631 u45 45)⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1993 7),Z5956,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3470,(R Z7537 u116 116),Z3470,Z3470⟩,(R (R (R Z4969 u14 14) u42 42) u93 93)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z5494,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u107 107),Z6264,(R (R (R Z2452 u79 79) u103 103) u107 107),(R (R (R Z2452 u79 79) u103 103) u107 107)⟩,Z3732,(R (R Z5065 u45 45) u84 84)⟩⟩,⟨⟨⟨Z290,(R (R Z5188 u84 84) u117 117),Z290,Z290⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5627 u45 45),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2941 57),(R Z6648 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4239 u117 117)⟩,⟨⟨(R u76 Z591 76),Z5306,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1765,(R (R (R Z5770 u42 42) u48 48) u117 117),Z1765,Z1765⟩,⟨(R Z3258 u128 128),Z7035,(R Z3258 u128 128),(R Z3258 u128 128)⟩,Z4707⟩,⟨⟨Z881,(R (R Z5408 u90 90) u117 117),Z881,Z881⟩,⟨Z2164,Z6000,Z2164,Z2164⟩,⟨Z3528,Z7598,Z3528,Z3528⟩,(R Z4989 u14 14)⟩,⟨⟨Z1126,(R (R Z5523 u93 93) u107 107),Z1126,Z1126⟩,⟨(R u121 Z2548 121),Z6340,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3801,(R (R Z5086 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5114 u84 84) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1207 u23 23) u56 56),(R (R Z5561 u45 45) u93 93),(R (R Z1207 u23 23) u56 56),(R (R Z1207 u23 23) u56 56)⟩,⟨Z2635,Z6428,Z2635,Z2635⟩,Z3866⟩,⟨⟨(R u1 Z402 1),(R Z5223 u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u87 Z1588 87),(R Z5666 u42 42),(R u87 Z1588 87),(R u87 Z1588 87)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6832,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4383 u42 42) u93 93)⟩,⟨⟨Z681,(R (R Z5342 u42 42) u90 90),Z681,Z681⟩,⟨Z1834,(R (R Z5817 u45 45) u48 48),Z1834,Z1834⟩,⟨Z3359,Z7314,Z3359,Z3359⟩,(R Z4935 u14 14)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5437,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R (R Z2266 u12 12) u42 42),Z6120,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3593,(R Z7735 u28 28),Z3593,Z3593⟩,(R (R Z5024 u14 14) u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5136 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5582 u93 93) u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2680,Z6508,Z2680,Z2680⟩,(R (R Z4083 u14 14) u42 42)⟩,⟨⟨(R u76 Z479 76),(R Z5249 u107 107),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u1 Z1663 1),(R Z5688 u48 48),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z3055 121),Z6916,(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4495⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5373 u42 42) u90 90) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),(R Z5842 u48 48),(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,⟨Z3422,(R Z7484 u116 116),Z3422,Z3422⟩,(R Z4954 u14 14)⟩,⟨⟨(R Z1044 u23 23),(R Z5472 u42 42),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R Z2344 u110 110),Z6208,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3647,(R Z7792 u116 116),Z3647,Z3647⟩,(R Z5045 u14 14)⟩⟩,⟨⟨⟨Z160,(R (R Z5172 u48 48) u84 84),Z160,Z160⟩,⟨Z1389,(R Z5612 u42 42),Z1389,Z1389⟩,⟨Z2837,Z6592,Z2837,Z2837⟩,(R Z4169 u84 84)⟩,⟨⟨(R u76 Z578 76),(R (R Z5288 u45 45) u117 117),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1736 u42 42),(R (R Z5755 u42 42) u107 107),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u126 Z3197 126),(R Z6995 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4651 u48 48)⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5393 u45 45) u90 90) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5964,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨Z3501,(R Z7568 u28 28),Z3501,Z3501⟩,(R (R Z4973 u14 14) u93 93)⟩,⟨⟨Z1107,(R Z5505 u117 117),Z1107,Z1107⟩,⟨(R u104 Z2489 104),Z6284,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3763,(R (R Z5069 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R (R Z5194 u90 90) u93 93),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u126 Z1541 126),(R Z5632 u48 48),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2949 121),Z6672,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4263 u90 90)⟩,⟨⟨(R u76 Z595 76),(R Z5315 u90 90),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1788,(R Z5777 u42 42),Z1788,Z1788⟩,⟨Z3318,Z7139,Z3318,Z3318⟩,(R (R (R Z4905 u14 14) u84 84) u90 90)⟩,⟨⟨Z897,(R Z5417 u90 90),Z897,Z897⟩,⟨Z2186,Z6014,Z2186,Z2186⟩,⟨Z3546,(R Z7616 u116 116),Z3546,Z3546⟩,(R (R Z4994 u14 14) u45 45)⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),(R Z5527 u93 93),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6356,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3809,(R Z5090 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5119 u45 45) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1235,(R (R Z5566 u48 48) u93 93),Z1235,Z1235⟩,⟨(R Z2660 u116 116),Z6448,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3881⟩,⟨⟨(R u65 Z424 65),(R Z5229 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1614,(R Z5671 u42 42),Z1614,Z1614⟩,⟨(R u57 Z3020 57),Z6849,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨Z692,(R Z5346 u90 90),Z692,Z692⟩,⟨(R Z1843 u40 40),(R (R Z5822 u45 45) u48 48),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z3376,(R Z7356 u28 28),Z3376,Z3376⟩,(R (R Z4940 u14 14) u90 90)⟩,⟨⟨Z976,(R Z5444 u42 42),Z976,Z976⟩,⟨(R u76 Z2281 76),Z6148,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3610,(R (R Z7752 u28 28) u116 116),Z3610,Z3610⟩,(R (R (R Z5029 u14 14) u45 45) u48 48)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5151 u42 42) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1363 u28 28),(R Z5589 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2732,(R Z6526 u116 116),Z2732,Z2732⟩,(R Z4103 u14 14)⟩,⟨⟨Z512,Z5256,Z512,Z512⟩,⟨(R u65 Z1689 65),Z5693,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z3071,Z6951,Z3071,Z3071⟩,(R (R Z4575 u42 42) u117 117)⟩,⟨⟨Z758,(R (R Z5377 u42 42) u90 90),Z758,Z758⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z5853 u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨Z3428,(R Z7502 u28 28),Z3428,Z3428⟩,(R (R Z4959 u14 14) u48 48)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z5480 u107 107),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2418,Z6232,Z2418,Z2418⟩,⟨Z3658,(R Z7813 u116 116),Z3658,Z3658⟩,(R (R Z5053 u14 14) u117 117)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z5177 u48 48) u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u76 Z1426 76),(R (R Z5618 u48 48) u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u120 Z2856 120),Z6606,(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R Z4191 u90 90)⟩,⟨⟨(R u76 Z582 76),(R Z5296 u48 48),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1752,(R (R Z5760 u42 42) u107 107),Z1752,Z1752⟩,⟨(R u126 Z3208 126),Z7008,(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4671 u48 48)⟩,⟨⟨(R u65 Z856 65),(R (R Z5398 u48 48) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u57 Z2099 57),Z5976,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3512,(R Z7588 u28 28),Z3512,Z3512⟩,(R (R Z4978 u14 14) u93 93)⟩,⟨⟨Z1114,(R (R Z5512 u93 93) u107 107),Z1114,Z1114⟩,⟨(R u57 Z2509 57),Z6304,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3780,(R (R Z5075 u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u23 23),(R (R Z5200 u45 45) u90 90),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1553,(R Z5639 u117 117),Z1553,Z1553⟩,⟨(R u121 Z2954 121),Z6708,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4281 u45 45) u90 90)⟩,⟨⟨Z599,(R (R Z5320 u48 48) u90 90),Z599,Z599⟩,⟨(R (R Z1815 u67 67) u107 107),(R (R Z5784 u42 42) u117 117),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z3323,Z7203,Z3323,Z3323⟩,(R (R (R Z4912 u14 14) u84 84) u107 107)⟩,⟨⟨(R Z913 u84 84),(R (R Z5423 u45 45) u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2193,(R Z6022 u116 116),Z2193,Z2193⟩,⟨Z3563,(R Z7649 u28 28),Z3563,Z3563⟩,(R Z5000 u14 14)⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),(R (R (R Z5542 u42 42) u93 93) u107 107),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6368,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3830,(R Z5097 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5105 u42 42) u84 84) u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u87 Z1177 87),(R (R (R Z5547 u42 42) u93 93) u117 117),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2613,Z6400,Z2613,Z2613⟩,Z3858⟩,⟨⟨(R u7 Z340 7),(R Z5206 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1563,Z5646,Z1563,Z1563⟩,⟨(R u121 Z2959 121),Z6798,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4315 u93 93)⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z5330 u42 42) u90 90) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨Z1821,(R (R Z5796 u48 48) u107 107),Z1821,Z1821⟩,⟨Z3339,(R (R Z7255 u28 28) u116 116),Z3339,Z3339⟩,(R (R (R Z4917 u14 14) u84 84) u117 117)⟩,⟨⟨Z926,(R Z5429 u93 93),Z926,Z926⟩,⟨Z2204,Z6052,Z2204,Z2204⟩,⟨Z3572,(R (R Z7695 u28 28) u116 116),Z3572,Z3572⟩,(R (R Z5015 u14 14) u42 42)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5128 u42 42) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u57 Z1248 57),(R Z5572 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2665,Z6484,Z2665,Z2665⟩,(R (R Z4051 u14 14) u84 84)⟩,⟨⟨Z436,(R Z5239 u45 45),Z436,Z436⟩,⟨Z1644,(R Z5678 u107 107),Z1644,Z1644⟩,⟨(R u57 Z3031 57),(R Z6861 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4435 u107 107)⟩,⟨⟨(R Z704 u110 110),(R (R Z5355 u45 45) u90 90),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u104 Z1851 104),(R Z5830 u45 45),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z3386,Z7403,Z3386,Z3386⟩,(R (R Z4946 u14 14) u90 90)⟩,⟨⟨Z986,(R Z5450 u117 117),Z986,Z986⟩,⟨(R u76 Z2287 76),Z6176,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3619,Z7769,Z3619,Z3619⟩,(R (R Z5035 u14 14) u45 45)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5159 u84 84) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1369,(R Z5594 u117 117),Z1369,Z1369⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6548 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4135 u84 84) u93 93)⟩,⟨⟨(R u76 Z522 76),(R Z5275 u42 42),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u65 Z1700 65),Z5700,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6968,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,(R (R Z4621 u45 45) u48 48)⟩,⟨⟨(R u76 Z797 76),(R (R (R Z5383 u48 48) u90 90) u107 107),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R (R u38 Z1947 38) u40 40) u54 54),(R Z5864 u117 117),(R (R (R u38 Z1947 38) u40 40) u54 54),(R (R (R u38 Z1947 38) u40 40) u54 54)⟩,⟨Z3446,(R Z7523 u28 28),Z3446,Z3446⟩,(R Z4965 u14 14)⟩,⟨⟨Z1088,(R Z5488 u48 48),Z1088,Z1088⟩,⟨(R (R (R Z2449 u79 79) u103 103) u107 107),Z6252,(R (R (R Z2449 u79 79) u103 103) u107 107),(R (R (R Z2449 u79 79) u103 103) u107 107)⟩,Z3725,(R Z5060 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5183 u84 84) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1458,(R Z5624 u107 107),Z1458,Z1458⟩,⟨(R u120 (R u104 Z2920 104) 120),Z6638,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,Z4229⟩,⟨⟨(R u76 Z588 76),Z5302,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1760 u102 102),(R (R Z5767 u42 42) u45 45),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7021,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,Z4691⟩,⟨⟨Z875,(R (R Z5404 u90 90) u117 117),Z875,Z875⟩,⟨(R u121 Z2126 121),(R Z5992 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3524,(R Z7594 u28 28),Z3524,Z3524⟩,(R Z4985 u14 14)⟩,⟨⟨Z1123,(R (R Z5517 u93 93) u117 117),Z1123,Z1123⟩,⟨(R u121 Z2541 121),Z6324,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3787,(R (R Z5082 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5110 u84 84) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1199,(R (R Z5558 u93 93) u107 107),Z1199,Z1199⟩,⟨Z2626,(R Z6412 u28 28),Z2626,Z2626⟩,Z3862⟩,⟨⟨(R u1 Z392 1),Z5216,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1578 u23 23),(R (R Z5663 u42 42) u107 107),(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨(R u121 Z2963 121),Z6811,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4351⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),(R (R Z5334 u90 90) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨Z1828,(R Z5802 u107 107),Z1828,Z1828⟩,⟨Z3353,(R Z7263 u116 116),Z3353,Z3353⟩,(R (R Z4927 u14 14) u42 42)⟩,⟨⟨(R Z942 u23 23),(R Z5434 u107 107),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z2242,Z6104,Z2242,Z2242⟩,⟨Z3579,(R Z7728 u116 116),Z3579,Z3579⟩,(R (R Z5020 u14 14) u42 42)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5132 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5577 u93 93) u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2674,(R Z6496 u28 28),Z2674,Z2674⟩,(R (R Z4067 u14 14) u93 93)⟩,⟨⟨(R (R Z464 u12 12) u42 42),(R Z5243 u117 117),(R (R Z464 u12 12) u42 42),(R (R Z464 u12 12) u42 42)⟩,⟨(R Z1656 u128 128),(R Z5685 u45 45),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u121 Z3045 121),Z6903,(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4463⟩,⟨⟨(R u7 Z714 7),(R (R Z5359 u90 90) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1868 u116 116),(R Z5837 u45 45),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z3413,(R (R Z7451 u28 28) u116 116),Z3413,Z3413⟩,(R (R Z4951 u14 14) u90 90)⟩,⟨⟨(R Z996 u28 28),(R Z5467 u42 42),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2336,Z6188,Z2336,Z2336⟩,⟨Z3642,Z7779,Z3642,Z3642⟩,(R (R Z5040 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5168 u45 45) u84 84) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1377,(R (R Z5609 u42 42) u45 45),Z1377,Z1377⟩,⟨(R u126 Z2816 126),Z6576,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4163 u48 48) u84 84)⟩,⟨⟨(R u76 Z575 76),(R (R Z5285 u45 45) u48 48),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1706,Z5707,Z1706,Z1706⟩,⟨(R (R Z3123 u116 116) u128 128),Z6976,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,(R (R Z4635 u45 45) u117 117)⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5390 u45 45) u48 48) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1995 7),Z5958,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3471,(R Z7544 u116 116),Z3471,Z3471⟩,(R (R (R Z4970 u14 14) u93 93) u107 107)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z5495 u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u107 107),Z6268,(R (R (R Z2453 u79 79) u103 103) u107 107),(R (R (R Z2453 u79 79) u103 103) u107 107)⟩,Z3752,(R (R Z5066 u48 48) u84 84)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5189 u84 84) u117 117),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5628 u45 45) u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2946 57),Z6652,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4247⟩,⟨⟨(R u76 Z592 76),(R Z5308 u117 117),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1773,(R (R Z5772 u42 42) u48 48),Z1773,Z1773⟩,⟨(R Z3259 u128 128),Z7087,(R Z3259 u128 128),(R Z3259 u128 128)⟩,(R Z4715 u117 117)⟩,⟨⟨Z882,(R Z5410 u90 90),Z882,Z882⟩,⟨Z2177,Z6002,Z2177,Z2177⟩,⟨Z3531,Z7601,Z3531,Z3531⟩,(R Z4990 u14 14)⟩,⟨⟨Z1127,(R (R Z5524 u45 45) u93 93),Z1127,Z1127⟩,⟨Z2560,(R Z6344 u116 116),Z2560,Z2560⟩,Z3803,(R (R Z5087 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5115 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u120 (R u87 Z1212 87) 120),(R (R (R Z5562 u45 45) u93 93) u117 117),(R u120 (R u87 Z1212 87) 120),(R u120 (R u87 Z1212 87) 120)⟩,⟨Z2637,Z6440,Z2637,Z2637⟩,Z3868⟩,⟨⟨(R u65 Z415 65),(R (R Z5225 u42 42) u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u87 Z1597 87),(R Z5667 u42 42),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6837 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4395 u48 48) u93 93)⟩,⟨⟨Z683,(R (R Z5343 u90 90) u107 107),Z683,Z683⟩,⟨Z1838,(R (R Z5818 u45 45) u48 48),Z1838,Z1838⟩,⟨Z3372,(R Z7322 u28 28),Z3372,Z3372⟩,(R Z4936 u14 14)⟩,⟨⟨Z971,Z5438,Z971,Z971⟩,⟨(R (R Z2267 u12 12) u48 48),Z6124,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3594,(R Z7737 u28 28),Z3594,Z3594⟩,(R (R (R Z5025 u14 14) u107 107) u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5137 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1341,(R (R Z5583 u93 93) u117 117),Z1341,Z1341⟩,⟨Z2681,Z6512,Z2681,Z2681⟩,(R (R Z4091 u14 14) u45 45)⟩,⟨⟨(R u76 Z481 76),(R Z5251 u48 48),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u1 Z1666 1),(R (R Z5689 u48 48) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z3057 121),Z6920,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R (R Z4555 u42 42) u107 107)⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5374 u42 42) u45 45) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R (R Z5843 u48 48) u117 117),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117)⟩,⟨Z3424,Z7490,Z3424,Z3424⟩,(R (R Z4956 u14 14) u42 42)⟩,⟨⟨(R Z1046 u23 23),(R (R Z5474 u48 48) u107 107),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R Z2345 u110 110),Z6212,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3649,Z7799,Z3649,Z3649⟩,(R Z5046 u14 14)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5173 u48 48) u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1390,(R (R Z5613 u42 42) u117 117),Z1390,Z1390⟩,⟨Z2839,(R Z6596 u116 116),Z2839,Z2839⟩,(R Z4171 u84 84)⟩,⟨⟨(R u76 Z579 76),(R Z5290 u45 45),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1740,(R (R Z5756 u42 42) u107 107),Z1740,Z1740⟩,⟨(R u126 Z3199 126),(R (R Z6999 u28 28) u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4655 u48 48)⟩,⟨⟨(R u65 Z845 65),(R (R Z5395 u45 45) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 (R (R (R Z2078 u72 72) u102 102) u103 103) 104),Z5968,(R u104 (R (R (R Z2078 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2078 u72 72) u102 102) u103 103) 104)⟩,⟨Z3503,(R Z7578 u28 28),Z3503,Z3503⟩,(R (R Z4974 u14 14) u93 93)⟩,⟨⟨Z1108,Z5508,Z1108,Z1108⟩,⟨(R u104 Z2498 104),(R Z6288 u116 116),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3775,(R Z5071 u84 84)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z5195 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u126 Z1542 126),(R (R Z5634 u48 48) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2950 121),(R Z6694 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4267 u90 90)⟩,⟨⟨(R u76 Z596 76),(R (R Z5317 u42 42) u90 90),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1789,(R Z5778 u42 42),Z1789,Z1789⟩,⟨Z3319,Z7179,Z3319,Z3319⟩,(R (R Z4906 u14 14) u84 84)⟩,⟨⟨Z909,(R Z5419 u93 93),Z909,Z909⟩,⟨(R Z2187 u110 110),Z6016,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3547,(R Z7628 u116 116),Z3547,Z3547⟩,(R (R Z4995 u14 14) u48 48)⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),(R (R Z5528 u93 93) u117 117),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6360,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3823,(R (R Z5092 u42 42) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5121 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1239 57),(R (R Z5567 u48 48) u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2661 u116 116),Z6452,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3882⟩,⟨⟨(R u65 Z427 65),(R Z5230 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5673 u48 48) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z3021 57),Z6852,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4415 u93 93)⟩,⟨⟨(R Z700 u110 110),(R Z5347 u90 90),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1844 u40 40),(R Z5823 u45 45),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z3378,(R (R Z7360 u28 28) u116 116),Z3378,Z3378⟩,(R (R (R Z4942 u14 14) u42 42) u90 90)⟩,⟨⟨Z977,(R Z5445 u107 107),Z977,Z977⟩,⟨Z2282,(R Z6162 u116 116),Z2282,Z2282⟩,⟨Z3613,(R Z7753 u28 28),Z3613,Z3613⟩,(R (R Z5030 u14 14) u45 45)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5152 u42 42) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1364 u28 28),(R Z5590 u45 45),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2735,(R Z6528 u116 116),Z2735,Z2735⟩,(R (R Z4105 u14 14) u117 117)⟩,⟨⟨(R Z514 u12 12),Z5257,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u65 Z1692 65),(R Z5694 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6959,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,(R Z4583 u42 42)⟩,⟨⟨(R (R Z779 u12 12) u14 14),(R (R (R Z5378 u42 42) u90 90) u117 117),(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨(R u46 (R u38 Z1929 38) 46),Z5855,(R u46 (R u38 Z1929 38) 46),(R u46 (R u38 Z1929 38) 46)⟩,⟨Z3430,Z7504,Z3430,Z3430⟩,(R Z4960 u14 14)⟩,⟨⟨Z1076,(R (R Z5481 u45 45) u48 48),Z1076,Z1076⟩,⟨(R (R Z2423 u45 45) u48 48),Z6236,(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3663,Z7816,Z3663,Z3663⟩,(R Z5056 u14 14)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z5178 u84 84),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1427,(R Z5619 u107 107),Z1427,Z1427⟩,⟨(R u120 (R u87 Z2858 87) 120),Z6614,(R u120 (R u87 Z2858 87) 120),(R u120 (R u87 Z2858 87) 120)⟩,(R Z4199 u93 93)⟩,⟨⟨(R u76 Z583 76),(R Z5297 u48 48),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1753,(R (R (R Z5761 u42 42) u45 45) u48 48),Z1753,Z1753⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),Z7009,(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩,Z4673⟩,⟨⟨Z859,(R (R (R Z5399 u48 48) u90 90) u117 117),Z859,Z859⟩,⟨(R (R Z2105 u42 42) u45 45),Z5980,(R (R Z2105 u42 42) u45 45),(R (R Z2105 u42 42) u45 45)⟩,⟨Z3515,(R Z7589 u28 28),Z3515,Z3515⟩,(R Z4979 u14 14)⟩,⟨⟨Z1115,(R (R Z5513 u45 45) u93 93),Z1115,Z1115⟩,⟨(R u57 Z2512 57),Z6308,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3782,(R (R Z5076 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5201 u48 48) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1554,Z5641,Z1554,Z1554⟩,⟨(R u121 Z2955 121),(R Z6712 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4291 u90 90)⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R Z5321 u90 90),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),(R Z5788 u42 42),(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,⟨Z3324,Z7204,Z3324,Z3324⟩,(R (R (R Z4913 u14 14) u45 45) u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5424 u48 48) u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2194,(R Z6024 u116 116),Z2194,Z2194⟩,⟨Z3564,(R (R Z7650 u28 28) u116 116),Z3564,Z3564⟩,(R Z5001 u14 14)⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),(R (R (R Z5543 u42 42) u45 45) u93 93),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R Z2607 u116 116),Z6370,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3833,(R (R Z5098 u84 84) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5107 u45 45) u84 84) u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1182,(R (R Z5549 u42 42) u93 93),Z1182,Z1182⟩,⟨Z2619,Z6404,Z2619,Z2619⟩,Z3859⟩,⟨⟨(R u7 Z342 7),(R Z5207 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1566,(R Z5648 u117 117),Z1566,Z1566⟩,⟨(R u121 Z2960 121),(R Z6804 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4331 u42 42)⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R (R Z5331 u90 90) u93 93) u107 107),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1822,(R (R Z5797 u48 48) u107 107),Z1822,Z1822⟩,⟨Z3341,Z7258,Z3341,Z3341⟩,(R (R Z4919 u14 14) u84 84)⟩,⟨⟨Z932,(R Z5430 u93 93),Z932,Z932⟩,⟨Z2207,Z6056,Z2207,Z2207⟩,⟨Z3574,Z7701,Z3574,Z3574⟩,(R (R Z5016 u14 14) u42 42)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5129 u84 84) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 Z1276 121),(R (R Z5573 u93 93) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2668,(R Z6488 u116 116),Z2668,Z2668⟩,(R Z4055 u14 14)⟩,⟨⟨Z440,(R Z5240 u48 48),Z440,Z440⟩,⟨Z1649,(R Z5679 u107 107),Z1649,Z1649⟩,⟨(R u57 Z3032 57),Z6865,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4443 u48 48)⟩,⟨⟨(R u7 Z707 7),(R (R Z5356 u48 48) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u104 Z1855 104),(R Z5831 u45 45),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z3388,(R Z7413 u28 28),Z3388,Z3388⟩,(R (R Z4947 u14 14) u90 90)⟩,⟨⟨Z989,Z5453,Z989,Z989⟩,⟨(R u76 Z2288 76),Z6178,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3620,Z7772,Z3620,Z3620⟩,(R (R Z5036 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5160 u84 84) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1370,Z5596,Z1370,Z1370⟩,⟨(R Z2745 u61 61),(R (R Z6562 u28 28) u116 116),(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R Z4139 u84 84)⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),(R Z5276 u42 42),(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,⟨(R u65 Z1701 65),Z5701,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6972 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R (R Z4623 u45 45) u48 48)⟩,⟨⟨Z800,(R (R Z5384 u90 90) u107 107),Z800,Z800⟩,⟨(R u7 Z1990 7),Z5868,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3447,(R Z7524 u28 28),Z3447,Z3447⟩,(R (R Z4966 u14 14) u93 93)⟩,⟨⟨(R Z1097 u30 30),(R (R Z5490 u48 48) u117 117),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z2450 u79 79) u107 107),(R Z6256 u28 28),(R (R Z2450 u79 79) u107 107),(R (R Z2450 u79 79) u107 107)⟩,Z3727,(R Z5061 u84 84)⟩⟩,⟨⟨⟨Z247,(R Z5185 u84 84),Z247,Z247⟩,⟨Z1461,(R (R Z5625 u45 45) u48 48),Z1461,Z1461⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6644,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,Z4231⟩,⟨⟨(R u76 Z589 76),(R Z5303 u117 117),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1761 u102 102),(R (R Z5768 u42 42) u48 48),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7025 u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R Z4695 u117 117)⟩,⟨⟨Z877,(R Z5406 u90 90),Z877,Z877⟩,⟨(R u121 Z2128 121),Z5996,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3525,(R (R Z7595 u28 28) u116 116),Z3525,Z3525⟩,(R Z4986 u14 14)⟩,⟨⟨Z1124,(R Z5519 u93 93),Z1124,Z1124⟩,⟨(R u121 Z2542 121),Z6328,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3789,(R (R Z5083 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1205 u23 23) u56 56),(R (R (R Z5559 u45 45) u48 48) u93 93),(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨Z2632,Z6416,Z2632,Z2632⟩,Z3863⟩,⟨⟨(R u1 Z396 1),Z5217,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u87 Z1584 87),(R (R Z5664 u42 42) u45 45),(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨(R u121 Z2964 121),(R Z6816 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4367⟩,⟨⟨Z679,(R (R (R Z5336 u90 90) u93 93) u117 117),Z679,Z679⟩,⟨Z1832,(R (R Z5807 u107 107) u117 117),Z1832,Z1832⟩,⟨Z3355,(R Z7276 u116 116),Z3355,Z3355⟩,(R (R Z4930 u14 14) u48 48)⟩,⟨⟨Z958,(R Z5435 u45 45),Z958,Z958⟩,⟨Z2250,Z6108,Z2250,Z2250⟩,⟨Z3589,(R Z7733 u28 28),Z3589,Z3589⟩,(R (R (R Z5021 u14 14) u45 45) u107 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5133 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5579 u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2675,Z6500,Z2675,Z2675⟩,(R Z4071 u14 14)⟩,⟨⟨(R u76 Z470 76),Z5245,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1658 u128 128),(R Z5686 u45 45),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u121 Z3046 121),Z6905,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4467⟩,⟨⟨(R u7 Z716 7),(R Z5361 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1871,(R Z5838 u48 48),Z1871,Z1871⟩,⟨Z3415,Z7455,Z3415,Z3415⟩,(R (R Z4952 u14 14) u93 93)⟩,⟨⟨Z1023,(R Z5468 u42 42),Z1023,Z1023⟩,⟨Z2339,Z6192,Z2339,Z2339⟩,⟨Z3644,(R Z7780 u116 116),Z3644,Z3644⟩,(R (R Z5041 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5170 u45 45) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1379,(R (R Z5610 u42 42) u48 48),Z1379,Z1379⟩,⟨Z2825,Z6580,Z2825,Z2825⟩,(R Z4165 u84 84)⟩,⟨⟨(R u76 Z576 76),(R Z5286 u45 45),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1712,(R (R (R Z5753 u42 42) u45 45) u107 107),Z1712,Z1712⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6979,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R Z4643 u45 45)⟩,⟨⟨(R u1 Z823 1),(R (R Z5391 u45 45) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1996 7),Z5960,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3472,(R Z7550 u116 116),Z3472,Z3472⟩,(R (R (R Z4971 u14 14) u45 45) u93 93)⟩,⟨⟨Z1103,Z5498,Z1103,Z1103⟩,⟨(R u104 Z2485 104),Z6272,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3754,(R Z5067 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R Z5192 u84 84),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5630 u45 45),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u57 Z2947 57),Z6660,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4251⟩,⟨⟨(R u76 Z593 76),(R Z5309 u117 117),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1782,(R (R Z5773 u42 42) u48 48),Z1782,Z1782⟩,⟨(R Z3260 u128 128),(R Z7097 u28 28),(R Z3260 u128 128),(R Z3260 u128 128)⟩,(R Z4719 u117 117)⟩,⟨⟨Z884,(R (R Z5413 u90 90) u117 117),Z884,Z884⟩,⟨(R Z2183 u110 110),Z6004,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3534,(R Z7603 u116 116),Z3534,Z3534⟩,(R (R Z4992 u14 14) u42 42)⟩,⟨⟨Z1128,(R (R Z5525 u48 48) u93 93),Z1128,Z1128⟩,⟨Z2570,Z6348,Z2570,Z2570⟩,Z3805,(R (R Z5088 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5117 u42 42) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u120 (R u87 Z1217 87) 120),(R (R Z5564 u45 45) u93 93),(R u120 (R u87 Z1217 87) 120),(R u120 (R u87 Z1217 87) 120)⟩,⟨Z2652,(R Z6442 u116 116),Z2652,Z2652⟩,Z3875⟩,⟨⟨(R u65 Z418 65),(R (R Z5227 u45 45) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1602 u79 79) u93 93),(R (R Z5668 u42 42) u117 117),(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,⟨Z3018,(R (R Z6846 u28 28) u116 116),Z3018,Z3018⟩,(R Z4399 u93 93)⟩,⟨⟨Z684,(R (R Z5344 u45 45) u90 90),Z684,Z684⟩,⟨(R Z1841 u40 40),(R (R (R Z5819 u45 45) u48 48) u117 117),(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨Z3373,(R Z7333 u28 28),Z3373,Z3373⟩,(R (R (R Z4938 u14 14) u90 90) u93 93)⟩,⟨⟨Z973,(R Z5439 u117 117),Z973,Z973⟩,⟨Z2279,Z6128,Z2279,Z2279⟩,⟨Z3596,(R (R Z7739 u28 28) u116 116),Z3596,Z3596⟩,(R (R Z5027 u14 14) u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5148 u42 42) u84 84) u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1358,(R Z5586 u93 93),Z1358,Z1358⟩,⟨Z2682,Z6520,Z2682,Z2682⟩,(R (R Z4095 u14 14) u48 48)⟩,⟨⟨Z484,Z5252,Z484,Z484⟩,⟨(R u1 Z1668 1),(R Z5691 u48 48),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z3059 121),Z6926,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4567 u42 42)⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5375 u42 42) u48 48) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R Z5845 u48 48),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117)⟩,⟨Z3425,(R Z7491 u28 28),Z3425,Z3425⟩,(R (R Z4957 u14 14) u107 107)⟩,⟨⟨(R Z1047 u23 23),(R Z5475 u107 107),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R Z2346 u110 110),Z6224,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3651,Z7800,Z3651,Z3651⟩,(R Z5049 u14 14)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z5174 u48 48) u84 84) u117 117),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1391,(R Z5615 u42 42),Z1391,Z1391⟩,⟨Z2842,Z6600,Z2842,Z2842⟩,(R Z4183 u84 84)⟩,⟨⟨(R u76 Z580 76),(R Z5291 u45 45),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1741,(R (R (R Z5757 u42 42) u107 107) u117 117),Z1741,Z1741⟩,⟨(R u126 Z3204 126),Z7002,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R (R Z4659 u48 48) u117 117)⟩,⟨⟨(R u65 Z847 65),(R (R Z5396 u45 45) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2083,Z5972,Z2083,Z2083⟩,⟨Z3505,Z7581,Z3505,Z3505⟩,(R (R (R Z4975 u14 14) u93 93) u117 117)⟩,⟨⟨Z1112,(R Z5509 u93 93),Z1112,Z1112⟩,⟨(R (R Z2503 u110 110) u128 128),Z6292,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3776,(R Z5072 u84 84)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z5196 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u126 Z1546 126),(R Z5637 u48 48),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2951 121),(R Z6702 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4273 u42 42) u90 90)⟩,⟨⟨(R u76 Z597 76),(R (R Z5318 u90 90) u107 107),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),(R Z5781 u42 42),(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,⟨Z3321,Z7185,Z3321,Z3321⟩,(R (R Z4909 u14 14) u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5421 u42 42) u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z2188 u110 110),Z6018,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3548,Z7637,Z3548,Z3548⟩,(R Z4996 u14 14)⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),(R Z5530 u93 93),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R Z2584 u58 58),(R Z6362 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3824,(R (R Z5095 u48 48) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5122 u84 84),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u57 Z1242 57),(R (R (R Z5568 u48 48) u93 93) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2662 u116 116),Z6460,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3883⟩,⟨⟨(R u65 Z428 65),(R (R Z5231 u93 93) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5674 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z3022 57),(R Z6854 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4419 u93 93)⟩,⟨⟨(R Z701 u110 110),(R (R Z5348 u90 90) u117 117),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u104 Z1845 104),(R (R Z5824 u45 45) u117 117),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z3382,Z7364,Z3382,Z3382⟩,(R (R (R Z4943 u14 14) u90 90) u107 107)⟩,⟨⟨Z980,(R Z5447 u48 48),Z980,Z980⟩,⟨(R u76 Z2283 76),(R Z6164 u116 116),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3614,(R (R Z7764 u28 28) u116 116),Z3614,Z3614⟩,(R (R Z5031 u14 14) u45 45)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5155 u42 42) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1365 u28 28),(R Z5591 u48 48),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6532,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4107 u14 14) u117 117)⟩,⟨⟨(R Z515 u12 12),(R (R Z5268 u42 42) u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u65 Z1694 65),Z5696,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6961 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R Z4603 u107 107)⟩,⟨⟨(R (R (R Z780 u12 12) u14 14) u48 48),(R (R Z5380 u42 42) u90 90),(R (R (R Z780 u12 12) u14 14) u48 48),(R (R (R Z780 u12 12) u14 14) u48 48)⟩,⟨(R u38 Z1931 38),Z5856,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z3441,(R Z7512 u28 28),Z3441,Z3441⟩,(R Z4961 u14 14)⟩,⟨⟨Z1077,(R Z5482 u45 45),Z1077,Z1077⟩,⟨(R (R Z2425 u45 45) u48 48),Z6240,(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,⟨Z3672,(R Z7828 u116 116),Z3672,Z3672⟩,(R (R Z5057 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5179 u84 84) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u76 Z1430 76),(R Z5620 u107 107),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u120 (R u87 Z2860 87) 120),Z6618,(R u120 (R u87 Z2860 87) 120),(R u120 (R u87 Z2860 87) 120)⟩,Z4203⟩,⟨⟨(R u76 Z584 76),Z5298,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1754,(R (R Z5762 u42 42) u45 45),Z1754,Z1754⟩,⟨Z3211,Z7015,Z3211,Z3211⟩,Z4675⟩,⟨⟨Z864,(R (R Z5401 u48 48) u90 90),Z864,Z864⟩,⟨(R u121 Z2115 121),Z5984,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3517,(R Z7590 u28 28),Z3517,Z3517⟩,(R (R Z4981 u14 14) u42 42)⟩,⟨⟨Z1118,(R (R Z5514 u48 48) u93 93),Z1118,Z1118⟩,⟨(R u57 Z2516 57),Z6316,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3783,(R (R (R Z5078 u42 42) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z5202 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1557,Z5642,Z1557,Z1557⟩,⟨(R u121 Z2956 121),Z6793,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4295 u90 90)⟩,⟨⟨(R (R Z623 u14 14) u45 45),(R (R Z5323 u90 90) u117 117),(R (R Z623 u14 14) u45 45),(R (R Z623 u14 14) u45 45)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R Z5790 u45 45) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨Z3326,Z7207,Z3326,Z3326⟩,(R (R (R Z4914 u14 14) u48 48) u84 84)⟩,⟨⟨(R Z915 u90 90),(R Z5425 u93 93),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2196,Z6028,Z2196,Z2196⟩,⟨Z3566,Z7657,Z3566,Z3566⟩,(R (R (R Z5012 u14 14) u42 42) u107 107)⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),(R (R (R Z5544 u42 42) u48 48) u93 93),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R Z2608 u116 116),Z6374,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3835,(R Z5101 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5108 u48 48) u84 84) u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1193,(R (R Z5550 u42 42) u93 93),Z1193,Z1193⟩,⟨Z2620,Z6408,Z2620,Z2620⟩,Z3860⟩,⟨⟨Z387,(R Z5213 u107 107),Z387,Z387⟩,⟨Z1572,(R Z5649 u117 117),Z1572,Z1572⟩,⟨(R u121 Z2961 121),Z6807,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4343 u48 48)⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z5332 u45 45) u90 90) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨Z1826,(R (R (R Z5798 u48 48) u107 107) u117 117),Z1826,Z1826⟩,⟨Z3351,Z7261,Z3351,Z3351⟩,(R (R Z4920 u14 14) u84 84)⟩,⟨⟨(R Z938 u23 23),Z5431,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z2210,Z6060,Z2210,Z2210⟩,⟨Z3575,Z7705,Z3575,Z3575⟩,(R (R (R Z5017 u14 14) u42 42) u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5130 u45 45) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 Z1277 121),(R Z5575 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2669,Z6492,Z2669,Z2669⟩,(R (R Z4059 u14 14) u90 90)⟩,⟨⟨(R (R Z461 u12 12) u14 14),Z5241,(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨(R Z1654 u128 128),(R (R Z5680 u45 45) u48 48),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u57 Z3033 57),(R Z6867 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4451⟩,⟨⟨(R u7 Z710 7),(R Z5357 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u104 Z1857 104),(R (R Z5833 u45 45) u117 117),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z3390,Z7436,Z3390,Z3390⟩,(R (R (R Z4948 u14 14) u90 90) u117 117)⟩,⟨⟨(R Z992 u28 28),(R (R Z5465 u42 42) u45 45),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z2289 u107 107),Z6180,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3632,(R Z7774 u116 116),Z3632,Z3632⟩,(R (R Z5037 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5165 u45 45) u48 48) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1372,Z5597,Z1372,Z1372⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6568 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,(R (R Z4153 u84 84) u107 107)⟩,⟨⟨(R u76 Z573 76),(R Z5279 u107 107),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u65 Z1703 65),(R Z5703 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z3120 u128 128),Z6973,(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4627 u45 45)⟩,⟨⟨(R u76 Z803 76),(R (R Z5385 u90 90) u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u7 Z1992 7),(R Z5871 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3469,(R (R Z7529 u28 28) u116 116),Z3469,Z3469⟩,(R (R Z4967 u14 14) u93 93)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5493 u48 48),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z2451 u79 79) u103 103),Z6260,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,Z3729,(R (R Z5063 u42 42) u84 84)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z5186 u84 84),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1464,(R Z5626 u45 45),Z1464,Z1464⟩,⟨(R u57 Z2939 57),(R Z6646 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4235⟩,⟨⟨(R u76 Z590 76),Z5305,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1764 u102 102),(R (R Z5769 u42 42) u48 48),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z3257,(R Z7032 u116 116),Z3257,Z3257⟩,Z4703⟩,⟨⟨Z879,(R Z5407 u90 90),Z879,Z879⟩,⟨(R Z2131 u107 107),Z5998,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3527,(R Z7596 u28 28),Z3527,Z3527⟩,(R (R Z4987 u14 14) u117 117)⟩,⟨⟨Z1125,(R (R Z5522 u42 42) u93 93),Z1125,Z1125⟩,⟨(R u121 Z2547 121),Z6336,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3792,(R (R (R Z5084 u84 84) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5113 u84 84) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1206 u23 23) u56 56),(R (R Z5560 u45 45) u93 93),(R (R Z1206 u23 23) u56 56),(R (R Z1206 u23 23) u56 56)⟩,⟨Z2634,Z6424,Z2634,Z2634⟩,Z3864⟩,⟨⟨(R u1 Z398 1),Z5221,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1586,(R (R Z5665 u42 42) u48 48),Z1586,Z1586⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6829 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4371 u93 93)⟩,⟨⟨Z680,(R Z5340 u90 90),Z680,Z680⟩,⟨Z1833,(R Z5810 u107 107),Z1833,Z1833⟩,⟨Z3357,(R Z7288 u116 116),Z3357,Z3357⟩,(R Z4931 u14 14)⟩,⟨⟨(R u87 Z961 87),(R Z5436 u48 48),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R (R (R Z2264 u12 12) u42 42) u48 48),Z6116,(R (R (R Z2264 u12 12) u42 42) u48 48),(R (R (R Z2264 u12 12) u42 42) u48 48)⟩,⟨Z3591,(R Z7734 u28 28),Z3591,Z3591⟩,(R (R (R Z5022 u14 14) u48 48) u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5134 u84 84) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5580 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2676,Z6502,Z2676,Z2676⟩,(R (R Z4081 u14 14) u42 42)⟩,⟨⟨Z473,(R Z5248 u42 42),Z473,Z473⟩,⟨Z1659,(R Z5687 u48 48),Z1659,Z1659⟩,⟨(R u121 Z3048 121),Z6906,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4473 u42 42)⟩,⟨⟨(R u7 Z719 7),(R Z5362 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1897 u45 45),(R Z5841 u48 48),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z3417,(R Z7459 u116 116),Z3417,Z3417⟩,(R Z4953 u14 14)⟩,⟨⟨Z1032,(R (R Z5469 u42 42) u117 117),Z1032,Z1032⟩,⟨(R Z2342 u110 110),Z6200,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3645,Z7791,Z3645,Z3645⟩,(R Z5042 u14 14)⟩⟩,⟨⟨⟨Z141,(R (R Z5171 u45 45) u84 84),Z141,Z141⟩,⟨Z1381,(R Z5611 u42 42),Z1381,Z1381⟩,⟨Z2836,Z6588,Z2836,Z2836⟩,(R Z4167 u84 84)⟩,⟨⟨(R u76 Z577 76),(R Z5287 u45 45),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u38 Z1724 38),(R (R (R Z5754 u42 42) u48 48) u107 107),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6980 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4647 u45 45)⟩,⟨⟨(R u65 Z840 65),(R (R Z5392 u45 45) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1997 7),Z5962,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3493,(R Z7562 u116 116),Z3493,Z3493⟩,(R (R (R Z4972 u14 14) u48 48) u93 93)⟩,⟨⟨Z1105,Z5502,Z1105,Z1105⟩,⟨Z2487,Z6280,Z2487,Z2487⟩,Z3756,(R Z5068 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R Z5193 u90 90),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5631 u45 45),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6664,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4259 u90 90) u93 93)⟩,⟨⟨(R u76 Z594 76),Z5312,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1787,(R Z5774 u42 42),Z1787,Z1787⟩,⟨(R Z3261 u128 128),(R (R Z7135 u28 28) u116 116),(R Z3261 u128 128),(R Z3261 u128 128)⟩,(R (R Z4904 u14 14) u84 84)⟩,⟨⟨Z887,(R (R Z5414 u90 90) u117 117),Z887,Z887⟩,⟨(R Z2185 u110 110),Z6008,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3545,Z7609,Z3545,Z3545⟩,(R (R Z4993 u14 14) u107 107)⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),(R Z5526 u93 93),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2576,Z6352,Z2576,Z2576⟩,Z3806,(R Z5089 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5118 u84 84) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u120 Z1223 120),(R (R Z5565 u45 45) u93 93),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2657,(R Z6444 u116 116),Z2657,Z2657⟩,Z3880⟩,⟨⟨(R u65 Z422 65),(R (R Z5228 u48 48) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1606,(R Z5670 u42 42),Z1606,Z1606⟩,⟨(R u57 Z3019 57),Z6848,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4403 u93 93)⟩,⟨⟨Z686,(R (R Z5345 u48 48) u90 90),Z686,Z686⟩,⟨Z1842,(R (R Z5821 u45 45) u48 48),Z1842,Z1842⟩,⟨Z3375,Z7337,Z3375,Z3375⟩,(R (R Z4939 u14 14) u90 90)⟩,⟨⟨Z974,Z5441,Z974,Z974⟩,⟨Z2280,Z6136,Z2280,Z2280⟩,⟨Z3609,(R (R Z7746 u28 28) u116 116),Z3609,Z3609⟩,(R (R Z5028 u14 14) u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5150 u42 42) u48 48) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1362 u28 28),(R Z5588 u42 42),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2686,Z6524,Z2686,Z2686⟩,(R Z4099 u14 14)⟩,⟨⟨(R Z491 u90 90),Z5253,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u1 Z1672 1),(R Z5692 u48 48),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z3069 u107 107),Z6938,(R Z3069 u107 107),(R Z3069 u107 107)⟩,(R Z4571 u42 42)⟩,⟨⟨(R u7 Z725 7),(R (R Z5376 u42 42) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R Z5848 u48 48) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,⟨Z3427,(R Z7499 u116 116),Z3427,Z3427⟩,(R (R Z4958 u14 14) u45 45)⟩,⟨⟨(R Z1049 u23 23),(R Z5476 u107 107),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2401,(R Z6228 u116 116),Z2401,Z2401⟩,⟨Z3656,(R Z7801 u116 116),Z3656,Z3656⟩,(R Z5050 u14 14)⟩⟩,⟨⟨⟨Z164,(R (R Z5176 u48 48) u84 84),Z164,Z164⟩,⟨Z1393,(R Z5616 u42 42),Z1393,Z1393⟩,⟨(R (R Z2848 u23 23) u56 56),Z6602,(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩,(R Z4187 u84 84)⟩,⟨⟨(R u76 Z581 76),(R Z5292 u48 48),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1746,(R (R Z5759 u42 42) u107 107),Z1746,Z1746⟩,⟨(R u126 Z3206 126),Z7003,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4667 u48 48)⟩,⟨⟨(R u65 Z854 65),(R (R Z5397 u48 48) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u57 Z2097 57),Z5974,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3509,(R Z7586 u116 116),Z3509,Z3509⟩,(R (R Z4977 u14 14) u93 93)⟩,⟨⟨Z1113,(R (R Z5511 u42 42) u93 93),Z1113,Z1113⟩,⟨Z2507,Z6296,Z2507,Z2507⟩,Z3778,(R (R Z5073 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z5198 u42 42) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1547 u90 90) u93 93),Z5638,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u121 Z2953 121),(R Z6704 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4275 u42 42) u90 90)⟩,⟨⟨(R u76 Z598 76),(R (R Z5319 u45 45) u90 90),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z5782 u42 42),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z3322,(R Z7200 u116 116),Z3322,Z3322⟩,(R (R (R Z4911 u14 14) u42 42) u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5422 u93 93) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2191,Z6020,Z2191,Z2191⟩,⟨Z3550,(R Z7646 u28 28),Z3550,Z3550⟩,(R Z4997 u14 14)⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),(R Z5531 u93 93),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6364 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3825,(R Z5096 u84 84)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5123 u84 84) u117 117),Z35,Z35⟩,⟨(R u57 Z1244 57),(R (R Z5570 u48 48) u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2663 u116 116),Z6468,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3884⟩,⟨⟨(R u65 Z430 65),(R Z5233 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5675 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z3029 57),Z6856,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4429 u42 42)⟩,⟨⟨(R Z702 u110 110),(R (R Z5353 u42 42) u90 90),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1846,(R Z5827 u45 45),Z1846,Z1846⟩,⟨Z3384,Z7367,Z3384,Z3384⟩,(R (R (R Z4944 u14 14) u45 45) u90 90)⟩,⟨⟨Z982,Z5448,Z982,Z982⟩,⟨(R u76 Z2284 76),Z6168,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3615,(R (R Z7766 u28 28) u116 116),Z3615,Z3615⟩,(R (R (R Z5032 u14 14) u45 45) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5156 u42 42) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1366 u28 28),Z5592,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6536 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4119 u14 14)⟩,⟨⟨(R Z518 u12 12),(R (R Z5270 u42 42) u48 48),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u65 Z1695 65),Z5697,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6962,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R (R Z4607 u107 107) u117 117)⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R (R Z5381 u42 42) u90 90),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨(R u46 (R u38 Z1933 38) 46),(R Z5859 u117 117),(R u46 (R u38 Z1933 38) 46),(R u46 (R u38 Z1933 38) 46)⟩,⟨Z3443,(R Z7520 u116 116),Z3443,Z3443⟩,(R (R Z4962 u14 14) u117 117)⟩,⟨⟨Z1079,(R (R Z5484 u45 45) u117 117),Z1079,Z1079⟩,⟨(R Z2426 u48 48),Z6244,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3703,(R Z7838 u116 116),Z3703,Z3703⟩,(R Z5058 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5181 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u76 Z1439 76),(R (R Z5621 u107 107) u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u120 (R u104 Z2907 104) 120),(R Z6622 u116 116),(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩,(R Z4219 u107 107)⟩,⟨⟨(R u76 Z586 76),(R Z5299 u117 117),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1758,(R (R (R Z5764 u42 42) u45 45) u117 117),Z1758,Z1758⟩,⟨Z3231,Z7019,Z3231,Z3231⟩,(R Z4679 u117 117)⟩,⟨⟨Z866,(R (R Z5402 u48 48) u90 90),Z866,Z866⟩,⟨(R u121 Z2117 121),Z5988,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3519,(R Z7591 u28 28),Z3519,Z3519⟩,(R (R Z4982 u14 14) u107 107)⟩,⟨⟨Z1119,(R Z5515 u93 93),Z1119,Z1119⟩,⟨(R u57 Z2518 57),Z6318,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3784,(R (R (R Z5080 u45 45) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z5203 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1559,(R Z5643 u117 117),Z1559,Z1559⟩,⟨(R u121 Z2957 121),Z6795,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4307 u90 90)⟩,⟨⟨(R Z625 u45 45),(R Z5326 u90 90),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1818,(R (R Z5791 u45 45) u107 107),Z1818,Z1818⟩,⟨Z3331,(R Z7217 u28 28),Z3331,Z3331⟩,(R (R Z4915 u14 14) u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5426 u93 93),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2198,Z6040,Z2198,Z2198⟩,⟨Z3568,(R Z7671 u116 116),Z3568,Z3568⟩,(R (R (R Z5013 u14 14) u42 42) u45 45)⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),(R (R Z5545 u42 42) u93 93),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2611,Z6386,Z2611,Z2611⟩,Z3837,(R (R Z5102 u84 84) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23431 ok23431)
