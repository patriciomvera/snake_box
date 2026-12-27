import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s20769 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 102260353220660) (lf 155653) (lf 155653)) (node (lf 7449468971) (lf 1130485979774369812) (lf 7449468971) (lf 7449468971)) (node (lf 1558297154224275530) (lf 882806693040783396) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3342687)) (node (node (lf 1663115) (lf 15302311990) (lf 1663115) (lf 1663115)) (node (lf 105015911211163) (lf 134703730999344) (lf 105015911211163) (lf 105015911211163)) (node (lf 1099004218327990436) (lf 107764488454212) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 1008916276754251848)) (node (node (lf 12416360585) (lf 8265096218100487585864) (lf 12416360585) (lf 12416360585)) (node (lf 15235375299) (lf 7453178234893030866952) (lf 15235375299) (lf 15235375299)) (lf 206716307161176) (lf 1008892084881113116)) (node (node (lf 1843393) (lf 1144050653250650198) (lf 1843393) (lf 1843393)) (node (lf 14966972619) (lf 7969741118750436147220) (lf 14966972619) (lf 14966972619)) (lf 3391773) (lf 15033172008))) (node (node (node (lf 1335443) (lf 1117009263874179124) (lf 1335443) (lf 1335443)) (node (lf 3557187603) (lf 1130525562327777302) (lf 3557187603) (lf 3557187603)) (node (lf 14832853149) (lf 972878685722574886) (lf 14832853149) (lf 14832853149)) (lf 3424633)) (node (node (lf 1695879) (lf 116560715481146) (lf 1695879) (lf 1695879)) (node (lf 69823350956091) (lf 1130514569895690302) (lf 69823350956091) (lf 69823350956091)) (node (lf 136354878750920) (lf 8191246189211708604484) (lf 136354878750920) (lf 136354878750920)) (lf 15033171979)) (node (node (lf 102815008776339) (lf 9371981927318366765128) (lf 102815008776339) (lf 102815008776339)) (node (lf 56630687948871) (lf 909801896485978120) (lf 56630687948871) (lf 56630687948871)) (lf 1720444884563640414) (lf 9371981903129110954012)) (node (node (lf 1351717) (lf 1117018066946818144) (lf 1351717) (lf 1351717)) (node (lf 1744981) (lf 8191327227616722354196) (lf 1744981) (lf 1744981)) (lf 3391797) (lf 1008908582655885370))) (node (node (node (lf 10000375941) (lf 1867828) (lf 10000375941) (lf 10000375941)) (node (lf 65424633159703) (lf 138001058660388) (lf 65424633159703) (lf 65424633159703)) (node (lf 105785658223678075989245982) (lf 999900283755282474) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 85770967367708)) (node (node (lf 10403111059) (lf 126456320278586) (lf 10403111059) (lf 10403111059)) (node (lf 140200551866543) (lf 138002266177610) (lf 140200551866543) (lf 140200551866543)) (lf 2023635) (lf 1008892084880736284)) (node (node (lf 103914386186389) (lf 123159530176596) (lf 103914386186389) (lf 103914386186389)) (node (lf 14564270279) (lf 7453376393276635529224) (lf 14564270279) (lf 14564270279)) (lf 3449251) (lf 1008906378532012072)) (node (node (lf 1035927981531652230) (lf 1103463281693196296) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 52232775720983) (lf 101165136986134) (lf 52232775720983) (lf 52232775720983)) (lf 3375425) (lf 1117002670294368328))) (node (node (node (lf 1122313) (lf 109963377180726) (lf 1122313) (lf 1122313)) (node (lf 9076626847213796245654) (lf 1130522264866586662) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 23623114840) (lf 972885277557686320) (lf 23623114840) (lf 23623114840)) (lf 100064618528822)) (node (node (lf 954848892909928580) (lf 1116998268757917760) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953575609) (lf 7453151213295266594824) (lf 12953575609) (lf 12953575609)) (lf 8121147447) (lf 100066027552796)) (node (node (lf 1564831) (lf 1117012562409111638) (lf 1564831) (lf 1564831)) (node (lf 614469) (lf 7231979437793722482700) (lf 614469) (lf 614469)) (lf 3293455) (lf 13422362664)) (node (node (lf 837764100167843978) (lf 1130512367248523272) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 66526963769417) (lf 101165405421594) (lf 66526963769417) (lf 66526963769417)) (lf 3195211) (lf 1144034163663290458)))) (node (node (node (node (lf 548899) (lf 900825483422728244) (lf 548899) (lf 548899)) (node (lf 11745452199) (lf 1103489670777962516) (lf 11745452199) (lf 11745452199)) (node (lf 122610379350219) (lf 7231979450987862016036) (lf 122610379350219) (lf 122610379350219)) (lf 3514795)) (node (node (lf 774704907278172292) (lf 9371981917422762115126) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9224227824150619963546) (lf 138003608223792) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 61029808136231) (lf 972888582535184458) (lf 61029808136231) (lf 61029808136231)) (lf 1144024265575612488)) (node (node (lf 1777849) (lf 13422477384) (lf 1777849) (lf 1777849)) (node (lf 125908377182403) (lf 7453223270889304653832) (lf 125908377182403) (lf 125908377182403)) (lf 1121531563521802424) (lf 1116978477548617756)) (node (node (lf 2885984291) (lf 9150593986731289870426) (lf 2885984291) (lf 2885984291)) (node (lf 1843401) (lf 972858889278455828) (lf 1843401) (lf 1843401)) (lf 3227943) (lf 1144040757645852712))) (node (node (node (lf 1089541) (lf 126450683002932) (lf 1089541) (lf 1089541)) (node (lf 12282388627) (lf 137999044444186) (lf 12282388627) (lf 12282388627)) (node (lf 1008927827197329564) (lf 7453340380972290916390) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3539321)) (node (node (lf 927837191354269830) (lf 12482953274) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 96111964126363120197550110) (lf 138001460871230) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 974931) (lf 8191264204709729747014) (lf 974931) (lf 974931)) (lf 1867911)) (node (node (lf 8043618172539944263818) (lf 981901273039814740) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8486430125394151096454) (lf 882806691161735176) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 140204511772894) (lf 116559775957032)) (node (node (lf 94569074278532) (lf 136354475212896) (lf 94569074278532) (lf 94569074278532)) (node (lf 1531272257522515988) (lf 7969732112650693017622) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3359031) (lf 900825490133680192))) (node (node (node (lf 13221666949) (lf 16643981364) (lf 13221666949) (lf 13221666949)) (node (lf 105015777091763) (lf 1130525563267301412) (lf 105015777091763) (lf 105015777091763)) (node (lf 140202833862815) (lf 7453376411968333201450) (lf 140202833862815) (lf 140202833862815)) (lf 123154362794024)) (node (node (lf 1220629) (lf 900825484362317888) (lf 1220629) (lf 1220629)) (node (lf 7084410014100092207262) (lf 138003608354910) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 2056371) (lf 1144000075715117084)) (node (node (lf 103914386137229) (lf 15302557780) (lf 103914386137229) (lf 103914386137229)) (node (lf 1646789) (lf 8191264170624869285896) (lf 1646789) (lf 1646789)) (lf 3211529) (lf 1144014369366392872)) (node (node (lf 26940786663433) (lf 1130488177992351752) (lf 26940786663433) (lf 26940786663433)) (node (lf 103367511432038939215151174) (lf 7305793441184017317910) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3522881) (lf 125358554054740))) (node (node (node (lf 79791760605864921497911300) (lf 125356540084278) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 136902151184567) (lf 138001058709546) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843423) (lf 972888576092618800) (lf 1843423) (lf 1843423)) (lf 12214951990)) (node (node (lf 84023517546408279781031942) (lf 9371927879724791709760) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4765294659) (lf 6051207670890045292552) (lf 4765294659) (lf 4765294659)) (lf 7986798679) (lf 8486367050803601473564)) (node (node (lf 14966579355) (lf 15033172054) (lf 14966579355) (lf 14966579355)) (node (lf 182523896823820) (lf 8191327223218675843084) (lf 182523896823820) (lf 182523896823820)) (lf 3227925) (lf 1035944469373550632)) (node (node (lf 103365704237220) (lf 1130522262853320712) (lf 103365704237220) (lf 103365704237220)) (node (lf 12691900407449987498056) (lf 7969885237237047148570) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3391829) (lf 1144037462198173792)))) (node (node (node (node (lf 1204357) (lf 125357210992692) (lf 1204357) (lf 1204357)) (node (lf 35737416572945) (lf 1130496975025029142) (lf 35737416572945) (lf 35737416572945)) (node (lf 122610245001371) (lf 101166210220070) (lf 122610245001371) (lf 122610245001371)) (lf 3482023)) (node (node (lf 253969) (lf 8043645209526441345082) (lf 253969) (lf 253969)) (node (lf 12685107373) (lf 134703463465030) (lf 12685107373) (lf 12685107373)) (node (lf 1892581) (lf 7305793463174249873470) (lf 1892581) (lf 1892581)) (lf 1117009265149542484)) (node (node (lf 50031738724379) (lf 119860189937736) (lf 50031738724379) (lf 50031738724379)) (node (lf 954873085387358340) (lf 7305658325498614562824) (lf 954873085387358340) (lf 954873085387358340)) (lf 2056413) (lf 1026943870812553244)) (node (node (lf 11476967587) (lf 1144039664308437082) (lf 11476967587) (lf 11476967587)) (node (lf 6107603027) (lf 999900282278887444) (lf 6107603027) (lf 6107603027)) (lf 3244331) (lf 1409076))) (node (node (node (lf 4630585349) (lf 125358956036148) (lf 4630585349) (lf 4630585349)) (node (lf 169328347856932) (lf 1130511268944838682) (lf 169328347856932) (lf 169328347856932)) (node (lf 69825498701911) (lf 7969885243834116915238) (lf 69825498701911) (lf 69825498701911)) (lf 3359103)) (node (node (lf 1204243) (lf 119859250413626) (lf 1204243) (lf 1204243)) (node (lf 106115691405495) (lf 134703328641092) (lf 106115691405495) (lf 106115691405495)) (node (lf 1666396739890462770) (lf 972888577569128522) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 15435874315)) (node (node (lf 15944730714125) (lf 14227783764) (lf 15944730714125) (lf 15944730714125)) (node (lf 1646665) (lf 999900281473581064) (lf 1646665) (lf 1646665)) (lf 3162371) (lf 1409064)) (node (node (lf 125355869642884) (lf 1144040764491153510) (lf 125355869642884) (lf 125355869642884)) (node (lf 119311307415701) (lf 7969741119849947774998) (lf 119311307415701) (lf 119311307415701)) (lf 3391803) (lf 125357211877440))) (node (node (node (lf 73735) (lf 1026922981836144694) (lf 73735) (lf 73735)) (node (lf 135802505339063) (lf 134702523793446) (lf 135802505339063) (lf 135802505339063)) (node (lf 1144037465621479582) (lf 107764488110128) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 102266124582923)) (node (node (lf 10182836931262867980292) (lf 9371846814931498893376) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9371810785588483047582) (lf 5534689829625983565832) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 9224480056518695862450) (lf 1035922482765021212)) (node (node (lf 2080595991) (lf 9371981933915436531796) (lf 2080595991) (lf 2080595991)) (node (lf 1663051) (lf 7453223273088327909388) (lf 1663051) (lf 1663051)) (lf 3326217) (lf 1116994970222805032)) (node (node (lf 1342097980609806346) (lf 134699301601288) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 48934106603593) (lf 828753601236353050) (lf 48934106603593) (lf 48934106603593)) (lf 3227975) (lf 119858310889558))) (node (node (node (lf 1138699) (lf 1144014369366655030) (lf 1138699) (lf 1138699)) (node (lf 1531963) (lf 1130522265135022122) (lf 1531963) (lf 1531963)) (node (lf 6913024067) (lf 909831590682116158) (lf 6913024067) (lf 6913024067)) (lf 1144016568994218042)) (node (node (lf 1237129) (lf 15302393920) (lf 1237129) (lf 1237129)) (node (lf 6644392003) (lf 7010438362724686807048) (lf 6644392003) (lf 6644392003)) (lf 16712130791) (lf 109961632350236)) (node (node (lf 12953313437) (lf 1867862) (lf 12953313437) (lf 12953313437)) (node (lf 7449731147) (lf 6125057704176870785044) (lf 7449731147) (lf 7449731147)) (lf 3277079) (lf 15301525544)) (node (node (lf 103365704188044) (lf 1130485979237498892) (lf 103365704188044) (lf 103365704188044)) (node (lf 136903762026697) (lf 7453232293481722200100) (lf 136903762026697) (lf 136903762026697)) (lf 3359063) (lf 139653278957694)))) (node (node (node (node (lf 1335431) (lf 13422362676) (lf 1335431) (lf 1335431)) (node (lf 11215908654132681310224) (lf 1130507970141470742) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 9224362949183415074970) (lf 855785095410728998) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3506547)) (node (node (lf 1433739) (lf 8043681238323460374586) (lf 1433739) (lf 1433739)) (node (lf 12684992669) (lf 134705074077790) (lf 12684992669) (lf 12684992669)) (node (lf 1892553) (lf 8191246185913173721150) (lf 1892553) (lf 1892553)) (lf 1138774)) (node (node (lf 85232590957989897410068490) (lf 9150593976835685220424) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1026937276696404100) (lf 828755799051681800) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 1810621) (lf 9371954881531346681884)) (node (node (lf 12013854883) (lf 139652607492186) (lf 12013854883) (lf 12013854883)) (node (lf 14295916691) (lf 7453376399873705295892) (lf 14295916691) (lf 14295916691)) (lf 3211569) (lf 125356540788790))) (node (node (node (lf 9463472261) (lf 15033172020) (lf 9463472261) (lf 9463472261)) (node (lf 1499191) (lf 137999044952090) (lf 1499191) (lf 1499191)) (node (lf 69825364451407) (lf 8191327237512327004198) (lf 69825364451407) (lf 69825364451407)) (lf 3506559)) (node (node (lf 10134659219) (lf 123157785346106) (lf 10134659219) (lf 10134659219)) (node (lf 140200686117023) (lf 1130525565549002822) (lf 140200686117023) (lf 140200686117023)) (lf 2007251) (lf 17046683659)) (node (node (lf 10537361549) (lf 1026940576035717204) (lf 10537361549) (lf 10537361549)) (node (lf 48933166948361) (lf 7453340364479616499720) (lf 48933166948361) (lf 48933166948361)) (lf 3260675) (lf 136347495333928)) (node (node (lf 88859811120685952352403462) (lf 139653412798566) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 9002984002601856041108) (lf 891813891356016662) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3244351) (lf 109962706206792))) (node (node (node (lf 1122439) (lf 1026926280371077174) (lf 1122439) (lf 1122439)) (node (lf 135802505322647) (lf 1130512369261789222) (lf 135802505322647) (lf 135802505322647)) (node (lf 1843297) (lf 882809985133166640) (lf 1843297) (lf 1843297)) (lf 9060401204)) (node (node (lf 10537312389) (lf 9371900858127027437632) (lf 10537312389) (lf 10537312389)) (node (lf 175926223028272) (lf 828743704423596040) (lf 175926223028272) (lf 175926223028272)) (lf 2023543) (lf 10469408796)) (node (node (lf 6375596055) (lf 1008926169741606998) (lf 6375596055) (lf 6375596055)) (node (lf 113263322349706) (lf 909804095509233676) (lf 113263322349706) (lf 113263322349706)) (lf 3162383) (lf 1116998268757737512)) (node (node (lf 102816082665643) (lf 1130507969201946632) (lf 102816082665643) (lf 102816082665643)) (node (lf 66526426882121) (lf 882806692369694746) (lf 66526426882121) (lf 66526426882121)) (lf 3408201) (lf 139649520484438))) (node (node (node (lf 614411) (lf 9371927874227233570870) (lf 614411) (lf 614411)) (node (lf 1414164371814629402) (lf 16845832240) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15504007331) (lf 891820490707484740) (lf 15504007331) (lf 15504007331)) (lf 12885426187)) (node (node (lf 14564139159) (lf 136352327729216) (lf 14564139159) (lf 14564139159)) (node (lf 15235326147) (lf 7969669054559328321544) (lf 15235326147) (lf 15235326147)) (lf 1144050661371723958) (lf 8265096193911231774748)) (node (node (lf 15101075615) (lf 1117019159478976598) (lf 15101075615) (lf 15101075615)) (node (lf 1695947) (lf 828753600833699860) (lf 1695947) (lf 1695947)) (lf 3195163) (lf 14630469672)) (node (node (lf 4228259887) (lf 138001058463756) (lf 4228259887) (lf 4228259887)) (node (lf 16711885001) (lf 891802890870849572) (lf 16711885001) (lf 16711885001)) (lf 3391835) (lf 1144050656337707128))))) (node (node (node (node (node (lf 286725) (lf 125356808290356) (lf 286725) (lf 286725)) (node (lf 4228243495) (lf 1130488178797658132) (lf 4228243495) (lf 4228243495)) (node (lf 1558297154224275482) (lf 891813892295540772) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3408225)) (node (node (lf 1155085) (lf 1144039661892517942) (lf 1155085) (lf 1155085)) (node (lf 102816351084699) (lf 138002265882672) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892455) (lf 909835988728627270) (lf 1892455) (lf 1892455)) (lf 13422878792)) (node (node (lf 14564139157) (lf 116561655005256) (lf 14564139157) (lf 14564139157)) (node (lf 8338874188302428700867) (lf 7969687068957837836296) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 25233924184) (lf 125354795253788)) (node (node (lf 123158188507292) (lf 1026943874973302874) (lf 123158188507292) (lf 123158188507292)) (node (lf 14966972615) (lf 7453250299084138692628) (lf 14966972615) (lf 14966972615)) (lf 3309861) (lf 126459138850856))) (node (node (node (lf 1597587) (lf 1144030862041055284) (lf 1597587) (lf 1597587)) (node (lf 3959873587) (lf 137998776516630) (lf 3959873587) (lf 3959873587)) (node (lf 15101305045) (lf 999900283486847014) (lf 15101305045) (lf 15101305045)) (lf 3449251)) (node (node (lf 1433759) (lf 9150539925943575281722) (lf 1433759) (lf 1433759)) (node (lf 69823350956087) (lf 1103500668712976446) (lf 69823350956087) (lf 69823350956087)) (node (lf 69826438291503) (lf 7969903274725300846660) (lf 69826438291503) (lf 69826438291503)) (lf 15033524320)) (node (node (lf 120409073868947) (lf 136352864600136) (lf 120409073868947) (lf 120409073868947)) (node (lf 98530627489893313900199942) (lf 972852292208689160) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1720444884563640382) (lf 136349911810076)) (node (node (lf 1315073083908046852) (lf 1144039664711090272) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 46734814781461) (lf 7453178242589612261398) (lf 46734814781461) (lf 46734814781461)) (lf 3424565) (lf 125356809224250))) (node (node (node (lf 11074117765) (lf 139653278580788) (lf 11074117765) (lf 11074117765)) (node (lf 11437512784544503578662) (lf 1130507971080994852) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 140202833862875) (lf 101166479163434) (lf 140202833862875) (lf 140202833862875)) (lf 10469212171)) (node (node (lf 14161207443) (lf 136351925076026) (lf 14161207443) (lf 14161207443)) (node (lf 140200551866527) (lf 1103503968992739416) (lf 140200551866527) (lf 140200551866527)) (lf 2023603) (lf 125354794876956)) (node (node (lf 10537312397) (lf 9150593983432754987092) (lf 10537312397) (lf 10537312397)) (node (lf 1646791) (lf 7969885227341442498568) (lf 1646791) (lf 1646791)) (lf 3547567) (lf 125356539822120)) (node (node (lf 8486322024707295297670) (lf 1130484879457419272) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48934106488855) (lf 7305766419586253045782) (lf 48934106488855) (lf 48934106488855)) (lf 3408193) (lf 1144024268058640456))) (node (node (node (lf 40134926016521) (lf 1026937275487518774) (lf 40134926016521) (lf 40134926016521)) (node (lf 9076653869361651826838) (lf 1130525563401519142) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123710025212121) (lf 909835981346619440) (lf 123710025212121) (lf 123710025212121)) (lf 981884780365135883)) (node (node (lf 1237015) (lf 8265123235300205346880) (lf 1237015) (lf 1237015)) (node (lf 12953559225) (lf 7969660047360073564168) (lf 12953559225) (lf 12953559225)) (lf 8523800679) (lf 837755298369716252)) (node (node (lf 1826975) (lf 1144034160575987798) (lf 1826975) (lf 1826975)) (node (lf 5033730061) (lf 7305793435686459179020) (lf 5033730061) (lf 5033730061)) (lf 3326223) (lf 1117002666804314152)) (node (node (lf 837765199679471754) (lf 1103492968507588616) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12691792317210438565960) (lf 7453340374375221149722) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3293515) (lf 125359359361120)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954868679756480564) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12819226795) (lf 137998642298900) (lf 12819226795) (lf 12819226795)) (node (lf 122610379350171) (lf 7969885242734605287460) (lf 122610379350171) (lf 122610379350171)) (lf 3457383)) (node (node (lf 85771370446980) (lf 136351656640566) (lf 85771370446980) (lf 85771370446980)) (node (lf 9224218816401005428890) (lf 16845226032) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 13208400238163494748198) (lf 999910180299456586) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 116557292945492)) (node (node (lf 14564139145) (lf 1117002666804428872) (lf 14564139145) (lf 14564139145)) (node (lf 125908377215173) (lf 7969732104954111623176) (lf 125908377215173) (lf 125908377215173)) (lf 2089211) (lf 1144000075715493916)) (node (node (lf 2886000675) (lf 9371954915616207143002) (lf 2886000675) (lf 2886000675)) (node (lf 15034073288) (lf 882806691967041556) (lf 15034073288) (lf 15034073288)) (lf 3309863) (lf 16643981352))) (node (node (node (lf 872488965) (lf 704564) (lf 872488965) (lf 872488965)) (node (lf 12550824099) (lf 134702523695130) (lf 12550824099) (lf 12550824099)) (node (lf 1826911) (lf 7969849215037097885734) (lf 1826911) (lf 1826911)) (lf 3187075)) (node (node (lf 1140957193) (lf 1116994970223034426) (lf 1140957193) (lf 1140957193)) (node (lf 96114251527134608856825886) (lf 1103490773510832196) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 974899) (lf 8191327255104513048646) (lf 974899) (lf 974899)) (lf 1867787)) (node (node (lf 8043618171440365453450) (lf 1008922871206690900) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1035937878814244998) (lf 891813890416492552) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 140204511772862) (lf 11543429160)) (node (node (lf 125355869642914) (lf 139653010145376) (lf 125355869642914) (lf 125355869642914)) (node (lf 1531270608053633044) (lf 747680004737122326) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3424567) (lf 105564659695680))) (node (node (node (lf 13221798021) (lf 17046683700) (lf 13221798021) (lf 13221798021)) (node (lf 101717107957927) (lf 137999716040740) (lf 101717107957927) (lf 101717107957927)) (node (lf 140202699612367) (lf 8191264189316566958122) (lf 140202699612367) (lf 140202699612367)) (lf 15301148679)) (node (node (lf 46732801122323) (lf 8265042170506912530496) (lf 46732801122323) (lf 46732801122323)) (node (lf 9371810785588751548590) (lf 7305541231908302716936) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 1859795) (lf 819749700650844188)) (node (node (lf 121506572181645) (lf 1117018066141511764) (lf 121506572181645) (lf 121506572181645)) (node (lf 13490495625) (lf 8191327221019652587528) (lf 13490495625) (lf 13490495625)) (lf 3227913) (lf 864793387331960872)) (node (node (lf 26940786647049) (lf 1130493675550572552) (lf 26940786647049) (lf 26940786647049)) (node (lf 103367511432038939215151126) (lf 7969876227838769135638) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3547567) (lf 1035944474071318612))) (node (node (node (lf 9740205152082650513412) (lf 1035927976699150390) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16711622839) (lf 1130507971483648042) (lf 16711622839) (lf 16711622839)) (node (lf 1843421) (lf 999917870841004080) (lf 1843421) (lf 1843421)) (lf 954865381221548043)) (node (node (lf 12282159251) (lf 8486511185782886891584) (lf 12282159251) (lf 12282159251)) (node (lf 5033730115) (lf 6124994647185017716744) (lf 5033730115) (lf 5033730115)) (lf 7986798647) (lf 105563585773596)) (node (node (lf 12819095703) (lf 1117015860944044118) (lf 12819095703) (lf 12819095703)) (node (lf 1695823) (lf 7305586274501646270484) (lf 1695823) (lf 1695823)) (lf 3162391) (lf 14227767336)) (node (node (lf 95119165653132) (lf 1103503963624030216) (lf 95119165653132) (lf 95119165653132)) (node (lf 123709622493385) (lf 8191246166121964421146) (lf 123709622493385) (lf 123709622493385)) (lf 3424597) (lf 126459139424358)))) (node (node (node (node (lf 1335429) (lf 1035933474257109044) (lf 1335429) (lf 1335429)) (node (lf 11215908654132681310224) (lf 137998776008726) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 9224371956933029675210) (lf 891803990382477350) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3359091)) (node (node (lf 253963) (lf 1026926280639512634) (lf 253963) (lf 253963)) (node (lf 12685107357) (lf 134703731900490) (lf 12685107357) (lf 12685107357)) (node (lf 16711999717) (lf 7969876249829001691198) (lf 16711999717) (lf 16711999717)) (lf 123154362794070)) (node (node (lf 50031738740763) (lf 9150566955237920948296) (lf 50031738740763) (lf 50031738740763)) (node (lf 1026930679425286276) (lf 7453232278088559411208) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 2056381) (lf 8486511165991677591580)) (node (node (lf 12013838499) (lf 126458467762266) (lf 12013838499) (lf 12013838499)) (node (lf 6107619411) (lf 7305766418486741418004) (lf 6107619411) (lf 6107619411)) (lf 3260715) (lf 136350985551924))) (node (node (node (lf 1409392645) (lf 14630469684) (lf 1409392645) (lf 1409392645)) (node (lf 169328347856916) (lf 1130512368456482842) (lf 169328347856916) (lf 169328347856916)) (node (lf 69825498701855) (lf 8191246172719034187814) (lf 69825498701855) (lf 69825498701855)) (lf 3383707)) (node (node (lf 1543675923) (lf 9150566947541339553850) (lf 1543675923) (lf 1543675923)) (node (lf 140200686117051) (lf 138001863524420) (lf 140200686117051) (lf 140200686117051)) (lf 2023669) (lf 16643981323)) (node (node (lf 156132597514252) (lf 1117009263874195540) (lf 156132597514252) (lf 156132597514252)) (node (lf 48933166964805) (lf 101164197462024) (lf 48933166964805) (lf 48933166964805)) (lf 3187075) (lf 136350985551912)) (node (node (lf 56628540153895) (lf 16644866168) (lf 56628540153895) (lf 56628540153895)) (node (lf 121510330671253) (lf 7453250300183650320406) (lf 121510330671253) (lf 121510330671253)) (lf 3440955) (lf 1035933478955040832))) (node (node (node (lf 188423) (lf 102266795671606) (lf 188423) (lf 188423)) (node (lf 105015642841239) (lf 138001058676774) (lf 105015642841239) (lf 105015642841239)) (node (lf 9371954918371161129118) (lf 108863999754288) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 1409163)) (node (node (lf 10182981046450943836164) (lf 8265096213702441074752) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9371806279240076607646) (lf 6051198663690790535176) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 2040053) (lf 11544002588)) (node (node (lf 4228112411) (lf 136353669906516) (lf 4228112411) (lf 4228112411)) (node (lf 6107553867) (lf 828753600296828940) (lf 6107553867) (lf 6107553867)) (lf 3195149) (lf 1144016568389681192)) (node (node (lf 1342104577880973322) (lf 137997836484616) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 66526426882133) (lf 7453232287984164061210) (lf 66526426882133) (lf 66526426882133)) (lf 3260743) (lf 123156845822038))) (node (node (node (lf 106507) (lf 8265123229802647207990) (lf 106507) (lf 106507)) (node (lf 34638576050203) (lf 1130525563669954602) (lf 34638576050203) (lf 34638576050203)) (node (lf 6913024035) (lf 972881985465417790) (lf 6913024035) (lf 6913024035)) (lf 1144016568389681163)) (node (node (lf 1515671) (lf 1144039662563606592) (lf 1515671) (lf 1515671)) (node (lf 13356277955) (lf 7231799291609604079624) (lf 13356277955) (lf 13356277955)) (lf 16712130743) (lf 9150485866255372320796)) (node (node (lf 15100797085) (lf 136354743648342) (lf 15100797085) (lf 15100797085)) (node (lf 6375989319) (lf 738671705970737172) (lf 6375989319) (lf 6375989319)) (lf 3293463) (lf 126450683002920)) (node (node (lf 1433647) (lf 1130496974353940492) (lf 1433647) (lf 1433647)) (node (lf 14564368585) (lf 7969741127546529169444) (lf 14564368585) (lf 14564368585)) (lf 3424599) (lf 15436447846)))) (node (node (node (node (lf 1597575) (lf 1117002666804314164) (lf 1597575) (lf 1597575)) (node (lf 1466419) (lf 1130514567211335702) (lf 1466419) (lf 1466419)) (node (lf 9224371956382669815962) (lf 882806693175001126) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3252619)) (node (node (lf 1695883) (lf 109963645616186) (lf 1695883) (lf 1695883)) (node (lf 864795044787617948) (lf 138003608961118) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 2040037) (lf 7969903271426765963326) (lf 2040037) (lf 2040037)) (lf 136348502523990)) (node (node (lf 102814874558611) (lf 9371954905720602493000) (lf 102814874558611) (lf 102814874558611)) (node (lf 1630279) (lf 7453250292487068925960) (lf 1630279) (lf 1630279)) (lf 137455329837244) (lf 1035953269090598940)) (node (node (lf 15235080355) (lf 9372063002007264231514) (lf 15235080355) (lf 15235080355)) (node (lf 14698569923) (lf 7969885233938512265236) (lf 14698569923) (lf 14698569923)) (lf 3244337) (lf 12215222326))) (node (node (node (lf 10000343173) (lf 1117015860944044084) (lf 10000343173) (lf 10000343173)) (node (lf 30239992635415) (lf 1130494776941264932) (lf 30239992635415) (lf 30239992635415)) (node (lf 69825364451359) (lf 101166478655530) (lf 69825364451359) (lf 69825364451359)) (lf 3539327)) (node (node (lf 10403094675) (lf 9150593969139103825978) (lf 10403094675) (lf 10403094675)) (node (lf 105015911309487) (lf 138001997742150) (lf 105015911309487) (lf 105015911309487)) (lf 2007219) (lf 17046790270)) (node (node (lf 12684861595) (lf 119860995244116) (lf 12684861595) (lf 12684861595)) (node (lf 1477229061188665412) (lf 7969849198544423469064) (lf 1477229061188665412) (lf 1477229061188665412)) (lf 3285391) (lf 837769590141796392)) (node (node (lf 819750800901554310) (lf 9372063008604333998182) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 9003002017000365523092) (lf 909828289865531414) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3277119) (lf 981894681473007688))) (node (node (node (lf 1237127) (lf 105565330604086) (lf 1237127) (lf 1237127)) (node (lf 7010591510958326464662) (lf 1103492970520854566) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 193520556818520) (lf 909831583300042800) (lf 193520556818520) (lf 193520556818520)) (lf 5771788299)) (node (node (lf 14295474325) (lf 981890277923536960) (lf 14295474325) (lf 14295474325)) (node (lf 21475369022) (lf 7010429355525432049672) (lf 21475369022) (lf 21475369022)) (lf 8523817079) (lf 7379517370382741323804)) (node (node (lf 6375858207) (lf 125358956036182) (lf 6375858207) (lf 6375858207)) (node (lf 119860593516682) (lf 882806691430170636) (lf 119860593516682) (lf 119860593516682)) (lf 3211535) (lf 1144019866924613672)) (node (node (lf 102815948431523) (lf 1103489669972656136) (lf 102815948431523) (lf 102815948431523)) (node (lf 53332287332425) (lf 891813891624452122) (lf 53332287332425) (lf 53332287332425)) (lf 3424585) (lf 125358956707930))) (node (node (node (lf 1155211) (lf 1026943872557383734) (lf 1155211) (lf 1155211)) (node (lf 1414162721943142426) (lf 138001460478000) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15369789637) (lf 909834889216999492) (lf 15369789637) (lf 15369789637)) (lf 12886040640)) (node (node (lf 1220745) (lf 139650862661696) (lf 1220745) (lf 1220745)) (node (lf 13624729795) (lf 8191029983444245594120) (lf 13624729795) (lf 13624729795)) (lf 2039929) (lf 116558702215196)) (node (node (lf 1581213) (lf 1144040757645852758) (lf 1581213) (lf 1581213)) (node (lf 1695943) (lf 7231871355800711905300) (lf 1695943) (lf 1695943)) (lf 3244315) (lf 1144034160575987752)) (node (node (lf 7449485359) (lf 1130507969470382092) (lf 7449485359) (lf 7449485359)) (node (lf 1117015867454554312) (lf 909817289648767012) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3440987) (lf 125356539822132))))) (node (node (node (node (node (lf 286739) (lf 12482723892) (lf 286739) (lf 286739)) (node (lf 7449468967) (lf 1130494775867523092) (lf 7449468967) (lf 7449468967)) (node (lf 1558297154224209946) (lf 909828290805055524) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3440993)) (node (node (lf 9887580933094851559428) (lf 126456051843126) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 9224227824150620029098) (lf 134704670638128) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 61029808365639) (lf 972886383511928902) (lf 61029808365639) (lf 61029808365639)) (lf 13422911560)) (node (node (lf 1515657) (lf 9150539933640156676168) (lf 1515657) (lf 1515657)) (node (lf 1613893) (lf 828752500516749320) (lf 1613893) (lf 1613893)) (lf 16712130745) (lf 1035913683047989276)) (node (node (lf 1335331) (lf 8486511200076538052698) (lf 1335331) (lf 1335331)) (node (lf 1695945) (lf 891794094777827348) (lf 1695945) (lf 1695945)) (lf 3162407) (lf 1867816))) (node (node (node (lf 1597603) (lf 119852807929908) (lf 1597603) (lf 1597603)) (node (lf 12550856883) (lf 1130494776270176282) (lf 12550856883) (lf 12550856883)) (node (lf 15101304989) (lf 101166210727974) (lf 15101304989) (lf 15101304989)) (lf 3473785)) (node (node (lf 1695903) (lf 9371900854828492554298) (lf 1695903) (lf 1695903)) (node (lf 69823350956079) (lf 1130522266477199422) (lf 69823350956079) (lf 69823350956079)) (node (lf 13503584176538181550126) (lf 8191327254005001420868) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 1117015861950873696)) (node (node (lf 6862900449933387776138) (lf 139651399532616) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 98531217821735768159698950) (lf 999873890375565320) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1720444884563509310) (lf 139648446742556)) (node (node (lf 125905692565667) (lf 126458870415456) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933972254741) (lf 6125057705276382412822) (lf 48933972254741) (lf 48933972254741)) (lf 3506485) (lf 1035930180420157498))) (node (node (node (lf 13221601413) (lf 15435874356) (lf 13221601413) (lf 13221601413)) (node (lf 11437512784544503578646) (lf 1130514568150859812) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123710025195679) (lf 7453340383171314171946) (lf 123710025195679) (lf 123710025195679)) (lf 11543863336)) (node (node (lf 14161240211) (lf 139650460008506) (lf 14161240211) (lf 14161240211)) (node (lf 140200551833775) (lf 1130525566756962392) (lf 140200551833775) (lf 140200551833775)) (lf 2056419) (lf 1035913683047612444)) (node (node (lf 12684861581) (lf 9371954912317672259668) (lf 12684861581) (lf 12684861581)) (node (lf 13490512009) (lf 8191246156226359771144) (lf 13490512009) (lf 13490512009)) (lf 3383707) (lf 1035927976698888232)) (node (node (lf 26940786663461) (lf 1103464381204840456) (lf 26940786663461) (lf 26940786663461)) (node (lf 52232641470487) (lf 7969849206241004863510) (lf 52232641470487) (lf 52232641470487)) (lf 3440961) (lf 116559775973460))) (node (node (node (lf 9740061023700435124228) (lf 116560447045686) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 9076653868811560468630) (lf 137999850258470) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101321437) (lf 972886377069330480) (lf 15101321437) (lf 15101321437)) (lf 125356539822091)) (node (node (lf 10256632915856606773254) (lf 119859653066816) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115624304824) (lf 8191020976244990836744) (lf 106115624304824) (lf 106115624304824)) (lf 8523800663) (lf 102265050841116)) (node (node (lf 10671579287) (lf 125359358738518) (lf 10671579287) (lf 10671579287)) (node (lf 614413) (lf 7969876222341210996748) (lf 614413) (lf 614413)) (lf 3178773) (lf 1008922871206674472)) (node (node (lf 95119232770189) (lf 1130514566271811592) (lf 95119232770189) (lf 95119232770189)) (node (lf 12691900407449987498068) (lf 7969849208440028119066) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 3391821) (lf 15033794656)))) (node (node (node (node (lf 1106053) (lf 981890277923356724) (lf 1106053) (lf 1106053)) (node (lf 12819226791) (lf 1130488178931875862) (lf 12819226791) (lf 12819226791)) (node (lf 121510733439179) (lf 8191327236412815376420) (lf 121510733439179) (lf 121510733439179)) (lf 3285391)) (node (node (lf 94567463469188) (lf 139650191573046) (lf 94567463469188) (lf 94567463469188)) (node (lf 9224227823600260169882) (lf 138001461477438) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15503777959) (lf 999917876880851032) (lf 15503777959) (lf 15503777959)) (lf 116557561380948)) (node (node (lf 972878684649324680) (lf 1144024264971305032) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 125908377182341) (lf 8191093033839028895752) (lf 125908377182341) (lf 125908377182341)) (lf 2056411) (lf 8265123215508996046876)) (node (node (lf 6644097059) (lf 15302606938) (lf 6644097059) (lf 6644097059)) (node (lf 1728595) (lf 891813891221798932) (lf 1728595) (lf 1728595)) (lf 3162411) (lf 17046683688))) (node (node (node (lf 1409359877) (lf 136347495612468) (lf 1409359877) (lf 1409359877)) (node (lf 12550824083) (lf 138001058578458) (lf 12550824083) (lf 12550824083)) (node (lf 53332690034775) (lf 7305793449980110340134) (lf 53332690034775) (lf 53332690034775)) (lf 3219847)) (node (node (lf 3288473613) (lf 1144016568389910586) (lf 3288473613) (lf 3288473613)) (node (lf 96114251527134608588390430) (lf 1103500669115629636) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 811091) (lf 972886378545872966) (lf 811091) (lf 811091)) (lf 1867915)) (node (node (lf 8043618172539877081226) (lf 125358553350228) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1035941177416278150) (lf 909828288926007304) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 1148555360443547838) (lf 15302230056)) (node (node (lf 1026915284114751620) (lf 9372063005305799114848) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1531272257522401300) (lf 828753600967917590) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3522871) (lf 981890283426496576))) (node (node (node (lf 7231862348606289805445) (lf 837769592020877366) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 105015777091751) (lf 1130496976098770982) (lf 105015777091751) (lf 105015777091751)) (node (lf 1144037465621479630) (lf 909820590599782442) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 1105960)) (node (node (lf 46732801187861) (lf 109964048269376) (lf 46732801187861) (lf 46732801187861)) (node (lf 9371810785588751548574) (lf 7453115184498247565320) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 1859763) (lf 954857689472204828)) (node (node (lf 8117414155484147122316) (lf 1144039663905783892) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1777865) (lf 972852293685411848) (lf 1777865) (lf 1777865)) (lf 3260681) (lf 125356808290344)) (node (node (lf 1400875) (lf 1130494775062216712) (lf 1400875) (lf 1400875)) (node (lf 1777753) (lf 7969885235038023893014) (lf 1777753) (lf 1777753)) (lf 3162439) (lf 14228488276))) (node (node (node (lf 9740205152083120300038) (lf 12214517814) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 16711688377) (lf 1130512369530224682) (lf 16711688377) (lf 16711688377)) (node (lf 1843417) (lf 882809992917844030) (lf 1843417) (lf 1843417)) (lf 981886979388424203)) (node (node (lf 819742003734659206) (lf 123158187999296) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 5033746499) (lf 675614714117668872) (lf 5033746499) (lf 5033746499)) (lf 7986667575) (lf 8265042150715703230492)) (node (node (lf 14966841503) (lf 1144037459110920278) (lf 14966841503) (lf 14966841503)) (node (lf 5302214727) (lf 7453160227091591118868) (lf 5302214727) (lf 5302214727)) (lf 3211543) (lf 1117009263874179112)) (node (node (lf 103365704237196) (lf 1130525561388253192) (lf 103365704237196) (lf 103365704237196)) (node (lf 136904298930389) (lf 828753601907441700) (lf 136904298930389) (lf 136904298930389)) (lf 3490133) (lf 1867948)))) (node (node (node (node (lf 1597573) (lf 12885426228) (lf 1597573) (lf 1597573)) (node (lf 1369121227842846736) (lf 134702523662358) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 9224371956933029675162) (lf 909818389160394790) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3391859)) (node (node (lf 81605370723245044590002182) (lf 105565599039546) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953559213) (lf 138002266783818) (lf 12953559213) (lf 12953559213)) (node (lf 15504023753) (lf 882809987951788094) (lf 15504023753) (lf 15504023753)) (lf 123154631229526)) (node (node (lf 85231410240267290920763402) (lf 9371927884122838220872) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8412670170696942895236) (lf 7969741112153366380552) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2007261) (lf 123155772080156)) (node (node (lf 15235063971) (lf 9371981937213971415130) (lf 15235063971) (lf 15235063971)) (node (lf 14698586323) (lf 7453367392674450538516) (lf 14698586323) (lf 14698586323)) (lf 3309867) (lf 100067101556790))) (node (node (node (lf 2483200005) (lf 1117012562409111604) (lf 2483200005) (lf 2483200005)) (node (lf 1387137825643986964) (lf 1130522264061280282) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232909938767) (lf 7969903258232626429990) (lf 52232909938767) (lf 52232909938767)) (lf 3408255)) (node (node (lf 1812111379) (lf 9371927876426256826426) (lf 1812111379) (lf 1812111379)) (node (lf 140200686117047) (lf 1130514570432561222) (lf 140200686117047) (lf 140200686117047)) (lf 2056437) (lf 16644137080)) (node (node (lf 1279038238836817932) (lf 1144030862041071700) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 40136939708425) (lf 7231979435594699227144) (lf 40136939708425) (lf 40136939708425)) (lf 3227907) (lf 15301247016)) (node (node (lf 88858040197222780681601030) (lf 17047519358) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 9003002018649834406084) (lf 909809593067372566) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3522875) (lf 12886310976))) (node (node (node (lf 319495) (lf 9371783759039157452854) (lf 319495) (lf 319495)) (node (lf 105015642742935) (lf 1130507971215212582) (lf 105015642742935) (lf 105015642742935)) (node (lf 1144037465621381278) (lf 111063023042608) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 100059182432267)) (node (node (lf 10537312403) (lf 116561118134336) (lf 10537312403) (lf 10537312403)) (node (lf 1581121) (lf 6124985639985762959368) (lf 1581121) (lf 1581121)) (lf 2007269) (lf 1116987276057837596)) (node (node (lf 6375596059) (lf 139652204838996) (lf 6375596059) (lf 6375596059)) (node (lf 12175256455500754599946) (lf 7453232280287582666764) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 3244301) (lf 125357210992680)) (node (node (lf 10994520702000933650442) (lf 134702523547656) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 53332287348809) (lf 7453250302382673575962) (lf 53332287348809) (lf 53332287348809)) (lf 3293511) (lf 15302230102))) (node (node (node (lf 221195) (lf 1026940574022451254) (lf 221195) (lf 221195)) (node (lf 32439015923739) (lf 138000118693930) (lf 32439015923739) (lf 32439015923739)) (node (lf 15369789635) (lf 999903583229689918) (lf 15369789635) (lf 15369789635)) (lf 1144016569262653498)) (node (node (lf 1777815) (lf 126456722931776) (lf 1777815) (lf 1777815)) (node (lf 13624713411) (lf 7305586267904576503816) (lf 13624713411) (lf 13624713411)) (lf 17114783975) (lf 954848888681562140)) (node (node (lf 1581215) (lf 139653278580822) (lf 1581215) (lf 1581215)) (node (lf 7449731143) (lf 7453223277486374420500) (lf 7449731143) (lf 7449731143)) (lf 3326231) (lf 136347495612456)) (node (node (lf 3288719403) (lf 137998104920076) (lf 3288719403) (lf 3288719403)) (node (lf 16711885013) (lf 828755800930730020) (lf 16711885013) (lf 16711885013)) (lf 3178841) (lf 16644407416)))) (node (node (node (node (lf 1204363) (lf 1144024264971190324) (lf 1204363) (lf 1204363)) (node (lf 3691421747) (lf 1103500666028621846) (lf 3691421747) (lf 3691421747)) (node (lf 15101305051) (lf 891813892429758502) (lf 15101305051) (lf 15101305051)) (lf 3375481)) (node (node (lf 1302663) (lf 9150485882748046737466) (lf 1302663) (lf 1302663)) (node (lf 1564735) (lf 16845832302) (lf 1564735) (lf 1564735)) (node (lf 1876169) (lf 8191327250706466537534) (lf 1876169) (lf 1876169)) (lf 136348770959446)) (node (node (lf 120407060603027) (lf 15302459464) (lf 120407060603027) (lf 120407060603027)) (node (lf 56630687899719) (lf 101164196954120) (lf 56630687899719) (lf 56630687899719)) (lf 2089087) (lf 15302098972)) (node (node (lf 12013887651) (lf 1035953273654001760) (lf 12013887651) (lf 12013887651)) (node (lf 14698569875) (lf 8191246162823429537812) (lf 14698569875) (lf 14698569875)) (lf 3309873) (lf 900822191598796858))) (node (node (node (lf 11074084997) (lf 1144037459110920244) (lf 11074084997) (lf 11074084997)) (node (lf 34638307581975) (lf 1130496975964553252) (lf 34638307581975) (lf 34638307581975)) (node (lf 105784551419033653416149022) (lf 909820588183650346) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 9060401163)) (node (node (lf 12013707411) (lf 15302344762) (lf 12013707411) (lf 12013707411)) (node (lf 105015911309471) (lf 1130522267282505802) (lf 105015911309471) (lf 105015911309471)) (lf 2056439) (lf 819740897712603164)) (node (node (lf 14832345243) (lf 9371927890719907987540) (lf 14832345243) (lf 14832345243)) (node (lf 13490512069) (lf 8191210127429340741640) (lf 13490512069) (lf 13490512069)) (lf 3293443) (lf 864791188308672552)) (node (node (lf 1035923583015338118) (lf 139654620758136) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 9003002018649834291348) (lf 972878684648833046) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3309887) (lf 1008916279237279816))) (node (node (node (lf 1368199) (lf 900819986804178998) (lf 1368199) (lf 1368199)) (node (lf 9076653869361651925158) (lf 1130514568285077542) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 193520556818520) (lf 891820483057057840) (lf 193520556818520) (lf 193520556818520)) (lf 119852807651339)) (node (node (lf 14295408773) (lf 1008911876090413120) (lf 14295408773) (lf 14295408773)) (node (lf 21475369008) (lf 7231790284410349322248) (lf 21475369008) (lf 21475369008)) (lf 8121147495) (lf 1026920781068025884)) (node (node (lf 1302683) (lf 1035947767908483158) (lf 1302683) (lf 1302683)) (node (lf 119860392116362) (lf 909828289194442764) (lf 119860392116362) (lf 119860392116362)) (lf 3244303) (lf 125357747929128)) (node (node (lf 783720904639398026) (lf 1130511267736879112) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 66526963769429) (lf 909828290133966874) (lf 66526963769429) (lf 66526963769429)) (lf 3457353) (lf 14631141466))) (node (node (node (lf 1269899) (lf 123157516910646) (lf 1269899) (lf 1269899)) (node (lf 105016045559963) (lf 134703328297008) (lf 105016045559963) (lf 105016045559963)) (node (lf 15369789605) (lf 972885284000301124) (lf 15369789605) (lf 15369789605)) (lf 109960223178824)) (node (node (lf 1515669) (lf 9372062987713613070400) (lf 1515669) (lf 1515669)) (node (lf 14161600707) (lf 828747002958528520) (lf 14161600707) (lf 14161600707)) (lf 206716307161176) (lf 9150539909450900865052)) (node (node (lf 1843357) (lf 16643981398) (lf 1843357) (lf 1843357)) (node (lf 1827023) (lf 7305658332095684329492) (lf 1827023) (lf 1827023)) (lf 3277083) (lf 125359358738472)) (node (node (lf 3154468903) (lf 1130525561656688652) (lf 3154468903) (lf 3154468903)) (node (lf 1794139) (lf 972867685371478052) (lf 1794139) (lf 1794139)) (lf 3277151) (lf 12214255668))))) (node (node (node (node (node (lf 548883) (lf 1144016568389681204) (lf 548883) (lf 548883)) (node (lf 7449600047) (lf 134702523645972) (lf 7449600047) (lf 7449600047)) (node (lf 1558295504352788506) (lf 972878685588357156) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3490145)) (node (node (lf 95118293049477) (lf 9150620988537844842550) (lf 95118293049477) (lf 95118293049477)) (node (lf 9224227824150620029082) (lf 138003205521456) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 61029808365607) (lf 999907981276201030) (lf 61029808365607) (lf 61029808365607)) (lf 1117002667811340360)) (node (node (lf 1777801) (lf 9371900862525073948744) (lf 1777801) (lf 1777801)) (node (lf 5704851525) (lf 7305649318299359805448) (lf 5704851525) (lf 5704851525)) (lf 16711884985) (lf 10469687324)) (node (node (lf 2617548835) (lf 123159932829786) (lf 2617548835) (lf 2617548835)) (node (lf 1843407) (lf 909808493555744788) (lf 1843407) (lf 1843407)) (lf 3211559) (lf 139653278580776))) (node (node (node (lf 7158066364012550996100) (lf 15301525556) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282388643) (lf 1130496975293464602) (lf 12282388643) (lf 12282388643)) (node (lf 14832803997) (lf 7231979452087373643814) (lf 14832803997) (lf 14832803997)) (lf 3506553)) (node (node (lf 1695919) (lf 125356808519738) (lf 1695919) (lf 1695919)) (node (lf 69823216705591) (lf 1130525565012131902) (lf 69823216705591) (lf 69823216705591)) (node (lf 974947) (lf 972885279034245188) (lf 974947) (lf 974947)) (lf 1117015862219309152)) (node (node (lf 8043492070650799079562) (lf 9372062992111659581512) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 927851487757353094) (lf 855785093397463048) (lf 927851487757353094) (lf 927851487757353094)) (lf 140204310257855) (lf 102266124582952)) (node (node (lf 125905692565637) (lf 9371981940512506298464) (lf 125905692565637) (lf 125905692565637)) (node (lf 1531272257522516036) (lf 738672805482364950) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3522869) (lf 12483657786))) (node (node (node (lf 11074183301) (lf 1144040757645852724) (lf 11074183301) (lf 11074183301)) (node (lf 11437512780695877238806) (lf 1103500666968145956) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 140202833862863) (lf 7453367404769078444074) (lf 140202833862863) (lf 140202833862863)) (lf 9060401192)) (node (node (lf 7748434236364146507923) (lf 7822320312737077985344) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140200551833759) (lf 134704670818392) (lf 140200551833759) (lf 140200551833759)) (lf 2056403) (lf 10469310492)) (node (node (lf 14832345229) (lf 1035953272848695380) (lf 14832345229) (lf 14832345229)) (node (lf 14564270277) (lf 7969903241739952013320) (lf 14564270277) (lf 14564270277)) (lf 3178761) (lf 12214255656)) (node (node (lf 22542605918217) (lf 1130485978969063432) (lf 22542605918217) (lf 22542605918217)) (node (lf 52232641372183) (lf 8191210135125922136086) (lf 52232641372183) (lf 52232641372183)) (lf 3506497) (lf 981901278542774356))) (node (node (node (lf 9740205138888510980100) (lf 1008906378532274230) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12953526455) (lf 138000118186026) (lf 12953526455) (lf 12953526455)) (node (lf 15101321433) (lf 999907975236206640) (lf 15101321433) (lf 15101321433)) (lf 12214919222)) (node (node (lf 10256777031044682629126) (lf 9150566950839874437184) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1597507) (lf 666607519023661064) (lf 1597507) (lf 1597507)) (lf 8523800631) (lf 9371783744745506291740)) (node (node (lf 12819095707) (lf 1035951066443415638) (lf 12819095707) (lf 12819095707)) (node (lf 565261) (lf 7969903243938975268876) (lf 565261) (lf 565261)) (lf 3195157) (lf 125358553333800)) (node (node (lf 103915460010125) (lf 1103500665089097736) (lf 103915460010125) (lf 103915460010125)) (node (lf 12691900403601495457864) (lf 7305793443383040573466) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3375445) (lf 1117015864433901664)))) (node (node (node (node (lf 1138821) (lf 1008911876090232884) (lf 1138821) (lf 1138821)) (node (lf 104465350082726) (lf 1130494776001740822) (lf 104465350082726) (lf 104465350082726)) (node (lf 121510733373595) (lf 7453250308979743342630) (lf 121510733373595) (lf 121510733373595)) (lf 3309935)) (node (node (lf 94568470126730) (lf 9372062982216054931510) (lf 94568470126730) (lf 94568470126730)) (node (lf 12953559227) (lf 134703329247300) (lf 12953559227) (lf 12953559227)) (node (lf 1108012517094375590) (lf 118759604731992) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 1008922874092453972)) (node (node (lf 1269787) (lf 8486484168583169130568) (lf 1269787) (lf 1269787)) (node (lf 1026937276696404162) (lf 828753600028393480) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 2056379) (lf 1026940572277620764)) (node (node (lf 11208532131) (lf 1117018066544164954) (lf 11208532131) (lf 11208532131)) (node (lf 5839167571) (lf 909828289731313684) (lf 5839167571) (lf 5839167571)) (lf 3195179) (lf 119858310889524))) (node (node (node (lf 2483101701) (lf 139646433148980) (lf 2483101701) (lf 2483101701)) (node (lf 837769598262853778) (lf 1130507970409906202) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 69825498701915) (lf 7969876236634862157862) (lf 69825498701915) (lf 69825498701915)) (lf 3416479)) (node (node (lf 3288473609) (lf 1026940574290886714) (lf 3288473609) (lf 3288473609)) (node (lf 96114251522628260181950494) (lf 1103503967650562116) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 679987) (lf 8191327257303536304202) (lf 679987) (lf 679987)) (lf 139653278580747)) (node (node (lf 1286173) (lf 1035944469373567060) (lf 1286173) (lf 1286173)) (node (lf 1035941177349128326) (lf 972878683709308936) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 140204511576254) (lf 126455380754472)) (node (node (lf 125355399856260) (lf 15436906598) (lf 125355399856260) (lf 125355399856260)) (node (lf 119311307530437) (lf 7453232285785140805654) (lf 119311307530437) (lf 119311307530437)) (lf 3359035) (lf 1008911881190768704))) (node (node (node (lf 1105927) (lf 8043618185729653817398) (lf 1105927) (lf 1105927)) (node (lf 105015777091735) (lf 137999849750566) (lf 105015777091735) (lf 105015777091735)) (node (lf 1008928926708908190) (lf 104465953177648) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 1138728)) (node (node (lf 46732801122309) (lf 9150485886046581620800) (lf 46732801122309) (lf 46732801122309)) (node (lf 9371810785588751483038) (lf 7969624018563054534664) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 1728691) (lf 125355869569052)) (node (node (lf 1302559) (lf 126458065109076) (lf 1302559) (lf 1302559)) (node (lf 1646729) (lf 7453178237092054122508) (lf 1646729) (lf 1646729)) (lf 3293449) (lf 12482723880)) (node (node (lf 10994520702000933650442) (lf 1130496974085505032) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 53332287348821) (lf 8191246163922941165590) (lf 53332287348821) (lf 53332287348821)) (lf 3211591) (lf 1117009267364134996))) (node (node (node (lf 109960357789828) (lf 1116992771199778870) (lf 109960357789828) (lf 109960357789828)) (node (lf 136352328261814) (lf 1130514568553513002) (lf 136352328261814) (lf 136352328261814)) (node (lf 1859683) (lf 891817192172601406) (lf 1859683) (lf 1859683)) (lf 12483387450)) (node (node (lf 1237141) (lf 9150593972437638709312) (lf 1237141) (lf 1237141)) (node (lf 5570650179) (lf 828744803935240200) (lf 5570650179) (lf 5570650179)) (lf 17114800375) (lf 8486403079600620503068)) (node (node (lf 1302685) (lf 126459138850902) (lf 1302685) (lf 1302685)) (node (lf 6375989323) (lf 7969669061156398088212) (lf 6375989323) (lf 6375989323)) (lf 3227927) (lf 123151745466408)) (node (node (lf 846771849111306380) (lf 137997836992520) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15101272277) (lf 7305658340891777351716) (lf 15101272277) (lf 15101272277)) (lf 3539285) (lf 136354744074360)))) (node (node (node (node (lf 1204359) (lf 981894675969933364) (lf 1204359) (lf 1204359)) (node (lf 1369129474381430800) (lf 138001058545686) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 9224371956933029609626) (lf 972868784883105830) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3424627)) (node (node (lf 1302667) (lf 900822185827434554) (lf 1302667) (lf 1302667)) (node (lf 12953559197) (lf 134704671424600) (lf 12953559197) (lf 12953559197)) (node (lf 2040039) (lf 7969885257028256448574) (lf 2040039) (lf 2040039)) (lf 126452897726550)) (node (node (lf 85232590831888008332066826) (lf 123158724870216) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1026937276495052932) (lf 8191102041038283653128) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2007229) (lf 9150593952646429409308)) (node (node (lf 11476983971) (lf 136354072559706) (lf 11476983971) (lf 11476983971)) (node (lf 14295916739) (lf 8191237155624174780436) (lf 14295916739) (lf 14295916739)) (lf 3178801) (lf 981884785868357686))) (node (node (node (lf 4630683653) (lf 1144034160575987764) (lf 4630683653) (lf 4630683653)) (node (lf 169328347742228) (lf 1130525562596212762) (lf 169328347742228) (lf 169328347742228)) (node (lf 69825364451415) (lf 8191264187117543702566) (lf 69825364451415) (lf 69825364451415)) (lf 3441023)) (node (node (lf 1812127763) (lf 1026943872825819194) (lf 1812127763) (lf 1812127763)) (node (lf 140200686117039) (lf 1103500669249847366) (lf 140200686117039) (lf 140200686117039)) (lf 2007267) (lf 17046757502)) (node (node (lf 10537361557) (lf 8265123246295321624660) (lf 10537361557) (lf 10537361557)) (node (lf 48933166964745) (lf 7305766411889671651336) (lf 48933166964745) (lf 48933166964745)) (lf 3252619) (lf 426024)) (node (node (lf 88859811084653856798556166) (lf 136354877866086) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 9003002018649834406036) (lf 972859988790083606) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3211583) (lf 954873083708735560))) (node (node (node (lf 581639) (lf 8043645207327418089526) (lf 581639) (lf 581639)) (node (lf 135802505322663) (lf 1103489671985922086) (lf 135802505322663) (lf 135802505322663)) (node (lf 1144036915530023070) (lf 118759604551728) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 102258474123275)) (node (node (lf 14295408787) (lf 9150539929242110165056) (lf 14295408787) (lf 14295408787)) (node (lf 175926223028272) (lf 666607514862911496) (lf 175926223028272) (lf 175926223028272)) (lf 2007253) (lf 125354794975260)) (node (node (lf 4228112407) (lf 9372062998708729348180) (lf 4228112407) (lf 4228112407)) (node (lf 981897982089117834) (lf 7453250294686092181516) (lf 981897982089117834) (lf 981897982089117834)) (lf 3293453) (lf 12885426216)) (node (node (lf 96218878664867) (lf 138001058430984) (lf 96218878664867) (lf 96218878664867)) (node (lf 66526963769431) (lf 909811792090628122) (lf 66526963769431) (lf 66526963769431)) (lf 3342663) (lf 1409110))) (node (node (node (lf 352267) (lf 119858981978166) (lf 352267) (lf 352267)) (node (lf 1414164371814629418) (lf 16443179056) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15369789603) (lf 104465953570878) (lf 15369789603) (lf 15369789603)) (lf 105562176667712)) (node (node (lf 14563860617) (lf 9371981922920320254016) (lf 14563860617) (lf 14563860617)) (node (lf 14161584323) (lf 7453160220494521352200) (lf 14161584323) (lf 14161584323)) (lf 17114783927) (lf 8043735265026314502172)) (node (node (lf 1843359) (lf 15435874390) (lf 1843359) (lf 1843359)) (node (lf 7449862223) (lf 747678905225494548) (lf 7449862223) (lf 7449862223)) (lf 3162395) (lf 125358956036136)) (node (node (lf 3288719399) (lf 134702523580428) (lf 3288719399) (lf 3288719399)) (node (lf 16711950553) (lf 101166076002340) (lf 16711950553) (lf 16711950553)) (lf 3277145) (lf 17047060606)))) (node (node (node (node (lf 1335435) (lf 14227767348) (lf 1335435) (lf 1335435)) (node (lf 3959857203) (lf 1130522263792844822) (lf 3959857203) (lf 3959857203)) (node (lf 14832853205) (lf 909828290939273254) (lf 14832853205) (lf 14832853205)) (lf 3408249)) (node (node (lf 1433735) (lf 9371846811632964010042) (lf 1433735) (lf 1433735)) (node (lf 35738356244535) (lf 1130512370872401982) (lf 35738356244535) (lf 35738356244535)) (node (lf 2040009) (lf 7969885260326791331908) (lf 2040009) (lf 2040009)) (lf 139647037456470)) (node (node (lf 120409073885339) (lf 1117018065336205384) (lf 120409073885339) (lf 120409073885339)) (node (lf 56630687883331) (lf 891787497708060680) (lf 56630687883331) (lf 56630687883331)) (lf 69826438225983) (lf 1144039660147687452)) (node (node (lf 15235113123) (lf 15302656096) (lf 15235113123) (lf 15235113123)) (node (lf 981901281160872082) (lf 7969903248337021779988) (lf 981901281160872082) (lf 981901281160872082)) (lf 3375413) (lf 102266124812346))) (node (node (node (lf 13221568645) (lf 126459138850868) (lf 13221568645) (lf 13221568645)) (node (lf 65425170161687) (lf 137999715532836) (lf 65425170161687) (lf 65425170161687)) (node (lf 105785658228184424395685918) (lf 909828291207708714) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 837755296490422283)) (node (node (lf 14161191059) (lf 1144039662160953402) (lf 14161191059) (lf 14161191059)) (node (lf 140200551866551) (lf 1130525565817438282) (lf 140200551866551) (lf 140200551866551)) (lf 2023651) (lf 954848888546983964)) (node (node (lf 86322065875085) (lf 1026943874570649684) (lf 86322065875085) (lf 86322065875085)) (node (lf 110514274869385) (lf 7305793433487435923464) (lf 110514274869385) (lf 110514274869385)) (lf 3318163) (lf 954863182198259752)) (node (node (lf 1035927981061849222) (lf 1130480481410842632) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 52232775721031) (lf 999900282413105174) (lf 52232775721031) (lf 52232775721031)) (lf 3350935) (lf 13423181896))) (node (node (node (lf 1630343) (lf 8043681236124437119030) (lf 1630343) (lf 1630343)) (node (lf 9076653869361651925142) (lf 1103500667102363686) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 23623114846) (lf 909834881834975280) (lf 23623114846) (lf 23623114846)) (lf 837769590141796363)) (node (node (lf 117108525670533) (lf 12885606464) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953575613) (lf 7305577260705321746440) (lf 12953575613) (lf 12953575613)) (lf 8121147479) (lf 8486322014807327686684)) (node (node (lf 1302679) (lf 14630469718) (lf 1302679) (lf 1302679)) (node (lf 981897982089117834) (lf 972878683977744396) (lf 981897982089117834) (lf 981897982089117834)) (lf 3260687) (lf 1035937872303685672)) (node (node (lf 837765199746654346) (lf 1103490769484300296) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 66526426865737) (lf 999900282681540634) (lf 66526426865737) (lf 66526426865737)) (lf 3162443) (lf 1117012565899018330))) (node (node (node (lf 1400971) (lf 1035953270835429430) (lf 1400971) (lf 1400971)) (node (lf 105015911276715) (lf 138001997414448) (lf 105015911276715) (lf 105015911276715)) (node (lf 15369543845) (lf 999906881764573252) (lf 15369543845) (lf 15369543845)) (lf 981894678989979720)) (node (node (lf 1777813) (lf 954873077937373256) (lf 1777813) (lf 1777813)) (node (lf 15235342531) (lf 7305604282303086018568) (lf 15235342531) (lf 15235342531)) (lf 25233924214) (lf 981870486714236956)) (node (node (lf 15101075613) (lf 17046683734) (lf 15101075613) (lf 15101075613)) (node (lf 13893198023) (lf 7453232284685629177876) (lf 13893198023) (lf 13893198023)) (lf 3293467) (lf 1035951066443415592)) (node (node (lf 4228243499) (lf 137998105427980) (lf 4228243499) (lf 4228243499)) (node (lf 52232909840411) (lf 855785095276511268) (lf 52232909840411) (lf 52232909840411)) (lf 3318163) (lf 1116992771199516724))))))
set_option maxRecDepth 524288 in
private def p20769 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x369e05780ad137d272e0e281c91395367630d854a9aff01540e48d9c941f355424a8d7f1b5614342858a0f1b5e369a6bfc50f00e201d403b8a25149a059c6bf4da7892a283c6d38053059a36cc0fd850f0a1602542ae85370ade0b84165823901c936d611c82cb05aa08626d9c50d06e20dd46d8ca5d19fa29626d7c159199e298a6d6c053012a16740744dab815e36a608289cc9b4f02c405b8da69a2b08c468a82789b4f35845124da58a1a368e040835a9b4308c4693cd2709fd023603d808c8b33163c2cc82149b3f0f044af4d9d805a01926b1c50f0a16132425e81611ac609841694d9b94ba122455a4d998c5a154a6a5cd4b0429365e03b80550316362c0e885871b2b18b42c74d9380aa362a6c8c3831b0936261bc8d889b1f0dc41ba8ab49b1b06140f14d8b831606da6c4c07b1b0f14341ad4d858a1a142c22b4d7f9a6e082c01081e29a9f14341b88375150633f453f4ce580fa353a4fcccfd1571125624a8d6d03be33944fc8a689af714342858377199e29ca29dc0b70a7527e66bd82cd092a33946b6820d0a1e142c0b082cf05a609546bf89f89b07019400080e49b0300f46714d7f942e01746bf815100a602b416a820100ee194c054836b042d35fe516817b1ad1166631685989af7339453c4d7181020de40544ce5841a358a24ac20d00ba35c40c78d7b02c2125229dc53b01292a7630d856e8b3b15bc30d855c8a7714ec2af4495841a35c40c7804300f62a7402e82cd0a1e142c16782d301520b5412a8d791afa06f46bf8a2d14f207ec1b5818f00ba123424a8a1700a6167405782168b3b14344f0837906fa33944f6853f878e257a10bc0950ac2085c29f859c9aff285c0a88a2c892b12540374d7d80ea01dc5134d71841a01ec54e805d059a144c287850b03d2058416782d305aa093412a80a91af235c45348a1714f228b4100815100ea0dac03d80531a9a02bc6be89d69aeb18ac2b54d718a16083428782d3049a35d401c8d709afb00e40464d4980ca02546a485469af709340dd4d758a26083403d8a9d03d2143c28582cf02f602226b8ca411ab329e40e589d6953b143c0cb81e29497120c192453b8a7615c407242cd859a292c28981e90416358c54e42cd82c20b3269cc07b0115282e286850b1a9a351c0d842cd951635d44f78d59141607241668a64941735c46bc8a391ab208e46ba89ef00a2292c54581e514ea07d450585330ad616146a88a6504aa288c69c8d7782a20392505cd591ae2292c5458d7513de02bc02881e514ea07d4287850b099212f42a3859700ca35dc109802d05aa282c16780fd041a09826bcc1391ad13566287850b1ab20b2a6bbc05101de01940168a0a9aeb041454e4495892a06ba6b9c62b0b0935c66b68a4a9adf18b42bc4d6d8a26143c0f681f100fe082c6b5c19103c5173631585cc9ad3143c2868d6780fa04a26b2c5330a8e01926b1c50f0a16058417082ce9ac3059c69b4d5f81ca01946aec56b0c56151a664c62d0acd292e54e8a8b02c21cc4664850f0a1606ac52581c514ca357412682d29abb1cc4664820d14ca2a2c0e281ab1495077e287807f03bd34e605880b71a71356e08289ee9ab30b8454e4d578b16025429f85609a9f143c2868d4e83bf082c0ef41b1999e2b220d5c1ab002606c26aac50f0a16093c6a9c2e1059535460c581b49a9f03040964d4d8426352e04a85971a9318ac2ac4d478a1a0dcc1b78d45957633f45604d43949635060c781ba9a7f0174106818f0379331e66384fc9993332424d87f49a7b017c179832a9a77005401281a899a300fc6684d39947234de287850d1a6b01f40964cc9853a3322699c38308ad33262858cc90fed34c61ec87d89993136c66442cd849a2a72165c2cd01460b2a2d6c0a5059d150e2a185ac8a8b09e42d785450c3a13fa68acd150b5d34be0cc819b09a134b61fa84d304da1422695c4dd09f934a626d85249a4f187c2d0c62f0b4115062a0862109f9349631085410b8a0b62691c4e9063a0f22690c4f309a609a428445c18a8a170268fc45d071e18142f583a89a3b139c2924d1b8b8216a631985a89a33116c2f4862f0c05168e2d182db0a82171268bc6311a2b18cc2cf46178c2e12c22f5c6230bd5344e1e485e70be318cc2f84d11852e146a687c20903b9343627e8d0b88b6342631086230c09341e27382a3048534161e88d03871e0e9a680c01100460c4267fc2b3050d33f6040837f05f60d7a67dc2150b0a18ac2cb428b8a1e0a441454cf98a1e0a2a67bc50b19eb0a5428d4cf380be0c9a678c60d0ae1065604d80a1004d064e0c9819509a133be02f837f064d33b604089ed07020d7a675c4ef089933a61be8ce782c6113a22fc42f08bd33961fe850b199e335a671c059069e01ba670c4d309de142266fc0a303053376285850f1189336e235851a99b3119428d4cd793ca0ffc4f64cd58a1e22a21abc08105ea0d5a669c37b08a3017c19e82f30651113622880a50899334602c834b00dd333e0b18ccd88d20df42294ccb80b20dec1a2832886af0de41ab4cc989fe148c663c61d198b18cc3184cc387c2140a280c4e10a0133061cb8399004d32fe28084ab046132f6111829f04ed32ee0cb8209038532e62168393080132de1ea8cb2919323241eb83d91195232646483e111b932d647088ef07aa233a659c31d0675) (ReplayFast.packedGroup 6 0x1dc139823d022a193c54e857a945b355444a4a178bfe1652507c50f147e299c502c07f1ad5280e51c827314e9175e2df85d69403010c0f289c9832206a23a3ca6704e629ea35dc07f0b5d1ade02880ab010a019c6ce85548c9f02dc07245c184e6073a126c393085a100a096c42d134504a603b81ce80c312d411f806119ca01f428984c9097a05746bc8d6d0b81018625a8061025a01f4327823f0a1a143c0ae8129148205ec1268db7148509361268a3f039228ea096c4b5047e04b40d48ce5099212f4010818f1ac20992096c07d0a1a143c008815d0259170613285af03d9018625a850b034201840ae8d790d6e1fda030c4b5034205746bc86b70a1e0184327823f1ab21e443d385c104ce1ed235bc51303e1170615085c08b5f143c2d745c1843e02c413c81cb0b8116c631785b08b2718342c944b5896a280c07e8a2c864f017c1bd82f3064d19a62ca85ff0aad15ae1a1832c896b08fc11c864f019228b413380f3020a042450689c9146a014c01684b5145e36d40ab8dab0ad618ac2a38a29015e019c19b8339146628c42468cd2896b093425a46678c4217122d7c1970412078a25aca25039228a2249ca210a3e288a11fc669047e124c2d786670a2612d45018ce502ba34dc6bc8a01004208f450281bb04121ada25ac50b0b5e124c15386bb1aaa36cc286850f0e8e12d235bc1ed1b1912d62d78493054e08fc6aa8db3145a144425a850b098e05ec392810910960edc06689548cd3124c6aa8db30a1a142c287888d10ee19a40bd8175030204a443e842f199e28da11fc50d0a1e08fc03e8cec847f124c6aa8db301de28340648a2d04da08fa333c50b0d6e0a9c333423f8b5e142c11f888d0ffa222c10f8631046508fe2d784930a16088c153823f109626f439bcd27046516be39b84931aaa36cc286850b0b5e28dc0c0844c8b5f143428788b10b5e337239bc50f0cde143439b815d02511cde2498d5502f636ca318c5a70b9618a466b449389261cdc517850d0a1e19bc50b8a0f0252144425a84c70c622a941db88a11b5e05f445c4daf8a1e0f3c45446318a1a143c54688b119ba142c31888b9085e1134553463187ee18c41374a0f8a1a143c4588a0f19b9285e286850f1162337405d8d37141f05a42d78aa68e6f143c327850b0596285c0b382d3041a1cdc5078a5314f2071452047378a16143c24982cb0c63143428788b119ba09b44618cd70c3a18cc3188d290b5f10dc45444939b5e1cdc24985af05c2216a2d7c4930ffa124c10f82790b5e16d431985cb0c3a18ec6de8dbb111536f62858cd7111936ee285888d096a12f428483f710da354c43e4daf951a124c3fe87370926216c285888d043e09e42d786330c3a335c136888a99af136c27f4a0f945a05846b08d79004200446b681a893bb283c52745f98c6a151631785f88927151427382230c9e277413c85b30b6a188c2e585ab0c76090c0d984931b761492249cd1d19ae124c2868993086e25da66bc50d131a10dc4b849dd89ce13fc30f862f0b62335a2a2c2230a1627744de84e10a89277611187370a1623ec327850f04f216bc319859f04da2a34516816705a608344258a5314f2071411847378a161cdc11182790b5e16d431985cb0c3a18ec4ee8dbd1b5e126c4da4daf844609e42d986230b5616bc319859f0c9e36bc68381c5036608c424b88449b7b142c4de8d1d1b77142c4de850d132e287e21b897c93bb138427f47378a16223428688770e6e222c16d85c90b9618ec694843710d91cde24d88808c9f143c3a7864f0eae142c3c682a105b627742e1464f8e6e193c5178a1785c228b2327c50d0c9e143c3a3c15d02f604a239bc73701c6143c3a7850b0f1a132425e829d054e1d1c133825e8c43188c31047378e6e285c079850f0e9e087c6dd8a1704660324327850d141a0574094850f0e9e142c3c68511096a131c084817b02fa287c1db87570f021dac15083dd143206b43c54dbb942e142c3c6850f0e9e087c2cf86330b5e09e4150875719ae099c3a34a17942e339451645e98c5e17a24eec62f0b6227726dcc21f0465277628789dd0e9d36c60f18a6a9aab0b542878db11aaa33726d9c50f1b6536de285850f0f4e1fdc15087b49b6736c444a4d8d8a16143c6d987a6944f01542878d51036a36345134db5944a28bc26484bd0a1e2834132823d1b62214a6d9c7f7054e1e6a6d8c50b1b620a7c15388fa9b63142c44682a110b536be66b85c185b217042d74d558546214a6a9c4e50862149268ac21f046133b60ae80bb025933960b28ce499af088c153827893bb09e410f87368ae318cc3188d288acf159c316854881271cc424a809314a607140e48a411b02275a21dccd71391044e089843b146d077e1b9836f1b61024e0498a0e835b142c287826d04d60b2a049c105012502c610f8d14812715c4049814f03ee01540ef850d0a16143c3ee87310f4e1fdc0e489cb022610ec4e789c9031634dc0e880210022008c05880bb0b2206b467689c30c3611fc4f2853513ba0bac01b800a8ae307dc02a81df1aaa354c39881c9020a03f44e389cf138601dc0c580b301ca15c4306859303a136ae07280b70166280a6a9c50b0a1e08e46a9458d8c56163229bc50d14de33f4536453380aa07ec04a855d0a6e16242ac85330b2e143c2858db51aa106e60c584890371)) (q (ReplayFast.packedGroup 6 0x175454f41df814a077c155814f02c605840af86bb013a14342858a6b14da28445398a750a3e258c1e08a710682073e246832c829f053c05580a5055636940b1816102be077c35d850b0a1e124c0e7885504e614dc4f88abf0a3e27cc55e83c1115927ce15580a51b4a27c42ea8ab493e30aac0b181df0d76073c0b0849304e6057c26484bd0a1e0ffc55c89f1158a33540ba8177112a22e46aa83d704be09ac46149f1814a17561a0853f88da0e2a155c16302c2057c0ef86bb0a1a143c15585d50a7e224613988b08a7f1434553853f14311756286850b14d628445398a75078e147c4b142ab82c6057c0b0814f015602bc0ef86bb0baa21544488273055607fc1ff8a88855727c41558d8913f90aae285850f055527c66c489fe83ff2b0455f851f03fd224655389fb07fe224242ac54f1b1227c22eaca7313e60ffc6c48a6e8013002455045638ac602522e8c27303a5153e51083ff143514de56483ff0a1a3512249c50d153e2a9c67e83ff1541073e29b83ff14e5001600281ce855335f4286850b0a1e0aa445a8119016e124a154ca0304e62844539851f078e11020ffc50d0a16143c45a88ad07fe0f1c50d414f83be0aa40a7849514f5053e154814f1a9e2a2a0a7c1df0d760aa453381ff02ba28a41398d7d029e014450742ab878e147c45642a982ba077c35d8d7d029e014424a884d0baa17440ef86bb092a21342a782a906e2289a154c16303be125435d884d0ba2153c0ae8d7d029e014404a85590abe18ac30685970b760aac28f885514e609cc15482391486283452442ab82ba077c35d8d7d092a21340a78051012a157c30685bb0ba20ab411c82ab0ab218ac2a38a13147a288e01781cb00c9284e13980608a9f05740ef86bb1afa053c0288a0302c62b246a380950ab2157c315860d0b2e16ec154854f141b072c10945d183be1aec24a884d02ba35f40a780a5012e01442868a0d142628e4501815f02c6288c56480b71a8e02542ad855d0c5a186c2bc85d102320ffc5608cfd06be2aec17382f5078e0c8c19a8ab2942701440ae81df092a1aec4268a131419289e2868377144d284e6be814f0a1a142c25a8d550472284c6bd815f02c6284453980b71b5a147c1e3899907fe14da509c14f0a1a09cc66e851f1426074c2c7862d0ab60254513c37502c6162a509c371141f02542ad862d0b1e074a506c6bb1afa053c2eac163145e29ac553815f0baa286404a80b70ab618b42c785e1141a0ffc004c35500120742506c14f0baa02542ae861b0ba214345508a4b19fa08e454f83c71b59282e6c78abb06da2b024fcc559012922466c48aa0909b33b40fc8a6a83bf057c0ef473b9aca15622eac50d06de0dcc5508cfd153d16e62dc8205040e29522dcca6504062aa22c5c9f9157d0bbe2a382ee864b14342858a6b14de147c1ff899485e3142c287851f04e6231216bcd57036d077e0ef8a2303be058c510815d141a028c286850b1a6e286c1ff89990a3e358c50c41df899212f407181df05ae0bc414e823d04ca1754426873b02c62a2405b823d0406028c028832504e6162c0da8187141d162e0a7850d0b1616242ff861b0ae616e407482ad086210dc42b817910e51cee0ef82d705e208f407184c9097a0a7413285d5109a0144057889102c62b2403a82030a1e282c53982730e75282e0a780a50146025c286850f03c600941af8d4d06e22afa448c051040608f42ea80af109a01d40a78a0b0a3e0ddc51a484f94660252426c20302ba053c051809710aa289c2c4861b0b720ab428f8a388bab05740e48a29038e072411e81631122028c1928273141d0c96286850f109a213a178c1df1ac20bc40e48a7a85e305746b08a2f03be038c0518163147e0b5c6af815d145e01d40a78051142602bc0fb8aa906ee353216bc0e302ba028c51b816305ae358c51742d7946e077c07180a305ae07246b18a7a85af028c0718a37147e077c6b08d5f05ae07dc50942ef86520cc403442d79abe090411d8d41016e014417781b70b1617fc2ea82f115420dbc1ff82d685e3029404b850d19fa0d7c54f82e7078e0dcc19242ef814a02742418aa9091215ac54f42d780ea053c02885610a7a15fc04a8117015e04bc6a182d70016170c17782f10c2b18bc30a84b09abf35040a780511ad6357c0da4d6b83ee29ea6b0c0e30146358a6afc58b0bfe15cc3274a3f9ac62a9a51bc0e3099212f414e82651aa92896150873a91230724544485582c628da426c50b0a1e215421b884c83bf038c0ae80a50146025c28684c9097a142c2878a251ac6058c1328a5514c6077c10b83ff14ba33f41af8a59004a0f1c0f18a4d04e6213415188ac842f1434285850f147e0a7c15188b483bf058c53181df0146038c6b18a5502ba289403a814f00a2293c05781f9042d215e286850b0a1e215c47482a71121356613982a88b3736742cd4d43812e00a4015808b13f5350605180970a1e06140c58db09a6f029404b8d8699db07fc0fa8a7a83bf14340ef4a3d8d76290c51e4a4b814a028c04e80970a1a2a8467e835f153e009417383c71496070a521c0a3013a35022a7c239014602746a1400380a2153c2ff858b036a00140018d5e8a9f01442a785731b0529061bb8d46947f1434285850f10f20a844274a35812a0ab4519c55f0c1a16ea509ca7b047a284a518c0b702a2) (q (ReplayFast.packedGroup 6 0xaac154432593ca041454a42f18a1a142c66783ff05df041454d42cd8a26041417242ab84e6144c28781ed0f4d0aa653983ff04ea000408289ce84eb144c26484bd04ba0b9400241b1800206c210bc055146106b6000850d0a1627344e389ef087627b411e81ac80c30184539420586fa02a20d8c9d9020a2a320d6c51f10f1044e000850d098a12f428789cd13b227bc13988b108763644247820513c1018653a84c5097a29b42478113064900060008060822729d42448a4c801317342a340018a1a044c00080af0012114c53f81ad0ef1002600080af022600242e08855151106b603183431221053e07982648013044c00080af0a1a142c24985c114f62a2c533807b151216bc28f874714fe1dec00081130a1a142c03183431229001610b8856800300040a78a41000a0dd41b886710a1a162a002c50d0a1606c2000c1130002001424a82f10a1a1de2002c001022601d4028850d035a09d435d884d012a156c316858f0bc20aa400282ab153e33f40044005835a01d4028800104ea1aec42680950ab618b42f081130a1a00142e8835b1541001615481ad00ea014400082750d76213404a855b0c5a163c2bc811300090aa613a86bb022629a4154874f14da073e02e8343039d0aa613a86bb14d606b403a80510002213404a855f0c1a17f42ad862d0af2044c087850d0a16333c07982a885571434287889084eb06b403a80510b7200041558275035a01d402885b9012a15842ff860f059a299452c856b00be0dec1778a62859b06b403a80510b7202542ac862b0b2e0004089850d0a1607243bd850d0a1e22c4150821884eb06b403a80510b7202542ae861b0b12000413a844104e6295416681c90912362a220c1130a1a143c45842758b7206b4000807500a209d4155c48d14a909d608984bd098a0c6c24781ad00ea01442dc80950abe18342fe80010a1a142c13a8a65149a0aac2c2844114c50aae053853684eb06b403a80510b72123400041ad8b8219d2000c113029e1434285850f00021254527845314fe0dec1558a67116226643bc8275038e29e40d68833132e18c411842ab84160aaa229c495149e2a2c28684c5097a0c6c2ea400180ea014453d81531516081c04a85610bfe183c0008a7f06f6017c53d8a8b040e161454482ef8a3e12941a184830659000653d815300ea01445458207012a156c31685e10226053c286850b0a661aec533800110aa0cdc1778453150d14ce299874685e307241784747863612f4262848f0a1a142c53d8a4f15162a2428f84891329000603a805119da02542ad862d0af215643158547039a044c3a38000811704bc045485594f622d454546719b2219c23a7c37d10aa264c4ee88b50e9d27761bd8a9e916b1434285850f04e6147c45a499386f62aea42ac37b14d91d3e286850f112229ca177c11300ea0bbc2e88abe8e7726644c3843112bd00161398005023119d60a98155154d19c6286836b1b46282a2eac48f0912264a220c51f088226541df831d14c20d3448a45d185da0d52000c0010231110628f84408b3b02542ce80e684ab0954169435f81020d7a2e0c50d0a16333a0ffc15300ea07fa2c2c14f1b09044e29981128ad7053c286850b1a66296229bc07f0ab218ac2a380510a1e078c0c88a23147514ce0a7850d0a163332229c37d08ce114a109c1f90406293a0ffc0b7047a36b2089c2ef03fe044c0578a88840b1224460411383fe2b2455f83710a6e2a9c089849514c5044e0ff8ac9040a29cc03a810f0a16143c54481c90f1a14cc089874e840b053c028850b0a1e01fc2d7820b14c6078c16982cf040a06140c8823905aa29240e381b50b0a18ac2cb8213151114de0ff8ac906e201d40288153040e02542ad862d0b1e14dc35d85d114e514de0ff8a6315920dc403a815300a22a240e482071a950d6e040837906b50bc64ee8a5283ff07fc177c3791b490b361668aa883ff0ffc520815500ea2b040ff82ef14de0bc4550820d10aa1702178c3ff05de0bc453742ef948201d40aa81ff03e601441ff8a83015e02642d78ac104162a8428f80a7013e0b5c241856b1b350b5e04a85610bfe183c25241ff87fe2b04520815500ea053c028850b0a1e0b5c537820103fe175455082d30472215404a855b0aba18b430d858f0ade162429b82ee8bab29bc285850f04e6147c33a8671015107fe1ff8ac105ae29bc1008a4102aa01d402881ff10aa02520ffc3ff15820b5c537820102aa053c028850b0a1e157430d856f0b1207fc55082d304721cec29b8a5c83ff0dec55a827303fe03cc54a42d787fe2b04520815500ea21542ea82d690ab02bc54145c194ba2a0c0e4853285df08040a7850b0a1e29741778aa105a608e439d42ef94ba062c10080750b810b5e028850f00fe16bc0f18a5d003200940c28191040a291404a81c7005e156416b862b09060bbc6cd473b80a235440e48a8285e30bc456045d581360ffc5608a4102aa01d4028850f0b5e078c52e8191040a291404a81c7005e1cea2a7cd9d0b2114de12a864f0a9d124e05780ab13e9077e0ef8094891b07246a542ab8a1e01fc0f1801900fe02a2000c00100cd077e2ae8d9d00d1053e030850d0a1e05840b1814f03be0aac4488aa68557053c286850f1162077c0a7816102be14341398a190556367c55242ab82c2029415581df04e6) (ReplayFast.packedGroup 6 0x2d540568583162600ac60f80f301fa04245d78b7f186a054405b8131010a15dc2aa8553153a034c1e880e685f314e416d42f785f20bdc268459780ca3574246458994ba296c2c18b130b12072c5f885958b16164e0a2858f828e146a2c5c0431a71162660f8583162602bc00185870b1215ec5bf458997e2010c14e80f3175e16240978d388b1300b405a815100ca151c2a48d751992039407380d1043a13b411882430b52167a2c3c0af03ea06242c2c59903a1160e0828c1e8b030e6c20c457f81f603f4154457d81fa2e0a2bdc0410af3050c69c42638b0e36540e8425b84b6130c13141ff82b607fa0dcc0790ba1015e02b81b88aef01cc35b4573919232d22b7c1fd1b2d15ae2878cfe80d30144034406580a20192035c05100d5019e028806680db014403641b580aa06d20e8c07703a1045e03a8116823301d408c408580e60212191c057064506de02a81b681d3014c07440e780a6039a072c05301c90d5603c83548ad3188c30b45618c4617ca2afc6230bb5157631185aa8ab718bc2f245598c5e1602252c61b0949154e30d85688a9718ac4fc44938c56124a29ec62b0bbd14e62e585c88a6f172c2da45358b96169a299c6090c0d14c630485ec8a5f1844305452d8c221772284c6330a1114ae2df86008a5317fc2c145138c1a17da258c6190961142630984b0801714f400544b58a72002a252c5350015124e298800a891b02dc0298d76839f0dec0e7448180fe343a0ddc05d03750d66040835886bb02041ae41c380ba070a0dfc05d037d06f602e81bc838301740e041e380fe078a0eec07f03b9078603f81e088a7142c29744418a1614aa143c50f050d10ee28585288873142c29643b789ae0eda20ac50d0829105e28684168833143420c44138a1a104a194c05f065103b602d80ec811301ec044408f80f6023a20dc4d509010ef626b83bc8773135c1dc43b589ae0ed21ddc4d7077501be02c806e86e3134c284428d8a1e0a32144c50f05110a162878284824f01f4093412580fa0492095c07d02550dbe286841a8657017c195432d80be0cb2178c2fb19dd0bbe02e8cba859b00044f742af800227a2156c00113c909ce00089e0847f00044e942118002273a101c0011399022e00089d88007000c04580f318e107562c8861b0a96074a08acae102622b32045c003011603cc62a408b8006022c0798c3e811701dc0fc808b000604540c580f301de080c30d859103aa09cc5ee42038a962cb45c781d3815e35fa0a9c29503d1045600180f3183d022e07880038006022c0828c708117022c5eb8c15187a2ed403a82730406062c0a9408b811608fc08a415383aa164430d856f042104560fc8c0f17a62ebc5aa807702a609cc05b81d30b2a17fc2bf8115026203ec5bf408b811608fe11f8105187d08fe11f810517b908fe0c5807703f209cc0ea85910c3615bc1088105177508460a98055047a193a045c08b17a502562348ce88117303c01c807b01162ebc05b805302a609cc03b81150af6186c2b7864f020a08fa001c36f000630546078b1317a62ebc03b827302a602dc108811907fa02bc028807703f20abc2c7862d0ab60ab404a8c3706d611a467342ad815e01440fc82ac855f01dc0e942ad8b22163c30d862d0ade156c1b880e6842309cc03b81f9059907fe0ff8dad01d210e42b982ad055d07fe21b8435109e0aba001c203000608fc11e8ba3176a2bdc5d9807504e6062c0ea85910c36152c05780fd1afe2db2001c20303fe2c045eb8ba3015e07240ab800283ff080c02a807502a60bc4139818b03aa16442c785950c3618b42ff856f0b12156c2db857f1aa2356415782ef03fe193c5da41ff87fa14740a98075040601540e4821103fd0bbe0a9807502320bbc05b8bb485e3054c10182f118790dd6631832f80be0cba0ffcaf7012a07fc1b58b4902c6115a178cbb3163607241784371886a02520ffc203087210dc0ff436f9852316c5f18c45167207dc03a818b039202bc2cc81d0864b058c22a42f1815e000a177c20302a601d40e48b1b15ee09cc05b8119059b074c2c9857c855b17fc2de42ab8a320b92154cc5503922cb211fcc1f047a2eea109c4310fa1044e3158576800b0014089810f099212f4672825f047d044e0028001020a27944ec807902ba35a409b812f1af23394000850d0a16274c4e38da7137e270c0fc805302ae00cc04285530c5a156c04a836f199e27b2030c00113ad001625a8005151a084c002c2a9099212f40028113020a03c412f806082270b34002c0050d760004286850b13de333c08942a9800a000435d89cf020a29a213ac18f035d06c607580c6800b12d400281b08427000408289d8835b016401e806e800b14342858ccf000901862878273145900160028001064900160308001000a0bbc4f64005899212f41ff8275029e0012089c001139e10ec45a89ec80c3000428982e500c204144f240618a260b9400080611b520aac08982d500aa06b40828001087627b428f850d0a161dec50089ca835b0dc4089821302a601d4082800113da369c28f80950abe18342dd82ad047203cc0d64113800204144e940618a260b94030851305ca132425e815f0225018626484bd00c2044e132810503590186154807b041e1434287805b01520184089827305e222c2030c37b00c10aae0008d5a8553)))) (q (q (ReplayFast.packedGroup 6 0x168411849ef80ba016458b8b0d038a2c924f6c3c3174927a602f805d00b22c444f2cbef0396304a4f1c0a1093e0e2a4f0c1c5038e2c8a10ac59b0429277614e826485cf191c33081b3092e1a5a11dc26b0c8e198432c81c9038e08f411d82e693b313bc21d49d78546347416cc2d913a714e431d49cf863a191a4e6c51b084e0c424e5c4210a35271e0e481c717ed270e02f80591656072462949bf801a00640d7499381420e2a464cd1b05b522d60f181dd044a2246148828685d30ba4199832284ab083412a487989ee1102061c0c301d9215e1868047083521562c28502909f05042f64601851e1802426c50f051e146a3e8c4f50875188e25484ab0c451dee27b82b508711de60b0859c8e9f0a8c16d474787de174235dcb0f18360cd460e46b789ea110233ac3f706e119c62158452896312c429883a68cd3113c229464f8c1e194a31cc07b001e01fc00f81af03dd18ce1f583b48c1f0a543074631843a08ca317c07b00fa109c06d814c8c5b187c2d08d148c570e441d44617810201f420f86168c470ea430dc2330c3314d42f74617872a1062309c00f003e06a2308c00f003e06ba307c07b00fe07b22a1c4fd0a8618a2256c42f0805129e10481970379067e25384ad079106760ce819f09a118360c781bc8927023414c8d3880ab01540c384928c170b6c2e185c50b42188465f45718ae21872304c59d015201f467c45f98bf2100a0dac0370369167603f820b0151159e19c83a500ce159c06941d180a616720c4c1f503120742303c165018203b2300c2b1044a0a12242c485079117fe1c783cf075117ae1c785ea8bfb10c46a9845d0bf714cc31c45eb879e354c1d485eb0c6d17de211851a8be7108c1da45ed817604922f2c39507691786286851a8bbf134c18cc2990a350c3e18780150631177602583188bb7131428d45d5808a0bd418845d1883e0e541db45cb872a0eea2e4c11f0299170618583bc848b087415182448b7f10ac69445bd87a616ee2cc83a88b730a7414345ab884216aa2dbc5e9086216d6301845a8b57047c20a4405885e10122ccc5310c4e13f22cbc4db09f9165610582ce8b2311dc23a80268b1b0e5420945898982104a2c3c2910a35161633382da82e705cc0544135819a04d22c1c21f04f516060c881dc8a4f149c143457f80ea01cc099457d849a15042fd457980f602a22b7c011035112d60228d38840b058c10244a58802319419c8c5c88030cd419b8c6081cb055c11e80e486eb02ec0ae8137024903160928d67018a104a190c37d08a90bfe213851a85e70bfc17e84d0855b0f04073429b87221002129c0a7071509060208d3881a30ba419140038006034462a41fd817203b2068c00301a230fa08ac25904a61342068c003022a2f72035c2f3070633ca001c00300d6305461e8bd716b2041459080d101fa2e1a068c1fd031604c4068418d82fa0a6c66d40d1805602ac2c4406d843e09da035c06b000601b45ea8b4f031602b40828b0103921612036c06b000604545ab81051636072405681f700da03cc5d9406d805601942a48cc90a8e35d403a805502a202dc2cb80e70a96090411d8321031a061c2be813101a2034c118838f094901ae5e98583181d000e0018105055a01b460a806b16410c7e1bd8cf285cf08c42d085c305b101ae5eb8c3d150203cc2bd8bb5170e00b403581c70b2a2fea094ccf1096901ae03a8151016e0b840b081fd031601542b7806b0a8e35d46b981290926039c6c980a705ce0c7c24183748adf2a042c98d3902120114634833918bd155e1bd838a80db0414001806d181e2c6c2ab857b170505260a4851a86430dac6b98055036e120c1908c49065e334c1738c470062124a2abcbd5016a02bc03a81f700aa058417080f3176605440e985470226152c6268377189611a404a85790305052e0a58d3883cf0bcc18841d5804a0c4a036c1e7020a01b40e48115160101b60f3810503aa01b4580454f89a6146a154c0e71aea15920f3c58317a506d61d280d2822b160c0ea81b5039207140c5857f03ea04545ae8b8f015a04c40198588822b07d40e88a170aae04540568acd1b022d4208ac105022906d60da81c50552360460241b58392071408282ad13c616545844129831635cc2c681b5025208e413882c883ab07540f380af0b06062c0fa856f01fa2d74015854e8adf079c2b785828af30ff4097811683ab079c2c181d5008615e42b7c06d031607d45c7856f03a501b60c581f501fa0424131818b03ea364c241806d0adf151c2c681d080db02bc0e9806d0ade2e7c19b8cd3173107562c38c0501fa07522b7c0af03a601940188b94894b14242cf41d5815e062c0fa859903a207545ba41e78b5602b40f38acd015a04145ae41e78b56000c2c181e70122062c0fa856f03a2120c2c88a9d165a0584170857b15c202d4079810915ee2d1c07383c107862d245a0846906fa02540c1832f084216020f3c0390af2160c252810503ce16bc0a38a951526146a2d7c0391a7112960c581f503a2164454e856f0906024402a807701e2041c0828b8f1776301464480b5006a039c1e083c3094a322c64182e706fa0cba08acacd022a2b84019808483cf010c0f38145011116ae2c1818b0b0b07d42c245a7810a15546ce80648b330624017854f83a2153c0324589810a19a40e845838b12) (q (ReplayFast.packedGroup 6 0x540d746498966146a00cc019013e078a2b8c57109f9191e218845c8c83064420d463d819a17fa2dec0cd0b7918ce2cc83a68c43105425c850d0b0d16f626f85bc8bd717bc29a8630854b1c8c152897c8b8b161428045a7834e106a2c1c26704b515de15080b08ad7065c10481e284670f6c1ee83cf121508061d484af046506e61b681b880af080402b4529805615da12ac4230c65092e21085288333066412540a182d202820b5c16b04a915561518d1c8a970a3c2b5452b807201ba0a5c041029514a608f8416894b047c20a84cf19f1123603a80770b0512061ca843f81b60eea21ec22504b910d627285208803101c1c9865a86330ad443c4315804200440d7424b849606fa173c18f037d0b8e267826085bb011c07042ad88460eda154c4e909be13944dd42a5819a17aa02fc02b00bd09f620e81ff872a10520e9c4db03fd034e0cb848080bf02ac2d3405993ca07240694033884a0c62000c05f000200cc324827d00b6017402c833717620cd45e589bf1752061c5db81f70392074c152854680b3016c02c805d15f22bac1998af315da0aa42348afb077e26fc57481c50c8d0aa635282e6854b35cc4e781b684e30e441d3423b8c3e00361c8800c83ff331c29040a18822049a02ac1a90835013e26b84d307f5000602f8000801b17a41d34001800227e4234800d00660cd419b805d185e329450d84008003192406489f9030211a422c83310066003419b8335062a0004059827d009e09c4154805502b20dcc1e380e5014218f433b85750a56140c21e843f0c5214e416d82dd05460a9415080af03fd01560198649005a0cdc02e8c3916d232bc635807305da074c2a38055137e3032050c09f013a01740ac8373078e039434d86770aea09ac2958661087e147415182d1047630aa00bc6270a661182006c649001a00cc1e180c900ba016c4fc845908d611a40c0817d0cee190400b869b07be1a2c1db84c1099e028416d829d04ca10e433082a30d3d02862e2862109fe335c26e869f0fa21a5a00bc3c30166032427d86590c8e033434583e5077a17d46ba80e5137e27ba006c0330c920cc4050838b0166027402c8017001a11642348b4b02b20dcc1e380e50aea05f42958641087a0ff40938b03026234e456742a9814200341c584931446146a0d1c529034509f619880a10a7e016432480c900b60432072c159078e039a019c03300bf0cc450640338c92016c019805901920432019c05f01ca00ca138c01b001a0466516835681cb0cc400d800d062611fc154864c80bf00cc32489f908d6017c02c827302320b8c0724119821227fa072c05f00b209cc198809f013a017402d804f0212129405789ff055a2f3461880b303a607dc2a38d750226039464b899319b611a413e8cab17d2055403a848d0a96039c11c8435059209c408c42ad80be0cc4050805d00b60ce45e48c2d0166074c2a38d750716017c02d8bc900ba30b40728c9100b209cc66d846904fa32845f381550559154e1508a108553286402f89e901a7071c5fc403380be01643248b2b1442017c02c89e300b2017c198801b001a00cc1d083a506222cfa019c05900be032451780331596003469c805900be00cc565805900be277c13985928067016402f805b15ea02cc0198aff02a20aa451440338066016402f805b15ea02cc04e8017024e04bc06985650aa635d42aa80e701220212517c3cd0ba21a2a516c5d1062128a6019813101a509f604e8017027609f40924a238036003421183109443288c5104a2786c62d02511c05900be016c57a846908da2d141e08b429443016402f8b2b0d4a278e0848b428d4b0f541ec89e30d49284e09c8d388c930cc43248a0d88da264a4e1c9c316560ce463c49c3866e0ccc594469389be13f2324c05b0d26270c50683370c9203f45b746498c9228341e3869313860cdc51080fd14262e22510c05d01fa2e02506c9c300be017450680fd16f928364e1805f00b6283407e8b6a941b270c02f8a0d01fa2e12506c693039219244e18a0d00be03f45cd49c38d26017c324805d00b6270c6428bbd1842315c50dc3c71427072432349c380be192402e805b066e2ee460e89c3141b0f0432346938c920cc402f8059141a2cac59783bf06662ca402e8059161e017c595801b001a0c4c3498b32941b03f4324833100be016c02c8adf15a22b8c1e3833315ba016402e8ad500be2b7c00d800d06262b9c349c49114190b9e34983e10d3609ac17342e385c6146a506c4890d2d27fe55b83391555192632489f913fe2834509833708d203f46464315862a2ab2509c9f90c9211a45094a19839227a2509c05f01fa321a508c57119ad283632489f908d22832507cd270c610c5600d800d09ae135418a4a0d80b203f459849ff93f2192402c89ff08ce040c5984a03823e089414349ff93f219244ff833500be119c50149ff93f2192423389fe9407040c64349ff86620fbc4ff810318fd27fe00d800d0621192602f8a03173a11a44ff8a0300b2017c56f805d16fa19245c24a038662280c4c9464983921922501c33114060cd419b846917422e5c00d800d07de0c42505c4fd0a121872501c05915ca016c5688ad913fe042457183c308d21a4a4ffc45913f127f60e48bfc93f7168411b49f98662264a4dfc47f137d27d626a851a93e70a8469449f18c3e) (ReplayFast.packedGroup 6 0x13744bd4a7b884a146a53ac8ff104529ce47f883694e30f643eb47c39a621f0a505c3d91055277649283d912fd1ede3db83df07a61ee23dbc7c507b21eda4dfc9bf12060f644984609870e1822071c4e501c5272631b89ce9377274c29143cb853a17f2071c5f1198a0e4c21b83cb0a4a038c4ee45b9886e16e2201c4af080516e630f861d0a8a33142dc84028ae3136c2b8457d87ae15f22b4c21d09ce15a24c9c4e1141525ae27384ed12d917e62728393086e17e429242f985f2354a109c42f0425250e2aa890b9a2e286246dc42f11b5003600687ec8afb137c2be4905814a0e2a480c0a70cd1234e1c08da28b9f33242e747c787b616dc68247ad860e0f6c68c82708b332a3420c400d89361664006465b856629ea2ccc42114e112b61c0835885d70c1c682400d893a00320d4c42b087100363c8800d03521f943fa87dd07ba1e6c27082ea84b3138412c42eb8722087427e861f0b4217a430a823104e211bc48542598b3209c2006c791001a1fd2110c013004a0c42006c00d00ab0afc43c400d80aa0c140d487f719ae1f943ee861f07ba003202ac22500aa06a4149801314ba043c3fb8cd70c3e15143f287dd072212b20d4ca730f99061621787ac81d30c1c48d4055852608944b587c7052608944b5865b092229cc02a841b004a06841ae81a9137606140128239089a0fec195894309b2096412884fd0c3e17a447f8bbd191232346428c7d095e0884029815900f20bac1e383a901d2033c094465b8cb61f1e23b84750d062a0a32dca730526106c0d4829d12821f1c32d87f68c6712bc2558632845725141f08906835327240d4822b0509231e10e84e104851a2e46983e1118d08ce48082330d1624124a1c021073e29d2499ca8105092406480899312652406495894307b224024b5c07d003e2972499c91907a225aa482c93307aa2412546c38108a92a2e5458837085a20ba545c431085e2092544c287051201fc5404a8780fa01fc1444a8385262a04013811b14b92a06115822d004d29ee14384c314fd152e2a58a7a94ff0acc2204a7b856610e253cc2f506b129d626a850f045611dc2684a6d884e29b24f7c42d13de32e229dc0530a7529ce2138a7185261354287851a91b710c446d4435886e10d216cc9cf05460b62537c1a11b4129b61fa8a6894d7089415f828694530f3c5144a5594aa0d6a33bc0c9079a19dc2814a6981b60ef252ac01b09ae107c52a85870fd9299e0d381a5004d29961eb83e1121116ce21785b294c70a8c6a94a61886e10bc4b54a5d99f20a1c10581dc94b7137426f897a94b3107c1ca83b50ba20bd4024831294ab161c51947bd8f7a0f643e949fb883e27ea023c04b008e0eea2dccd29021e16e2527c4d30a1e089427984d08c8319040ee4a4d9a4a13fa146c2250519292e0be871c8c8311dc3204a49853a182a505c21d1415291621b89648037006c1ad461b8c360eb2521c4310a4124a61e8838f125129060d9831d182527a64f4893e947f14cc32346ed87be0f743764a3d8bd617fa51dc38f13e324a4318450193e2140251ccd03105528de26e84fe9433087411844a588420a4c252401b80362864519c69b1441286600d87ec93ff0f4c1ee89648d37009400a869a8d4b0a3c11282b1050d1a6e18082f500a9196620d849d0621188e1ee8621819a08022dac3d70de9156e50c8930881b0f74100c6230401006e00d862105220eae0f483698b1607b20b2c2a30d49006e2da84d502ca161c206840f00350a9614e8452803713540ec829106f20d6400d83010cb2130c44882c30c1105962da84d51466126c0b289531282255451b849d0d1505962da84d51466076c0ec862114720da439180cd0b0e124420789b702ca23e434d837911160bbc1ac849d0046005417a878b124603840d9830716f505964d489bd02ca0a921b4c5b514721354519862105220eac38a83dd0e4a136c27e861f0b42156c2f48351093a0da21d5c37906b2127418082f51376106c0d080cd0c4627fa1b4c6f1060e0da41d58083095e07c40d082309473135451988491072212c1ee8a37802e165a51ac2f5032a0d62519c41d0b0d28c613382e48a97130c2a54a2186f20d622dac6210b6a27644208a21129128be15f8a2389ee10e22dac5b5129128661ec83d712060e244a045b590821884148850f1446153c20e85b512e20f3c4cf45b592e226d44cf838f086228642da4a298862347a511c8410c4228824f2c9e5134128864d989710b7a1c7250dc2fb06fe0d6250cc5e90752033438e46218842047c31042f985f218ea380c3d30e01283626a85868d03000434049f1843a27c24ffc67709f927ee26b85878a1e161a2d9c43112b515062d984db0a8127e61f083d912d1171614f85c48d130004344468780021a1a341c0010d0527be2a285b493d30f5c49649e5879e25ca4f1c4af0461273e27382a30a4505be0b780a8891f13d424749bf87a60f7c48449bb87ba264e1ef8916916b0f741e9896882cb0a7415188b5111503060b280c1024d080627e861f0b4217a410049298c320ea2485c1a1060a106a47fc9f10a051a962d186308d3f17143fe469b856222d234bc42f086224a2345c3d707c223fa33bc9fb0c3d0eae1d383ab0466033438a46498c9210ea330c43712cd196e2178a108cb3143c268827f087116f61c785bc8c9b))) (q (ReplayFast.packedGroup 6 0x109406c814108ea106c0d08233084a089409e8287053a182c122414181b201740bd826f044a109421085110532000426a8141034207bc23e84d1073e046c143829d048a08cc30541ef844a0a6421f40d982f61094210868b01b106c614c822506ba299c06a40d98b2e189c299823f11d9035614c822506ba07bc20d81db09960364013811b01aa06c206cc0d9020a0132240c05d0532000423f81f085530aa4540443f84a204f4143423f91b611720a0c29903e10176248805c827f050420c405d82fa017409f87c2844f1374693413f80ba0f3409f822714d208fa113c00d0fea05ec182805d19ae1894314852d0a7215cc11382da847f02743fa405d8fee1fd40bd805d09aa075c2cb86290a721ed40f287a68127024c11f4229843e04ea0ebc50f052629ea02ec7f709221fd40eb800d00ba05ec09f84810aa5075e3fa805d060a00340bd84950ade08a421581d7087d15be00685538aa612a63ee842f0fc910fe2cb86250a5a10fa24ac37914f1089e1508226887f1ea43d987af196e1eaa1aec07d00fe33e20e9c1d319250ca61948cae82770a8413c405d946605ec006805d027e241409d8321082d04ee09d84d502f604fc00685e100b90ca6658851f19350c4607e814c83a7329428f8ca6830b1a6c1ac409d813a1f9202ec7f700ba061209fc427062205ec21284210fee061409f805d80ba1fd40eb851f03a50c46212800c83a7074c3f242f7804215ba166c915060e24f20e9c21303a509ce1ae814588ea0bd420d413f8fca02743e0405d8fca01743fa409d87ba1f3202ec2131421016e00980250cb1015e05980e68033082c0f14001800214ac0a3829709aa146c286806106b60b8400240018032016c02b842709aa143c1498a7b0472021c03d805d1402069421f84cf072a330467c80010d0e043c33e868080b705f402b8019028a016c02ec42709aa176c20d405b80ae109c00c807b00860bdc0d2827300b604fc1dd83991982027469a405b8032015c17b8273034a010c248807b00ba0b2c166842701b604241dd805b198101765008043084e01ec02e8687042d0176213807b14b618a429c805d0d12085e660843e80bb109c06d83bb072e330402e821685ef010c0464217825e113419582cd021203d42ea82170a3e0b6c17b42cd884e29a2139c4270901098e53089610862262202bc58f00ad092e2d18230848b28442158a5504961e7a11dcb2f18ae072461042398a1e13541498a7b001903e612e80f904c9084618e8be884070e0c19441f589ce091202bc1f50086015c04641858d161fa40c287ae83eb006420d8147098a13540a2851a83cb0a8416d418b91a223a2074c98b128a03a413840578032124429584d5053212a411d8a7b098a143420d835d03ca0014108823f059a0b2c24a81f5065608e410182730316098c02b423b847611f411d847705320c4208ec421023908ee119801908360a6426a823b032b14344e5411d873a04740ca8595895a106211dc1a104750656210890b082a0d6408e8194895305f411984d5003211d420d81a1028e0a642f0823b84761d6c28184a90c5219fc29c81d70b2a18cc34b82da8eb726f43d6821f0eb6228a34bc3070d2d12a6167821f118908ee11d867f09521eb4118859f198a230c4d482a11aa625f2254c8ff09521e7e5458838895323fc0eb883d123612a233fc809101e335c30f85a11a2a225211dc8d9047626f233ec67d0afa19fa00cc0190b1f143c26a82930b1d1d6e45d843111551a5e34b82a1112d1d2e3a48753053e1d6a39ec74b144a1cf23cec80b160a271c5f64229872a242a113c79d0f4a1e8465b879e813f089c114405b80ba027c02d401980320116022808c8f831f043f383db0f9d154e3da85530f4d1f0e3e187f88fd31fdc3da81d70fe91f863f487e1085a1f62405c82d1015006623f8018845308a4013483b86fa0e2a10bcc4118462efc5ef821718e91d2e15182a70e951a5e46d88ca8bab2f846218c2518ee085c5e044a9937a29d44738d0d09520e9a00cc29909aa00642ea82f5084e17841ae45958d2e24aa188c1e902df094c0f14019853207a4022829909aa006405380a50b2a078a00cc019008a01ec188842701b605bc1db83ef0715075e66b8a110c4e0a84299845b117105be66081d702dd0c46022829909aa0c4401281e30416001453d838a905b072c0e28b0e8b2b00942ca8005139920861c984371a451eb641d8821106a206c41687ac901f203c47748e78bde14c429a8627197e20f4661881c845723dc473822a91b3246c493830712ad2346468830711b1246e47f8a75060e2072411c8a51a2a208a11dc50314e608ec53a48d7965e017c5af4899899e097244bc899086e225a345c68b119e235c1ed88ee8d171a2c1ef83dd119523de493895707b626b2473c3df07ba246a407c8e7101d23a647e88f711b223a411d8d2a905b20d421b882c925724ac21b8936901730444e38b1c85ef236c405422f845e0bda451c8a3116622ec3d6889c91cf239c21788ee906f157431b40bd817a02fc26842cf859e20da485c421082523ae3168cd691c7242c4e748dd8366341a407c8e711ae1eb4467480d89f21342405c8cb11c623ac46e8437063a321a404c80f10122034405842f0f590b3e41e881d10462a2c3d6405b80b60274167825a94b713fc66b8a5a9503) (q (ReplayFast.packedGroup 6 0x8444ec8848842304fc0bc88d91032060440a882b07b210ec22984f7053a1a7a0bcc8d71092236440c817d14161e4436c81791096060440a813f088a20141508211103e09f4232883284fb09f42f6874688cb04442fc882a888b143c1488211103e09e626b85f68423212c2cb861f0bd2084451c42638cce07920bcc263103e108c26b884b09b605e440a84fd0f2218a42c3853903ca2012131c26304230c1c46d413f827e207c1c48819060e235c42482111066110c131c84b04c620aa108c13f103e0e2440c830711ce09c4298862711ae234c424413f91ce119c2328389027e09e436c882b09ae20643c885871082201422288331ace044424888450bc60842222c23f0cfe17441ca8495109e106213cc13f0db2135c23288d7109210ac222844902da20cc1ad884b000a1e442c38cf5100a205408882a104f104fe46b8389027e11240008840827f119c1c384650712235c09f850b05fe1e4222bc2c510f104fe00084570cfe17441ca8a59027d239e1c4881911ae282c42448db9032236624e884091af126c42048d38d2620aa468c29505c90eb606683ac8c170714305447988f2078a12fc25f04c2083440548cb841a070a343cd1b048516ee14786868917088c30a4403871e137c2dd419f89d2067c24542799a5218d42d88545080609e2095c125025605a420942f385e633ca3aec767060e1d72462c3430aad22fe04b818291770a5433f48ab8176057409348a391460fd44de48a3883e266421189ab079a19f44bf489989be13744ae849112b5225e4ae84311309225626084cf04bd224e5a58b4d0a3e2cea42cc297051e049241ec14d015116e61c985b8905b05b422a425d899a12fc12e480f86620bc2405cd2f03791eae1c087aa86bf0e04208835e90130ff41af419d833a078a2edc3410bc50d161a285db19951ff6054837d08751fe644188f3053e22fa153c7e910b20a9c44947e985460a8442847c3820e2a5a3e0c04101c10c5e02583168f670124070479f89aa134c3d9879f07a626823d9c4d509a6135c1e783d712951a56269826f13a9040e08189d48d1f001c191468d88d60e2a2fdc03f00dd117e2fd845e8bc317841e983dd0d29178634683d70d1d17061c783d307510fae21183eb0b8115562f08554851701fc03e822505151ebe20e8418851b01fc03e82bf05190a2614782888b4f0c342d347ad854226ec0f247a181ea097a3a7c7a109aa134c4b9874f09aa27fa3d5c41119cd1ea626984d704651d3e0be874f0f411e962708d2714311e8626a84d712591e7e26a84d7127d00260048584836f07dc0db474f89aa1d3c413475b89a6295c5558ab1091226da3a7c0cd0e051b0606686c08d2f145425c809b01d2113a345c91713f226a22a5c16302ba152a344ccbd039a07a217fc4d705320bfa343c2b305c9075600981d481630444058468189aa164a33fc4d70a1a107c28d467d89be10b4686467587de0ef232cc51903d909661ee82588c8b01241da46339a0618be1c78d1284ef0a9c11182768c1702b467d45e589822262166c4eb03660b322f1c37b065917864e9874e863f0c7c2edc01500dd02160158084816f02dc07343e3816e045a193c3c307c5091e19e8326845f00ac03341bb802206ea104c22304f106ee0118312832f0094011822e82af065c10481ba82530bd42564053848e055c0298128842b1074221841480d302bc10a80688603132c20a8419060212b20abc243048e055c073426387a6098c2cb45d982ba04922eaca170bc5077e02881de8b4701fc03d81eb0c89163e0ac83c100ad0ba61b982e88b0b0db417683228acf00b42b342df85be146a2b7c3791a7200541af41ff883e07fa2a9c5e90bb1149e610823d18e514466dc86190bfd06a614e81a88a13130c260811f0b560a4c293424d82220932240c0cd0c61111e1c783c8887f0fcc6104425884e34421b2c9cf106e341a1aecc1d078e308a188c21f0a110b3e587848916550b36111829f0485098e30f85e91a05091628589f4847f107c2f2422b89e609ac33a422788b617ec2924217819a36e20f7c1ef08d210ea0f7c46b098212cc27a888509de222c3cd850b0b0e214c28d82990ffa1b840f782271b7107be06480cd10ca06c61f782ac8317161427f414d888e10ea08dc2b9056e02a2074c07d0102106206cc981124e0f444ab405d86f20e2a00dc395073234d2000c68300ba000414c848103e2069400d862f034e109c10b40d5853e092a00dc49100ba0a6400081ed03e2064400d817d01b1006e08d805d00020a640f881a703da129c00d812f09aa075c1fd823301d2047c06a89bc82371094210805d00020a640f881a703da129c00d812f137a0fec11980d5889a098c6358c3916d203540378b4a81d304bc0a6831101f608ec46b401b82fa000402e829901d2006c506805c81ab072402f401b80ba0a640008425003603a202dc47700b5006e06a842508420004240801b07f608cc5af8c8906c631f200dc8d30035035621280d50002017414c80e983e2069406cc16f03d9035624084250842000406c822b01aa11d420d81a107f611344bf88e70a06295407486270a66046c1668141885a117208dcb6506ca328a06ac17b084a0364115842103161a2413782250902017414c800101aa06c40d0811b059e292414340d980ba0a640bd826f0902) (ReplayFast.packedGroup 6 0x231c0d988dd063a0a744d58671033d192627084ff0c4e14cc532846087e70fcc18585c58836132c1dc42a584b204fc27084ff0c3e168415285438e3a12044a442a58526138427f86270a66267c4b883d70b8a050445e89fb13190a4e14988f104b21bac27084fb027e087439b80c9019a0e6446a4293827e138427f86270a6623b447888df07ae12443ab88f508b606cc21584310a860a9447d425982fa192449984e1132613fc30f85e904b225a4175849d122d096627084ff0c3e16844ab86270a6617a42d8829907ba04fc3d281a10d12096446b88a912be1a6414948d7871e235c681464989c2264c27f8933133e25c41ee86270a661874662829913a6142c33e845b131a10ac2108648926713844c984ff0c3a33144f48933128224c4531895505320914210867d127524ce27d893293d32524090899309c213fc30e8cc513a726d44b88a63133d264e46f817d09c223b41eb84fd0c3e17a44c988fb0242235417588f1093a23324c9c4e107ae13f451f862684b30f741c8825911af264c182873188de106a2cac52b03e10fae24884f887330fac137842311ae0fbc156810d073205dc07641ff872a16540ff45c98e621724463c4e1143229340e288c69397094c0e049338532234e213849d141501a60e480688df311843f241218a160bfa08ec32b05fa0ed200ec01d0241037627280dc810b02ac04240238046047213fc07511a5067613f819c8c1707dc30545ed80a235222e4c29f0f4d16d637c83dd0b690d664e58359014a17b44e944a58b920f641ef893485271084149808708ba10ac252492b80460d62422c4df09c221a2315c6230e3901a60fb80688b8318ac2e089628b6716cc422489789c2137443f4369852a0da40a941218522008c00889331256076409080a8882f295420b486b93fe27a2224c44908a5198626e886a845b225c2178660818f08b40634a0d89aa344216bc37705ad21ae26f84e110d5186e066861a94170914000483d939617422a1c543118d09de13b88bc8b3f167c2d48d068f73115c27b87b910791c0625381e88363035c0d84235874e0e441c78825095e0e441c782350dfd1be638086f8940712b452a4a01920a060a3b9c7c70ee51ee627b82c70f7106a622e81a905b527ce20e851a8bff25bc4ce85ff128d2116422898293a707fc1c089ca8ecb00ec03746c18d821d924e6ca65122d272e1ca841f07930f2405d8418938f14641e449bb89ae14341ca84d0935b00541ac4385870a02a24d0c4130a2a134223cc10901ea0982105c20b08f10e6e1cd839d06b2176420b445588aa05a420c499983d2010c0f646458c8a0eda179c37b05e5261621b89f2856b0ad451849818862089a4aec21d14dd255e0648631027d241e01185d88b931724483426581820992212c4d70849251635b84a0927f10ac113457d822215f23dec90d076d1ee622484388cd3027c13045098f7a0f5c3dc4171856605c4284844082e30acc0b88669127b0df422948958882130c42046838d06225206bc68301ad17de34185f6907b1a0c41e49378d0635c23fec6830ff91646341859092671a0c499411b8d06046a304c6830c11027e341809e92571a0c54447798d061de22cec6830b3915e6341857882e71a0c0b942058d060812054c6830151009e3418026921b1a0c660484f818a105a1ddc30d10ae0eea2e4c3d312190a4e14985c88b57110c21d44a58d0612942d581db109d246e6428c210912323a33ec3d70cf9242e0668a3c838f2ddc56b81c716e50236019808c8b97107c2e54901838e2eaa354c29314051a0e354849d0d0523fe14c81e8915722ac5e3422787ae089a47bc09100cd149e2938bbc91e70fbc2f948e989e20dc2473c1cb1629236e4558bc491b313742708744833b082c0ce48d7820e17ec1de42d388760b4a11ac3ad019a08d213ac03d04ea01ba469c07300f22d3a29dc0750a7522ae45583c70782325a455cc990786327213ac49d04e9225628684d1109f0e741cd8026909705840c14275807a09d23d9c2dd0f66106a021c043035d031e091839d018d21261e080b6908b29144d1462d8c5a13f2420c2b310730a3c14247c587b20f7c3e24553877e0f045e1433b87a234142a9833a8a4b138c21785248d0f1a1c16d48338c3218aa104c111041120ae46482cc903f10e440cc53308561172150c2a10ccd13266038c57038a3082099c42f0991020e0418132902b06a442a480783921d72333c2db0cce335a402c4a703d51fe6011801501c11b9e44a820d05c51b9640386e7019a229236ccd010f65082614f82088a83133412f43018a320c0420d42298a8208a22cbc2630b2d15c609f86e5019a2282124c249059508d630c823489930a842b842a7854e1fe20cec4c309761324267819c879304ac20c40dd872610dc1e440d781ae0374013469789ca290a08ec02102391a4e0518692812735b4049422f815608ba04bc0970d2d0ba61df82e8855313ec154458d883e163234fc13711550476008811c8d270adc48042a989b60aa232dc29503e117e6147865a867b0cf42ab40b782a202da2fbc1670b390b8e26082e285af056c28f82d68abb08340e0413f827e20e446b8849105611961eb84df002f005c27e44458aba090a13ec4310aa9089e6858692842310bc11341fd856a0b920bcc0c303fa0eda09fc13f02f2))))) (q (q (q (ReplayFast.packedGroup 6 0x9c61388d03104a188437f42af8dc61884400429f827e1bac31088d484bf12743db87cd0f22188436942598c3e17a412c425d814e16b2110c4cb098a1502026c49d0099084e13388d0809b005c18c804c822b20f42e8823f05ea0d62026c4fb0002005c026849102290136026818103fb1f941f087be82d713ec00040bd817a1eca0a3c7af0252105204ec22108c9013624884fb009a051c00b809d022b0454133829503d223440a7c29308ca006208ac29503e2053c25f84b50835027600b8319009a28cc0ba81810642163415487e50fee084c686404d89f6005c026809d052e07f4000404d802e013414a81e904ce016c468809985620062026c4fb002e027414f805b03020fec18c808f022a135420d84cb098a133425f847504be03ac0b5851905be12fc26a84c50996133412f80eb04ba03c4077804d013105ae172816b01e203bc0cd804d004d045627d8017013a0a7c0c083fb02ea3404092847b0db20c1426a82a919a213f4086861f0bd204541d686f6822b0abc0b5811503ee0e341d38728875b0aac2ca838d0de90a7e14782b105c9053e14782b1044a1c040a7843c85270a54100c4b503e10276133801789f6005c04e829f028f0a5c469409d875a005c14f829709aa13ec02d8195013a054c1008708813b1e6c00b829f013a135413d8cf7028e196a0b8c17104f713ec384409d802e0a7c04e829709f6234a04ec79104f60eb400b800d09c213fc507861f0f9a1e9c04e85e90dee0c141d1829284f7005c210829f0a1a2832111c22304f50eb60be801684031a4c0b881e2802f067c24e8201002e13ec0c082328403067c1d6865b0b5e124400b820100b606fc3b9876a875b005c3e6820184020f4c1ef8509093a2172100c13f002e1424248805b037e067c100865b0b5e18843b986bc840304fc2848491075a127410080cd060e1b6a1d6c3ad0c3e13f425584dd0c361b7a1d6c5e9075a1b2a284c13f0922005c02d81bf033e1da4270821d0e6e033427d86c70da6196c2d7849d0dda0fec0fb4017893a14240cf865b002e0f3425a857b0b89005e0cf850902a6055c32d852b002e1dce3ce810903ed005e3b9876107c21dcc24888d9002d1dce3b487808a131da43b985090ed20f843f247738a06189c29984610fca1da60c0819e8eaf301c59781cb18ad1d3628c81f08e8f05a4054473197fe30640e28c4e8e2f04340af80ec84cb09944484709893a000237cc89b03ca233237bc7cd04e21f7237ac3a70f991bc6253879c8b47107420a419b83ee168a04cc19b0b2202640de46e18b221a0a32cc58b0cb1026e227809b0ff91a9e1a684a08d3b016458881c5163d1a6624c838a8d171a2c37a83930ded1a464f2894a8d170e441c786fe8d130adc15c83848afb1ddc361874d0ee215f43be46718ce221bc27488868ce313ac27689788c931c5c37e83cf0e1118de2f0891e8bdb0c0420d807d0b2117664658440887324ac2ec41679ace059c0b48438850b028c0ee828502ce33e20e1c0a70385166e0af81788a8717b42a1859a8bdb324459a83371925150e19c8333166d0c0e2678302888b139c29184450c6d08b611685428bc30c1c4a545c98a1a27ca2cdcb3b066a325a096c12d132116662f086910d4e0f3c34e45958b321052116c22d132a10b44bd4543845a269a297c47f0941122e56981c515a9119623b841a87bb270c1ee41f783ee27844fe8b0a83ef305c4738bf280cb07dc03244638efe1da43b9878884330adc3fe4065815e072410c859b00c90fce4df897d12a60f444914303899a0c0a1eecc7d165e0cd4642433b860e0cea1ccc50d084227d206fc30d01be172a152c4f70b5507fe1ca81ff05ea10620f7c1cb0bd9067e1cc819f10b60a7c37081ef111a04fc66b86290a720794429850f054a1e6c148827910ca18841ef849d10c10e660cf887d08ca21b2166c3e108c2342466142a5833e220214fc17d033e21b426f887d07ae13f430f85e9053e218415282eb10c90a960cf886d053e218443e80db09be0f5c27e86270a661894296845b0cfa10ac2188877111a172c3e88305196e221214fc19f093a220212cc7cd0fae0bac3df42098da603343e6419f827e0874270819f0e6e032414f8259041213ec36980cd07321f3214fc17d04b10a4e398848a84b309640cf813f09c213fc30f85a10c3a16a42e487b484b3067c104813f09c213fc10e87370192187c2d08a190342003431385330fca1b4c31187cd07e61efc1f086f884131fb40cfc4e1052613fc30e85a90c3e168412c84fb027e08743d286310342067c104829f09aa0a94240805b092209bc3b581bf129e231c0d982cd11ba0a7424e857112aa161c4df8c2108c6114a152c25904120a7c27084ff0c3e17a437d849d0de20bac383429f89c213fc30f85a10a8604fa104c19f09c20a4c27f861f0b4204fc31880c904b213ec26b84230e8e0e6427084ff0c3e16c438e8587117a08244c6419f852604fc3d281a109c213fc30f85a10c6218a429c825909f60a940cf83dd09020b6c02d8491053e09bc3b581bf0ae21e74148849d0b290f7612c84e109fe187c09f819f054a1e940d085e90e2a1bec1ee88d70e0d067e15284e1052613fc30f85a1027e18c406487a503420fcc09f821d09c213fc30e85f10b521894297861f0b4213ec3248969122e1a2c2488781134a) (ReplayFast.packedGroup 6 0x22aa13cc73d0e9509de0ab81ea84e70a140938a5c84e324341dc42658d3a2fe2131cc1d06e6308a12ac25f04b2095212fc477034a106a12cc4cb0b4e243207bc4df09ba259a01ec03d01ee19a2114c71f108603344a642278c76354a105c0cd0ed9081e3e780cd0da9080611282b10f4107fe1ed84e3063a10c431941db89ee076a0f2c5fb0219076e15f843c8137026c55b41b1804a19320d4c1ab00fd051e27d84a0821f13844ae8083828e000c08781a9010625c44da899f057e24fc5114083800601fc47881b101061c720d8c0030fc626043ea41a9800601fc0a3810f11e206a44b889b5133e13dc1eb8815044d06a666b8263116e2604453410f821e143c001813f12e21fb438e85bd052209e44a4410f8006051c08786ad0f7226d2087c4db021e000c27f816b84c622f2087c07f000623c2041c2a1117a08941488cd70cce187c14e8559112207c40878082828f01fc0cf413b8a16109208ac20705ad040628689a081bf054429d409b866a2ab203fc17b01360c6427d8003013601fc080811502a6196c06f877d0e6a1b0c3118767117615f208ac09b00fe196c2d784fb000604040a981570cb6037c462813b0c1e13ec080815302ae1a9c25081f70d1221ac08a845282771adc105848e822b22ec04a41018c1e0e1c1c4811b1289037e15981d90a9624f42bc409b8136000c4da40a593ce2a140e58a46813705ec052807f0cb616bc0a981cd19ae187c2d880030ad6026c3c282670f39029603f813f0302054c06f88bb03b2335c31385330006267c307898d085e016c052891c81bf000c4cf862b129102960ba8384813f0ac4109409b84ee220203fc0030fd9016e1f0845a809b334408083bc80470a5c0ca401785320e62001c491093a016c00180170a160a6434081f0802f01fc001804d002e016c27b84fb11a6008c22b84f7014a026c21d40238046185c06f85910bda26ec184809e80ff013427d823304b2140a02dc16b000501360be8003802e000c02d849d00fe115c27b804d02760454232841b037a133423c4115861a0c241d7811482771a8c1668684822b13dc28584d5013e11ec268404d809a01fc45f800300b6005c03f8055022a04ec052c0a5058e339c511413b80b6005c06ec4f708ae1ff203fc05b002e1ee403f807b03d6194a02dc0dd00b603e624e89f91399037602d849d13ba013466b861d198a18a429c8003093a016c26a8423079a03742c3811501f20f6444d88cd130a244207cc1a911bd037653887be80b70aa427e86270a66016c06e84611355037602d8003093a037418282a909fa1894296897f137232cc49240dd8836132c479405b855213f431485390c4e14cc30e85f10006127402681db08ea03e402d81e5060a1be410081a903620c7406e814706b2172a02dc0f903b611d423b84cd00b6005c15484fd00060a2c148813b02ce07fa09dc05b0522005c14580f903b611d423b84cd055213f4001830d0275076e20d80f9060a013415484fd093a076c0f2c6290a72189c29986250a5a1be410081a9036232dc0f288b88403237c32388ec83b7106c07c80030612016c2d38017055213f4112828b052207a40ed813b804e04ec0ffc6270a66051c2dc846112d1051e4c3873b08b904ee20f813a81f3000c02d82a909aa108c2c38003093a013407c8146836318a429c81e5118106a60f288a8828f13f431485390c3a17c40a381e51152230444d88211161051e46f88f5119a208447240f987de045202dc2a909fa189c299800301f2051c02d416781ae172a0a3c47508ee132c32981b080b71f94323805a8277048c0ff40f988361274154830509fa189429687bf0fe632cc3eb405b88c21f4a001c13b01f2051c00b84f7009a0a7c28186270c5214cc29c8003054a06a44a04003828e140c49886250a5a135400b825f01f2016c22b81bd0452078c27b827302ce08041b080028403253c24e8cb31205051e26a801704be03e402d8457037a08a40a383d31152080429a862909fe13744bb4201827e085c383414789aa005c12f80f900b6115c0de8229028e140c30f861d0bd2080426f838f1a060c1420d846f062204fa114c4f7044a0a4415f8a6b145e161c205826481f303e411488b512620f5c4a04229855203e427f86270a6608a449889550c8e2502114c2a901f213fc3138533040208a409f86210e4908a609f86210c8e1c52100c13f0c421c1a07cc0f9027713ec24e83f281f3097c154804d01f20a4409d82291276080445081110df508a627e861f0bd209c40a38305083611bc09f84fd0c3a188434583108277097c07c82910552013409d841b060211bc087822904030a7c450820112a908a627e861d053e051c100813f05be0e3c1884201845204fa0a3c2af0ae2100a09dc25f01f20a4428c804d0276097c07c8291009a0a7c450859712a904ee154830509fa187c2f485b1074e340c14f838d095e0abc16f8147021e04ea07cc2a909fa187412f801709aa17243808201083611bc26684bf057603e449d82bd114a04fc49a839306210af6071893081f3016c20d846f09aa172427e861f0bd2187413880f9027e170437283a3062103e620d84bf099a131426a85c904e6005c0f4801901f233641b083288577097c100841b097e133426a85c9002e1c0413282bd0576182216fc70b0c4220ba100c20104bd)) (q (ReplayFast.packedGroup 6 0x161425a85d31836144c1d283e70b16020a01cc00702be307401680410072012461083bf184601ec0c1837d012a0c842e88ce10b320aec08d808501d6076c15a85e5138d02160af804116f203b4303801117a204c469c8b5280f730740248c21077e039a024c0f5000d00e600380f5183a001c0af802d0072030c303804908421062024cc21077e02546114039800e057c01c8c1d18420efc611817d161e0cdc02485e5010a2d4c03d8321058a0812042c02d183e3074176836d045e02542a383fd0a7a0d52024cc1d18420efc611800702be0254190842101d2115c102403981e2001a01bc2810031001e0208b79175a02cc0168c1f183a0db40488c1b06c62d4c0038b0f0d76012461180b7006e0f0c0424037806e03442e985d719e2154447b8056800f01045bc80b3005a307c1b680390b5e284c083812f17a230840a88333078606d4003856481232eb460e809116a602ac587834b016e308c0ac80b5015a304205bc469107502d60558b0f020e30841e1804116f202cc0168c1f06da01e405a40ab805a307c0558399184102ae055804116f202cc0168c1f06da01e41a3846d107602ec6118159016b050c0e8409194a2294c2c984b4811b155c0468d38810b0d34610406788aa1132016c0bf0059012607283c70aea175c068402d8082019c5a9802d007201240428c1b067e0382042c0b7025e012417d837f010a2f440488c2302aa01045bc80b5184206d42b28113061102de0338b530b5e00b2024c06716a600b401c8d390122308c6108c1d005a01045bc808517a202d40978049016d00b60488c2306a22c3c01680af182102460488015095902460948c1b070201045bc808517a202d40338b53184234e409781b50aca044c6d183fd022e02440a88567175a03c4587408580ce2d4c1bc8085025e02e2042c15d010a103c02085d114a6019c5a98c2116f2036c69c808f096a162c0088c1b010604941d286fd0522153a06dc06702722d4a042c06716a604e42b74067984203fc58780db183a0cdc117808501fe0d440338c230822025206dc35101fe019c6118b0f05f6203c06d40ff80820d9c05bc0b71835019e58780ab005b307c0208b79161e00b41bc80ff07160cc403385470b9a12546108c1b05d2286c60e40ff86f22c3c53c8c2100822de40168c1b0672019c2a385cd05d203fc60e40fb8716108c18740e185ea28b467e40db845e0d7c042cbd10a92366404240bf86f20d3429f408580822de409880848177155c41d835c817326b469c40b785ea00fc1a5811881430ff41ab404985d2173c0da4041814230741bd80b719e6028460e804901f6010406d82fd0be61fe205bc38901b502860248c1b01f6308402080db08b20ccc05c83a108460ed405f80ef175a0f0c19385f50b9a35d41328585016e308c0508c1e81730c6c06d80ef175a02e423482628173010407d8c210092306c19980db08b20f0c06885d319e2144c05b83e917a2020c05d82dc8093091c60e80fb18423344587833701f633445878041096a2d4c1238c1d0092308411785470a9a35d428981370742038405c80bb175a2f441e180b6826f03ec61080db08b20c9c1c640fb88da036a020ca5314a2036c07d8b530082023207dc0fb183604bc06d813717a20e340a8846908da308c61088490ada35bc1f183fd07fe0d5c60f4143984a07ec60840fb81b603ec2368c2081f70e3407d83c3183a036c1b18c1f01ff0e2417840fb81b603fc2e980fb183a0d8c50d8c1e81ff33c405b813717a103ee17480e788d2308a06dc0db025e03ec19880e716a60d3c2948b0e81cf052406dc0db01ce1fe451040e781ce2d4c06d80ff0482039c0a14149829629445298148848302e43e040e781ce0e1460d40ff983e03ec1988bad069a0d0c1a78c21183a2c3c1e18241001203fa120c0e718360d8c0a1c14316a5039e1a480fa800f17346ba8323000e039a07fc24116a503ee07f80fa83cf08742cf863081f7308406d82330762308c61081e7183603ec0778b0f175a0ce41e0890883cf01240f38c1d075e30841ed8c23077e0cf21edc3af01b6308411983b199c20c961be8324875f036c1fd83ad89360c3a1c9c39309410cf648483370759079e06d804903cd036e19e8c1b075e307c06d824106c62d4a1d7c379071610fc19e83cd047e0d6a19ec349067a30741d88c21076601245288a53120a094c41d89371846307c1df851b09262d4c1d183ad80de2c3a1d1c33700110e6619b83c300130024117439388fe1e721c6c0ef175902860508bd0870b0d8c60f42c3834a069c370409381260012144c4230ce907661618448803b0074054812703b20a22194c4eb09c6223a186c49d0f7d016602c81f6850b0a1446d43099012045a180c3fd0899081e103879284d30684001420189e609a41008d2085bf139c12188371a390b5e34d8a02859b207468a889e857b13fc66b82bc8223233c489892710361bcc44e81110aed0af626e8920804f069c0d28026857716d432441b79b02334420d4187830e182c0e281b6855f2cb459883ff15f904b609685b312e90a7e2c485aa81b3129406c429789362472132cd750b9a0f1c1b9868f01c904b62d9812c80b3099402c8297038a1a741e18aea852f2c1c1e18ae880b301640e581c913d90a2e61881c51815099613283c3174e240457642858aa6) (q (ReplayFast.packedGroup 6 0x6162a285a100ea01e450c866313c6101a047c033085101de0b0823900660b5c03b80030b02029c24e838a80ef01e40398077011e2d5a0bbc2b1051e28c209ac4d50c3e15142ac807500f201cc0bb8185006622e432b8651052a0c6433984050cda008c33f8134830b187c2d8848d027d04d609a866a82ef16c403a807702ee1954111865682ef16c424685a102c2197c1348a18826b04d431f416b81f2140a0b0c6b309361aaa0afc537044d05561fb809282a312240c3414985720862092c125027d011e02381ae8227044c09f4145837a1834232403f877a00fc3de4043831e010a0a1c7e30f4614443e4413989d213b43a240c385de06642ae8838812709b424d809311d2348444087850186126c24f891d0302024c69087e30f3204e41ea87d481e30cac19680250385024e24d88e91a4221fc07881430302024c1b888e919c226744b789b1086205146468ceb047e17ac2ff414592de26741ea849f1239050e474814309361faa0a1c49b0286127c1874143852a23a40c0809306e212f4670814313ea107c1d9844d045a2e420a1ccd106e212f414a8d21093e153c0dd83b30e2d04de4bd888912a224841c783d113e103c64748136812703c44748093026f126c41f4093826e03c44748ce1012605ec0644093826e024c47480f10936251a049c181026e024c07888e9019a127c0bd86ef01d202d2064c721019a254205ac0b50e25024e07880c911d2050c049892e828723a40788829019a05ec38241378192024a078c0c901260514097813701e223a46908143000e06cc3b5414382860a54104813e828b04dc1b880c9098223a4690817b028a15740a182ab052a0edc366414582f604dc07880c9000e06cc04986be828715741724137826e04fc06681450302050a0a2cce102f61c2a0a1c13f019a04dc6708143079e05ec38c4143827e033409b80f119c204e40bd86c8827323a469081b3000e0b9c0df801319c61d5a09bc181026e04e424d88268273033409b817b09361c0a09bc49f052e04fc066849b026e05ec3884137860e07fa078cd2109361fec06481370127126c1b884c1093e0ee40dd8d21012603c438b413789363484431849b1a4221a424d849f026e348443080cd0dba05fc074887a826f3384690849b110504c63fd80cd0db903e607c818101d703e4075803312e103ae0cf80eb01f205f40418033025318443dc40eb87b2137c27f812901f204c433d88cd0f6a03ac478413181f204a421184d7006626d43f6858702d504a609483d30ab504a64b8803301f303e409440f7827e22e404181a11a2a267c29a862909fe124407b412992e20f5c4cf41259b7222e208dc4a90fc104660e3848b039607245b84117843a250c15189d7038a0b7a089cd1511710446419863080f70a6403d40ff85ce09da075c30b04a903a618387c681cb12fc07240e78cc219c2017c02f03dd0136085804c81cb12dc11040e3907610ea070c315024d037e32d81530a561bc206cc0d9093626a206dc47f0525036609f807f03421e9443e40c58c5a22e2061c1b311a2157400340bf89aa33da05cc23f0cee172a05ac0cd128102ce0d08082815b141c58e40939a5a0fd413681e509820ee2031c2a500c605840c08443083a16ac2608413042a295416480a714aa05f421c40638886114a024c49b0e11009e23f8303004d00ce235818108d211b41c380b9093a06b423f8491093600cc0318d3b0656024c18683dd01fa0ef43fa82a90f6a062c3e2829d00921fda049c1d908a60afc160819f0165018e26a80ad017212740d6803300c6024c0c64063870e0612019c0ad09aa161c0318032815b02e40be858a80c70d6c5108017120e02d2019c4d50b0e02e4234846d093a06b423f84910936068404980330bc6018c21d8453053e13dc14e826f033e0f740584063892212742f184d50b0e02e4234846d035a11fc24d8177018a213c05683dd01fa0ef403183dd04de068415480bf018622b406c862d105d030e66b861f126217a41ef8307046902fe1ee81a107b2140c30f861d0b4217a405f8049053a34fc124825110aa038c47240bf85d6208a056c491093a126c05c81a102220af430f85a1059a02b444d40b9893602e205dcb191876072c5fa40b9830212442348003017210ec25f84f7083609bc66884530aba1e743c540b9817e05f4001846b08d205dc05d80b8817f051451040bb89aa03142c387f48173000c248817d00c602d62358469070e105c1cd85a280c70e1c1c4835b137a05dc0c08469136e02cc0f9892311f2265c05a85e312fa10dc18e8ca9190e2fac1a9810501e62d145e7878b00c6037a05aca1f0aa902ce35a80a881631bcc44e881b0162244a056c4db09fe187c2d080030342345409f40ab936e1dd418e8762812b118c3af409184ae202a046c8550a060a7440f8626810f06cc003404b80960c4c1f88316810b0334388407b810e07b2024c5431126074c19a8cab0a3e32b2020c2cf166500e60e68368805b142c14a89f508a612741be868c80131374194400780120d0c0034009800e00e467980150012306c0168c1f14a2294c1b1808d16a500e61bd80068013091c003c00701e22c3c0048c1d066e01246104009808200e40168c1f183a294452980090b262d4a020c039000e00b460f8c1d00822de40788b0f01ea30841d1833716a6) (ReplayFast.packedGroup 6 0x8c00b4037851e0acc03a4017806e005c09f80f9017900de20f80bf002900ae22f8524804f34542b88236803303244234011821600f2000c49b004e004402a800109220b9c002826f033e26dc3c58087111500460138005000211f40d281a7034200cc26a8011033e05ac27b861f0b42044c09f8d150cde22a4118821b0cfa1a0c4584011827e000400284910936004446180330936001447c89a9093600040d08d150b4a14cc10f8027093a092c14e8a2312fa10ac22e83d5124500464db81a105ce09bc00380110032222a013c49d0066241402480050066060a00cc1b3043a1d6406a875080231ffc0d987388003004400088790936000c4de80330936000c4d4849b0006127401380191245009e001849b12f9006624d8491000626dc1ea843101d2116c302855f0ac232dc410830504be106c4a9899708ea0222008c033000a126c24e8003053a004400c88ef11fa15cc2fe88e0803300cc002849b093a000c14e801100320b6c4d4897d0b8e14cc1ea84608033233c48c892705f22422008c001001313dc24e80b08003126c002826f0066124424e89cb000233440008003093a126c248839300120a6446980aa8013127401980051401000624e80050066280424e80090a56124424d8003000a106c23a826f097e000421d820300550026019849d04be07ac0f8829102dd0016002849d013e006402482950066017412f825303c60eaa002c49d093600240028009034e017412f8019009200cc00b82950c1e135428d801111a2042407e80368023009c00b80190092135414a851b001211f402e825f0922126c019860f033a10a412c880c8013017412f80190092126c24880270066127406c8017052a135432d841b09961314266851b029634e4214808304a6241400883b9136e078c09383cd11460024143829d0422265a02ec0190092036a01bc271085100b60d6852b0cb5009e00c829502a607b4024858a802f127400b83690a1a00cc24d8491004e005c45d801905c202dc06d805d04be00dc04c836f09f20fec265839d036e01c438b4027893a2344133849b002e0da40ab88d111760064307803304660fec06d80f3020a03f4248825f09f2094c2f1805d03c6031c013808303ee02aa013c4d5004e0b0a00cc295005a006403ac0750881006601682b3003100b601682b3011e00cc26a8cf70a1610940168693013a28140a7408f82f613540478cf6813b19640a94019802e22ec15b849d06d20064502809c800b142c286835b000200142c58d6c81cf13dc04640e38242038a064c0c9026d007e24d80e708ae00cc071849d0466124409d814501ba007c30981bd0335051624e8145001e01ba0a2c0dd02770b1c0b18a2281cf00cc071849d07f502ae3b0876d0eea02ac19d40e3893a0194058c03301c5022630b816680cb005427b819f09de1fd2015c9b712fa248c3c5831d18062cac014c1cb18a5005600a849b0616124429780030fe9005609d84d5002a107c1ca85cb109a0f2434d8358802b00cc3498641002a0acc44a401580661a4c2488145063204ec24d801501ce00a424e841b0342360469d832b0112070c1ad81b508a60a744db80b112fa265c18e82d500562cfc5138aca80570c74032802b00622d8a032c0650fcd070e019883a836b03e40cc4015802a00a625f84410572194c01986930ff9005618c8029002a126c09d80330d2612440a282d5093a106c42b832b0342360407381b5053a0ae441d82d309820ee41e68199136e02c44be89971352019618e842d168a319c0328c32836b215c22084c107760ee428c810905c906663c8862d0f4d063600181a10f4e062e68a85350c5205aa05ec6d30c421f32038c4d5017900be038802e822b01c408a405380e2014a0c3c07103bd057e0388562801701c4005411982322a5a036c15f00d906161fa809282ef10bc21b886682eb02dc4ec417189020334494412b824604ac0b8891d093e263a0b8c49d052e244a095c12b131a05c440b8491121e13743dd8761146e18742d4831910be08740d98243053a00b20b8c49d131904ae0b0813f116204ac0d08003131904ae0958d1482c301540cf413589fe187c2d08d151161038607086a48257226469341239322048c24e891482472644095899b0246140c3138533006611844c5412b89362642056c0ad1645048e4c8896307aa00cc4c541198e9e281a062c12710b201d603182e509b2130c07e81090ba2114c2158075050e02dc24e807900fe21ac0d080c39a1a02a6062813e80f313bc4d9407784161ce203ac4f709de0b940ba84f50c9e114c22580a901fa04242e8817b020a018c25984c10f56102c1228cf7035601fc03a80c30e66081c08c4075825600840df81e1041d01ce1be8746803b2a1c00e407182c201c435c8cd70c3e1564355857f0092190a038c6ab02c201c416a819f09ee00cc07c808d0d4101c60b0807100e601d40b0807119ae01cc33c83190d5d01ce038807302c101d633284e109fe0582039c491146e1ac2038c6790d5604d426a816100f201cc0bb884d00ee05c403a8003024601c42dd858b021203e45b3407182e20584001858b09aa2134091807104fd048e2048a5480e30a3c0f681610006135427d80710506048c1f582c282e30584019817080eb187c2a2807502c2000c0d0818480eb01d403c84010cb9)))) (q (q (ReplayFast.packedGroup 6 0x15c091801f01c604843ed4057800a1474384898c80a301444c740558062075a028c0010fbd013e2e182da809306cc0f34005800a263201ec0310b0d001601980050073126c4c64005807200144724039930e265c01c80010fb900e601c88b1000a0584091800502d6189c299895b01d6191a01cc039106a00140cf82a1024604ac1f080e6807300e40d0818b132d00e60418996800b0124002804f007a00e40b5861f0b42003409184db01060684118813504360a3c300819105ee09ca024c78f000b013c00280510d4a00f401c808302ba00cc070400580920014418405180a204fc027803d007200340918213056222e405988ea80a3014401e8039001a048c02a8431000a256a02ac051009e00f401c800d0246284414e821280a31164027803d00720034091811b14220a7402886a50c020304069858280a304fc024c03d0072003409184db016604d201ec13f009e0804028805700aa00f402e8511019a012202ec49b115d015e24d898280a308ac02740398302013c18c87df009e20d402888b31312048c13388d1053a258401c806c80a31f7c04f804f80a204fc027810f10e9013e028804f131d0146028804f000a1f7a028c13f0106068400287a50f2d013e04983f7009e126c028805512b621d4485870e80ab061424d893880a3061424f8027027e1c34439894102e22562027c49b1061012624d870e807b126c4ad4037861e1d7462c403180620d3c01b8027007a00c40248a91066633445474049863e00c201ec031020a1f0c0184037820a00c6259803108820152018c03d00920e241be80310a2a135428b84d7097205b4416859d089e007420c8a21004a266401b4031809200c401e816909660df41c485f708820c82018c03d02d201f4024804f00a2126419884d309ae0d24039820f00ae007422b82b70eb61a54137803114ee01a4003405780920e24190803c80a3135c0248389007a0df426a84b30a2e134c0288055003a1a642ec82ef031e07a43f7405580920e24192803c80a301241c4803d0966126404b8055014605b4220805080ab0374190405180920e2401e837d0a2a12e40de80251442019a027c34300930124234803c80931ea4024804f13cd012601e80510092013c0358aac809f00f4233804e809300f426984d700aa0124542405589ae135426980270bc2007401e805100ba0e0c28a84b905e2119c0334051804e135426b830f00aa00f4269804988ce0fea01ec4d509ae015c01e802700a20124187805581360ce419b8aaa80930154028803d004e01c402b84d509a6135c024830f00ba0ce40e780fd02fa295c07c8a090e46072403b405d89aa135c1878aad039e201c52f404986f6012401e851509aa12cc25c8cf308760bec209812c80ab014401e802709aa135c542830f00c901460848070809300f40388057004e135426b810915860ce4044403d869a0e2426a84d309ae01745618343156e0dcc01e8aa302b62a140fc8057015e0cc40288ac70932045403c84890062297c0c384a700c6029201ec4b306860e24198807100ae0144046843b00aa2b0c5428ab7158e0ddc05781fb009228741e38159007a0342024c5150972093c30384150091023603c838900a901e61a48aac80e3015c03c84d509ae03d454b807101ea2a5c54c80ef02320efc1a18a9080f301e454c4089861e2aba03cca1500ae12dc25984bb09a6135c25c807901120f34119810d066215ec4fb822f0a8e35d44248a2b0d3e0dd452a81008113015c03c84d309ae2a5c1a683fa80f3060426a84d707120c3c01384b30976134c54783350c6e2a440e78261033d01c6187802706722a3a02bc9eb00f2271402b89e707821d3c03889c080af27ac03c89c502b202241988341068e277c4ed83c706e603442e98cf100ae040c4e0408989a6135c23683fa810f05ec0cf407981e6275203ac13110c501c607e89d480c7135428b818f00c501964e8833914f9018e4cc81aa80bb21ac348405589aa134c26b879f10d625ca024c4d5025900f62eb815e806f135426987ee804f1efc000891c803b0074004c0090045007600f871d027e007407c8620803b0034013801d1282235407c808c803f008c004816b0c4e14cc013800d01d6007c1638a230856116c4cf401f803e0a6431c80dc803f007c3f64027804e008c01b8457003a053401982990c7205ca01bc0330fd9002e23984710346002a013c023006e0a3401340378f72008a013c13f010606840b5861f0b42009a00ec01d09ee008e006819e803b01e4277801780021fd200ac49f02e9003600e8005003a00cc00e817b001a0054248849d000606840fe87910f9a066431084dd0da1005600a801c801b29fc00e8033002e1a4c261800d00460acc2fc884103ba00842a580c48047003426c80f909fa187c2d0801d00ca04fc00181a1004d003600e800d031a04fa00ec17b0302008c00e80170a3a00dc198812b0632225c05980f909fa02a430f85a10a8a00f436b8049100500760d4801705660a3c49e854b003901261268826806f051c011c6b70c9e13d40a4401781f200dc00b88bb00c61f8c01180170632211427e88190c4d00de0bd8023085600dc00b80630106068418c884510d6030a01ecd150a022142011c13f0046005c3bd843b096600f42108cf6807b020c0d087a51101008e3f6801789aa) (q (ReplayFast.packedGroup 6 0x2940ab807d0046007c02180f10a5623fc25a806e80d7029403580fe80f314ac022806f80f20262009c01300d7034405a401380fa03744d880dd0f1a01ac04680a701ba1e3403e8023013e02d406981bf05ce0754009806f00f21d5a046c08d0382029606980b4811b03743c6806b800e06cc06e807d016a034c4414041801e031c06e807d003e02d426080d30bc601e44e58253014624140ea81bb000e02fc04e8645064203b40d78a35014a01ac04680410f3a08f4041878d02ee321a018c09300c203743ce803101fe02943ca82a30fb1031e00f8023001e178c04c80b501a6031c06e89cb04a6028c482891b013a05e405f85270e89031e11d82e70ead01fe04e859a80f301e4595807f18f101e603c80831651030e06180cd018d03ae03e81d4811310b421b808881cf039c05240ad813a0cbc22883970769000e001884a8137000c04d4017815a005a074c00304b9012e025801681cf000c13c40e38006337a070c5df002d037e00182a681bb338400b40db949e005a06cc26b002d0356282801681a713cc00b40d189e2005a064c00311e1031e00186e8818b000c3aa40c380062352060c003059502fe00182d0817b000c40940b98a0e005a05ac371002d02ce00187b0815f0fb400b40ab87f2005a049c00311bd024600a878c811f0fdc00b4089802e126c4d14085813a34f408e405d802e126c4a44009810a005a001c01704da005c001805d002e000c0478009010b126c3b34009802e0024001817b010a126c0444085802e002404284ed0006127c00f801502f604fc04983cd0bce17bc2f8853509021b24362843100ee111a004c017010a000c0478155027e024c1e680b50011021600b8003011e055404983cd010a02ac05a89410e820e3c10080908157005c0428003093e007c00a817b027e024c1e6808f01561cfc3a487450d7a04e421880770c5e18f2055c0170936005c0598015000608040bd813f01720e3c04485e701561b2410b87528157005c2f88cc50006007c09f8093079a02ac05784310d2e1c9c3978485062102e6001808f0ecd02ce0bd8003011e1694298807d0ece0226059813e810b000c016c07d0ee1002651d89408007005c24d8017093e05ec00480b9002e04fc0aa808f0fc61f543e48003147a050c1008798800704fc04780028013005c00f808f093e00540bd81ab062a17740d8802d05ba0cac0448009010a02ac11440b18bb602c205cc01f01bd02160c0813f011e02144a04009827e023c00440b5830205ec09f808f0d8102ce31e86c2801f003c00b40b1980630040138b04815f138c27289768157005c04983cd07962342047c185002d019e047806680832bbc5958041078625da054c0a901562cdc03f8c96815701e40138b3a8153324c59a8083192102965938c73010601fc6378d3d18d9028e1d68016811f0abc013808e813f005c24b832c813b005c24f8017084e108c0498a0081371d543a1878702ca1cd203ec49b002d01c603e807081332cbc63e80271909025e0d9844481230ea430c8124811f321c5ed83ff190502260448b8a809f013c01e4081843a139c3434071810201c2046caef177a020c5dc408995b2009c5c6405b801a016c1db408786f22022013c335004d020e19b802680ff0ce401340798666009a03bc31d004d01ce1fe839e800b1054002407188320012036c4210009016e20f8004809f107400240318aba0834018402f815e00ba01fc0cd145100ee151804e801f33441a78ce30076041c049800f051229b4500400f99a2016c0078497068a0d3c6c08ce30026041c0df8027093600fc036807100e604142644073804e0f443e54071863a01c414583d10f9101c6520879880db009c3c1831d00da0f44394406d8eba327a02ec49b0ee100fe24d800f0fa900de05a813e801f016c24d8015092e0d3c6718d810a5600b4009800f00761d34402803d020e00fc6688345054e0b2c2958037020a1cc201bc75d006e32546048c27192205445b0405b89e609ac083837080ab1b7436181b30e3500ce1fa80168047127c00b4015802a005a00fc497002d000600083e4802f000400b80011365004613a8010801b0e5400240098e06033449640038f92033436740018046007c006800100061e443f2840d019a1b4a001c00d000205ac004801f0f9a127401380030fca189c299811b00b5008e004827b0019007e019800c80070034000800d000606843c8847f017100363f68009136a335c3138533001a267c07c864712e1003600f80231292003438e8cd70c3e168445e8217027d008e0068009084600f404181a10045007e148850f003d003602a88bd001a05fc004805c80ab0154006c08700121fb4006816b044a187466289b500da00143548421023e0a742df841680db0a642dc8970801b0034004807f117a017647882a1136900360d0816b0c3e168408980090fda05ec006801d803a0012011c13f136a23ac45e401d85320172006c16b0c3e06842d080f9136a22f468a81331021002600e806d0012003409087e302fa00360048023001a04a4041400d801a058407b806d801203e4006802301ce23c2035c413000901a601c81ae80cf31fc63d83ff17b100c6018809080cb00c417940638062202a02ec0310329015e018819680a300c42c940398062064a00fc03119b5001601c800500a2) (ReplayFast.packedGroup 5 0x1f43f64001802a0014001801f000211640608033001e004402d8023010a00c40498977005621c4456882b0f190006000800380fa037a000c0c10006008c00f8977001a007c1d08423015e01fc04284690022016c1de82ad0142005c00c800f0001006664d8c9d07fe2f9200bc15d0035000600085f51aea005c0418c991786163c5c94017967a2bc42c78ada801b024c45c886712da25ac00c87ac8007008c0608013002e027400183b5077a131c2678065005d000e01682470026027400b80c10006022c02b8031001a01c402d80eb01ad00c61808089167a32740418c98805b0304016402f8eca02a2016c0af003e11a403f828506f602b2014c01f004a26ba013c01f10fd009600c8021800a01f44404019827e00840d9801900fa0322010c02100fa0312010c02d0546087427188c91a0e07d42438555078a185401d401985460202001c04d0005005e06a8002802702e4001401181fa000a003c3cf0025001606c8003802a0014047801f00fa0014055838b000e001405580190bb60184001803301a60f340538379014602c4008879d094e06f403180bb00420094039802f004e2cac5968017037217540c44027804e00a2017cb2903963142008c005015600640018033014602c41be836b0bb61d743c68095165231fc6288c791902128c017807708661dba001c07d000a03d400380050362034c308801100c206ac072803101b600e4034803704b603a43bc807b000500de0de84a700f6038a018c0070dce183417140138b6e340a003c01f000a02ac00c800700fa004c396807d00c20bfc187875d16520184097805f00a22d6a009c007003201f40308013035606c4070806d000a01f4025832b010e02dc09e80668027004c00c89cb0f3900660838004800f0014019807d0026007c00380190062005402e8005079a04fc01b8a3d008100de4ba8093009225da018c005079a017409f8031002a220a018c031008200fc4344019802a026a003c043003e004c022800700ba1b0c066813e800f001c00a8075036625dc01b80190862011c13e80bc808f045c06140458026038c0e0404381560012020c87b14762592018c7030dba28f43884013811e0016011804108d2010c00f85e3014a0014009807700fa003c0d5806f061e075403f81bf00b21e0a009c043016a130400f85e3014a01f400781ab00de0114018872a800b010c05a84c1003e178c0528079000a01f400781ab00621dc2002c01f0bc6321c64280b50982029400983c1086e2ee423586070009010e0528023001e007c02180dd0bc601bc03e80b5008213041c380fb061e075401e804701821e74073404380d6))) (q (ReplayFast.packedGroup 3 0x44a48005027e000c0078015003a220c088821d019e032c00581b309d60e441d384b10bce17a423884730b52180c0a08052801700541b089ef12e9002603e8015136a000402e813f00121684240802080130094271807d027e003c31a89cf0a4600143f488690002273c03e805d007e10d4027887a8007003c09f8009012201f400180050e85000e03e864b018a00944e788e30c6a168424086310d8600d4065801d00160e44001400f801e01f400a87f0801f003c03e872c801f01f400780050f31003e012813f043a06cc1b2807d0165003610e82a3012d00260008008800700942b489c88003004c000809d007a) (q (ReplayFast.packedGroup 2 0x401487830006087416c88e3038a0d92001c027000301f4064807d0012292c0028009027e120c00080550dba087400180150e3d000e01283648003001409f8003001e002c2718025001a000400e886310f610bc29086350a8a0a6c1b0800710d1002e00580151345002e000894900160f3c00a89748017) (ReplayFast.packedGroup 0 0x1f400f8015000226c4002813f0192))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20769 : (runProg 6 (evenMask 217) (s20769,get4 s20769 0) p20769).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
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
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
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
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h38 h46 h54 h64 h76 h80 h84 h90 h102 h104 h107 h116 h117 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u80 (R u71 Z369 71) 80) 104)
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u53 := (R u62 (R u54 (R u38 Z2780 38) 54) 62)
  have u50 := (R u62 (R u54 (R u38 Z2789 38) 54) 62)
  have u22 := (R u62 (R u54 (R u38 Z2792 38) 54) 62)
  have good : Claims4 f s20769 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5331 u90 90) u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1145 7),Z6104,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7523 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3757⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5495 u50 50) u53 53) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1487,(R Z6510 u88 88),Z1487,Z1487⟩,⟨(R Z2611 u118 118),(R (R Z7747 u28 28) u119 119),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z4486⟩,⟨⟨(R u76 Z586 76),Z5665,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u65 Z1704 65),Z6773,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z5022 u107 107)⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R Z5816 u107 107),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R u71 Z2018 71),Z7103,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3452,(R (R (R Z5174 u53 53) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5380 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1245 57),Z6224,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u126 Z2384 126),(R Z7593 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3860⟩,⟨⟨(R u71 Z329 71),(R (R Z5547 u53 53) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1557,Z6580,Z1557,Z1557⟩,⟨(R u116 (R Z2716 u84 84) 116),Z7800,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,(R (R Z4659 u53 53) u117 117)⟩,⟨⟨Z637,Z5701,Z637,Z637⟩,⟨Z1782,(R Z6833 u88 88),Z1782,Z1782⟩,(R (R Z3232 u61 61) u64 64),Z5050⟩,⟨⟨Z864,(R Z5841 u50 50),Z864,Z864⟩,⟨Z2136,Z7167,Z2136,Z2136⟩,Z3564,(R Z5228 u22 22)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z5404 u50 50) u53 53) u90 90) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1361,(R Z6364 u28 28),Z1361,Z1361⟩,⟨Z2427,(R Z7649 u28 28),Z2427,Z2427⟩,(R Z4086 u107 107)⟩,⟨⟨(R u65 Z424 65),(R (R Z5577 u53 53) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1594,(R Z6672 u119 119),Z1594,Z1594⟩,(R u121 Z2956 121),(R Z4914 u84 84)⟩,⟨⟨Z684,(R (R Z5770 u53 53) u117 117),Z684,Z684⟩,⟨(R u104 Z1849 104),Z6863,(R u104 Z1849 104),(R u104 Z1849 104)⟩,Z3333,(R Z5095 u84 84)⟩,⟨⟨(R Z968 u84 84),Z5958,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2196,(R (R Z7256 u28 28) u119 119),Z2196,Z2196⟩,Z3614,(R Z5256 u22 22)⟩⟩,⟨⟨⟨Z141,(R (R Z5450 u53 53) u117 117),Z141,Z141⟩,⟨Z1391,Z6436,Z1391,Z1391⟩,⟨(R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64),(R Z7708 u88 88),(R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64)⟩,(R Z4334 u107 107)⟩,⟨⟨(R Z491 u90 90),(R Z5623 u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u80 Z1638 80),Z6742,(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u57 Z3022 57),(R (R Z4962 u53 53) u117 117)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5794 u107 107),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u54 (R u38 Z1930 38) 54),Z7001,(R u54 (R u38 Z1930 38) 54),(R u54 (R u38 Z1930 38) 54)⟩,Z3388,(R (R (R Z5134 u53 53) u84 84) u117 117)⟩,⟨⟨(R Z1074 u117 117),Z6004,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2259,(R (R Z7361 u28 28) u119 119),Z2259,Z2259⟩,Z3663,(R Z5291 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5340 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1167 71),Z6138,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2323,Z7531,Z2323,Z2323⟩,Z3763⟩,⟨⟨(R Z294 u72 72),Z5502,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1497,(R Z6524 u88 88),Z1497,Z1497⟩,⟨Z2632,(R Z7755 u28 28),Z2632,Z2632⟩,Z4510⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R (R (R Z5676 u53 53) u107 107) u117 117),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨Z1746,Z6800,Z1746,Z1746⟩,(R Z3120 u128 128),(R Z5027 u107 107)⟩,⟨⟨(R u1 Z817 1),Z5821,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z7124 u88 88),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,Z3501,(R Z5186 u84 84)⟩⟩,⟨⟨⟨Z35,(R (R Z5385 u90 90) u107 107),Z35,Z35⟩,⟨(R u121 Z1277 121),(R Z6252 u88 88),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2396 u102 102),Z7599,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3864⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R (R (R Z5555 u53 53) u107 107) u117 117),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨Z1574,(R Z6600 u119 119),Z1574,Z1574⟩,⟨(R u57 Z2940 57),Z7820,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R (R Z4678 u50 50) u53 53) u117 117)⟩,⟨⟨Z649,(R Z5753 u107 107),Z649,Z649⟩,⟨Z1814,(R Z6840 u28 28),Z1814,Z1814⟩,(R (R Z3258 u119 119) u128 128),(R (R Z5063 u22 22) u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5848 u53 53) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7211,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3572,(R Z5235 u22 22)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5413 u53 53) u90 90) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1368,Z6392,Z1368,Z1368⟩,⟨Z2437,Z7667,Z2437,Z2437⟩,(R Z4162 u84 84)⟩,⟨⟨Z440,(R Z5589 u107 107),Z440,Z440⟩,⟨Z1600,(R Z6708 u119 119),Z1600,Z1600⟩,(R u121 Z2960 121),(R Z4920 u84 84)⟩,⟨⟨Z695,(R (R (R Z5775 u50 50) u53 53) u117 117),Z695,Z695⟩,⟨(R u116 (R u104 Z1856 104) 116),Z6871,(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,Z3352,(R Z5101 u84 84)⟩,⟨⟨Z976,Z5968,Z976,Z976⟩,⟨Z2210,Z7265,Z2210,Z2210⟩,Z3619,(R (R Z5271 u22 22) u50 50)⟩⟩,⟨⟨⟨Z164,(R (R Z5475 u50 50) u107 107),Z164,Z164⟩,⟨Z1427,(R Z6456 u28 28),Z1427,Z1427⟩,⟨(R u104 (R u80 Z2489 80) 104),(R Z7719 u88 88),(R u104 (R u80 Z2489 80) 104),(R u104 (R u80 Z2489 80) 104)⟩,(R (R Z4356 u53 53) u117 117)⟩,⟨⟨Z519,Z5631,Z519,Z519⟩,⟨(R u1 Z1663 1),Z6750,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z3032 57),Z4986⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5798 u53 53) u107 107) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R u38 Z1946 38) u40 40) u46 46),Z7031,(R (R (R u38 Z1946 38) u40 40) u46 46),(R (R (R u38 Z1946 38) u40 40) u46 46)⟩,Z3415,(R Z5152 u84 84)⟩,⟨⟨(R (R Z1124 u88 88) u118 118),Z6016,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R Z2267 u12 12),Z7379,(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3708,(R Z5297 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5346 u50 50) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1199,Z6188,Z1199,Z1199⟩,⟨Z2336,(R (R Z7578 u28 28) u88 88),Z2336,Z2336⟩,Z3830⟩,⟨⟨(R u7 Z304 7),Z5513,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u126 Z1535 126),(R Z6542 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7769,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z4584⟩,⟨⟨Z609,(R (R Z5683 u53 53) u117 117),Z609,Z609⟩,⟨(R Z1760 u102 102),Z6811,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u126 Z3198 126),(R Z5036 u50 50)⟩,⟨⟨(R u65 Z843 65),(R Z5827 u50 50),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u57 Z2089 57),(R Z7134 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3521,(R (R (R (R Z5204 u22 22) u53 53) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5391 u50 50) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6264,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2407,Z7614,Z2407,Z2407⟩,Z3880⟩,⟨⟨Z387,(R (R Z5562 u53 53) u117 117),Z387,Z387⟩,⟨Z1580,(R Z6626 u119 119),Z1580,Z1580⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7839 u119 119),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4695 u53 53) u117 117)⟩,⟨⟨Z657,(R (R (R Z5757 u53 53) u107 107) u117 117),Z657,Z657⟩,⟨Z1818,(R Z6845 u28 28),Z1818,Z1818⟩,Z3317,(R (R (R (R Z5069 u22 22) u53 53) u84 84) u117 117)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5856 u50 50),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2177,Z7223,Z2177,Z2177⟩,Z3591,(R (R Z5241 u22 22) u50 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5425 u50 50),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1374,(R Z6410 u28 28),Z1374,Z1374⟩,⟨(R Z2450 u107 107),(R (R Z7689 u28 28) u88 88),(R Z2450 u107 107),(R Z2450 u107 107)⟩,(R Z4199 u22 22)⟩,⟨⟨(R Z461 u12 12),Z5597,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1604,Z6731,Z1604,Z1604⟩,(R u121 Z2964 121),(R Z4932 u22 22)⟩,⟨⟨(R u7 Z716 7),Z5782,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1871,Z6953,Z1871,Z1871⟩,Z3359,(R Z5113 u84 84)⟩,⟨⟨(R (R Z1046 u22 22) u53 53),(R Z5986 u88 88),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨Z2244,(R Z7322 u28 28),Z2244,Z2244⟩,Z3645,(R (R Z5277 u22 22) u107 107)⟩⟩,⟨⟨⟨Z194,(R Z5480 u107 107),Z194,Z194⟩,⟨Z1447,Z6480,Z1447,Z1447⟩,⟨(R u57 Z2521 57),(R Z7735 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z4418⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R (R (R Z5639 u50 50) u53 53) u117 117),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u1 Z1678 1),Z6755,(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R u121 Z3046 121),(R (R Z4998 u53 53) u117 117)⟩,⟨⟨(R u80 Z787 80),(R (R (R (R Z5803 u50 50) u53 53) u107 107) u117 117),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u7 Z1993 7),Z7082,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3427,(R (R (R Z5159 u50 50) u84 84) u107 107)⟩,⟨⟨(R (R Z1128 u88 88) u118 118),Z6036,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2282,Z7495,Z2282,Z2282⟩,Z3716,(R (R Z5302 u22 22) u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5359 u53 53) u90 90) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1207 u56 56),Z6200,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2346,(R Z7588 u28 28),Z2346,Z2346⟩,Z3840⟩,⟨⟨(R u71 Z325 71),Z5524,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u126 Z1546 126),(R Z6558 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7779,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,(R (R (R Z4608 u53 53) u107 107) u117 117)⟩,⟨⟨Z625,Z5691,Z625,Z625⟩,⟨(R Z1764 u102 102),(R Z6819 u28 28),(R Z1764 u102 102),(R Z1764 u102 102)⟩,(R u126 Z3209 126),Z5041⟩,⟨⟨(R u65 Z851 65),(R (R Z5834 u53 53) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u121 Z2119 121),Z7152,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3546,(R (R Z5216 u22 22) u50 50)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5399 u53 53) u90 90) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1341,(R Z6292 u119 119),Z1341,Z1341⟩,⟨Z2415,Z7627,Z2415,Z2415⟩,Z3885⟩,⟨⟨(R u65 Z415 65),(R (R Z5568 u53 53) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1589,Z6644,Z1589,Z1589⟩,(R u121 Z2952 121),(R (R Z4719 u53 53) u117 117)⟩,⟨⟨(R u80 Z680 80),(R Z5762 u50 50),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1833,Z6850,Z1833,Z1833⟩,Z3323,(R (R Z5086 u84 84) u90 90)⟩,⟨⟨Z943,(R (R Z5865 u53 53) u117 117),Z943,Z943⟩,⟨Z2186,(R Z7250 u28 28),Z2186,Z2186⟩,Z3609,(R (R Z5249 u22 22) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5437 u50 50),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1386,Z6424,Z1386,Z1386⟩,⟨Z2454,(R Z7697 u88 88),Z2454,Z2454⟩,(R (R Z4278 u90 90) u107 107)⟩,⟨⟨(R u76 Z477 76),Z5616,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6738 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z3018,(R (R (R Z4948 u53 53) u90 90) u117 117)⟩,⟨⟨(R u7 Z723 7),(R Z5789 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z6986 u88 88),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,Z3382,(R Z5125 u84 84)⟩,⟨⟨Z1051,Z5996,Z1051,Z1051⟩,⟨Z2250,(R Z7354 u28 28),Z2250,Z2250⟩,Z3653,(R (R Z5284 u22 22) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5487,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z6496 u28 28) u88 88),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2548 121),(R Z7741 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R (R Z4455 u53 53) u117 117)⟩,⟨⟨(R u76 Z582 76),(R (R Z5648 u53 53) u117 117),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u65 Z1695 65),Z6760,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z3069 u107 107),Z5014⟩,⟨⟨(R u80 Z794 80),(R Z5809 u107 107),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z7097 u28 28),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,Z3443,(R (R (R Z5168 u53 53) u84 84) u117 117)⟩,⟨⟨(R u7 Z1137 7),(R Z6064 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u76 Z2288 76),(R Z7515 u88 88),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3735,(R Z5312 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5334 u50 50) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1146 7),Z6108,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7524 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3759⟩,⟨⟨Z247,(R Z5498 u50 50),Z247,Z247⟩,⟨Z1490,(R Z6512 u88 88),Z1490,Z1490⟩,⟨Z2613,(R Z7748 u28 28),Z2613,Z2613⟩,(R (R Z4498 u53 53) u117 117)⟩,⟨⟨(R u76 Z588 76),(R (R Z5668 u53 53) u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1706,Z6775,Z1706,Z1706⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z5023 u50 50) u107 107)⟩,⟨⟨(R u80 (R Z808 u72 72) 80),(R Z5817 u50 50),(R u80 (R Z808 u72 72) 80),(R u80 (R Z808 u72 72) 80)⟩,⟨(R u71 Z2021 71),Z7112,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3495,(R (R Z5178 u50 50) u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5381 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1248 57),(R Z6232 u119 119),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2386 126),(R Z7594 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3861⟩,⟨⟨(R u71 Z330 71),Z5549,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1560,Z6586,Z1560,Z1560⟩,⟨Z2843,Z7804,Z2843,Z2843⟩,(R (R Z4660 u53 53) u117 117)⟩,⟨⟨Z644,(R (R Z5703 u53 53) u117 117),Z644,Z644⟩,⟨Z1787,(R Z6835 u88 88),Z1787,Z1787⟩,(R (R Z3233 u61 61) u64 64),(R (R Z5052 u53 53) u117 117)⟩,⟨⟨(R (R Z887 u22 22) u50 50),(R Z5842 u50 50),(R (R Z887 u22 22) u50 50),(R (R Z887 u22 22) u50 50)⟩,⟨Z2145,Z7182,Z2145,Z2145⟩,Z3566,(R (R Z5229 u22 22) u50 50)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5407 u50 50) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1363 u28 28),Z6368,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2430,(R (R Z7651 u28 28) u119 119),Z2430,Z2430⟩,(R (R Z4107 u53 53) u117 117)⟩,⟨⟨(R u65 Z428 65),(R (R Z5582 u53 53) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1595,Z6690,Z1595,Z1595⟩,(R u121 Z2957 121),(R (R Z4915 u50 50) u84 84)⟩,⟨⟨(R u80 Z689 80),Z5772,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u116 (R u104 Z1850 104) 116),Z6865,(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,Z3339,(R (R Z5096 u50 50) u84 84)⟩,⟨⟨Z969,Z5960,Z969,Z969⟩,⟨Z2198,Z7258,Z2198,Z2198⟩,Z3615,(R Z5257 u22 22)⟩⟩,⟨⟨⟨Z160,(R Z5467 u50 50),Z160,Z160⟩,⟨Z1392,Z6440,Z1392,Z1392⟩,⟨Z2481,(R Z7712 u88 88),Z2481,Z2481⟩,Z4339⟩,⟨⟨Z493,Z5625,Z493,Z493⟩,⟨(R u80 Z1644 80),Z6744,(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R u57 Z3029 57),(R Z4970 u107 107)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5795 u107 107),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u38 Z1931 38),Z7009,(R u38 Z1931 38),(R u38 Z1931 38)⟩,Z3390,(R Z5136 u84 84)⟩,⟨⟨(R Z1075 u117 117),Z6006,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z2264 u12 12),Z7364,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3668,(R (R Z5292 u22 22) u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5342 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z1169 71),(R Z6168 u119 119),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2325,Z7548,Z2325,Z2325⟩,Z3789⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z5504 u53 53) u117 117),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1498,(R (R Z6532 u88 88) u119 119),Z1498,Z1498⟩,⟨(R Z2637 u52 52),(R Z7756 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R Z4554 u107 107)⟩,⟨⟨(R u76 Z592 76),(R Z5678 u107 107),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1752,Z6802,Z1752,Z1752⟩,(R u126 (R u121 Z3151 121) 126),(R Z5028 u107 107)⟩,⟨⟨(R u1 Z823 1),Z5822,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 (R (R Z2078 u72 72) u102 102) 104),(R Z7129 u28 28),(R u104 (R (R Z2078 u72 72) u102 102) 104),(R u104 (R (R Z2078 u72 72) u102 102) 104)⟩,Z3505,(R (R (R Z5188 u53 53) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z5386 u53 53) u90 90) u107 107) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 Z1279 121),(R Z6254 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2401,Z7601,Z2401,Z2401⟩,Z3866⟩,⟨⟨(R u7 Z335 7),(R Z5557 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1577,Z6602,Z1577,Z1577⟩,⟨(R u57 Z2941 57),Z7827,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R (R Z4679 u50 50) u53 53) u117 117)⟩,⟨⟨Z650,(R Z5754 u107 107),Z650,Z650⟩,⟨(R Z1815 u107 107),(R Z6841 u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R (R Z3259 u119 119) u128 128),(R (R (R Z5064 u22 22) u84 84) u107 107)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5849 u53 53) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7216 u88 88),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3575,(R (R Z5238 u22 22) u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5414 u53 53) u90 90) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1369,(R Z6400 u119 119),Z1369,Z1369⟩,⟨Z2441,Z7675,Z2441,Z2441⟩,(R (R Z4165 u50 50) u84 84)⟩,⟨⟨Z450,Z5591,Z450,Z450⟩,⟨Z1601,Z6724,Z1601,Z1601⟩,(R u121 Z2961 121),(R Z4922 u22 22)⟩,⟨⟨Z696,(R Z5777 u50 50),Z696,Z696⟩,⟨(R u104 Z1857 104),Z6878,(R u104 Z1857 104),(R u104 Z1857 104)⟩,Z3353,(R Z5102 u84 84)⟩,⟨⟨Z982,Z5976,Z982,Z982⟩,⟨Z2212,Z7268,Z2212,Z2212⟩,Z3620,(R Z5272 u22 22)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z5476 u107 107),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u76 Z1430 76),Z6460,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u104 (R u80 Z2495 80) 104),(R Z7727 u88 88),(R u104 (R u80 Z2495 80) 104),(R u104 (R u80 Z2495 80) 104)⟩,Z4383⟩,⟨⟨(R u76 Z522 76),Z5633,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u1 Z1666 1),Z6751,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z3033 57),(R (R Z4987 u53 53) u117 117)⟩,⟨⟨(R u71 Z748 71),(R Z5800 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1977,Z7046,Z1977,Z1977⟩,Z3422,(R (R (R Z5153 u53 53) u84 84) u117 117)⟩,⟨⟨(R (R Z1125 u88 88) u118 118),Z6018,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2279,Z7380,Z2279,Z2279⟩,Z3710,(R (R Z5298 u22 22) u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5347 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1203 u22 22),(R Z6192 u88 88),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2342,(R Z7581 u88 88),Z2342,Z2342⟩,Z3833⟩,⟨⟨(R u7 Z308 7),(R Z5515 u50 50),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u126 Z1536 126),(R Z6546 u28 28),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u116 Z2694 116),Z7772,(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R Z4594 u107 107)⟩,⟨⟨Z615,Z5685,Z615,Z615⟩,⟨(R Z1761 u102 102),Z6812,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u126 Z3199 126),Z5037⟩,⟨⟨(R u65 Z845 65),(R (R Z5828 u53 53) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u57 Z2095 57),Z7138,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3522,(R (R Z5206 u22 22) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5393 u53 53) u90 90) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6268,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2411,Z7615,Z2411,Z2411⟩,Z3881⟩,⟨⟨(R u1 Z389 1),Z5564,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1583,(R Z6628 u119 119),Z1583,Z1583⟩,(R u121 Z2949 121),(R (R Z4715 u53 53) u117 117)⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z5759 u107 107),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1820,(R (R Z6847 u28 28) u119 119),Z1820,Z1820⟩,Z3318,(R (R Z5071 u22 22) u84 84)⟩,⟨⟨Z926,(R (R (R Z5858 u50 50) u53 53) u117 117),Z926,Z926⟩,⟨Z2180,Z7232,Z2180,Z2180⟩,Z3593,(R Z5242 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5427 u53 53) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1379,(R Z6412 u28 28),Z1379,Z1379⟩,⟨Z2451,(R (R Z7690 u28 28) u88 88),Z2451,Z2451⟩,(R (R (R Z4240 u22 22) u53 53) u117 117)⟩,⟨⟨(R Z462 u12 12),Z5610,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1605,Z6734,Z1605,Z1605⟩,(R u126 (R u121 Z2992 121) 126),(R (R (R Z4933 u22 22) u53 53) u117 117)⟩,⟨⟨(R u7 Z719 7),(R (R Z5784 u53 53) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u38 Z1873 38),(R Z6961 u28 28),(R u38 Z1873 38),(R u38 Z1873 38)⟩,Z3373,(R Z5114 u84 84)⟩,⟨⟨(R (R Z1047 u22 22) u53 53),(R Z5988 u88 88),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨Z2245,Z7326,Z2245,Z2245⟩,Z3647,(R (R Z5278 u22 22) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5481,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1461,Z6484,Z1461,Z1461⟩,⟨(R u57 Z2522 57),(R Z7737 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z4419⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R Z5642 u50 50),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨(R u65 Z1689 65),Z6756,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z3048 121),Z5000⟩,⟨⟨(R u80 Z788 80),(R (R Z5805 u50 50) u107 107),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u7 Z1995 7),(R Z7084 u88 88),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3428,(R (R Z5160 u84 84) u107 107)⟩,⟨⟨Z1129,Z6056,Z1129,Z1129⟩,⟨(R u76 Z2283 76),Z7497,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3719,(R (R (R Z5303 u22 22) u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5361 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1235,Z6212,Z1235,Z1235⟩,⟨Z2347,(R Z7589 u28 28),Z2347,Z2347⟩,Z3854⟩,⟨⟨(R u71 Z326 71),(R (R Z5528 u53 53) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1547 u90 90),(R Z6560 u28 28),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7783,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,(R Z4614 u107 107)⟩,⟨⟨Z631,Z5692,Z631,Z631⟩,⟨Z1765,Z6823,Z1765,Z1765⟩,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z5042 u50 50)⟩,⟨⟨(R u65 Z853 65),Z5837,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u121 Z2126 121),Z7154,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3547,(R (R (R Z5218 u22 22) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5401 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1355,Z6352,Z1355,Z1355⟩,⟨Z2417,(R (R Z7633 u28 28) u88 88),Z2417,Z2417⟩,Z3886⟩,⟨⟨(R u65 Z418 65),Z5570,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1590,(R Z6652 u119 119),Z1590,Z1590⟩,(R u121 Z2953 121),(R (R Z4720 u53 53) u117 117)⟩,⟨⟨(R u80 Z681 80),(R (R Z5764 u53 53) u117 117),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R (R Z1839 u40 40) u52 52),Z6852,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,Z3324,(R Z5088 u84 84)⟩,⟨⟨(R Z964 u84 84),Z5868,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2187,(R Z7251 u28 28),Z2187,Z2187⟩,Z3610,(R Z5250 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5439 u53 53) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1388,Z6426,Z1388,Z1388⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z7699 u88 88),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,(R (R Z4279 u90 90) u107 107)⟩,⟨⟨(R u76 Z479 76),(R Z5617 u107 107),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z6739,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,(R u57 Z3019 57),Z4954⟩,⟨⟨(R u7 Z725 7),(R (R Z5790 u50 50) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z6993 u28 28),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,Z3384,(R Z5126 u84 84)⟩,⟨⟨Z1054,Z5998,Z1054,Z1054⟩,⟨Z2253,(R Z7355 u28 28),Z2253,Z2253⟩,Z3654,(R (R Z5286 u22 22) u50 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5488 u50 50),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6500 u88 88),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u116 Z2589 116),(R Z7742 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R (R Z4456 u53 53) u117 117)⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R (R Z5649 u53 53) u117 117),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R u65 Z1698 65),Z6761,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z3071,(R (R Z5017 u53 53) u117 117)⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R Z5810 u107 107),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z7099,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,Z3445,(R Z5171 u84 84)⟩,⟨⟨(R u7 Z1139 7),Z6068,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2289 u107 107),(R Z7516 u88 88),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3737,(R (R Z5321 u50 50) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5336 u53 53) u90 90) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1148 7),Z6120,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7525 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3760⟩,⟨⟨(R Z268 u22 22),(R (R Z5499 u53 53) u117 117),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1495,(R Z6518 u88 88),Z1495,Z1495⟩,⟨Z2625,(R Z7750 u28 28),Z2625,Z2625⟩,(R (R Z4500 u53 53) u117 117)⟩,⟨⟨(R u80 (R u76 Z589 76) 80),Z5670,(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨Z1712,(R Z6796 u28 28),Z1712,Z1712⟩,(R u116 Z3106 116),(R Z5024 u107 107)⟩,⟨⟨Z811,Z5818,Z811,Z811⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z7121 u88 88),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,Z3498,(R (R (R (R Z5179 u50 50) u53 53) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5382 u90 90) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1274 121),Z6244,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u126 Z2390 126),(R (R Z7596 u28 28) u119 119),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3862⟩,⟨⟨(R u71 Z331 71),Z5550,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1562,Z6588,Z1562,Z1562⟩,⟨(R Z2850 u56 56),Z7812,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z4666⟩,⟨⟨Z646,(R (R Z5704 u53 53) u117 117),Z646,Z646⟩,⟨Z1791,(R Z6836 u88 88),Z1791,Z1791⟩,(R (R Z3234 u61 61) u64 64),(R (R Z5053 u53 53) u117 117)⟩,⟨⟨Z897,(R (R Z5843 u53 53) u117 117),Z897,Z897⟩,⟨Z2151,Z7202,Z2151,Z2151⟩,Z3569,(R Z5230 u22 22)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5408 u53 53) u90 90) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1364 u28 28),Z6380,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2431,Z7654,Z2431,Z2431⟩,(R (R Z4124 u22 22) u84 84)⟩,⟨⟨(R u65 Z431 65),(R (R Z5583 u53 53) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1597,Z6692,Z1597,Z1597⟩,(R u121 Z2958 121),(R Z4916 u84 84)⟩,⟨⟨(R u80 Z692 80),Z5773,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u104 Z1851 104),Z6866,(R u104 Z1851 104),(R u104 Z1851 104)⟩,Z3341,(R Z5097 u84 84)⟩,⟨⟨Z971,Z5962,Z971,Z971⟩,⟨Z2202,Z7261,Z2202,Z2202⟩,Z3616,(R (R Z5268 u22 22) u107 107)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5469 u53 53) u117 117),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1393,(R Z6448 u119 119),Z1393,Z1393⟩,⟨(R u104 Z2482 104),(R Z7714 u88 88),(R u104 Z2482 104),(R u104 Z2482 104)⟩,(R Z4347 u50 50)⟩,⟨⟨(R Z514 u12 12),(R (R Z5628 u53 53) u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1654 u88 88) u128 128),Z6745,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,(R u57 Z3030 57),(R (R Z4975 u53 53) u117 117)⟩,⟨⟨(R u71 Z742 71),(R (R Z5796 u50 50) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u54 (R u38 Z1934 38) 54),Z7012,(R u54 (R u38 Z1934 38) 54),(R u54 (R u38 Z1934 38) 54)⟩,Z3412,(R Z5150 u84 84)⟩,⟨⟨Z1108,Z6008,Z1108,Z1108⟩,⟨(R Z2265 u12 12),Z7366,(R Z2265 u12 12),(R Z2265 u12 12)⟩,Z3672,(R (R (R Z5294 u22 22) u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5344 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1172 71),Z6172,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2326,Z7561,Z2326,Z2326⟩,Z3823⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z5505 u53 53) u117 117),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1499,(R Z6536 u28 28),Z1499,Z1499⟩,⟨(R u116 Z2649 116),(R Z7763 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R Z4556 u107 107)⟩,⟨⟨(R u76 Z596 76),(R Z5679 u107 107),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1758,Z6803,Z1758,Z1758⟩,(R u126 (R u121 Z3156 121) 126),Z5029⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5824 u50 50) u53 53) u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z2083,(R Z7130 u28 28),Z2083,Z2083⟩,Z3517,(R (R (R Z5189 u53 53) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5388 u90 90) u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 Z1280 121),(R Z6256 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2402,Z7605,Z2402,Z2402⟩,Z3868⟩,⟨⟨(R u7 Z337 7),(R Z5558 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1578,Z6614,Z1578,Z1578⟩,⟨(R u57 Z2945 57),(R Z7829 u119 119),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z4680 u50 50) u53 53) u117 117)⟩,⟨⟨Z651,(R (R Z5755 u50 50) u107 107),Z651,Z651⟩,⟨(R Z1816 u107 107),(R Z6842 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R Z3260 u128 128),(R (R (R Z5067 u22 22) u50 50) u84 84)⟩,⟨⟨(R Z913 u84 84),Z5852,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7217 u28 28),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3579,(R Z5239 u22 22)⟩⟩,⟨⟨⟨Z87,(R Z5422 u107 107),Z87,Z87⟩,⟨Z1372,Z6404,Z1372,Z1372⟩,⟨(R Z2448 u107 107),(R Z7677 u119 119),(R Z2448 u107 107),(R Z2448 u107 107)⟩,(R (R (R Z4174 u53 53) u84 84) u117 117)⟩,⟨⟨Z459,(R (R Z5594 u53 53) u117 117),Z459,Z459⟩,⟨Z1602,Z6725,Z1602,Z1602⟩,(R u121 Z2962 121),(R Z4927 u22 22)⟩,⟨⟨Z703,(R Z5778 u50 50),Z703,Z703⟩,⟨(R u116 (R u104 Z1861 104) 116),(R Z6880 u119 119),(R u116 (R u104 Z1861 104) 116),(R u116 (R u104 Z1861 104) 116)⟩,Z3355,(R (R Z5109 u50 50) u84 84)⟩,⟨⟨Z1023,Z5980,Z1023,Z1023⟩,⟨Z2242,Z7274,Z2242,Z2242⟩,Z3642,(R (R (R Z5273 u22 22) u53 53) u117 117)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R Z5477 u53 53) u107 107) u117 117),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u76 Z1439 76),Z6468,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u104 (R u80 Z2498 80) 104),(R Z7733 u28 28),(R u104 (R u80 Z2498 80) 104),(R u104 (R u80 Z2498 80) 104)⟩,Z4391⟩,⟨⟨(R Z545 u107 107),(R (R Z5634 u53 53) u117 117),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u1 Z1672 1),(R Z6753 u88 88),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z3034 57),Z4995⟩,⟨⟨(R u71 Z751 71),(R Z5801 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1990 7),Z7047,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3424,(R Z5155 u84 84)⟩,⟨⟨(R (R Z1126 u88 88) u118 118),Z6020,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2280,(R Z7491 u28 28),Z2280,Z2280⟩,Z3713,(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5348 u53 53) u90 90) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1205 u22 22) u56 56),(R Z6194 u28 28),(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨Z2344,(R Z7582 u88 88),Z2344,Z2344⟩,Z3835⟩,⟨⟨(R u7 Z317 7),(R (R Z5517 u53 53) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u126 Z1541 126),(R Z6548 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u116 Z2695 116),(R Z7775 u119 119),(R u116 Z2695 116),(R u116 Z2695 116)⟩,(R Z4596 u107 107)⟩,⟨⟨Z620,Z5686,Z620,Z620⟩,⟨Z1762,Z6814,Z1762,Z1762⟩,(R u126 Z3205 126),(R (R Z5038 u53 53) u117 117)⟩,⟨⟨(R u65 Z847 65),Z5831,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u121 Z2115 121),Z7146,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3524,(R (R Z5213 u22 22) u107 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5395 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6280,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2412,Z7619,Z2412,Z2412⟩,Z3882⟩,⟨⟨(R u1 Z392 1),Z5565,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1586,Z6632,Z1586,Z1586⟩,(R u121 Z2950 121),(R (R Z4716 u53 53) u117 117)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5760 u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1822,Z6848,Z1822,Z1822⟩,Z3321,(R (R (R Z5082 u50 50) u84 84) u90 90)⟩,⟨⟨Z938,(R (R (R Z5859 u50 50) u53 53) u117 117),Z938,Z938⟩,⟨Z2183,(R Z7242 u88 88),Z2183,Z2183⟩,Z3596,(R (R (R Z5243 u22 22) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5430,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1384,Z6416,Z1384,Z1384⟩,⟨(R Z2452 u107 107),(R (R Z7691 u28 28) u88 88),(R Z2452 u107 107),(R Z2452 u107 107)⟩,(R Z4255 u90 90)⟩,⟨⟨(R u76 Z467 76),(R (R Z5613 u53 53) u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1606,Z6735,Z1606,Z1606⟩,(R u126 (R u121 Z2996 121) 126),(R Z4935 u22 22)⟩,⟨⟨(R u7 Z720 7),(R (R Z5785 u53 53) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1897 u53 53),Z6965,(R Z1897 u53 53),(R Z1897 u53 53)⟩,Z3375,(R (R Z5121 u50 50) u84 84)⟩,⟨⟨(R Z1049 u53 53),(R Z5990 u28 28),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2247,Z7337,Z2247,Z2247⟩,Z3649,(R (R (R Z5279 u22 22) u50 50) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5482 u50 50),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1464,(R Z6492 u119 119),Z1464,Z1464⟩,⟨(R u121 Z2541 121),(R Z7738 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4420⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R (R Z5643 u53 53) u117 117),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u65 Z1692 65),Z6757,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z3055 121),(R Z5012 u107 107)⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R (R Z5806 u50 50) u107 107),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨(R u7 Z1996 7),Z7089,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3430,(R (R Z5163 u84 84) u107 107)⟩,⟨⟨(R u7 Z1132 7),(R Z6060 u88 88),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u76 Z2284 76),(R Z7502 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3725,(R (R (R Z5308 u22 22) u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5362 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u57 Z1239 57),Z6218,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2377 126),(R Z7590 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3858⟩,⟨⟨(R u71 Z327 71),Z5530,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1553,(R (R Z6568 u28 28) u119 119),Z1553,Z1553⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7791,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,(R Z4616 u107 107)⟩,⟨⟨Z632,(R (R (R Z5694 u50 50) u53 53) u117 117),Z632,Z632⟩,⟨Z1773,(R (R Z6829 u28 28) u88 88),Z1773,Z1773⟩,Z3211,(R (R (R Z5043 u50 50) u53 53) u117 117)⟩,⟨⟨(R u65 Z854 65),(R Z5838 u50 50),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u121 Z2128 121),Z7155,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3550,(R Z5223 u22 22)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5402 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1358,Z6356,Z1358,Z1358⟩,⟨Z2423,(R Z7637 u88 88),Z2423,Z2423⟩,(R Z3939 u107 107)⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5573 u50 50) u53 53) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1591,Z6660,Z1591,Z1591⟩,(R u121 Z2954 121),(R Z4906 u84 84)⟩,⟨⟨(R u80 Z682 80),Z5767,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u104 Z1845 104),Z6853,(R u104 Z1845 104),(R u104 Z1845 104)⟩,Z3325,(R Z5089 u84 84)⟩,⟨⟨(R Z966 u84 84),(R (R Z5871 u53 53) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2188,(R Z7253 u28 28),Z2188,Z2188⟩,Z3611,(R Z5251 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5445 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1389,Z6428,Z1389,Z1389⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z7705 u88 88),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,(R Z4283 u90 90)⟩,⟨⟨(R u76 Z481 76),(R Z5618 u107 107),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z6740,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,(R u57 Z3020 57),(R Z4960 u50 50)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5791 u107 107),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z6995 u28 28),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,Z3385,(R (R Z5132 u50 50) u84 84)⟩,⟨⟨(R Z1072 u117 117),Z6000,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2254,(R Z7356 u28 28),Z2254,Z2254⟩,Z3656,(R (R (R Z5288 u22 22) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5490 u53 53) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1476,(R Z6502 u88 88),Z1476,Z1476⟩,⟨(R u116 Z2590 116),(R Z7744 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,(R Z4478 u107 107)⟩,⟨⟨(R u80 (R u76 Z584 76) 80),Z5652,(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨(R u65 Z1700 65),(R Z6769 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),Z5019⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R (R (R Z5812 u53 53) u107 107) u117 117),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z7100,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,Z3446,(R (R Z5172 u50 50) u84 84)⟩,⟨⟨(R u7 Z1141 7),Z6092,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2295,(R Z7518 u88 88),Z2295,Z2295⟩,Z3754,(R (R (R Z5323 u53 53) u90 90) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z5339 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1149 7),(R Z6130 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7527 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3762⟩,⟨⟨Z290,Z5501,Z290,Z290⟩,⟨Z1496,(R Z6520 u88 88),Z1496,Z1496⟩,⟨Z2626,(R Z7751 u28 28),Z2626,Z2626⟩,Z4506⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z5671,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u38 Z1723 38),Z6799,(R u38 Z1723 38),(R u38 Z1723 38)⟩,(R u116 Z3117 116),(R (R (R Z5025 u53 53) u107 107) u117 117)⟩,⟨⟨(R u1 Z814 1),(R (R Z5819 u53 53) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z7122 u88 88),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,Z3500,(R (R Z5182 u50 50) u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5384 u50 50) u90 90) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u121 Z1276 121),Z6248,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2393 126),Z7597,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3863⟩,⟨⟨(R u71 Z332 71),(R (R Z5553 u50 50) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1566,Z6592,Z1566,Z1566⟩,⟨(R u57 Z2939 57),(R Z7814 u119 119),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4668⟩,⟨⟨Z647,Z5707,Z647,Z647⟩,⟨(R Z1813 u107 107),(R Z6839 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z3256,(R (R Z5059 u22 22) u84 84)⟩,⟨⟨Z909,Z5846,Z909,Z909⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7204 u88 88),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3570,(R (R (R Z5231 u22 22) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5411 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1365 u28 28),Z6386,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2435,Z7661,Z2435,Z2435⟩,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨Z436,Z5588,Z436,Z436⟩,⟨Z1598,(R Z6698 u119 119),Z1598,Z1598⟩,(R u121 Z2959 121),(R (R (R Z4917 u53 53) u84 84) u117 117)⟩,⟨⟨(R u80 Z693 80),(R Z5774 u50 50),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u104 Z1855 104),Z6870,(R u104 Z1855 104),(R u104 Z1855 104)⟩,Z3351,(R (R (R Z5098 u53 53) u84 84) u117 117)⟩,⟨⟨Z973,Z5964,Z973,Z973⟩,⟨Z2207,Z7262,Z2207,Z2207⟩,Z3618,(R Z5269 u22 22)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5474 u107 107),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u76 Z1426 76),(R Z6452 u88 88),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u104 Z2485 104),(R Z7715 u88 88),(R u104 Z2485 104),(R u104 Z2485 104)⟩,(R (R Z4354 u53 53) u117 117)⟩,⟨⟨(R Z515 u12 12),Z5630,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1659,(R Z6747 u119 119),Z1659,Z1659⟩,(R u57 Z3031 57),Z4978⟩,⟨⟨(R u71 Z745 71),(R Z5797 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u54 (R u38 Z1943 38) 54),Z7023,(R u54 (R u38 Z1943 38) 54),(R u54 (R u38 Z1943 38) 54)⟩,Z3413,(R (R Z5151 u50 50) u84 84)⟩,⟨⟨Z1119,Z6014,Z1119,Z1119⟩,⟨(R Z2266 u12 12),Z7370,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3707,(R Z5296 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5345 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1177 u88 88) u119 119),Z6184,(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,⟨Z2330,Z7572,Z2330,Z2330⟩,Z3824⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z5508,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u126 Z1530 126),(R Z6538 u28 28),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2665 u119 119),(R (R Z7765 u28 28) u119 119),(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z4564⟩,⟨⟨Z599,Z5682,Z599,Z599⟩,⟨(R Z1759 u102 102),(R Z6808 u28 28),(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u126 (R u121 Z3157 121) 126),(R Z5030 u50 50)⟩,⟨⟨(R u65 Z840 65),(R Z5826 u50 50),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u57 Z2086 57),(R Z7131 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3519,(R (R Z5200 u22 22) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5389 u90 90) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1282 u90 90),Z6260,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2404,Z7608,Z2404,Z2404⟩,Z3875⟩,⟨⟨(R u7 Z340 7),(R Z5560 u50 50),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1579,Z6618,Z1579,Z1579⟩,⟨(R u57 Z2947 57),Z7837,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4691 u50 50)⟩,⟨⟨Z652,(R Z5756 u107 107),Z652,Z652⟩,⟨(R Z1817 u107 107),(R Z6844 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R Z3261 u119 119) u128 128),(R (R Z5068 u22 22) u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5853 u50 50) u53 53) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2164,Z7221,Z2164,Z2164⟩,Z3589,(R Z5240 u22 22)⟩⟩,⟨⟨⟨Z88,Z5423,Z88,Z88⟩,⟨Z1373,(R Z6408 u88 88),Z1373,Z1373⟩,⟨(R Z2449 u107 107),(R (R Z7688 u28 28) u88 88),(R Z2449 u107 107),(R Z2449 u107 107)⟩,(R (R (R Z4176 u53 53) u84 84) u117 117)⟩,⟨⟨Z460,Z5596,Z460,Z460⟩,⟨Z1603,Z6727,Z1603,Z1603⟩,(R u121 Z2963 121),(R (R Z4931 u22 22) u50 50)⟩,⟨⟨Z705,(R (R Z5779 u53 53) u117 117),Z705,Z705⟩,⟨(R u116 (R u104 Z1863 104) 116),Z6926,(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,Z3357,(R (R (R Z5111 u53 53) u84 84) u117 117)⟩,⟨⟨(R Z1044 u22 22),Z5984,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2243,Z7275,Z2243,Z2243⟩,Z3644,(R Z5275 u22 22)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z5479 u107 107),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6472,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2507,(R Z7734 u28 28),Z2507,Z2507⟩,(R (R Z4408 u53 53) u117 117)⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z5636,(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u1 Z1677 1),(R Z6754 u28 28),(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R u121 Z3045 121),Z4997⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R (R Z5802 u50 50) u107 107),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R u7 Z1992 7),Z7049,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3425,(R (R Z5158 u84 84) u107 107)⟩,⟨⟨(R Z1127 u118 118),(R Z6028 u119 119),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u76 Z2281 76),Z7494,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3715,(R (R Z5301 u22 22) u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5355 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1206 u22 22) u56 56),(R Z6196 u28 28),(R (R Z1206 u22 22) u56 56),(R (R Z1206 u22 22) u56 56)⟩,⟨Z2345,(R Z7584 u88 88),Z2345,Z2345⟩,Z3837⟩,⟨⟨(R u71 Z324 71),(R Z5523 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u126 Z1542 126),(R Z6554 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7778,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,(R Z4602 u107 107)⟩,⟨⟨Z621,(R (R Z5689 u53 53) u117 117),Z621,Z621⟩,⟨(R Z1763 u102 102),Z6815,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u126 Z3206 126),Z5040⟩,⟨⟨(R u65 Z849 65),(R (R Z5833 u53 53) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u121 Z2117 121),Z7149,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3545,(R Z5214 u22 22)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5396 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6284,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2413,Z7620,Z2413,Z2413⟩,Z3883⟩,⟨⟨(R u1 Z398 1),(R Z5566 u50 50),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1588,Z6638,Z1588,Z1588⟩,(R u121 Z2951 121),(R (R Z4718 u53 53) u117 117)⟩,⟨⟨(R u80 Z679 80),Z5761,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1827,Z6849,Z1827,Z1827⟩,Z3322,(R (R (R (R Z5084 u53 53) u84 84) u90 90) u117 117)⟩,⟨⟨Z940,(R (R Z5864 u53 53) u117 117),Z940,Z940⟩,⟨Z2185,(R Z7244 u88 88),Z2185,Z2185⟩,Z3608,(R Z5248 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5435,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1385,Z6418,Z1385,Z1385⟩,⟨(R Z2453 u107 107),(R (R Z7693 u28 28) u88 88),(R Z2453 u107 107),(R Z2453 u107 107)⟩,(R Z4259 u90 90)⟩,⟨⟨(R u76 Z470 76),Z5615,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R Z6737 u88 88),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4946 u50 50) u90 90)⟩,⟨⟨(R u7 Z722 7),Z5788,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1919 u102 102),Z6976,(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z3378,(R (R (R Z5123 u53 53) u84 84) u117 117)⟩,⟨⟨Z1050,(R Z5992 u28 28),Z1050,Z1050⟩,⟨Z2248,(R Z7347 u88 88),Z2248,Z2248⟩,Z3651,(R (R (R (R Z5281 u22 22) u53 53) u107 107) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5484 u53 53) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z6494 u28 28) u88 88),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2542 121),(R (R Z7740 u28 28) u119 119),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4434 u107 107)⟩,⟨⟨(R u76 Z581 76),Z5646,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u65 Z1694 65),Z6758,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z3057 121),Z5013⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R (R (R Z5807 u53 53) u107 107) u117 117),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R u7 Z1997 7),(R Z7096 u88 88),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3441,(R (R Z5166 u50 50) u84 84)⟩,⟨⟨(R u7 Z1135 7),(R Z6062 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u76 Z2287 76),(R (R Z7512 u28 28) u88 88),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3729,(R (R (R Z5309 u22 22) u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5378 u53 53) u90 90) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u57 Z1242 57),Z6220,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2380 126),(R Z7591 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3859⟩,⟨⟨(R u71 Z328 71),Z5531,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1554,Z6576,Z1554,Z1554⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7799,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,(R Z4618 u107 107)⟩,⟨⟨Z635,(R Z5696 u50 50),Z635,Z635⟩,⟨Z1779,(R Z6832 u88 88),Z1779,Z1779⟩,Z3231,(R Z5046 u50 50)⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5839 u50 50) u53 53) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z2131 u107 107),Z7159,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3563,(R (R Z5226 u22 22) u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5403 u50 50) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1360,(R Z6360 u88 88),Z1360,Z1360⟩,⟨Z2426,(R Z7646 u28 28),Z2426,Z2426⟩,Z4067⟩,⟨⟨(R u65 Z422 65),(R Z5576 u50 50),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1592,Z6664,Z1592,Z1592⟩,(R u121 Z2955 121),(R Z4911 u84 84)⟩,⟨⟨Z683,(R Z5768 u50 50),Z683,Z683⟩,⟨Z1848,Z6856,Z1848,Z1848⟩,Z3326,(R Z5092 u84 84)⟩,⟨⟨(R Z967 u84 84),Z5956,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2194,(R Z7254 u28 28),Z2194,Z2194⟩,Z3613,(R (R (R Z5254 u22 22) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5446,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1390,Z6434,Z1390,Z1390⟩,⟨(R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64),(R Z7706 u88 88),(R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64)⟩,Z4315⟩,⟨⟨Z484,(R (R (R Z5621 u53 53) u107 107) u117 117),Z484,Z484⟩,⟨(R u80 Z1635 80),Z6741,(R u80 Z1635 80),(R u80 Z1635 80)⟩,(R u57 Z3021 57),Z4961⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R (R Z5792 u53 53) u107 107) u117 117),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1923 u117 117),(R Z6997 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3386,(R Z5133 u84 84)⟩,⟨⟨(R Z1073 u117 117),Z6002,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2256,(R Z7359 u28 28),Z2256,Z2256⟩,Z3661,(R Z5290 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5494 u50 50),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1484,(R Z6508 u88 88),Z1484,Z1484⟩,⟨(R u116 Z2602 116),(R Z7745 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z4482⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R Z5663 u107 107),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R u65 Z1701 65),Z6772,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z5021 u107 107)⟩,⟨⟨(R u80 Z800 80),(R (R (R Z5813 u53 53) u107 107) u117 117),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u71 Z2016 71),Z7101,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3447,(R Z5173 u84 84)⟩,⟨⟨(R u7 Z1143 7),(R Z6100 u119 119),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2310,(R Z7522 u28 28),Z2310,Z2310⟩,Z3756,(R Z5325 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20769 ok20769)
