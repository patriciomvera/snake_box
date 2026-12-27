import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s38096 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195211) (lf 108862657576996) (lf 155653)) (node (lf 56628540153895) (lf 1026904285038542872) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027399305) (lf 9150611991234194735176) (lf 14027399305) (lf 14027399305)) (node (lf 15504007367) (lf 138001058758704) (lf 15504007367) (lf 15504007367))) (node (node (lf 79791760605864921497911300) (lf 3441021) (lf 882809992917844030) (lf 79791760605864921497911300)) (node (lf 7449468971) (lf 1144034160575987752) (lf 7449468971) (lf 7449468971)) (node (lf 14027448519) (lf 1144037459111002208) (lf 14027448519) (lf 14027448519)) (node (lf 2105521) (lf 5460866824533992112136) (lf 2105521) (lf 2105521))) (node (node (lf 1543675923) (lf 12885426187) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 109963377180726) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967005335) (lf 16845537300) (lf 14967005335) (lf 14967005335)) (node (lf 893021) (lf 855785093397463048) (lf 893021) (lf 893021))) (node (node (lf 1269787) (lf 139646433312779) (lf 1269787) (lf 1269787)) (node (lf 14161600707) (lf 119860458373196) (lf 14161600707) (lf 14161600707)) (node (lf 12913288357382577569822) (lf 16845946950) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3293455) (lf 6272640663966070390804) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335431) (lf 3359067) (lf 13960151120) (lf 1335431)) (node (lf 26940786663433) (lf 1144008871808172072) (lf 26940786663433) (lf 26940786663433)) (node (lf 8043708269824413548682) (lf 981896876067078220) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1876169) (lf 138001461477438) (lf 1876169) (lf 1876169))) (node (node (lf 1155085) (lf 83565568262155) (lf 8191291228506517274698) (lf 1155085)) (node (lf 35737416605737) (lf 9150404810258172526636) (lf 35737416605737) (lf 35737416605737)) (node (lf 12396576851988690042896) (lf 1130493675550572552) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056437) (lf 7305577260705321746440) (lf 2056437) (lf 2056437))) (node (node (lf 14161240211) (lf 15033524320) (lf 14161240211) (lf 14161240211)) (node (lf 1564735) (lf 7822338321638029361206) (lf 1564735) (lf 1564735)) (node (lf 16711852185) (lf 1103473178237517846) (lf 16711852185) (lf 16711852185)) (node (lf 9445858999802391134396) (lf 7453151215494289850380) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 6375596059) (lf 9150359763266782461976) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182403) (lf 126458467762266) (lf 125908377182403) (lf 125908377182403)) (node (lf 9371954918371161129118) (lf 138001058660388) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3522845) (lf 855785094202769428) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630618117) (lf 3506533) (lf 7010528450110397169700) (lf 4630618117)) (node (lf 1417261) (lf 15033172008) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114897932) (lf 8265123246295321624660) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315693613) (lf 1103496270666399806) (lf 7315693613) (lf 7315693613))) (node (node (lf 647215) (lf 109960223064104) (lf 647215) (lf 647215)) (node (lf 450611) (lf 900814490588217388) (lf 450611) (lf 450611)) (node (lf 12470404363979179180050) (lf 1130514566271811592) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 2007269) (lf 7010456377123196321800) (lf 2007269) (lf 2007269))) (node (node (lf 116558434312324) (lf 918844284475113544) (lf 116558434312324) (lf 116558434312324)) (node (lf 1144019871287656606) (lf 981884781439172662) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 121510733373595) (lf 1130534358420930582) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105593) (lf 7010501415318493364236) (lf 2105593) (lf 2105593))) (node (node (lf 3422904355) (lf 139648178307096) (lf 3422904355) (lf 3422904355)) (node (lf 56629748359235) (lf 17046683754) (lf 56629748359235) (lf 56629748359235)) (node (lf 6913040483) (lf 1130500274633703462) (lf 6913040483) (lf 6913040483)) (node (lf 3260715) (lf 84672461881366) (lf 3260715) (lf 3260715)))) (node (node (node (lf 73735) (lf 3359091) (lf 936849888703545382) (lf 73735)) (node (lf 130304007577741) (lf 981896874993221672) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707800064226900869260) (lf 8486511200076538052698) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911055) (lf 1130517868967493702) (lf 16040911055) (lf 16040911055))) (node (node (lf 7600842271574581133446) (lf 918828891312324652) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512780695877238806) (lf 9371900847131911159852) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12544200348022960848916) (lf 1130500272888872972) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577781943) (lf 6125057697579801018376) (lf 16577781943) (lf 16577781943))) (node (node (lf 6715326495144419672198) (lf 1026937272333533268) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9445602264933595545776) (lf 123158187999296) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 761941) (lf 16443015204) (lf 761941) (lf 761941)) (node (lf 3514795) (lf 93468420816916) (lf 3514795) (lf 3514795))) (node (node (lf 55528357437477) (lf 9150503878454858579992) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535120437257) (lf 7822338331533634011208) (lf 44535120437257) (lf 44535120437257)) (node (lf 13134568224772871192612) (lf 1130534359494672422) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3277119) (lf 90170288537626) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 286731) (lf 3490125) (lf 107763280150566) (lf 286731)) (node (lf 88859811120682653817520134) (lf 9372062965723380514840) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 50033081294923) (lf 1117002666804592712) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911015) (lf 1130511270421233712) (lf 16040911015) (lf 16040911015))) (node (node (lf 900799099506311300) (lf 3359103) (lf 909834889216999492) (lf 900799099506311300)) (node (lf 11879702699) (lf 1117018059967332392) (lf 11879702699) (lf 11879702699)) (node (lf 14966972619) (lf 1144040757645885542) (lf 14966972619) (lf 14966972619)) (node (lf 1007735) (lf 6272523563778688778248) (lf 1007735) (lf 1007735))) (node (node (lf 3422740499) (lf 13690830855) (lf 3422740499) (lf 3422740499)) (node (lf 106115288719513) (lf 123157516910646) (lf 106115288719513) (lf 106115288719513)) (node (lf 1745097) (lf 101165002874900) (lf 1745097) (lf 1745097)) (node (lf 2056413) (lf 936849886690279432) (lf 2056413) (lf 2056413))) (node (node (lf 86871821664394) (lf 864774695634141208) (lf 86871821664394) (lf 86871821664394)) (node (lf 8338874188302428700867) (lf 13691076684) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321423) (lf 16846028880) (lf 15101321423) (lf 15101321423)) (node (lf 3227927) (lf 7305658332095684329492) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597579) (lf 3162463) (lf 108864805060676) (lf 1597579)) (node (lf 1333091880732491784) (lf 981884780365135912) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 981897982089117834) (lf 8486511192379956658252) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 61030076604459) (lf 134703731900490) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 95117487743109) (lf 954846692946640920) (lf 95117487743109) (lf 95117487743109)) (node (lf 11215908654132681342992) (lf 112161729380396) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101206735) (lf 1103478674856214536) (lf 15101206735) (lf 15101206735)) (node (lf 2056439) (lf 5682272789415183171592) (lf 2056439) (lf 2056439))) (node (node (lf 204821) (lf 15436177510) (lf 204821) (lf 204821)) (node (lf 11732417495893667069982) (lf 8486421108292781178934) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1794139) (lf 134702523662358) (lf 1794139) (lf 1794139)) (node (lf 69826438225983) (lf 6272586616372495335436) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10671579287) (lf 8043600154838469885976) (lf 10671579287) (lf 10671579287)) (node (lf 125908377215173) (lf 125359358771296) (lf 125908377215173) (lf 125908377215173)) (node (lf 1585320401457348688) (lf 1103490771363348516) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3309861) (lf 936849887495585812) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9463472261) (lf 3457383) (lf 7674638258362913259556) (lf 9463472261)) (node (lf 26941055082509) (lf 16643981352) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849541) (lf 8412724220483030745172) (lf 121509793849541) (lf 121509793849541)) (node (lf 1941677) (lf 1130534361105285182) (lf 1941677) (lf 1941677))) (node (node (lf 1302673) (lf 123154362794024) (lf 1302673) (lf 1302673)) (node (lf 12282388627) (lf 8265060173910305767468) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 1130525561388253192) (lf 14295916691) (lf 14295916691)) (node (lf 8121147495) (lf 90169080578056) (lf 8121147495) (lf 8121147495))) (node (node (lf 84022336846697872777953286) (lf 1117002668079775816) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1581121) (lf 9371954895824997842998) (lf 1581121) (lf 1581121)) (node (lf 9224371956933029609626) (lf 1130496975293464602) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17248821441) (lf 828759097855049740) (lf 17248821441) (lf 17248821441))) (node (node (lf 12013838499) (lf 8265006119719660945432) (lf 12013838499) (lf 12013838499)) (node (lf 12027736542807803314182) (lf 9150485886046581620800) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15504023779) (lf 1130507971215212582) (lf 15504023779) (lf 15504023779)) (node (lf 3211569) (lf 12349259798) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1122439) (lf 3375481) (lf 7674737338654227218470) (lf 1122439)) (node (lf 8707709976289488486564) (lf 1117004865827602472) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1695823) (lf 9150612001129799385178) (lf 1695823) (lf 1695823)) (node (lf 140203773452495) (lf 1130534361642156102) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5435957261) (lf 12214255623) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091751) (lf 8412724198492798189612) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832803989) (lf 1130511268005314572) (lf 14832803989) (lf 14832803989)) (node (lf 25233924214) (lf 6272640657369000624136) (lf 25233924214) (lf 25233924214))) (node (node (lf 153933305774088) (lf 1117012563684425818) (lf 153933305774088) (lf 153933305774088)) (node (lf 1153027620096901296) (lf 136352327729216) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 14832853197) (lf 16443064362) (lf 14832853197) (lf 14832853197)) (node (lf 3227913) (lf 107762072190996) (lf 3227913) (lf 3227913))) (node (node (lf 6778298373) (lf 8486457120597125791768) (lf 6778298373) (lf 6778298373)) (node (lf 13490512069) (lf 918844282260521032) (lf 13490512069) (lf 13490512069)) (node (lf 125909316706469) (lf 138001058709546) (lf 125909316706469) (lf 125909316706469)) (node (lf 3440961) (lf 107762474844186) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 548899) (lf 3342673) (lf 12349472816) (lf 548899)) (node (lf 127005875364007) (lf 918828887084204072) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829979607107) (lf 8265096220299510841420) (lf 58829979607107) (lf 58829979607107)) (node (lf 127008828350631) (lf 1130514568956166192) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 106507) (lf 3506559) (lf 936857586492899398) (lf 106507)) (node (lf 11745452199) (lf 136347495776296) (lf 11745452199) (lf 11745452199)) (node (lf 16040845519) (lf 1130484879457419272) (lf 16040845519) (lf 16040845519)) (node (lf 1007715) (lf 7674476113383164837896) (lf 1007715) (lf 1007715))) (node (node (lf 10134659219) (lf 14228185172) (lf 10134659219) (lf 10134659219)) (node (lf 105565532897432) (lf 136351656640566) (lf 105565532897432) (lf 105565532897432)) (node (lf 2040033) (lf 1130511268542185492) (lf 2040033) (lf 2040033)) (node (lf 2105565) (lf 7674755336560062316552) (lf 2105565) (lf 2105565))) (node (node (lf 1812111373) (lf 83569997578264) (lf 1812111373) (lf 1812111373)) (node (lf 46734412161093) (lf 123159530176596) (lf 46734412161093) (lf 46734412161093)) (node (lf 140202833862815) (lf 16846274670) (lf 140202833862815) (lf 140202833862815)) (node (lf 3424537) (lf 6494019607249497178132) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 130855037943876) (lf 7158066364012550996100)) (node (lf 10994736874783114616842) (lf 100062672109608) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 44535388921869) (lf 1026932872340865100) (lf 44535388921869) (lf 44535388921869)) (node (lf 109412288176133265261412394) (lf 134705074077790) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 774698310208405636) (lf 1035911486239457304) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879702701) (lf 125355869110316) (lf 11879702701) (lf 11879702701)) (node (lf 123709085556881) (lf 138001058430984) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056419) (lf 6493929528659879837704) (lf 2056419) (lf 2056419))) (node (node (lf 696341) (lf 1138794) (lf 696341) (lf 696341)) (node (lf 106115691372703) (lf 8043735279319965663286) (lf 106115691372703) (lf 106115691372703)) (node (lf 52232909905947) (lf 1103490770423824406) (lf 52232909905947) (lf 52232909905947)) (node (lf 140203773386943) (lf 12349177868) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14966579351) (lf 112160387203096) (lf 14966579351) (lf 14966579351)) (node (lf 125908377182341) (lf 139653010145376) (lf 125908377182341) (lf 125908377182341)) (node (lf 123710025212113) (lf 1103496268921569316) (lf 123710025212113) (lf 123710025212113)) (node (lf 3260711) (lf 7305793440084505690132) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000375941) (lf 3457387) (lf 909828290805055524) (lf 10000375941)) (node (lf 11068532859376786243596) (lf 105560230330408) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 121510062301381) (lf 9150611997831264501844) (lf 121510062301381) (lf 121510062301381)) (node (lf 1957999) (lf 1103496271069052996) (lf 1957999) (lf 1957999))) (node (node (lf 1433739) (lf 136348502523944) (lf 1433739) (lf 1433739)) (node (lf 169328146415636) (lf 9150503889449974857772) (lf 169328146415636) (lf 169328146415636)) (node (lf 14698569923) (lf 1130488178260787212) (lf 14698569923) (lf 14698569923)) (node (lf 7986798647) (lf 12349145096) (lf 7986798647) (lf 7986798647))) (node (node (lf 87421443301523) (lf 954875280517398604) (lf 87421443301523) (lf 87421443301523)) (node (lf 106115691421881) (lf 1035927976967716918) (lf 106115691421881) (lf 106115691421881)) (node (lf 6510321755) (lf 1130507970409906202) (lf 6510321755) (lf 6510321755)) (node (lf 3227907) (lf 936849886958714892) (lf 3227907) (lf 3227907))) (node (node (lf 15235080355) (lf 7822320290746845429784) (lf 15235080355) (lf 15235080355)) (node (lf 13893181639) (lf 954868681233039424) (lf 13893181639) (lf 13893181639)) (node (lf 15504007331) (lf 1130512369261789222) (lf 15504007331) (lf 15504007331)) (node (lf 3375413) (lf 114359276273686) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1122313) (lf 3473785) (lf 891813893100847152) (lf 1122313)) (node (lf 8707709976289488437388) (lf 1035944469373550632) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449747535) (lf 1117012562409242714) (lf 7449747535) (lf 7449747535)) (node (lf 2105583) (lf 1103512764146368586) (lf 2105583) (lf 2105583))) (node (node (lf 9731940489) (lf 918834384642424839) (lf 9731940489) (lf 9731940489)) (node (lf 135802102669479) (lf 1026915280154820652) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728711) (lf 1130514566540247052) (lf 1728711) (lf 1728711)) (node (lf 2039993) (lf 7674593206973476683784) (lf 2039993) (lf 2039993))) (node (node (lf 101715094462601) (lf 1117015861950873696) (lf 101715094462601) (lf 101715094462601)) (node (lf 5570601027) (lf 119860189937736) (lf 5570601027) (lf 5570601027)) (node (lf 1008927827197329612) (lf 2007224) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3195149) (lf 122055723565076) (lf 3195149) (lf 3195149))) (node (node (lf 94569074278532) (lf 8412697165899917639704) (lf 94569074278532) (lf 94569074278532)) (node (lf 13490512009) (lf 9150539933640156676168) (lf 13490512009) (lf 13490512009)) (node (lf 1892455) (lf 1130512369530224682) (lf 1892455) (lf 1892455)) (node (lf 3178821) (lf 7453250302382673575962) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204357) (lf 3424597) (lf 12752191550) (lf 1204357)) (node (lf 1035927981531652230) (lf 1026915279751708712) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99740291233317385788735498) (lf 9150539935839179931724) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1892581) (lf 1130525564072607792) (lf 1892581) (lf 1892581))) (node (node (lf 1155211) (lf 116557292929035) (lf 999913478834339920) (lf 1155211)) (node (lf 16040452263) (lf 8043600165833586163756) (lf 16040452263) (lf 16040452263)) (node (lf 53331750412361) (lf 16442785800) (lf 53331750412361) (lf 53331750412361)) (node (lf 811059) (lf 6124985639985762959368) (lf 811059) (lf 811059))) (node (node (lf 10403111059) (lf 14630469643) (lf 10403111059) (lf 10403111059)) (node (lf 1116998273120780440) (lf 864791191127326774) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 2039961) (lf 1130488178931875862) (lf 2039961) (lf 2039961)) (node (lf 2007229) (lf 81373255860236) (lf 2007229) (lf 2007229))) (node (node (lf 156136825323532) (lf 7527046284777389129752) (lf 156136825323532) (lf 156136825323532)) (node (lf 97926681079912863791333380) (lf 136353669906516) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140202699612367) (lf 1130496975964553252) (lf 140202699612367) (lf 140202699612367)) (node (lf 3375389) (lf 828759098391920660) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483101701) (lf 3375461) (lf 122059750096976) (lf 2483101701)) (node (lf 783720904639398026) (lf 13422362664) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 59928551661581) (lf 9371981929517390020684) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742821) (lf 1130511271360757822) (lf 7315742821) (lf 7315742821))) (node (node (lf 918828891447050372) (lf 94560953106443) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879686289) (lf 8412580083304722071596) (lf 11879686289) (lf 11879686289)) (node (lf 15101206673) (lf 1130511267736879112) (lf 15101206673) (lf 15101206673)) (node (lf 1859763) (lf 7305586267904576503816) (lf 1859763) (lf 1859763))) (node (node (lf 954846693886673028) (lf 16644137080) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 140200551833775) (lf 954863183674900534) (lf 140200551833775) (lf 140200551833775)) (node (lf 104576584825608357357961242) (lf 1103496267982045206) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249067257) (lf 111060070252556) (lf 17249067257) (lf 17249067257))) (node (node (lf 2617548835) (lf 125354526933016) (lf 2617548835) (lf 2617548835)) (node (lf 8412670170696942895236) (lf 15435907174) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15101305041) (lf 1130534359360454692) (lf 15101305041) (lf 15101305041)) (node (lf 3457321) (lf 7674737328758622568468) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13221666949) (lf 3260783) (lf 828759099599880230) (lf 13221666949)) (node (lf 95119232770189) (lf 1026930672914726952) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793800333) (lf 1117009263874359380) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438291535) (lf 1103512763743715396) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1695879) (lf 11543085063) (lf 1695879) (lf 1695879)) (node (lf 34638307680279) (lf 8412670155297269645356) (lf 34638307680279) (lf 34638307680279)) (node (lf 46734814781461) (lf 1103473177566429196) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114783975) (lf 111059801817096) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671562903) (lf 112159515033676) (lf 10671562903) (lf 10671562903)) (node (lf 141300197744817) (lf 109964048269376) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510321749) (lf 1130514567479771162) (lf 6510321749) (lf 6510321749)) (node (lf 3318163) (lf 828744804740546580) (lf 3318163) (lf 3318163))) (node (node (lf 1351717) (lf 9371846792941266337816) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 8412724209487914467392) (lf 1646665) (lf 1646665)) (node (lf 59930162274341) (lf 1130517866820010022) (lf 59930162274341) (lf 59930162274341)) (node (lf 3506485) (lf 882806692101259286) (lf 3506485) (lf 3506485)))) (node (node (node (lf 40134926016521) (lf 3219847) (lf 7305793455477668479024) (lf 40134926016521)) (node (lf 4228259887) (lf 1008926169741606952) (lf 4228259887) (lf 4228259887)) (node (lf 6375989319) (lf 1035951066711900256) (lf 6375989319) (lf 6375989319)) (node (lf 1941713) (lf 1103512764549021776) (lf 1941713) (lf 1941713))) (node (node (lf 14026940553) (lf 1026920777309929483) (lf 14026940553) (lf 14026940553)) (node (lf 105015642742935) (lf 1116987273641803820) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826967) (lf 1103512759985618956) (lf 1826967) (lf 1826967)) (node (lf 1007707) (lf 828759097586614280) (lf 1007707) (lf 1007707))) (node (node (lf 10268876937) (lf 125351439925259) (lf 10268876937) (lf 10268876937)) (node (lf 13624713411) (lf 13422641224) (lf 13624713411) (lf 13624713411)) (node (lf 69825364451407) (lf 16845881406) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162383) (lf 6493992585651732906004) (lf 3162383) (lf 3162383))) (node (node (lf 1026915284114751620) (lf 1008889886529028120) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646789) (lf 9371927884122838220872) (lf 1646789) (lf 1646789)) (node (lf 13208400242012121219142) (lf 1103512761998884906) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3260743) (lf 96768029491236) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 286725) (lf 3244363) (lf 114360215797796) (lf 286725)) (node (lf 56628540137507) (lf 9371972893730832941080) (lf 56628540137507) (lf 56628540137507)) (node (lf 14027399305) (lf 9371972920119112007752) (lf 14027399305) (lf 14027399305)) (node (lf 15504007335) (lf 1103486374122078256) (lf 15504007335) (lf 15504007335))) (node (node (lf 79791760605869320014209030) (lf 3473789) (lf 909831590682116158) (lf 79791760605869320014209030)) (node (lf 4228243495) (lf 1026943867054456872) (lf 4228243495) (lf 4228243495)) (node (lf 14966989007) (lf 9372063005305799114848) (lf 14966989007) (lf 14966989007)) (node (lf 1712305) (lf 5682227753418909384712) (lf 1712305) (lf 1712305))) (node (node (lf 1812111379) (lf 12886040640) (lf 1812111379) (lf 1812111379)) (node (lf 9076626847213796245654) (lf 112162400469046) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14966907031) (lf 1103472078591655956) (lf 14966907031) (lf 14966907031)) (node (lf 208915397443676) (lf 882806691161735176) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 6107160603) (lf 1144050654123114616) (lf 6107160603) (lf 6107160603)) (node (lf 15235342531) (lf 123158993305676) (lf 15235342531) (lf 15235342531)) (node (lf 15101321435) (lf 16443326538) (lf 15101321435) (lf 15101321435)) (node (lf 3326223) (lf 6494001592850987663380) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597575) (lf 3391835) (lf 14899675230) (lf 1597575)) (node (lf 26940786647049) (lf 12214255656) (lf 26940786647049) (lf 26940786647049)) (node (lf 927853687049044106) (lf 9150566957436944203852) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2040009) (lf 134703329247300) (lf 2040009) (lf 2040009))) (node (node (lf 24740152582149) (lf 10201686040) (lf 24740152582149) (lf 24740152582149)) (node (lf 35737416572945) (lf 9371765739143089799212) (lf 35737416572945) (lf 35737416572945)) (node (lf 12396644407632502292496) (lf 1103473177297993736) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007267) (lf 7453151213295266594824) (lf 2007267) (lf 2007267))) (node (node (lf 7748434236364146507923) (lf 15301640203) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823350956087) (lf 8043699250522946633782) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101141145) (lf 1130494776001740822) (lf 15101141145) (lf 15101141145)) (node (lf 2089087) (lf 7674512144379207122956) (lf 2089087) (lf 2089087))) (node (node (lf 4228112407) (lf 100065759117336) (lf 4228112407) (lf 4228112407)) (node (lf 117111747322053) (lf 14630600794) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843297) (lf 1103486373316771876) (lf 1843297) (lf 1843297)) (node (lf 3178789) (lf 882806691967041556) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483200005) (lf 3539301) (lf 828759099465662500) (lf 2483200005)) (node (lf 26941055131685) (lf 15301640232) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082885) (lf 8412697198885266473044) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315497005) (lf 1130517868430622782) (lf 7315497005) (lf 7315497005))) (node (node (lf 81605370723245044590002182) (lf 112159246352424) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 417827) (lf 9150485875051465343020) (lf 417827) (lf 417827)) (node (lf 1745107) (lf 1103496267042521096) (lf 1745107) (lf 1745107)) (node (lf 2007253) (lf 7231817306008113594376) (lf 2007253) (lf 2007253))) (node (node (lf 1237015) (lf 954873081225707592) (lf 1237015) (lf 1237015)) (node (lf 1144019871287591070) (lf 9150566945342316298294) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 122610245001371) (lf 16845586458) (lf 122610245001371) (lf 122610245001371)) (node (lf 17249018049) (lf 7453223273088327909388) (lf 17249018049) (lf 17249018049))) (node (node (lf 6644129827) (lf 7527136356769936703512) (lf 6644129827) (lf 6644129827)) (node (lf 56630151028807) (lf 139654620758136) (lf 56630151028807) (lf 56630151028807)) (node (lf 7181475939) (lf 101166210834470) (lf 7181475939) (lf 7181475939)) (node (lf 3309867) (lf 90170020102166) (lf 3309867) (lf 3309867)))) (node (node (node (lf 188423) (lf 3391859) (lf 1071957877524906022) (lf 188423)) (node (lf 103915460010125) (lf 1008918473160097832) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898132620) (lf 1008926170412744794) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040911023) (lf 1103503967784779846) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187857) (lf 94567060553772) (lf 1187857) (lf 1187857)) (node (lf 105015777091763) (lf 8265123224305089069100) (lf 105015777091763) (lf 105015777091763)) (node (lf 1531274456545656852) (lf 134702523580428) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 2023607) (lf 6272631650169745866760) (lf 2023607) (lf 2023607))) (node (node (lf 1253401) (lf 1008926172358901850) (lf 1253401) (lf 1253401)) (node (lf 1153027620231151800) (lf 125357211287616) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 761933) (lf 16845668388) (lf 761933) (lf 761933)) (node (lf 3383707) (lf 96766955749396) (lf 3383707) (lf 3383707))) (node (node (lf 2751766533) (lf 9371864807339775852568) (lf 2751766533) (lf 2751766533)) (node (lf 1477224663142137864) (lf 8043699260418551283784) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1603340847750348836) (lf 1103478677137915946) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3309887) (lf 91269800181786) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 548875) (lf 3178833) (lf 108862791794726) (lf 548875)) (node (lf 88859811120685952419553286) (lf 819749693805658152) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 50032947060803) (lf 1144024264971468872) (lf 50032947060803) (lf 50032947060803)) (node (lf 16577781959) (lf 1103490772168654896) (lf 16577781959) (lf 16577781959))) (node (node (lf 900803497552822404) (lf 3383707) (lf 936856486981271620) (lf 900803497552822404)) (node (lf 11879702695) (lf 1144039658134208552) (lf 11879702695) (lf 11879702695)) (node (lf 16040714443) (lf 1144050653250650218) (lf 16040714443) (lf 16040714443)) (node (lf 974947) (lf 6493884492663606050824) (lf 974947) (lf 974947))) (node (node (lf 5570224147) (lf 13690830859) (lf 5570224147) (lf 5570224147)) (node (lf 136902151184567) (lf 125356540198966) (lf 136902151184567) (lf 136902151184567)) (node (lf 2040021) (lf 138001058529300) (lf 2040021) (lf 2040021)) (node (lf 2056381) (lf 999900281473581064) (lf 2056381) (lf 2056381))) (node (node (lf 119857371897994) (lf 918817891967893528) (lf 119857371897994) (lf 119857371897994)) (node (lf 1613893) (lf 136353133035596) (lf 1613893) (lf 1613893)) (node (lf 17114603743) (lf 16443490398) (lf 17114603743) (lf 17114603743)) (node (lf 3277079) (lf 7453232284685629177876) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335443) (lf 3277151) (lf 111063828348996) (lf 1335443)) (node (lf 1400875) (lf 1008906378532012072) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 1008918473831350348) (lf 1679437) (lf 1679437)) (node (lf 58830516477995) (lf 138002266783818) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 112709673787525) (lf 981868290710913048) (lf 112709673787525) (lf 112709673787525)) (node (lf 11215908654132681310224) (lf 116559775957036) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 123709085556937) (lf 1130500272620437512) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023651) (lf 82472499068936) (lf 2023651) (lf 2023651))) (node (node (lf 5704458261) (lf 868359) (lf 5704458261) (lf 5704458261)) (node (lf 96114251527134608588390430) (lf 918834386655871030) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 52233044189211) (lf 138001058545686) (lf 52233044189211) (lf 52233044189211)) (node (lf 14093884496544902529118) (lf 90169349013516) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12819095707) (lf 819738702179123224) (lf 12819095707) (lf 12819095707)) (node (lf 125908377247941) (lf 126458870415456) (lf 125908377247941) (lf 125908377247941)) (node (lf 193520556818512) (lf 1130512369127571492) (lf 193520556818512) (lf 193520556818512)) (node (lf 3162407) (lf 999900282278887444) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000343173) (lf 3359083) (lf 855785095276511268) (lf 10000343173)) (node (lf 59926672416805) (lf 17046683688) (lf 59926672416805) (lf 59926672416805)) (node (lf 130305886871749) (lf 9150593983432754987092) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906676941) (lf 1103490773510832196) (lf 15906676941) (lf 15906676941))) (node (node (lf 1433745) (lf 125353386082344) (lf 1433745) (lf 1433745)) (node (lf 100067571941522) (lf 8412634126500250615852) (lf 100067571941522) (lf 100067571941522)) (node (lf 1794259) (lf 1103512759717183496) (lf 1794259) (lf 1794259)) (node (lf 8121147447) (lf 91268592222216) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256524826167014998022) (lf 1144024265575612488) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 175926223028272) (lf 8486529194683838267446) (lf 175926223028272) (lf 175926223028272)) (node (lf 9224362949183415074970) (lf 1130500273828397082) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162371) (lf 882806691430170636) (lf 3162371) (lf 3162371))) (node (node (lf 15235063971) (lf 8412580072309605793816) (lf 15235063971) (lf 15235063971)) (node (lf 12027736546106405347334) (lf 9371846814931498893376) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15369789635) (lf 1103489671985922086) (lf 15369789635) (lf 15369789635)) (node (lf 3244337) (lf 107762206408726) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1237127) (lf 3408249) (lf 828759099868315690) (lf 1237127)) (node (lf 8707655931444491223180) (lf 981901273039798312) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436465227) (lf 1035947768177016922) (lf 5436465227) (lf 5436465227)) (node (lf 140203773452463) (lf 1103496271471706186) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3288473609) (lf 12214255627) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091735) (lf 1008900881645305900) (lf 105015777091735) (lf 105015777091735)) (node (lf 14295802005) (lf 1103490769752735756) (lf 14295802005) (lf 14295802005)) (node (lf 25233924214) (lf 828753600028393480) (lf 25233924214) (lf 25233924214))) (node (node (lf 84122774184073) (lf 1144034161448697946) (lf 84122774184073) (lf 84122774184073)) (node (lf 1597507) (lf 139650862661696) (lf 1597507) (lf 1597507)) (node (lf 15101305045) (lf 16845717546) (lf 15101305045) (lf 15101305045)) (node (lf 3293449) (lf 108861583835156) (lf 3293449) (lf 3293449))) (node (node (lf 88255274378863047984037892) (lf 954846691000483864) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912455614601) (lf 9150503904843137646664) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676933) (lf 1130507971483648042) (lf 15906676933) (lf 15906676933)) (node (lf 3506497) (lf 108861986488346) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277139) (lf 107763951239216) (lf 77978150488493595035746308)) (node (lf 819750800901554310) (lf 954857684640038952) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99739700883462732043010058) (lf 8412670172889455689804) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407143297191) (lf 1103496269726875696) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 221195) (lf 3539327) (lf 1071965575314260038) (lf 221195)) (node (lf 12819226795) (lf 1144050653250650152) (lf 12819226795) (lf 12819226795)) (node (lf 8781650092566125297862) (lf 1103464381204840456) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1007699) (lf 5534689829625983565832) (lf 1007699) (lf 1007699))) (node (node (lf 10403094675) (lf 14227767307) (lf 10403094675) (lf 10403094675)) (node (lf 136352328261814) (lf 139650191573046) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843353) (lf 936830094608564244) (lf 1843353) (lf 1843353)) (node (lf 2105533) (lf 8191264170624869285896) (lf 2105533) (lf 2105533))) (node (node (lf 156136825372692) (lf 1116976278524985368) (lf 156136825372692) (lf 156136825372692)) (node (lf 55530505183301) (lf 125358553464916) (lf 55530505183301) (lf 55530505183301)) (node (lf 14967070927) (lf 1103473179177041956) (lf 14967070927) (lf 14967070927)) (node (lf 3490073) (lf 828755799856988180) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1089541) (lf 3440993) (lf 114362497499206) (lf 1089541)) (node (lf 10994736874783047434250) (lf 1116992771199516712) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 42336231399437) (lf 9150611993433217990732) (lf 42336231399437) (lf 42336231399437)) (node (lf 109412288167125515646877738) (lf 138003608961118) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 918813498284261508) (lf 83571944275992) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12953460911) (lf 11543593004) (lf 12953460911) (lf 12953460911)) (node (lf 14027432081) (lf 1103486371437723656) (lf 14027432081) (lf 14027432081)) (node (lf 2056403) (lf 828744803935240200) (lf 2056403) (lf 2056403))) (node (node (lf 117108257235091) (lf 16643981319) (lf 117108257235091) (lf 117108257235091)) (node (lf 140200686117047) (lf 8265096208204882935862) (lf 140200686117047) (lf 140200686117047)) (node (lf 52232909840411) (lf 1130512368188047382) (lf 52232909840411) (lf 52232909840411)) (node (lf 9445881521099734106334) (lf 104463000387596) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 14966841503) (lf 116558433779736) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172896167502018) (lf 15301689444) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15101321425) (lf 1130517866685792292) (lf 15101321425) (lf 15101321425)) (node (lf 3309863) (lf 7453367392674450538516) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074117765) (lf 3506539) (lf 936849888569327652) (lf 11074117765)) (node (lf 97318390292645) (lf 1116998268757737512) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724033677) (lf 9371972926716181774420) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438324327) (lf 1130517868833275972) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1695883) (lf 136348770959400) (lf 1695883) (lf 1695883)) (node (lf 20669825044) (lf 9371864818334892130348) (lf 20669825044) (lf 20669825044)) (node (lf 14698569875) (lf 16442818572) (lf 14698569875) (lf 14698569875)) (node (lf 17114800375) (lf 104462731952136) (lf 17114800375) (lf 17114800375))) (node (node (lf 100615582834835) (lf 981896878281670732) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115691421873) (lf 9371981917422762115126) (lf 106115691421873) (lf 106115691421873)) (node (lf 6241869909) (lf 1130511268944838682) (lf 6241869909) (lf 6241869909)) (node (lf 3252619) (lf 82473304375316) (lf 3252619) (lf 3252619))) (node (node (lf 12013887651) (lf 8043681219631762702360) (lf 12013887651) (lf 12013887651)) (node (lf 15503777987) (lf 9371900858127027437632) (lf 15503777987) (lf 15503777987)) (node (lf 1035953273856082082) (lf 1103492970520854566) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391797) (lf 122055857782806) (lf 3391797) (lf 3391797)))) (node (node (node (lf 40133852209157) (lf 3506553) (lf 909828291610361904) (lf 40133852209157)) (node (lf 1433647) (lf 116555346772008) (lf 1433647) (lf 1433647)) (node (lf 5302214727) (lf 1144034160576118874) (lf 5302214727) (lf 5302214727)) (node (lf 1958097) (lf 1130534361910591562) (lf 1958097) (lf 1958097))) (node (node (lf 11879456909) (lf 918834384642424843) (lf 11879456909) (lf 11879456909)) (node (lf 105015642841255) (lf 9150611975841031946284) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728663) (lf 1103496267310956556) (lf 1728663) (lf 1728663)) (node (lf 2056315) (lf 8191102041038283653128) (lf 2056315) (lf 2056315))) (node (node (lf 10268893321) (lf 1117015862219309152) (lf 10268893321) (lf 10268893321)) (node (lf 5033746499) (lf 123158724870216) (lf 5033746499) (lf 5033746499)) (node (lf 1826911) (lf 1507451) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 130851816718356) (lf 3244301) (lf 3244301))) (node (node (lf 125355869642914) (lf 9150566928849641881624) (lf 125355869642914) (lf 125355869642914)) (node (lf 14027399365) (lf 9371900862525073948744) (lf 14027399365) (lf 14027399365)) (node (lf 56631493189671) (lf 1130514568553513002) (lf 56631493189671) (lf 56631493189671)) (node (lf 3162439) (lf 936849887898239002) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335429) (lf 3473749) (lf 13154844740) (lf 1335429)) (node (lf 8486322024707295297670) (lf 1035922479140667432) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113813212455107) (lf 9371900864724097204300) (lf 113813212455107) (lf 113813212455107)) (node (lf 2040039) (lf 1103512762401538096) (lf 2040039) (lf 2040039))) (node (node (lf 1269899) (lf 119855827861515) (lf 1071971072872398928) (lf 1269899)) (node (lf 16040583343) (lf 8264961094718503436332) (lf 16040583343) (lf 16040583343)) (node (lf 53331750395977) (lf 9127813128) (lf 53331750395977) (lf 53331750395977)) (node (lf 679987) (lf 6493920521460625080328) (lf 679987) (lf 679987))) (node (node (lf 12013723795) (lf 14630871130) (lf 12013723795) (lf 12013723795)) (node (lf 136352328261784) (lf 7822320307239519846454) (lf 136352328261784) (lf 136352328261784)) (node (lf 15101239497) (lf 16442900502) (lf 15101239497) (lf 15101239497)) (node (lf 1941725) (lf 6124985642184786214924) (lf 1941725) (lf 1941725))) (node (node (lf 1302559) (lf 7822194189957278826520) (lf 1302559) (lf 1302559)) (node (lf 112713432342723) (lf 139652204838996) (lf 112713432342723) (lf 112713432342723)) (node (lf 140202699612319) (lf 1103478676735262756) (lf 140202699612319) (lf 140202699612319)) (node (lf 3391773) (lf 7231916391796985692180) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630585349) (lf 3391845) (lf 828753601907441700) (lf 4630585349)) (node (lf 95669055742090) (lf 13690830888) (lf 95669055742090) (lf 95669055742090)) (node (lf 100344827939109294114947140) (lf 1117004865827848268) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742797) (lf 1103490773108179006) (lf 7315742797) (lf 7315742797))) (node (node (lf 385041) (lf 1105960) (lf 385041) (lf 385041)) (node (lf 12953460881) (lf 7527172396562072010796) (lf 12953460881) (lf 12953460881)) (node (lf 8265082710607389065360) (lf 1103490769484300296) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1728691) (lf 7674521149379438624776) (lf 1728691) (lf 1728691))) (node (node (lf 116558434312338) (lf 17046683659) (lf 116558434312338) (lf 116558434312338)) (node (lf 140200551833759) (lf 9150539923744552026166) (lf 140200551833759) (lf 140200551833759)) (node (lf 104576584825608357357895706) (lf 1130517865746268182) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105599) (lf 114358605185036) (lf 2105599) (lf 2105599))) (node (node (lf 2885984291) (lf 126454038577176) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172895966150788) (lf 136354877866086) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17248821457) (lf 1103475378334548006) (lf 17248821457) (lf 17248821457)) (node (lf 3162411) (lf 7674755343157132083220) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221798021) (lf 3285391) (lf 855785095410728998) (lf 13221798021)) (node (lf 103915460059277) (lf 109958276907048) (lf 103915460059277) (lf 103915460059277)) (node (lf 130305886822541) (lf 1144030862041235540) (lf 130305886822541) (lf 130305886822541)) (node (lf 13503516619794991923246) (lf 1130534361507938372) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1433759) (lf 11543085067) (lf 1433759) (lf 1433759)) (node (lf 34638307581975) (lf 8486457131592242069548) (lf 34638307581975) (lf 34638307581975)) (node (lf 1531274456545771588) (lf 1130494775330652172) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 2089207) (lf 114358336749576) (lf 2089207) (lf 2089207))) (node (node (lf 12282175639) (lf 1117004867103031372) (lf 12282175639) (lf 12282175639)) (node (lf 106115557171377) (lf 112163071557696) (lf 106115557171377) (lf 106115557171377)) (node (lf 6510321741) (lf 1130517866014703642) (lf 6510321741) (lf 6510321741)) (node (lf 3326211) (lf 7231799298206673846292) (lf 3326211) (lf 3326211))) (node (node (lf 2751766563) (lf 8412634115505134338072) (lf 2751766563) (lf 2751766563)) (node (lf 44535120453701) (lf 1008911876761583680) (lf 44535120453701) (lf 44535120453701)) (node (lf 1603340847750594628) (lf 1103503965637296166) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3522869) (lf 7305793441184017317910) (lf 3522869) (lf 3522869)))) (node (node (node (lf 40134926082057) (lf 3375485) (lf 7453367408067613327408) (lf 40134926082057)) (node (lf 7449485359) (lf 1026940568519524392) (lf 7449485359) (lf 7449485359)) (node (lf 7449731143) (lf 9150621011627589025888) (lf 7449731143) (lf 7449731143)) (node (lf 1941681) (lf 1130534362313244752) (lf 1941681) (lf 1941681))) (node (node (lf 14027202705) (lf 1035927978913873974) (lf 14027202705) (lf 14027202705)) (node (lf 135802505322647) (lf 1144008871808679980) (lf 135802505322647) (lf 135802505322647)) (node (lf 2023623) (lf 1130534357749841932) (lf 2023623) (lf 2023623)) (node (lf 2089211) (lf 7231916385199915925512) (lf 2089211) (lf 2089211))) (node (node (lf 12416393365) (lf 1144039658134208523) (lf 12416393365) (lf 12416393365)) (node (lf 14161584323) (lf 136352864600136) (lf 14161584323) (lf 14161584323)) (node (lf 12913153249393756454942) (lf 16443277380) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211535) (lf 828752501322055700) (lf 3211535) (lf 3211535))) (node (node (lf 125355869642884) (lf 9150593950447406153752) (lf 125355869642884) (lf 125355869642884)) (node (lf 13490495625) (lf 8486511190180933402696) (lf 13490495625) (lf 13490495625)) (node (lf 13208400242012121219110) (lf 1130534359763107882) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3293511) (lf 12349374500) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 548869) (lf 3293515) (lf 96768163708966) (lf 548869)) (node (lf 88858040197222780681601030) (lf 1116976278525526040) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1646729) (lf 9150620998433449492552) (lf 1646729) (lf 1646729)) (node (lf 16577847527) (lf 1130507971886301232) (lf 16577847527) (lf 16577847527))) (node (node (lf 684626317392527492) (lf 3506557) (lf 936853188446388286) (lf 684626317392527492)) (node (lf 7449468967) (lf 123152416636968) (lf 7449468967) (lf 7449468967)) (node (lf 16040730831) (lf 1117018059967381604) (lf 16040730831) (lf 16040730831)) (node (lf 17248690353) (lf 76974940848136) (lf 17248690353) (lf 17248690353))) (node (node (lf 5570207763) (lf 13422878792) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651826838) (lf 116560447045686) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568218308758) (lf 1130494775867523092) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2105595) (lf 891813890416492552) (lf 2105595) (lf 2105595))) (node (node (lf 6107127827) (lf 774702701744554008) (lf 6107127827) (lf 6107127827)) (node (lf 14161633475) (lf 125358016593996) (lf 14161633475) (lf 14161633475)) (node (lf 140202833862875) (lf 16845979722) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162391) (lf 828753600833699860) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1204363) (lf 3440987) (lf 15973417070) (lf 1204363)) (node (lf 1333091880732508196) (lf 918834384642424872) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 981897982156300426) (lf 9371927886321861476428) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 136354878750920) (lf 134703463465030) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 5167751181) (lf 900803497418096664) (lf 5167751181) (lf 5167751181)) (node (lf 91880723694654925561987088) (lf 105564659515436) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12396644407632502259728) (lf 1130494775062216712) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007251) (lf 7674512142180183867400) (lf 2007251) (lf 2007251))) (node (node (lf 1220629) (lf 15301959780) (lf 1220629) (lf 1220629)) (node (lf 69823350956079) (lf 8265060179407863906358) (lf 69823350956079) (lf 69823350956079)) (node (lf 16711950489) (lf 1130496975025029142) (lf 16711950489) (lf 16711950489)) (node (lf 69826975227967) (lf 82472767504396) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 6375596055) (lf 7527091320773662916632) (lf 6375596055) (lf 6375596055)) (node (lf 125907840344261) (lf 136354072559706) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401457348688) (lf 1130507971080994852) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195173) (lf 891813891221798932) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630683653) (lf 3359079) (lf 7010555471708161441828) (lf 4630683653)) (node (lf 26941055131661) (lf 15435874344) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301387) (lf 981901274113589332) (lf 121510062301387) (lf 121510062301387)) (node (lf 1941733) (lf 1130525565012131902) (lf 1941733) (lf 1941733))) (node (node (lf 1187979) (lf 116557292929064) (lf 1187979) (lf 1187979)) (node (lf 417811) (lf 7822338316140471222316) (lf 417811) (lf 417811)) (node (lf 14698586323) (lf 1130517864806744072) (lf 14698586323) (lf 14698586323)) (node (lf 2023543) (lf 7453178234893030866952) (lf 2023543) (lf 2023543))) (node (node (lf 30238247673875) (lf 1026930675263766600) (lf 30238247673875) (lf 30238247673875)) (node (lf 9371810785588483047582) (lf 8412724203990356328502) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 9224371956933029675210) (lf 1130493676758532122) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105569) (lf 828753600296828940) (lf 2105569) (lf 2105569))) (node (node (lf 11208532131) (lf 7822284261949826400280) (lf 11208532131) (lf 11208532131)) (node (lf 12027628456416746422278) (lf 7527172407557188288576) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 6778806339) (lf 138001058676774) (lf 6778806339) (lf 6778806339)) (node (lf 3457325) (lf 91269531746326) (lf 3457325) (lf 3457325)))) (node (node (node (lf 319495) (lf 3424627) (lf 7305793449980110340134) (lf 319495)) (node (lf 130303739076749) (lf 1026932871938015272) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854107422429315212) (lf 9150593986731289870426) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718415) (lf 1130525565549002822) (lf 17114718415) (lf 17114718415))) (node (node (lf 1140957193) (lf 94567328989228) (lf 1140957193) (lf 1140957193)) (node (lf 101717107957927) (lf 8412697176895033917484) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295916741) (lf 1130507969470382092) (lf 14295916741) (lf 14295916741)) (node (lf 2039929) (lf 6493992579054663139336) (lf 2039929) (lf 2039929))) (node (node (lf 13745439023113) (lf 1008926172627337306) (lf 13745439023113) (lf 13745439023113)) (node (lf 1153027620231151792) (lf 126456722931776) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15101305051) (lf 16443031590) (lf 15101305051) (lf 15101305051)) (node (lf 3178761) (lf 12349243412) (lf 3178761) (lf 3178761))) (node (node (lf 6778331173) (lf 8043735262827291246616) (lf 6778331173) (lf 6778331173)) (node (lf 114912455614661) (lf 8265060189303468556360) (lf 114912455614661) (lf 114912455614661)) (node (lf 15369789637) (lf 1130500274902138922) (lf 15369789637) (lf 15369789637)) (node (lf 3350935) (lf 12349292570) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3211601) (lf 111061815083046) (lf 286739)) (node (lf 88859811120685952352403462) (lf 11543085096) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979623499) (lf 9372062992111659581512) (lf 58829979623499) (lf 58829979623499)) (node (lf 15503777959) (lf 1130512369932877872) (lf 15503777959) (lf 15503777959))) (node (node (lf 900803498022609030) (lf 3408255) (lf 999906881764573252) (lf 900803498022609030)) (node (lf 12819243183) (lf 126450951569448) (lf 12819243183) (lf 12819243183)) (node (lf 14966972615) (lf 1103458883646619656) (lf 14966972615) (lf 14966972615)) (node (lf 974931) (lf 828739306377019400) (lf 974931) (lf 974931))) (node (node (lf 3422773267) (lf 13691347020) (lf 3422773267) (lf 3422773267)) (node (lf 136901614297241) (lf 126456051843126) (lf 136901614297241) (lf 136901614297241)) (node (lf 1745049) (lf 1103486372243030036) (lf 1745049) (lf 1745049)) (node (lf 2105589) (lf 1071957875511640072) (lf 2105589) (lf 2105589))) (node (node (lf 119857170497674) (lf 954846689523728408) (lf 119857170497674) (lf 119857170497674)) (node (lf 55530236715075) (lf 139651667968076) (lf 55530236715075) (lf 55530236715075)) (node (lf 15101321375) (lf 16846143582) (lf 15101321375) (lf 15101321375)) (node (lf 3293463) (lf 7674593213570546450452) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597587) (lf 3318163) (lf 114362363281476) (lf 1597587)) (node (lf 10994466657705893576714) (lf 1026920777309929512) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 44535388921925) (lf 9150593979034708475980) (lf 44535388921925) (lf 44535388921925)) (node (lf 109412288176133265261609034) (lf 134704134553680) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 112711552868493) (lf 1008889888475185176) (lf 112711552868493) (lf 112711552868493)) (node (lf 11215908654132547092496) (lf 119858310889516) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 14027432137) (lf 134702523547656) (lf 14027432137) (lf 14027432137)) (node (lf 2023635) (lf 6051207670890045292552) (lf 2023635) (lf 2023635))) (node (node (lf 5704458261) (lf 1106026) (lf 5704458261) (lf 5704458261)) (node (lf 11732696719070564040734) (lf 9150503894947532996662) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 51133398278219) (lf 1130507970141470742) (lf 51133398278219) (lf 51133398278219)) (node (lf 14093884496544902529086) (lf 91268860657676) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14966579355) (lf 105563317338136) (lf 14966579355) (lf 14966579355)) (node (lf 117111747289221) (lf 15033253984) (lf 117111747289221) (lf 117111747289221)) (node (lf 193520556802128) (lf 1103492970386636836) (lf 193520556802128) (lf 193520556802128)) (node (lf 3211559) (lf 1071957876316946452) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074084997) (lf 3391851) (lf 882806693040783396) (lf 11074084997)) (node (lf 59926672416781) (lf 918839882200645672) (lf 59926672416781) (lf 59926672416781)) (node (lf 112713566560397) (lf 9371954912317672259668) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676909) (lf 1130512371275055172) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695889) (lf 125353654517800) (lf 1695889) (lf 1695889)) (node (lf 20669939748) (lf 8486421102795223040044) (lf 20669939748) (lf 20669939748)) (node (lf 1728707) (lf 1130534357481406472) (lf 1728707) (lf 1728707)) (node (lf 8523800679) (lf 93467615510536) (lf 8523800679) (lf 8523800679))) (node (node (lf 10256632915856673923078) (lf 954875280248963148) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 21475369022) (lf 1026920777712959542) (lf 21475369022) (lf 21475369022)) (node (lf 9224371956382669815962) (lf 134702523695130) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3187075) (lf 891813890684928012) (lf 3187075) (lf 3187075))) (node (node (lf 11476983971) (lf 9371810764144247308312) (lf 11476983971) (lf 11476983971)) (node (lf 12027736546106338197510) (lf 7822338327135587500096) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15369789603) (lf 1130511269750145062) (lf 15369789603) (lf 15369789603)) (node (lf 3309873) (lf 108861718052886) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1368199) (lf 3424633) (lf 855785096081817648) (lf 1368199)) (node (lf 8707709976289488486540) (lf 1008922871206674472) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436465223) (lf 9150621008329054142554) (lf 5436465223) (lf 5436465223)) (node (lf 1144045712428351662) (lf 1130517869235929162) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 5435957257) (lf 12214951990) (lf 5435957257) (lf 5435957257)) (node (lf 135802505339063) (lf 9150593961442522431532) (lf 135802505339063) (lf 135802505339063)) (node (lf 9003002017000365523092) (lf 1130512367516958732) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3080313) (lf 7231871349203642138632) (lf 3080313) (lf 3080313))) (node (node (lf 101715094462613) (lf 1035951068658057312) (lf 101715094462613) (lf 101715094462613)) (node (lf 4765294659) (lf 112163608428616) (lf 4765294659) (lf 4765294659)) (node (lf 15101305037) (lf 16443113520) (lf 15101305037) (lf 15101305037)) (node (lf 3326217) (lf 111060607123476) (lf 3326217) (lf 3326217))) (node (node (lf 125905692565667) (lf 9150539907251877609496) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646791) (lf 9371864833728054919240) (lf 1646791) (lf 1646791)) (node (lf 15369543845) (lf 1103489672254357546) (lf 15369543845) (lf 15369543845)) (node (lf 3522881) (lf 114359544709146) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1106053) (lf 3375445) (lf 108863462883376) (lf 1106053)) (node (lf 1035923583015338118) (lf 981879282806915112) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291179273090748661770) (lf 8486457149184428113996) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 135805189808295) (lf 1130517867491098672) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 352267) (lf 83571943604235) (lf 936859785516154954) (lf 352267)) (node (lf 16040452267) (lf 7527091331768779194412) (lf 16040452267) (lf 16040452267)) (node (lf 1712209) (lf 1130485978969063432) (lf 1712209) (lf 1712209)) (node (lf 1007667) (lf 81372987424776) (lf 1007667) (lf 1007667))) (node (node (lf 12013707411) (lf 14228217940) (lf 12013707411) (lf 12013707411)) (node (lf 1116998273120780440) (lf 7527136373262611120182) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 2040009) (lf 1130517865612050452) (lf 2040009) (lf 2040009)) (node (lf 2007277) (lf 8781587002582412951560) (lf 2007277) (lf 2007277))) (node (node (lf 156136825372684) (lf 94568200896536) (lf 156136825372684) (lf 156136825372684)) (node (lf 55531042054213) (lf 126458065109076) (lf 55531042054213) (lf 55531042054213)) (node (lf 17114587355) (lf 1130494776941264932) (lf 17114587355) (lf 17114587355)) (node (lf 3522841) (lf 7231889370199221420052) (lf 3522841) (lf 3522841)))) (node (node (node (lf 872488965) (lf 3490145) (lf 122059079008326) (lf 872488965)) (node (lf 96218878664867) (lf 1144014369366392872) (lf 96218878664867) (lf 96218878664867)) (node (lf 44535388872717) (lf 9371972922318135263308) (lf 44535388872717) (lf 44535388872717)) (node (lf 109412288176132714901618730) (lf 134706147819630) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 7527046280383705464964) (lf 1116976279532273688) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106114751766673) (lf 136350985551916) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101206729) (lf 1130507969201946632) (lf 15101206729) (lf 15101206729)) (node (lf 2056371) (lf 7010438362724686807048) (lf 2056371) (lf 2056371))) (node (node (lf 117108257235077) (lf 16644104312) (lf 117108257235077) (lf 117108257235077)) (node (lf 140200686117039) (lf 8412670160794827784246) (lf 140200686117039) (lf 140200686117039)) (node (lf 50033349713947) (lf 1103492969447112726) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445881521099734106302) (lf 107761535320076) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 999903581552459926) (lf 119856968712216) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 7822338331541218279556) (lf 136354743648356) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17248821471) (lf 1103503965503078436) (lf 17248821471) (lf 17248821471)) (node (lf 3326247) (lf 7674728321559367811092) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221601413) (lf 3162479) (lf 1071957877390688292) (lf 13221601413)) (node (lf 103915728511147) (lf 918844280247222312) (lf 103915728511147) (lf 103915728511147)) (node (lf 121510062301325) (lf 9150621005030519259220) (lf 121510062301325) (lf 121510062301325)) (node (lf 61030076833871) (lf 1103503967650562116) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1302663) (lf 139647037456424) (lf 1302663) (lf 1302663)) (node (lf 1499191) (lf 8043735273822407524396) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 16845471756) (lf 1744981) (lf 1744981)) (node (lf 2040055) (lf 107761266884616) (lf 2040055) (lf 2040055))) (node (node (lf 10268893331) (lf 1008918476045942860) (lf 10268893331) (lf 10268893331)) (node (lf 106115691389105) (lf 1144014369366818870) (lf 106115691389105) (lf 106115691389105)) (node (lf 6241869901) (lf 1130512368456482842) (lf 6241869901) (lf 6241869901)) (node (lf 3260675) (lf 6051207677487115059220) (lf 3260675) (lf 3260675))) (node (node (lf 15235113123) (lf 900803495471939608) (lf 15235113123) (lf 15235113123)) (node (lf 15503843527) (lf 8265123235300205346880) (lf 15503843527) (lf 15503843527)) (node (lf 1876069) (lf 1130514568285077542) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 828752501456273430) (lf 3424565) (lf 3424565)))) (node (node (node (lf 40134925950981) (lf 3539321) (lf 936849889374634032) (lf 40134925950981)) (node (lf 3288719403) (lf 1117009263874179112) (lf 3288719403) (lf 3288719403)) (node (lf 6375989323) (lf 9372063002007264231514) (lf 6375989323) (lf 6375989323)) (node (lf 1958065) (lf 1103503968455868496) (lf 1958065) (lf 1958065))) (node (node (lf 14026940557) (lf 954863182198259719) (lf 14026940557) (lf 14026940557)) (node (lf 105015642841239) (lf 9371972904725949218860) (lf 105015642841239) (lf 105015642841239)) (node (lf 1827015) (lf 1130517865075179532) (lf 1827015) (lf 1827015)) (node (lf 1040507) (lf 6494019600652427411464) (lf 1040507) (lf 1040507))) (node (node (lf 12416393367) (lf 1144037459715145824) (lf 12416393367) (lf 12416393367)) (node (lf 5570617411) (lf 125357748158536) (lf 5570617411) (lf 5570617411)) (node (lf 69825498701915) (lf 2056376) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293453) (lf 6125057704176870785044) (lf 3293453) (lf 3293453))) (node (node (lf 1026915284114751620) (lf 9371927857734559154200) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027399365) (lf 8265123239698251857992) (lf 14027399365) (lf 14027399365)) (node (lf 61029808136231) (lf 1130517867088445482) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211591) (lf 91270471270436) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597573) (lf 3490133) (lf 13289062470) (lf 1597573)) (node (lf 26940786663461) (lf 94565113888808) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410416455883) (lf 8265123241897275113548) (lf 120410416455883) (lf 120410416455883)) (node (lf 1892553) (lf 1130534360165761072) (lf 1892553) (lf 1892553))) (node (node (lf 1400971) (lf 126452897726475) (lf 7674755369545411149892) (lf 1400971)) (node (lf 8781505959783715651750) (lf 8412535047308448284716) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750363153) (lf 16845438984) (lf 53331750363153) (lf 53331750363153)) (node (lf 13651140118577370775602) (lf 828743704423596040) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 14161207443) (lf 15033491552) (lf 14161207443) (lf 14161207443)) (node (lf 12953559213) (lf 8265042165009354391606) (lf 12953559213) (lf 12953559213)) (node (lf 15101239449) (lf 16845553686) (lf 15101239449) (lf 15101239449)) (node (lf 1941693) (lf 828743704692031500) (lf 1941693) (lf 1941693))) (node (node (lf 2080595991) (lf 8412490000317058220056) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289283) (lf 123159932829786) (lf 117111747289283) (lf 117111747289283)) (node (lf 17114587343) (lf 1130500274499485732) (lf 17114587343) (lf 17114587343)) (node (lf 3440925) (lf 7305703368091958116372) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409392645) (lf 3424613) (lf 6494019616045590200356) (lf 1409392645)) (node (lf 94569476931722) (lf 14227767336) (lf 94569476931722) (lf 94569476931722)) (node (lf 100344827939109294114947084) (lf 1144026463994724428) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742765) (lf 1130512370872401982) (lf 7315742765) (lf 7315742765))) (node (node (lf 647185) (lf 327691) (lf 647185) (lf 647185)) (node (lf 864788446912544912) (lf 8265042159511796252716) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728595) (lf 1130512367248523272) (lf 1728595) (lf 1728595)) (node (lf 9224480056518695862450) (lf 8191029983444245594120) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 954846693886673028) (lf 17046790270) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 864796144030826654) (lf 8265123229802647207990) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 104576584816600607743361050) (lf 1130525562327777302) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17249067233) (lf 6125057699778824273932) (lf 17249067233) (lf 17249067233))) (node (node (lf 2886000675) (lf 10201415704) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172896167501956) (lf 139653412798566) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1153045214564942032) (lf 1130496976098770982) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3195179) (lf 8191264177221939052564) (lf 3195179) (lf 3195179)))) (node (node (node (lf 7231862348606289805445) (lf 3309935) (lf 882806693175001126) (lf 7231862348606289805445)) (node (lf 97318390243469) (lf 1117002666804314152) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132676) (lf 9372062998708729348180) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13503584176538181550126) (lf 1130514570432561222) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1695903) (lf 11543863340) (lf 1695903) (lf 1695903)) (node (lf 65425170161703) (lf 954857686116761644) (lf 65425170161703) (lf 65425170161703)) (node (lf 1531274456545771540) (lf 1130496974353940492) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 17114783927) (lf 122054918258696) (lf 17114783927) (lf 17114783927))) (node (node (lf 12282159251) (lf 1008922873824018516) (lf 12282159251) (lf 12282159251)) (node (lf 141300197695665) (lf 116561118134336) (lf 141300197695665) (lf 141300197695665)) (node (lf 794717) (lf 1130525562596212762) (lf 794717) (lf 794717)) (node (lf 3350935) (lf 90169885884436) (lf 3350935) (lf 3350935))) (node (node (lf 6778298403) (lf 8486421091800106762264) (lf 6778298403) (lf 6778298403)) (node (lf 40136939708425) (lf 9150593972437638709312) (lf 40136939708425) (lf 40136939708425)) (node (lf 1603340847750594596) (lf 1130525563401519142) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3359031) (lf 7674728322658879438870) (lf 3359031) (lf 3359031)))) (node (node (node (lf 79790579942186610048679940) (lf 3391869) (lf 7674728336952530599984) (lf 79790579942186610048679940)) (node (lf 3154468903) (lf 119853881704488) (lf 3154468903) (lf 3154468903)) (node (lf 7449862223) (lf 9371981940512506298464) (lf 7449862223) (lf 7449862223)) (node (lf 15906513073) (lf 1103512765488545886) (lf 15906513073) (lf 15906513073))) (node (node (lf 936845489248239752) (lf 1116992772475125814) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 7010591510958326464662) (lf 9372062976718496792620) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1630359) (lf 1130488178797658132) (lf 1630359) (lf 1630359)) (node (lf 2056411) (lf 7305703361494888349704) (lf 2056411) (lf 2056411))) (node (node (lf 12416393353) (lf 1117019160754192486) (lf 12416393353) (lf 12416393353)) (node (lf 15235326147) (lf 139651399532616) (lf 15235326147) (lf 15235326147)) (node (lf 105785658228184424664121374) (lf 16845930564) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244303) (lf 7305649324896429572116) (lf 3244303) (lf 3244303))) (node (node (lf 1368103) (lf 9371954879332323426328) (lf 1368103) (lf 1368103)) (node (lf 13490495625) (lf 9371954905720602493000) (lf 13490495625) (lf 13490495625)) (node (lf 13208400238163494748198) (lf 134702523875376) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3342663) (lf 104464611000356) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155659) (lf 3391821) (lf 12349390886) (lf 155659)) (node (lf 88859811084653856798556166) (lf 1143997876692402200) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 9371981927318366765128) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 1103489672657010736) (lf 16040911047) (lf 16040911047))) (node (node (lf 7379382255801213173892) (lf 3539325) (lf 891820490707484740) (lf 7379382255801213173892)) (node (lf 7449600047) (lf 1117015860944044072) (lf 7449600047) (lf 7449600047)) (node (lf 13893198023) (lf 1144039658134257764) (lf 13893198023) (lf 13893198023)) (node (lf 1153052362329948336) (lf 6051162634893771505672) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 1812127763) (lf 13422911560) (lf 1812127763) (lf 1812127763)) (node (lf 9076653868811560468630) (lf 119858981978166) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843413) (lf 134702523645972) (lf 1843413) (lf 1843413)) (node (lf 2056429) (lf 909828288926007304) (lf 2056429) (lf 2056429))) (node (node (lf 10404368998033136959498) (lf 10200875032) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 15235375299) (lf 126457528238156) (lf 15235375299) (lf 15235375299)) (node (lf 123710025195679) (lf 16443375696) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211543) (lf 7231871355800711905300) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335435) (lf 3490139) (lf 107764890763326) (lf 1335435)) (node (lf 1333091880732508168) (lf 954863182198259752) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 981896882577490058) (lf 8412724216084984234060) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 59930564976683) (lf 138001998348358) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 81000834017446539126980612) (lf 918817895927611416) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11215841098488869093392) (lf 109962706092076) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14027448525) (lf 1130496974085505032) (lf 14027448525) (lf 14027448525)) (node (lf 2007219) (lf 8781316786604770230280) (lf 2007219) (lf 2007219))) (node (node (lf 172051) (lf 15435874315) (lf 172051) (lf 172051)) (node (lf 69823350956063) (lf 8412634131997808754742) (lf 69823350956063) (lf 69823350956063)) (node (lf 1117015867118911640) (lf 1103478675795738646) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 69826975096895) (lf 6051207673089068548108) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 6375858207) (lf 7822239225953552613400) (lf 6375858207) (lf 6375858207)) (node (lf 112713432342661) (lf 139652607492186) (lf 112713432342661) (lf 112713432342661)) (node (lf 193520556818524) (lf 1103489671851704356) (lf 193520556818524) (lf 193520556818524)) (node (lf 3227941) (lf 909828289731313684) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630814725) (lf 3408231) (lf 7453277329477995986980) (lf 4630814725)) (node (lf 24741897609229) (lf 868392) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082829) (lf 9150566961834990714964) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941709) (lf 1103512763341062206) (lf 1941709) (lf 1941709))) (node (node (lf 1187975) (lf 116553870016523) (lf 1187975) (lf 1187975)) (node (lf 12282388643) (lf 8043699245025388494892) (lf 12282388643) (lf 12282388643)) (node (lf 14295916739) (lf 1103503963624030216) (lf 14295916739) (lf 14295916739)) (node (lf 8523817079) (lf 8191047997842755108872) (lf 8523817079) (lf 8523817079))) (node (node (lf 30238650343447) (lf 1117002667811340360) (lf 30238650343447) (lf 30238650343447)) (node (lf 1144019320927797406) (lf 9150593966940080570422) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 9224371956933029675162) (lf 1130494776270176282) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105537) (lf 828755799320117260) (lf 2105537) (lf 2105537))) (node (node (lf 11476967587) (lf 8043645190834743672856) (lf 11476967587) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 900825485704495168) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7181492323) (lf 1103486373450989606) (lf 7181492323) (lf 7181492323)) (node (lf 3178801) (lf 96767089967126) (lf 3178801) (lf 3178801)))) (node (node (node (lf 581639) (lf 3252619) (lf 7674728331454972461094) (lf 581639)) (node (lf 6936768500368374268044) (lf 112157300195368) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898083468) (lf 9371954915616207143002) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718383) (lf 1103512763877933126) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288473613) (lf 1116987274916986924) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957911) (lf 981879283881033772) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832804037) (lf 1103489670241091596) (lf 14832804037) (lf 14832804037)) (node (lf 25233924214) (lf 828752500516749320) (lf 25233924214) (lf 25233924214))) (node (node (lf 153933305790484) (lf 119856096428122) (lf 153933305790484) (lf 153933305790484)) (node (lf 1153027620231119024) (lf 12885770304) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 14832853205) (lf 16845684774) (lf 14832853205) (lf 14832853205)) (node (lf 3211529) (lf 104463537258516) (lf 3211529) (lf 3211529))) (node (node (lf 6778363941) (lf 8412670144302153367576) (lf 6778363941) (lf 6778363941)) (node (lf 13490512069) (lf 8412634141893413404744) (lf 13490512069) (lf 13490512069)) (node (lf 15369789605) (lf 101166479269930) (lf 15369789605) (lf 15369789605)) (node (lf 3408193) (lf 104463939911706) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548883) (lf 3244369) (lf 114360350015526) (lf 548883)) (node (lf 127005875298467) (lf 864785690750451752) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979639883) (lf 8043735291414593568844) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407143526599) (lf 1103492971191943216) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1138699) (lf 3473791) (lf 1071964475802632260) (lf 1138699)) (node (lf 16040468655) (lf 1117019159478976552) (lf 16040468655) (lf 16040468655)) (node (lf 16040714439) (lf 1130480481410842632) (lf 16040714439) (lf 16040714439)) (node (lf 974899) (lf 7453115184498247565320) (lf 974899) (lf 974899))) (node (node (lf 5570256915) (lf 14227767303) (lf 5570256915) (lf 5570256915)) (node (lf 136902151184537) (lf 12214681654) (lf 136902151184537) (lf 136902151184537)) (node (lf 1843401) (lf 1103489670777962516) (lf 1843401) (lf 1843401)) (node (lf 2105581) (lf 8191210127429340741640) (lf 2105581) (lf 2105581))) (node (node (lf 981871590588432522) (lf 1026904284635398168) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 55530505150531) (lf 119860995244116) (lf 55530505150531) (lf 55530505150531)) (node (lf 140202833862863) (lf 16443621486) (lf 140202833862863) (lf 140202833862863)) (node (lf 3408153) (lf 8781397857995132813332) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1597603) (lf 3342687) (lf 122058944790596) (lf 1597603)) (node (lf 90068884478223274941366282) (lf 1035927976698888232) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132727140427) (lf 9371954907919625748556) (lf 51132727140427) (lf 51132727140427)) (node (lf 109412288176133265261609002) (lf 138002669437008) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 112711552835717) (lf 1026904286984699928) (lf 112711552835717) (lf 112711552835717)) (node (lf 106114751783085) (lf 123156845821996) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101206733) (lf 101164197568520) (lf 15101206733) (lf 15101206733)) (node (lf 2023603) (lf 6124994647185017716744) (lf 2023603) (lf 2023603))) (node (node (lf 172037) (lf 868363) (lf 172037) (lf 172037)) (node (lf 106115691372719) (lf 9371864823832450269238) (lf 106115691372719) (lf 106115691372719)) (node (lf 51133398212635) (lf 1103489670912180246) (lf 51133398212635) (lf 51133398212635)) (node (lf 14093884496544902398014) (lf 96766418878476) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12819095703) (lf 109961363914776) (lf 12819095703) (lf 12819095703)) (node (lf 125907840311429) (lf 136354475212896) (lf 125907840311429) (lf 125907840311429)) (node (lf 15101321437) (lf 1130514568150859812) (lf 15101321437) (lf 15101321437)) (node (lf 3227943) (lf 7305766418486741418004) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221568645) (lf 3441003) (lf 891813892295540772) (lf 13221568645)) (node (lf 59926403915789) (lf 1026926274868150312) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793849485) (lf 1026937270387376212) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906480301) (lf 1103492972534120516) (lf 15906480301) (lf 15906480301))) (node (node (lf 1302667) (lf 126452897726504) (lf 1302667) (lf 1302667)) (node (lf 20669939732) (lf 918828889097732140) (lf 20669939732) (lf 20669939732)) (node (lf 1728659) (lf 1130485979237498892) (lf 1728659) (lf 1728659)) (node (lf 8523800631) (lf 96766150443016) (lf 8523800631) (lf 8523800631))) (node (node (lf 10256632915856606773254) (lf 954875276826345483) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 21475369008) (lf 9371972910223507357750) (lf 21475369008) (lf 21475369008)) (node (lf 1810525) (lf 138001058578458) (lf 1810525) (lf 1810525)) (node (lf 3195139) (lf 909828289194442764) (lf 3195139) (lf 3195139))) (node (node (lf 12013854883) (lf 7527172385566955733016) (lf 12013854883) (lf 12013854883)) (node (lf 113812943986883) (lf 9150503900445091135552) (lf 113812943986883) (lf 113812943986883)) (node (lf 15504007363) (lf 1103490771497566246) (lf 15504007363) (lf 15504007363)) (node (lf 3326257) (lf 111060741341206) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1630343) (lf 3449251) (lf 882806693846089776) (lf 1630343)) (node (lf 8707709974640019669132) (lf 1026937269984591912) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6376005711) (lf 9371981937213971415130) (lf 6376005711) (lf 6376005711)) (node (lf 1958125) (lf 1130525565817438282) (lf 1958125) (lf 1958125))) (node (node (lf 5436219409) (lf 900819990092513334) (lf 5436219409) (lf 5436219409)) (node (lf 101717107859607) (lf 8486529189186280128556) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827027) (lf 1103492968776024076) (lf 1827027) (lf 1827027)) (node (lf 17249018041) (lf 7305658325498614562824) (lf 17249018041) (lf 17249018041))) (node (node (lf 10268893333) (lf 123152416636939) (lf 10268893333) (lf 10268893333)) (node (lf 5033730115) (lf 116561655005256) (lf 5033730115) (lf 5033730115)) (node (lf 14832804045) (lf 16845766704) (lf 14832804045) (lf 14832804045)) (node (lf 3178765) (lf 114359142055956) (lf 3178765) (lf 3178765))) (node (node (lf 125905692565637) (lf 9371900836136794882072) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490512009) (lf 954873079279550536) (lf 13490512009) (lf 13490512009)) (node (lf 9003074083391570215076) (lf 1130511270018580522) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3547567) (lf 828752501724708890) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3391829) (lf 114361021104176) (lf 1138821)) (node (lf 1035927981061849222) (lf 1008900880973791272) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291233317385855918090) (lf 954875278302806092) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9076870067985174806694) (lf 1103503966308384816) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 614411) (lf 1138695) (lf 999910180299456586) (lf 614411)) (node (lf 12819226791) (lf 7822239236948668891180) (lf 12819226791) (lf 12819226791)) (node (lf 44535523156041) (lf 1130488177992351752) (lf 44535523156041) (lf 44535523156041)) (node (lf 811091) (lf 6051198663690790535176) (lf 811091) (lf 811091))) (node (node (lf 14161191059) (lf 14630838362) (lf 14161191059) (lf 14161191059)) (node (lf 136351858475160) (lf 7822284278442500816950) (lf 136351858475160) (lf 136351858475160)) (node (lf 1646745) (lf 1130534358286712852) (lf 1646745) (lf 1646745)) (node (lf 2007261) (lf 8781650052977196253192) (lf 2007261) (lf 2007261))) (node (node (lf 1279072873453092876) (lf 7084324427007554584600) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 55531042086981) (lf 14227947604) (lf 55531042086981) (lf 55531042086981)) (node (lf 14967070879) (lf 1103475378200330276) (lf 14967070879) (lf 14967070879)) (node (lf 3195163) (lf 7305676346494193844244) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 114362765934666) (lf 1409359877)) (node (lf 783720904639398026) (lf 12885426216) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 59928820162573) (lf 1035940071595622476) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941613) (lf 1103489673596534846) (lf 1941613) (lf 1941613))) (node (node (lf 918828891648401546) (lf 1143997877296545816) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12953460909) (lf 139649520484396) (lf 12953460909) (lf 12953460909)) (node (lf 14027399313) (lf 1103489669972656136) (lf 14027399313) (lf 14027399313)) (node (lf 1859795) (lf 7231799291609604079624) (lf 1859795) (lf 1859795))) (node (node (lf 83572884127876) (lf 16643981323) (lf 83572884127876) (lf 83572884127876)) (node (lf 140200686117023) (lf 8486457137089800208438) (lf 140200686117023) (lf 140200686117023)) (node (lf 104576584825608357357961290) (lf 1130514567211335702) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9445881521099733975230) (lf 108861046964236) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1335331) (lf 123155503644696) (lf 1335331) (lf 1335331)) (node (lf 8412634141899923931268) (lf 139653278580836) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 141302345490641) (lf 1130525563267301412) (lf 141302345490641) (lf 141302345490641)) (node (lf 3408169) (lf 8781532965983954173972) (lf 3408169) (lf 3408169)))) (node (node (node (lf 11074183301) (lf 3211631) (lf 828755801064947750) (lf 11074183301)) (node (lf 97318390292621) (lf 954873077803057192) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323533) (lf 9371981933915436531796) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826438324303) (lf 1130525565414785092) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1433735) (lf 139646432772107) (lf 1433735) (lf 1433735)) (node (lf 34638307680295) (lf 8265096202707324796972) (lf 34638307680295) (lf 34638307680295)) (node (lf 51132995625029) (lf 1130493675819008012) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130743) (lf 108860778528776) (lf 16712130743) (lf 16712130743))) (node (node (lf 100615985504407) (lf 1026932874287022156) (lf 100615985504407) (lf 100615985504407)) (node (lf 141300197744825) (lf 9372062982216054931510) (lf 141300197744825) (lf 141300197744825)) (node (lf 761947) (lf 1103492969715548186) (lf 761947) (lf 761947)) (node (lf 3293443) (lf 6124994653782087483412) (lf 3293443) (lf 3293443))) (node (node (lf 8338730055520019054755) (lf 9150485864056349065240) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486430125394151096454) (lf 9371927879724791709760) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 55531981545509) (lf 1103496269055787046) (lf 55531981545509) (lf 55531981545509)) (node (lf 3473717) (lf 828759098526138390) (lf 3473717) (lf 3473717)))) (node (node (node (lf 40133852274697) (lf 3187075) (lf 1071957878195994672) (lf 40133852274697)) (node (lf 3288719399) (lf 1144030862041055272) (lf 3288719399) (lf 3288719399)) (node (lf 7449731147) (lf 9371972933313251541088) (lf 7449731147) (lf 7449731147)) (node (lf 16040730801) (lf 1130525566220091472) (lf 16040730801) (lf 16040730801))) (node (node (lf 11879456905) (lf 954863182198259723) (lf 11879456905) (lf 11879456905)) (node (lf 100617327796375) (lf 9371981911925203976236) (lf 100617327796375) (lf 100617327796375)) (node (lf 2023647) (lf 1130525561656688652) (lf 2023647) (lf 2023647)) (node (lf 1007723) (lf 828755799051681800) (lf 1007723) (lf 1007723))) (node (node (lf 101715094446217) (lf 1144037459110920203) (lf 101715094446217) (lf 101715094446217)) (node (lf 13356277955) (lf 126457259802696) (lf 13356277955) (lf 13356277955)) (node (lf 69825498701903) (lf 16443228222) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326221) (lf 6272631656766815633428) (lf 3326221) (lf 3326221))) (node (node (lf 125355399856260) (lf 8486511163792654336024) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912455598217) (lf 9150566955237920948296) (lf 114912455598217) (lf 114912455598217)) (node (lf 65427854647335) (lf 1130525563669954602) (lf 65427854647335) (lf 65427854647335)) (node (lf 3227975) (lf 93469494558756) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204359) (lf 3539285) (lf 13557497930) (lf 1204359)) (node (lf 22542605918217) (lf 1116987273641295912) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410282221763) (lf 8486484170782192386124) (lf 120410282221763) (lf 120410282221763)) (node (lf 2040037) (lf 134702926594110) (lf 2040037) (lf 2040037))) (node (node (lf 1663115) (lf 83571943735320) (lf 8191264203610218119236) (lf 1663115)) (node (lf 1450033) (lf 819749697295401004) (lf 1450033) (lf 1450033)) (node (lf 101553310987325458780586000) (lf 1103472077786349576) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023669) (lf 7231790284410349322248) (lf 2023669) (lf 2023669))) (node (node (lf 12013756563) (lf 15033171979) (lf 12013756563) (lf 12013756563)) (node (lf 12886450348) (lf 9150485880549023481910) (lf 12886450348) (lf 12886450348)) (node (lf 14295834777) (lf 1103472078725873686) (lf 14295834777) (lf 14295834777)) (node (lf 1810621) (lf 7231790286609372577804) (lf 1810621) (lf 1810621))) (node (node (lf 4228112411) (lf 774702705905336344) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311491) (lf 125358956118106) (lf 125907840311491) (lf 125907840311491)) (node (lf 17114587295) (lf 134702523777060) (lf 17114587295) (lf 17114587295)) (node (lf 3490077) (lf 7674638249566820237332) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483134469) (lf 3457381) (lf 828755800930730020) (lf 2483134469)) (node (lf 95668988559498) (lf 14630469672) (lf 95668988559498) (lf 95668988559498)) (node (lf 100344827939107644646129676) (lf 9372062994310682837068) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315693645) (lf 1130514569895690302) (lf 7315693645) (lf 7315693645))) (node (node (lf 385055) (lf 1138728) (lf 385055) (lf 385055)) (node (lf 1466419) (lf 8412616112101741101100) (lf 1466419) (lf 1466419)) (node (lf 6107603027) (lf 1103492968507588616) (lf 6107603027) (lf 6107603027)) (node (lf 2040053) (lf 84671522357256) (lf 2040053) (lf 2040053))) (node (node (lf 116558232961156) (lf 918844284206678088) (lf 116558232961156) (lf 116558232961156)) (node (lf 1144019871287656622) (lf 8486484158687564480566) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 122610379350171) (lf 1103512760656707606) (lf 122610379350171) (lf 122610379350171)) (node (lf 17249067201) (lf 828752500785184780) (lf 17249067201) (lf 17249067201))) (node (node (lf 3422871587) (lf 136349643374616) (lf 3422871587) (lf 3422871587)) (node (lf 1630279) (lf 16643981418) (lf 1630279) (lf 1630279)) (node (lf 1859683) (lf 1103478676869480486) (lf 1859683) (lf 1859683)) (node (lf 3244331) (lf 8781587009179482718228) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1105927) (lf 3482023) (lf 909828290939273254) (lf 1105927)) (node (lf 103915728511117) (lf 954875276826345512) (lf 103915728511117) (lf 103915728511117)) (node (lf 8117504253868195217548) (lf 8412724223781565628506) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114718439) (lf 1103496271203270726) (lf 17114718439) (lf 17114718439))) (node (node (lf 1695919) (lf 918828887084204043) (lf 1695919) (lf 1695919)) (node (lf 11437512784544503578662) (lf 9150539918246993887276) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1531270608053633044) (lf 1103478675124649996) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023655) (lf 130851011411976) (lf 2023655) (lf 2023655))) (node (node (lf 12282224791) (lf 1008922874092453972) (lf 12282224791) (lf 12282224791)) (node (lf 869299194305118384) (lf 119859653066816) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6241820749) (lf 1130534358689366042) (lf 6241820749) (lf 6241820749)) (node (lf 3449251) (lf 91269397528596) (lf 3449251) (lf 3449251))) (node (node (lf 3020234789) (lf 918817893981454360) (lf 3020234789) (lf 3020234789)) (node (lf 44535120453641) (lf 1116998268758081600) (lf 44535120453641) (lf 44535120453641)) (node (lf 1603336999258325028) (lf 1103512761730449446) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3244351) (lf 7674737329858134196246) (lf 3244351) (lf 3244351)))) (node (node (node (lf 79791760533807327459983364) (lf 3416479) (lf 7674737344151785357360) (lf 79791760533807327459983364)) (node (lf 4228243499) (lf 1117012562409111592) (lf 4228243499) (lf 4228243499)) (node (lf 14027448523) (lf 1117015860944126048) (lf 14027448523) (lf 14027448523)) (node (lf 2105553) (lf 1130534363252768862) (lf 2105553) (lf 2105553))) (node (node (lf 1204243) (lf 12886007872) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 105565330604086) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2023575) (lf 16442884116) (lf 2023575) (lf 2023575)) (node (lf 1007725) (lf 7674638242969750470664) (lf 1007725) (lf 1007725))) (node (node (lf 828746454143238280) (lf 136348770959466) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 13624729795) (lf 116561923440716) (lf 13624729795) (lf 13624729795)) (node (lf 12913288357932668928030) (lf 16443293766) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3260687) (lf 7674584206371291693076) (lf 3260687) (lf 3260687))) (node (node (lf 30239724216359) (lf 8486529178191163850776) (lf 30239724216359) (lf 30239724216359)) (node (lf 1712329) (lf 1026930673317609544) (lf 1712329) (lf 1712329)) (node (lf 13208400242012120989734) (lf 101166881923120) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3457353) (lf 107763145932836) (lf 3457353) (lf 3457353)))))))
set_option maxRecDepth 524288 in
private def p38096 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x470604c91c0a2db11fc8b651f188ee11ec72e475d8ffa030c3ae8782a3df1d4c8f6c77d018546ce06187790efa1d343a987650fee46cc04051eb81860f1c3be91e990ce1fda8f3c7b3105a1fea8f2c06500ce37428f1c1b7047d47860de8206a3bf17d48ed516d81321bf48b651dd8e161c1437d86b50d520c0c1b4833ea3b70dcc1e651d980ca08148ab81b71bca0a4c11f51d78dfa11dc23d91d59c2243cc706418f8136063a8e9d0f31cc946de07f810722f63522700cd911c0246dc6ba51d180fa00040a450cb809a432a8e7c0ef08e20aa28e6c771239721e43e451bd809602128dbd19322be0a5c03686fd0df60ba41a38213019e03740d981ab005e07142148d6f1ad636148db8243048a335a700c29700da38040e291bd1ae947168e280c2a393219c3c451c790ce1df28e2c77f21ca05223e6c0c30efa1d4c3c4814e8553030c3c082a90eb31d643e651c3a37235740d28d18a37306740d08d3ca36700141e351b1812602546a451af81de03ac66251ad80a607c2700c2970132469c0368d910e161c1c37d86b50d6609a48dc91af06860d1c1a482e905f246b4070915d236246ec09191b31bd234ac7008d4f05020674049846901321acc358806322aa03bc0758e2f1962012423f8481016a437c2298388a36738048d98da0a37702648a851b3848637a23c2c8770f0946c637d8297068e0ba48d98049236146be8dc870b0e0e0a5c04c91a704d201b40648d632376084c17491af2383012405851bba37635ba8c0c063230146ee6c882970132469c8dc91bb035606bc0d9819b01ba1c2c383826900da090c8de91c101321bf407791b71b1245b46c251c1850202548e087c70e9a1de46958e3300c611f406151c185020a9a8dfc29700da46f61748212a3770a5c036821305d237a28dcc70b0e0e0a5c04c91a704d2006c8d980c9016146de37e862915ce350c8dac5331b1946ce3858707052e02648d382690df60d1c17491ad016146c66d091af9c02088c65851ad8e161c1437d80c9111146ae37d8a4b0ca629128d4c6fb143a28843298a1aa34f073411f51a58df60d54174833ea347101404451a1a1d60a928cfc27700ca1bec06191550efa0d243a9833f0f5e0b54102516fa2de1eaa8cec19d0291466e14b8302a3330a948758204a32f21dc3d5519580d202128c9c70b0e0e46461368271013a0a4c8c6518f84e246360e3823ea17f10ac37e86fb21e611342238e691cb639ec033846d06da0f6c8c48e7f091216842d190bea31721dc3f9518988da019c0d080c30efa461e3a987f70789461643c877aa27b1c2c38286fb2279460e35a86a900d601b4181914aa303041c8bfc0c30efa1d4c3c4814aa2fb014c04c80f1016145ee0d5913aa2f3014c058517782ee02128bac78b22e7216c3d85171829201f43c2916f90ee1d928afc09d22bd45b62238424a1ab027c86a516b8eb21eca8b4d0f30a09459e0248084a2cb22348b1c87f109945863d980c30eb21e020c7c6fd031d457e149823a83e707cc00d81faa2bb1bf48adc09b0315456604d818ea2af06f4102418f8232063a8aac2a522a7030c3e388770ef1454602880b0a29f1bf423c8475229b39a48798e72a2971bec06a80d7068d452637d91478192032c1a35145852e450e0e28212a28301a4045513f89d604f289ec0cb01ee22261b4834290f7007401781f087ef013c1fb476391121d8c43d8702a2771bf4854c09b031d0d0636390a8867f0d0406d833ea2731bec14d866d226f03741a1510f8aa6443a89ac73b0cbe1cd2899c1cf03a21af23b0c4dd103a1bac3b08872a2571b1c8959125a24a2222898c55d0b4d44be0ad8302a25b1b24373512b8d8e1f52894c86b224f21fc3e951258ec621a43755123892a1a1a88ac7030b52445443e5121824a0b3a88fc8350ec21fac1a6511d8d8e1baa88dc1cb00614466367872e8fbb222c3ee5117902e445643f88308fab1bd4397475f8faa0d343af87e8a2270b3c86cc70321b21f52888c2c1059d443e25f84dca21b191c390510b8582080416f510989661a1a40cc86f1031441e37d86d30e691e4e3b087929043222c41048658d3a20944378864a203440435e510590de1f52881c2bb05660382337c66f0e414406015802d0ba508de1498236a1ff15bc32583ab08b943f62d290fb90da21bc41950f9803200b41da50f780d203dc04250f5863a2aa285ec37f217943ce04f848706fe10a2878c111026d43be09b802b03ed43b615390eb8f5621dc3e350e98df61cfc873c31d0e41439642d878aa1c701bc24390e187ae182e300860b0d79437e06980d9006143762f190db8e0620f486cc86f1101072e0e481cb0d79435e04f8cc921ab122421450d389220382868c56d08c5433e23584a2905321dc41450cd8ada119a865c0692193100c04450c78df62f02862c06901ee0222861c06921830ff404450bf878a127c3f98877101542f604f8487084116de2db85b10e4142ee6608533199142de04f8379216d0f96240806f07ca0ddc1eb43f780d203e41fb8088a17301a407c83f7010d42de221847f084142d6381834b10fa21fc3f350b3911621ea858c295047518c637c863b081a18c2857c6e90bba42b6435883b90fe20ea3e2c7030f8a217c44150ab8ada1c82854c6e90e5a429e43490a591162222851c6cb0dd5086e0e682910435) (ReplayFast.packedGroup 6 0xc36045926b1a8601c4937830d177d1ee6523808b1a8601c4935926f218e4474436886f0fd2088c184834f16cd089642f87b9044949be0c786b50d5205fc89d8300a27b44f4680526da2ba350a935cd43137a063c934cd1d02ca46a4680526780ae0714932c2b703e1498e40887778fca1dda3bac82d0ee94986079825d0579497e04c80f304ba45e292ed2470fd1496e378831aa4b30734148823ea4af21ac88e5255825204c44f552538f86004c4168756a4a30a2c109524f8dd24906381886b10fe21f28dec85f0f71469e3068504a28b00640c64cfda49e0b3a187c70b0e0a05dc1b142d9819203548de408b85b233f468c808b09f23572045ccfd0dfa2e8c863808b247a2d9c19085730e5215d46af8bad0e161c24382830f06c933f616c86a1831e3472187c6770b790b66587808b05b6469c16c830f125a24c437e818b031a036c01582131a0a04c48a2430f8e0a1c2c045923d16ce0c8416c8931161e0d9416d892d148e1c2435086b31a8e33f41459241042635149148131003607940798b97176602cc1d584ec85b3469c045923d16ce0c84385870505b22efc187836285b3022c58782d9218e4484927c7db0fde21d488e52418516450a8d3c08b247a2d9c1908d4312621bf489e8d01137a1c2c382812d172e142c18b8362811735e45238931125a022c9208cfd025204c44de91458a1a2e5a045c70b0e0e44ec6a7924d1a9645146a281df043a022c6a38269052e469a8a2d13b249a352c8a4914500ae351c1109177192d493637d8355067d208e43f8822a4831bf4920524b8d8e0d34924c7e910de21b4375524790de21b2922c7810185490e90782cea48306ac0c5481790fe205a91fc23f1bd548f68638323161d48ae2578686a44f38fc23b8e48a41706ac1a3418f8352063a8d4c09b0dfa44f6089818c911322245064da19a9218a46ac4889853e2224700808b1b8a08741108da1196246a4064913ca3530a7c382870721961a1a444c08b053e1c2c37d8705053646a444451dda176325a8d4c29b01160a7c35486fb0d6603740d781b30cda46a48ee51f984ea09dc6de51b780c637dc8db81a5029d022e14f808b243e0a6c8be86a90df61acc6b3806d05d20d1c10c81b32353184c282517d8df606bc1758346a2a303c48e0513b822645ea0fdc0c9019e4542045c1fb02fa022a876c6fb23f1022e0fd913b053648ac03486fb010a022c066861d0cd907ee8be913b22be484c0fd801922f646c46b590ed044232720fdd13b05361bec0fd91a923f30d1c1848342a3530a6c35486fb0d6603740d781b30cda181c282519f80d606bc91341fba2be46a48bd91b122760a6c909917d04ee01946b590ed245a1bc40fd831b06921864154c6fb0cda11a415450ed853609dc03286fb037a467c234866d0be243b48f051a9a2760a6c909917d04ee07f4032915f0dfa1bec0158025005a46a406e866d085217c40d591b103e248b46b586fd142a28748a9840f23f146a60168025005644ec14d921322fa09dc0fe806522be1bf437d8343069207c49168a15143a22e48aa8469081e19b421485f123f237ca8bed13b05361bf437d819b068e0bac8ad920ca2770a7c8be91a92416066c89d802d01361bf45598d9122be1c143838d6b0c523614214847f0d0d482e034819b241600649068171244f0bac0b0520b80d248340b882eb229202128d4cab322fa066c6c8827703fa01948af86fd0d621aa46b586292352483489d802b003207c4916920aa41b483468e51a99b22457c8be8d6b0c52066c0fe86b10d52063c91381a11b1a327428182212351489e0fe86fd0d621aa464b8d59044243cc8d4c6172351482e8d485f10c2e43cc8fc465980ca1dfc3d880c30cb208328bed20b043a088414f8a8d0dfa32749158d6302ee34048be81f119aa009c015818d244d482e6c881fd0dfa1ac435491a9143a185c90590f3247718a46c25237845e482606191850f791eee43b87ba9b3336649048cdca46b1c1c3829122a39f03c404251ab80d203e4201808c8ea71bf46f990f31be11d36032827b01861df43a987af0ef21d343e39234951b487c6c88e010dfa1ac435491cf2426327411092371b0a43cc30b8d810bea46ac546523780ca09ec04b847701861de43be874d0ea61f1c3d792371ad648e604e8293047608fc12081b7233d48de032827b246b1bec8ab82d5067e0d241555233a38e455a918c8670f5d48be08387cca45b08741108ca09b3309241228d98a39f01a4032827b0df648ac04280c9019603c407c8343232633546c4834922be02448e782451ad548ae00c8049009645ec914ccd51a02489e0c88d42a44b05c4042522390ce1da2910c6fd198243cc65e520780ca0884903521f9c02359a90ec0630295486e3148dd4a4331bf423b847b1baa43cc6e847cd80c61f3290bc37908cd485637e809f21e6109467684471cc1484e0758c9ca4230b34907d1290dd1482e8af8d6a8ee3482c3b8520d833a350a905d1cb054d48261218cd6a40f00dc03e47d38fa60b32902cdd50bea3972901d1cd014d480643c8770a2a7454c15351ff9bb245b466d50b38dfa351c6ac85f521e635523b1c69d0e0642cc430472f8ec61cba8fece610a0639da8e3d1c70f5d47ee03291e0a3f3375466091e101d643b28fbc77910ee1dba8fac055016947ce0738249054d)) (q (ReplayFast.packedGroup 6 0x14cc63752a981ba036c06780610dfa101c214802f06d60de411f8def1b7a0b743a952a788fa47440cd80610126030c3be88670fee037406786fd22d243cc214836b06f201846b38d811afa0b762fa917a85af0b7416b8762a2d31bf48b4528d8c522e8a8e8c7df03fa036c37e80eb01ca03b46a18d8d1b2235bc66a8d8924ea45b46b591699b0a18a42998ba2a2c3458410341b5836a34723efc1b50362347232ac6fd08ee11ec94941b59ace06d48b481430d6a1aa4190830705060b6c32a91d10cb1082e875820a8cb307f46a1465583fa350c10f822105b60a0c0cd80dd01b6018437d80931ade195494681bd16260ca43ef87e110ce216c3d78659041a348c6c85169a2d235e291bc6291bd545e6142806101d64a128b9c24319ca45e46d250eba1d60aaa8b4d2871b1a06d46b381fd1a8645a48b9923704ee09f46b78d6b254b0adc8af523783fa350c049819b01ba036c06780610df635d41aa8d6f01d648dc6c8866d0be20aac3e588670f5e081c8f09170a54708fc6b552379ade11f491c874d1ad545a60fe8d43020e024c0cd8221043e35d46b7928d246e49320dac1fd036a4a1c8b48d42a50f06cc6bc5169820e024c0da83491ace066c37d8d8d2546088410f9169067e35bc946923785aa195413e928908fa1f328b4c19b0192036c03091691c0a369415e91bf24c219d494382411bd63394724827d01ca11f491b52a3836a36341a491731af14a861eb83d901014a7e3788314a52f21fc431c8630d3945ce0838d6701b6018438486fd0df61c1c19f82d522e6361429991d104ee09f41428d6f1ad6364493a8cd50cee3624231843114c147460308107033647443d9c7b3105a1e340a751738336037406d80cf0dfa10a4017823f029e35ac3c5827d22e6455a0dac3491ace050c0fe86b50d520c8416d8307036a350c94b929f14451dd63ba87b2a53f024c141819b0192036c0308221043e38646db82bd237e498433a82410d0637dc67b8e7f1cee06f40728471241208b294bc2db05064a5a94ec1bd253709041165297820e024c0cd806109ea360494b8d89029e1e2c42d87b123a208843418d6ea52f066c076846d0f9906d6190814303fa15cc0da52958dfa1bec94b8323174d49a637e8b5ea47f05ec09b51e380c2087c01c807ca34f488c3e5516981b6033c0db81bd247d453e27a8e3c9a4717c433647f99bf646fc6dc41fd83fa06b40c7926d252a348c3fc847d146a453a691c6fd0d521acc04a809722d237ca3fcd26d1ad6063c93491e3234e348c0d5819b01ba036c06a80cf00c21bf40c6802b005a03fc21481490f16216c3bf87f9018609fc14082151c7e39242f8861323b638f28f1c071242603948f18d6ea53309fc13a8e04a3c7060404580ed1b1233548b691e31b094a560d68d8ca517184c33652818c5239ba8d3d1a703fb07f46b35217850e37ea8f1c6290cee36428d3c2d5035a063c06d80d50d521acc8d38218a287036c06a9142a2f70f741e3513d8be20852691c18f03fa348c9368d250302022c06e80cf0dfa28d46a086291a6e10a4016818c946b037406d86fb0d43182433641fd831e347403881fd0d42484c6b746a183fa1a841108d6e8d431a840c7819b019e1bf49408283146a45ec89e51d181b6033c8ab820522e3478c6b54a3580c228d441687b3040a0034001917083fb06b40fe8d8c946b01843b5878d23a10cae23e914e83fb0cac94086a1031e06ac35a86a903fa0c1c37d928b1469471e8e3820a8657060404581ab043e0cac90b92871b49485e06d832b043e19540c0808b035a4a3404a81bd251218a490b929524c236da94bc6fd160d485e10f86550302022c06e81ad251a06f404a80cf0e121bf43838629252a39bc21284290d06485a94ac2830d42066c03086fd08fa030c3be88670f5e08342fa92939b0a4a468798d808657087c32a834925020cac946528f90b61f82946cd6b237e358a32ac0ed0d063622195c2830d42060404581ad0336037406d80610caa216c3f0832b1b1a4a2e39492898cea3642940c1ab1af11a8694086a0a50f46fc6f580dd01b6033c38486fd0e0e498433a86831c9218a471f8425242e10a2942c0c30ef221dc3e382aaa5070d2412082bca50306ac16d8d788cab09f40de80950df61dfc3d880c3041a17c432a866d229e39fa93fc6fb051a482a8c2c013018646143a747c3905a1f0a6cecd9d1bca463604e918ca4fb0bac92651bf838e46fa93dc1c704d949e61b2831aa4ef1f943fe52758132095c11d51f7a3ee030a939c05304b2071c0f8526f8ef6030a936c09d24b149ae92e834ea37f0274129823ca2f7059468e50c786aa0c1a3dcc1c5237d1bae9118772861b1bec0d58225851a0d0a0c5c0950459022e6a1818b228a022c8bd81f7031e1ad4354926d01aa036c0d583070c3208520c5c7b91a86063c0c590c70136022c52380710e161ad4354870724d60c3493786c724e60c1c0fe925904d20a7c375822510e149ce3858707035643b4149828d04d1062e3dc8d430116291c038927324d649bc184818b05d206ac8768d95051a08846ce418b831e1ad435483071566062c6ce82a116cd1f4e43f87d28317026c37e828b057a03240c552739a86022c8a281f122f7063c35a86a9005607148bd8306a4e30a841a7514581361bf48a247b98f720c32436c289047d) (q (ReplayFast.packedGroup 6 0x19dc7304cdd99ee45b473b4a3599f645b473d47df9c8a390c672853322e106d66fb8cdd1bea14cc8b68df2817707ec0728cd501da36248b68d85036a49b46b587df1b2218a437e80bb06de2e8c6be840b08a62e2205dc1fb01ca33540768d8922da36140da926d1ad61f7c6c8862901d635bc05d81fd236245a46c681b11a3a041c51a8d63038a09748d64a3580c200e40dd9253046507ee0da81fd01ba036c37e81fb146a3554879928b01154a1e95c8d40946b1f7c94386fd0df628d4724cba71746195c6c84a35a5361f7c06d80dd036a07ec51a81b31c9206c494381fd24da46c40cd80610dfa030c3bd88790f2e1ef44008d911b0243cc95b92b9820e061a95bcd2d1a6e450c9565281a34a37a251ac7df036a28d40fd928724da34446b58d911af21bf437d8d81174e2e8c87987838e524a02392c783018507065e082310466105439281c0a56b34f42998d369c934ad413f82811c7a4a2c72452b5a4da37ac6f8928b242d4a1e94387df256319546c8529390ce1d42943d293036606d493687df250e354e90b8d52a50f4a4c3ef81fb03fa06d493691b10336032406780610dfa030c3bd88790f2e1ef4400929b1b0243cc6c892871b0a450c3148415046210ac0528241016e3352949cd8d03f61bf42999292a29b1bf48a652af8dfa38f472290f30a6638fa950c7530a6637da6a9cdeb050239220fdc1fb146a06d4688d1a51ae907ee0fd8d788b031ca42c041fb836a1f7c0fe926d23624a840cd8061242e030c0fd92a10fbe06d40fe80dd01b6035406786fd011610a495183791aa533a6215842483f707f40da926d23624a840cd80610fbe485c061877b10f21ef43cb8a350192036c06a80cf03f633a49148d6b1b42061c0068103045a34441208055016133a60fd92b103fa06d493691b12542066c03087df242e030c3bd88790f7a1e5c51a80c9019e4a6c95a81872572003c0068ce9045a090405892af07be33d294dc1b51a0349b46b541fb836a49b40fe91b10fbe485c950819b00c2030c3bd88790f7a28d43be8867256a4ae40c28789256e06c40fd8d1d1a0205940a541fb83fa06d493691b119aa35ac6b181fb03764a6a95ccd6b1ac606ec123822c99d306d493687df242e4a8451a81fd2362066c06480db01aa01640288cdd1b4233a295bc1b524da1f7c90b92a1146a07f48d8819b01ba032406d80d5019e1bf46c88d6b1b1a36848b48d7d06f210a295ac1b503fa036c06a81c524be08549148057256718640fb52b18d0628d2957c1fd036a49b48d892a1033601843ef921701861dfc42d87e10efa219c3fb8a350192036c06a83c70be24a0e10c82bd05aa0d241944da180c2030c3bf885b0fc21df443387f70ef621e43de83dd06da0f1c2f88215043206dc16a822d25060ca2045c1b524da07f40458da11abd4ab63148418a42f09fc90b52a98ae60efc953c6a90d661412951c77d10ce1fdc1b5802f00c20f7489e83c6a5431f7c23d8d908387469471941c1838607043218762a5171bec945514384fe003c0088187082208ca51acd6f036a28d48a151b380c246ca3aec75d0795450e8a181b524da380432c81fd2362066c030870b0df61c146c8865501861df46b5836510ce2dac5b387f70c524a828a1d1431b21474e1e283dd1cb5450e03081fd036a380493686591af246c40cd91d31ad618a432a80c30efa219c3fb91432543195406e80cf00c21bf43298d8521e610a46c0836b06f20f1c1ee8d7ca28707f40da926d2362066c03080c30efe216c3f0832d05aa49b438586fb0e0e450c6b1826904862ada8e9d1b123a635aa944d22f1a49474e0cd91d30f7a21e43bd8655018547c68798e6ea3a708c41508a46a3a347c473484731ce545ee3bc80c2a2e345b471f47df946a06d232cd29904f237aa0dacd670fbe36340fe8d4322e206d406e80db0df6196433685f10336018437e809322f647448b0847508f24a4a8e8c0eb01da35bc33b8d88a2f7036c06781b7037a4a8a8bcc6071c1945c632c865104424a246b741b5836a06bc6b382831af119660da81af0cb235166a28285050e37226a2cde10506392232ccd9123a21f7c37e86591bba351423b847b2167474c7374d459a8a37dc0de81fd1aba024c0cd80dd019e018437e80c30ef61df443c88670f7a1fdc11986291cde43cc2148e6506d60de42fa917b1cad35160fe8d5d0126066c06e80db01aa033c03086fd047e00bc0db81c7085236dc737821f007211dc8b080c30be217d43bc8e6510ee4a8232cd1d1036a066c030847d1a8a42cc32c809301861df443387f72552359c06d917122f2088410f8d9ca2e3036c067917097af14cc5eb517988fa066c030809301861df443387af0ef221dc3e387050e1606bc1b2820505aa4a9c39491791b0a14cc94a52a781b6033c6f58e05047609041535179812611f437e86fb17ae45e42998e10a16707f49538d429a8b11f48e881fd0336037406780610dfa4ab40458d471a8a46c46a48da1018618a487984290efa42cc6aa836b06f2219c6a987f722f535160fe819b01ba036c06a80cf00c208fc93a91bf005e06dc6688d45012200d410f80c322c21de42f885f510ee3554950c76525414ab623e91d1036a06bc0cd80610126030c3be877f10ce216c3fb882b254e4aa46bc8d850e5214cc2c052ab8dfa1bec6f58df30e52) (ReplayFast.packedGroup 6 0x3ec94d8428836b01841ef81b49b331bec5de832d19a3080452541b5813e1bf42ba83c5093e0dac215842682df1bf495d90f301161aa437d86b302de06d49368deb052e0e661a382f90a0906d60fe816f1b224aec04f832b0342024c37e81b50732037c1398293051210a49578dc91c0a0de42fa80eb0442462471c4399836a07f46c892bb01161bec96683991a8a09ec14283431b821fc61aa8dc487331bf404f823f005e109c215842908fe071c11d824121e60cac0d0809300c21c1438380c30ef221dc3b791b285af37642fa8e60836b05bc95d81fd0656068404980611bf636f46f5828505ae4b348f781b485af07f46fd8dbd050a05bc6f592a12576027c37e80df051a10a41b5837919a20b5a0dac78901161bec1a382d5236e34948be8de882df4aec04f81fd0656068404980610e161bf438390bf01be09cc2128429085600bc00e836b06f205bc936828b254237bc6f28cd100760f7407581b5018602843bc826d10ee1dbc3f880a7073236642ea81f482df4aec85f80df04e6035c951828902de4b4607580ed0a6314c48b68e1482df07f435486fd257643cc04f842906f200b419581a10126060404580610d66030c3bc877f10ee216c3b287e1257a1ca4964916d065a0b54282816102de48a2964c7050e0e1a1a95ec0611bc239a470e8e5b044200ec1ee8080a54707f49648dfaa17f4aec04f81fd0656068404980610dfa4b3485f806d24da4a8490b80c3257a42dc23f8def254610a295ed26d1bea0f7c19580930342018490b80c30efa219c3fb877910ee202c95e85f100da027c37e8215005e4b3e213842b09414b3604f808b01c603ac07280ed036a08fc01080e108fe385493a8cf4a17f07f41908d450dfa4aec879809f0656068404980610e0a1c1c061877910ee1dbc85f92c9047608fc120802f038e10a4213847f085646ce343927523664b2e01a80a6a36733d466d8ced19ae0f7c2fa821f23654b2639481fd0d521bf495d90f30d62185c37d92a11b7a17d45de50bf813e024c04586fd1bf608ec11f8241005e071c2138db9085642fc01c80a719f54b1e0618781105a217432e474d84421d32962c06122ae088471583551c2145a604f848b0dfa45a2961c22121d507f60fe8d8ca3eb11ac030837323e94b0603091f587be0f1a875d0eb22ad38261aa8e32830b06140094d4b848247d20fec67303f93386030847923de14aa298c0eb01ca3382295c0610fee1ebc1e383dd1b9a38240de8221040d0b5e29981a1012601840da8de50ea636f46f780e5006a11e411092c083fb352c14d827301be034429986fd03fa4abc71f8e4308520dac66841fd9a960a64147827301be034429585310a66068404980610dfa07f416b90f3084a10a4215836b06f24ae46ec8e151cc2394c11080eb08f200ec960c3dd017702ec06152b98342024c03080ed08de33440618e4d0ef20f84929c877101612828c4c3dd23650b5e03086f31cda38446ea80ed08de06f411080c322c21de43bd877d10ee21e443387c70f7a1ebc1538233040a18f42e382d683fb352c14a80d70a6607f26a5c6731a9545c637e91889a97352c04587090dfa1bec3828707257245c433692bb013e43cc2128429005e008c00e837901c2119c05680f30b7a186430e81f524a64b041ef83dd1ca54b0637d8b7d0aea2dca95dc5331b0945c66a585330d521acc247848b22e2141295cc5330342024c04586fd0df64ae433692bb013e356c2148df51bd61d4c011836b0686440c6688de50c1247e295dc08b0df638fc7368df3068603b4237809d24b208ec6ea82b71c22088491c52b9891636126a5c6731a95462604f91698852008c8c4513d813a08fc01091689a971bf46a5827f2582352c13f92bb0a66068404980610df64ad473680ed08de030c3bc877b0efa21dc43c886710161ef43fb87af227a19b42f892bf1cba4a2c6ea82db037a083289ece6d08de03b406980d92279352e29981a101261bf46a592b9013e122c0118428a57714cc045806b257612146c291898dfa027c8c48424a2d31c2c383809d047608fc07081c722d14aee03586fd257209fc95d92c1813e43cc245842906d636046688d88a57714cc0d0809300c21bec73680ed08de030c3be88670fee4aec33685f1257e181c72e52bf88de4af603083df07954aee04985331cda03b40d0806108de030c3be88670fee1dec43c87bd0ef221dc405806b01a644f6066848f1cba0f7c89e92bb045944f603081b7002206f41e3913d1ba94aee384870704824aec05880b700aa117295dce6d08de1c2437d870708c633c40528b8d0aea127a95cc5330342024c6a58d5b03fb07f43a94d4b9cda37cc237809d24b208fc0fd81b7038e352a94dc02301c1494e9578dab1c1a46b61218888a2e338fc14d9170a31312cc0705171a2fa38aa8b4c0f504e1356e04e8295047e00bc37e848b0851352e03086fb1cba39b46ea8daf091e03b42378283043e19b42f8916083f701846f98e6d013a496414a80ed03f507f6339853301161c2437e87071b0a027c2458425085200bc1b5837908ce02840fe8cd1036a0a5411f4cd1812603b41ef918883fb09cc13c80e1047e03cc6f241fb847e0f7c6ea81c7050636bc061821f007202ee3be92230101022e0fe81fb01d6039407680bb1a9633446ad916d0cee022a6bed28b1c1a)))) (q (q (ReplayFast.packedGroup 6 0x13d43bc88770f8e0a1c7068221054d07f61438093033e0184061877d10ce1ebc3fb83bf03fa37549028e110442081c00883cc83fb024c03080c30efa219c3fb808b0dfa1bec1b981fd1b82335c06f85a1078a0f7c682c5b31bb1335e04e877b10f21d3c3bc88770eca024c030823f003600ac0db81c71b2a00e4111801300fa0204081816307ba341489f8dcc83fb0dcc03080c30efa219c3fb81fc836b02740498061018605bc14491bf081608ec11f8241036e335c27a8e5d0ef621e43a7877910ee1dbc04980611b5633b401c81b499af024c03080c30ef621e43a78cd7007236bc6ea8373030936be03085f5043e458266bc77b10f21d3c04980611b5e335c1b98035030933761438093033e0184061877d10ce1fdc6f98dbd236e37c42818cdca36f01848ef50bf82de1f7c19086b50d5237ec739809d24b2378485f91d1081e140c1838d4105b62c3a85fcdfb013a49646f083211a8a067c049806101861df443387f7217e39a428182d71a8142fe04586fd0df60dcc85f83df1cf6462624191238b66168285fc0610789395e3be88670f5e1de443b87651bf6027492c8de10642351404580610ff20a2410f81b923c608fc1028163004200ac16a82db02c235023efc6fb09221f7c704c2990d411f7e33a8bbd0fbe13d4674cce91cba11ac3398e6099d311cc2368ce18ce639b25dec279050637023efc6750922067c04980610df6030c3be88670fee1ebc3ef8ce11be22ef414a8d2299c312440cf80930a0633446de8cdd85ae3492668c6fb052a181c3364bbd80c237446f88e0d013a0a5411f8221036e081a3efc6fd0df6022c24885a100c207ec1b983cd078a17c41ef866d052a1d362d98df483f719cc0fd42d7820e0b6c3e641c39cfe070c140847b012601840de82d70bea1f7c8b042dd8e9a024c0cf82dc8e9b03940768cdc85bb39fc14086fd21e6399423d809f00c2030c3bc88770ede1d3470c92351cee45b423f82dd19ed1d3637e90f30e9a39fc732847b05020184061877910ee1df443387f7177a01b43bf885b0fc21dec43c87bd1016022c1458d991cee334496085f1042a08640db82d50466194c1964cd1813e1bf41b592ce977b39fc732847b00c237742fa83ca8fbf088470c474d8dfa43cc73283dd07be395c85b8e768a63377473f86b10d52399430b852b8bea2ee2205c28924e9070e6ee81c31c0105be0b78d8c85af022c37d828d1c120d0a0fec5f5079906d6965840b030905be0fe808b257605bc16b81b50a62039407687df052e14ac700453182de07f495d82d7036a3644140809f0656068404980610dfa030c3bc877d10ee219c3b7880b0fee2ef47008e05255e1d3472185310fbd0b7612282dc977b07f41958093034205bc95d82d7036a3644140806101861df443387f70ef221dc405808b051636643c086fd21e636043a6c09f00c21d323c0ce43234a38ba3a6c6fd07be128421583c506d6109a0dac1a1012606d414592d1013e1bf40da80df085200bc145827f06560184061874d0efe1e04394885b105a1f8442e832d0cba0b5403685f1042d06d60da80ed0116027c03680e301c211fc6c441b584fe022c0da918925911d36195827f00c2030c3bc88770ede1c143838e1d2246027c37e8a351cf614c6122847f05bb33a496541b5865601840618781105a21743bf885b0fc201b40da8729065a0b54298865c836b022c6cc832b00c2030c3bf885b0fc21df443387f70ef221dc405806d0dfa43cc7348e7b036a0cb416a82dd0a6317c410c42dd80c2030c3be88670fee4afa16bc16f257607f416b8bbd05ba03ac07280ed0fbe0a3429842dd83fa4aec0b782d7177a364404f86fd01be10a41bc836b04e643cc19581a101260184061877d10ce1fdc16e828d0e9a33842fa921e85bb07f46c88061255e372416e8e38977b027c37e80df08520de41b58425085609cc35490f30d62185c115832b0342024c03086fb06420a7466880c301ca03b490a8a350e522ef42fa91fe99a309cc35486b10c2e068437d877f10b61f846688729065a2ef495c8a4b04021a0c6ec4cd18efa219c3fb832b00c2474c73442d7a576022c16b80eb01da14c4295cd991b110b5e0b781fd05ae364414086fd257643cc04f832b0342024c03080c30efa219c3d790bf0e9a46dc66890b708fe10a41b5917d0a5546de195809303423644140806101861df443387f7236e17d495f51b7a43e37223a6cd911c7a37443a68e0ca17f07f41958093034205bc16b8d9105020184061877d10ce1ebc3fb877910ee202c35486fd257643cc358861701161bec6cc90bf236e2ef48f7d17d1b0146de37e90f301161bec0da91b39c7a0d0c1aa8e26a17f334473047f19b921fc41a14d99813e1bf485f4cd18502022c03086fb1bb2390c0de85f5068e0b5410642d783fa1aa437e92bb21e61ac430b816f0342024c04586fb04fe36643948bbd2312334407682d699a31ca4195806101861dfc42d87e119a20cb28c4c47f22e1334639486fb0d521bf487986b10c2e2ef48be86fb19a237428bec5f51acd36666cc80e501da28d26cccde1037a09fc35486fd21e61ac430b809f0656018406187790ef61df43bf887710f2219c42d876510161ef43fb87e1045a366470e92bd048a0de467d844d084d366637e90f31cd2027c195808b1b3206d473d90bf88fe) (ReplayFast.packedGroup 6 0x24c045917d254201840b78d050fee219c3be81830185341623d83bf0dfa1bec04585a100c234141b58373255e481442683caa55f1bf4951c09f08514a8637d827305020a146a283431b7a37641aa809d01f64a6e8c180e09a0b11ec37e86fb0116168403083cd0bea34128bec6751b2245f4030823302de1bf437d808b0b42168c33a8d9107be11ec8d9c7f10795461e1b983c50fe31fcc43b880b094908ce0b787050e0e120c248868701161bec06f818502de12348d9816f0922120c38287070d0e022c37d80df030a05bc24182331c860d0c1aa8e2e846705bc24884830e0a1c1c11986868f570f7c0308b86846706140b784890fe208cc71f91a51c5508ce3f8816f092236443d5828107be11a406f80d9012601841b98629253608540db8233230e1efa94dc3df0c3a2de2940c0c30efa219c3fb83df170f0dcc1e247f1830a05bc3d5848901be022c37d87f11c7e0d0c1aa8e2a8fe305bc24886a9091a1ac430b81851b22037c04586fb0c522ee42fa87f08f5705bc24884830e0a1c1c34381850f5649b49408dea8f5706140b784911b221224246848301be034c04586b10d52185c5c387ab03831c2438380a10862118c0e04b878df637cc71f823b056e0d0a0e0c6fb17122e343298b86830b05bc04586b50d520c840c280e301d603940768d6f0f56335404c81c122da49d490a8d851b02359c2818675060e4a4668e8d9125170b6c90bc629161d45b6241848d1cc107060c280e501da335404c80eb1ade1eac071808b038249d490b916d1b1149d6036828b01c107060b784890381485e1df86b10d5219d430b8d851b22359c704c6290a551eae6b5840b19a914be67a840b1be9127e6fd840b19f507060c280ed01ca03ac05e816f00c2120c3ef8e6d1c2a33d41b9840b1bea18a40da88790fea0f1403c8a46836b1e5c3de8801038106162978185036907f637d84711c1245320dac6fd252106160c2816f0df614bc24481b508f611b46c88e0902db027c37e848908520de41b5802d00461bec04585a1084a19d4257827f0126022c0308dd91c2a394c0de822100760f74040876510ee1d2c3d5801322ae040c08382d51a2a34ec0b0816d1c5d061637e816f0df6022c29784890b42168c04f842906f20dac212842b21e606d413f819f0126018406187790efa21dc433876f10161fdc0fe8e4d007606148e992031c1a127c90a8245014d127e1f0849ea407027c37e842906f2008c21287070516366407080f321990616297809f0dfa05bc244842906f243cc37d808b0b420dac0da827f0126067c03080c30efa219c3fb81fd1c9a00ec3bd88790e9e06f40c241fd80c207f41e283dd0b66394a670c299251514be0b7852f19c2373627a8d8099c30efc239846d19c24742297c1b504fe067c0b7809300c2030c3bd88790f2e1ef4400852f1b9a07048dbc4f51cb9373629781b504fe05bc44690cf22d2474c6e682d71cba140c69b51698df63822867c4f51cd1373637e816f0df6022c44685a10b4606d413f8093033e0184061877b10f21ef43bc8877101615cc8e981bd0466103416b8dcd219e19cc89fd1fd1a7542fe03085f122c208848bc4dcd9cd2140c6a042d7833e024c16b488d891a1244734484d87be14d62d98e6c8a5f06d413f8093033e0184061877b10f21e5c3de8801109a36140e0c27f033e024c37986fb0a6a14bc8a18629038121360b786fb109a223473984911c1122360da827f0126067c03080c30efa219c3fb877b10f21ef43cb816f01161bf437d9143217e037c14c85a1078a0f7c51a484d9b9a06d413f8093033e0184061877d10ce1ebc3bd88790f7a05bc2b986f30df644fc6ea8e11037a0884119822d23c218f42e3862d0bee213443f888d0e56292a89fc1b504fe024c0cf806101861df443387f70ef621e43de879704560c840b7914303fa36bc14e86731b1142fe0da827f0126067c03080c30efa219c3fb877b10f21ef43cb816f228607f46d74dcd9b9a19d47394dcd836a09fc049819f00c2030c3be88670fee1dec43c87bd0f2e05bc04586fd0df6450c0fe87df1b5e16841478a349b5f022c03086fd0df61f7c2d083cd0be219b451ac5b31cf51f7e24184911cf507f603081fc836b067c0b780930dfa06d4203809f21e612242128429085600bc1bc87df1ad649646ad823f047a0a241208a35229a37447068e4d08e2088401d9215240644fa51ac6fd21e611ec2368e5b146a4af401d86eb014d1f7e37e8489013e10a41bc836b004600bc879832100c21f7c92c8d5b047e351414480c30ef21df443b88670eca1fdc95e8daf236e37426d7c061078a0f341ee85f51b991f7e37e86fb011612242d085a3013e10a41bc836b084a10ac20380610ea637bc6d783dd0fe61fdc43b886710161df424f80c31bea09cc8b49216836b05bc3ef81b509ea47420dad0bf050e067c0b7809300c2030c3be88670fee06d49368df319ba47fe27a8df099bb49b4030837319ba36be04580610dfa1bec2d083c507be1d3266ec4831bea07f61ef83c4836b42fc143819f02de33740da81fd02de067c0498daf23a713d46e84daf850e01840618daf01ae13d48dbc09d0efa219c3d7877910ee1f1c3b28287011601847068221227e090411e802b036e071c1028dab05aa0b6c8f18d3302c6058289fc287054d36be04e823b0482)) (q (ReplayFast.packedGroup 6 0x15f62fa8ba08793067c049806101861dec43c88010f7a1e5c07186fd0de61bec73f8e7b1cae11fc6c2914317462e9c0c384130c4e18ac39381fb8ac6043c0868762829715f40fd8dc90296022c37e86fb0f56168433a85a3229e0f7c3f883c88f57038c049848d0922122471e8d911c7e17d41b991f5230e1e263fa875d90f220020fdc1fb0afb11b4238846b0cea45320fdc14b03f619d46a284f50af91d4e04e828901c115f633a8093033e0184061877d10ce1fdc1e48dd105ae13e46994425813e10921e4c06107be1d720fdc19f0296024c030848d092212246a280c30efa219c3fb81fb1ba21eac6ea41fb8126067c03080c30ef621e440087bd0ef221dc3b78489091a037c06980e303f60f7c4468e5d0ffa105c2098629000a29120fdc093033e0184061877b10f220043de87970ef221dc3b2848d0912038c0fd8e5d0ffa1f3c20941fb8126067c030816f81861df443387f70ef621e43cb80e30791052e24a80e30126018437e81fb19b60f9c0b78e451b9238f40d0806f21e638fc33a8d451b22030c3bc877b0efa21dc43c88670eca20043c4918706d6003c008917d07b20f5c2f884fd22c234b403d814a87cf1bf4237846b216505be66d81fb01c619d46a28e4d0dfa43cc049819f00c2030c3bd88791002038c37d83e702de15f45d38753033e024c071877b10f21e5c27e92868afb1dfc42d882b0ef621e4400819f01c6024c2be8e5682df024c0cf806101861dec43c879701c605ba1f3c6fd21e61dec43c880101c6024c37d923507ce2e9c6c88753a55a34f21f3c6fd21e601bc3bd88791002038c049808b0df6395c67b872917f248bc3a9841307ce10b46f752358ef621e43cb8184a45f0a2404e823b23670ae40704cdb83f6038c04980610dfa11a466d8e451c7a0684879848f1c7e35146c880c30ef621e43cb880102de461a217c42f0ec5461e95684131bd610c42058ce4a2fb1bf48798e3f00c21c24383836b000a0dbc0408e39043e36941f485ed00b6497c23183b69a7b1ca4737457d892a1c2437e86fb0e0e33dc394857d0936104c61287530816118a67bce6f1bee104c205843119ed336e0fd806101c6336c2348093033e351406191711ca61dfc42d882b22fa067c23482d70b0213f469e51718ef621e43de8797033e024c8a68e57228645c28bec19f08d245e66ee85811bc145c63bd8879100211a406680d301c6024c8a68413085610b42188e5b19f601540594e5381c6393637e86fb1cca39a46d5c729174d336e0cf846901be034c049848b091e39746e8828301861de43bd887710f21dbc3cb87bd10021ff42098005228629166f8840b047633b412080a68ffb0a0c06680d3012610ac21684311c9a33b420580551be24a7405a47cf833e024c0308005228602046f8821f237e36aa0fdc09300c211b41ef81fb0cea35143fe8e4503421f3a3fec1fb0cea35141ef846d012601840cf87cf81861df443387f70eb91dde6de840b19b51d761df83c507960dac1b992af240a39ca0fdc3df08da024c03081fb1c8a37240d086751b2235142fa875c8a6b33942058dea83f711b40498061033e07ec6a280c30efa219c3fb877b10f21e5c0cf83df08da10a6071809300c20f260b783c483f7122c0cf80df01a60f7c236809300c208cc061827f050607ec6de8373081608ec1e28cdb04821ff42188777259508ce030877b0efa21e443387970fee0f140c2c19f01c6024c0b7c00f030d038e04586fb02de061411980e301d603940768d791ade33541468343013236241aa8483253508ce21483c90dfa05bc37d808b046616842d984f51cc110a6119853522d21f3c70084288f9f0614119816f0df6022c1e4853522d23644238926d01260a2c214834705aa0be490684f51be234cc140922e8a6b12540b7808b0e0a1c1c29a84290d0e1bec35a86a9051a0d0c1a3835509f20c0a29ac3c904661bec33a853504e619b4303917904ee374229ac2330cea0f24214820b8116018437d829b06860d1c336834905aa17c430391791ba208841054429879205bc0c2914e879305bc37e86fb011608cc2d081850a6a45f41e491691c02461a1e4c535077e1ac435483c91b22185c6b78d670bea088452243c9a2fa14d437e816f0df6022c11985a1030a49d491a847307920f744269187013e10a414d837922e2394a1e4c2330a6a45f40c283c9053635e21e4d2750116018437d866d0be219cc7218dd91c2a46cc1a1822107920d243e752758ce6376413b8e14a46b45f429a816f0dfa1bec04582330b420614030918705360d0c33683490be219cc8d98dd91c2a0f3411087cf8ffa0aac3f287cea3670dac1b992af1cd9461e2d98e42a2fb14d437e816f0df6022c11985a10b46061491a878187be11b403091b305361fc41e2836b06e64abc71f4535877e1bf40b786fb011608cc2d08185012601848be92030516461c3c08d9123a21d34140920d018614d43149274a41b060437d920d1af24a8617c8346a4eb0dcc145806d011601843bd877d10f2219c40087f7082a0f141e6842b07b20f742f882150036009c017927501f6394c28383b48e9b49b437e86fb0e9a16823c0c6770f01461e8be808b0dfa05bc37d82330b42480c6c28061046605bc37e86fb011616842d183df08da461a8d9c46d0df619b42f891b2a2fb08cc33a8d9108f6) (q (ReplayFast.packedGroup 6 0x37c06983df0296024c03083a3065608fc0e381c31b9238146d28277044200e405d41c387be052c0498061177a070a1d1c48b019a034c1ef814b0126018494c80c30ef221dc40584a1046610ac6e48e3f1c0a10c4216822122a633946a58e388657052c04980611bca37ac13c81c38466030a0a5c0e301161bf437d829f029601b414581c308d20e8c3b18d7d0656364423b842901f603844b5865712cd1d8e1d1846905160efc23984790852366433b91d088531bf437d8e771cda480c2d043a388d21bf437d846d08e211ac1f3914d0b4233849018e5c8387052c145808b10060e8c0a5828b24da01b414f80e301161bf40e184291afa36446b58d8901f63664070923b12cd10a66c484811b0107ee8b681fb08521d743a68dcc8ebb390c2408e3c8e9b1bf437d8daa885307ec73d84811cd107ee242848f1cc1070e1d1814b051649b4049808b0df607ec1a391a505aa0be421487f11b221d8c08392a903861d3414087cc885307ec0a5808b0df60a2c1a382f9074649b4071809300c210a46c892a90386120c2448df51cda0a043ae44938926030a3b1c1fb0296022c37d828b068e0be41d1926d01c6024c0308d3b1a4a36641408d370ebb030c44684938eba1dea214c3bf0d521acc24941fb8746052c145926d01c6024c04580610dfa1bec0fd86751aa6030c3bd877d10f2219c40087f719b61d8c21482dd0b42480c522884d06e622346d7476382960a2c1d181fb0cea01b4071808b0dfa1bec5d3891b0e52038407d8e7a83f70e8c0a5926d012601840fd87631aa6030c3ef8e43090639123efc77b10f220041d18763029649b4071809319ba0b7424184890fbe223473647638922121473b41fb8746052c145926d01c6024c045806103f6354c061877b10f220043b18cdb9bd6390c6c88d99111a38fa3b1c09300c2030c3bd887910021ef43cb80cd0746052c145806d01c61bf437986fb19b62e8c5d38da1030e1ca43938e5b001e0034087810d1cf642dc1168d850c7a18ac3b1841283f7024c37e86f30df6122c2428e6d1c8637d41b9827f01862e8c5d3877b0c4e18ac39388790f2e20040fd81868747052c145808b0746200e0cf920c87470e8c688814a87470e8c0a58df3100645a493680e301161bf437d8dcd0b42433c90191ff174618a48db4dcd8dfa39946fb8e7f21e64a347374803829637cc93680e30dfa19d46e688029be7052c936809300c20f7c33a8d5302dd10a63be88670fee1dec43c879708510b7607180931cfe37dc16e888d1cdd37360718d3d8dfa1bec6d58d908747052c68883a299ef123c713488d86e64ab20e1c1c31bed124e248850487470e8c249819f146a123471e44938746052c936888d01c61bf424988039bd638f46c890f3251a38fa249c14b24da22346a9809300c2030c3bf885b10560e8c07186fd0df645c42c0849317462e9c31486531742183473284891cb9124e6fb848d1be10e8e446814b01c6024c03083df0746067c0ce8a351b2234b42448e3f06e6461c40188670fee124a1d1c14b24da22346a980e30126018406183a30ef621e44008cf71c8a36442448e3f06e6461a67bc14b24da22346a9809300c2030c3bf885b0fc21df443387f70ef621e43de879707460334145806d01c633740c3800f001a4b0411685f104824a0a66ed26d1bee1224522c77d10ce1fdc9368cdd1be50e8e1ef888d0296024c03080c30efa219c3fb83a32552124e5228e208747024c03080c30ef621e43cb877910ee1d9424a83bf0ae6124c1ef80cd01a6052c145806d01c61bf437d8cdb174e36845b881870e52396c07f800102060de403f8d17084e058c02c83a30271336e3bf885b1056038c2c08e56948b0a2c03682ef043217c41e5488d829649b4071809300c21bf437986fb0922122c2478a35111a38f46f88e651cba09fc5d18ba70186189c31587270ef621e43cb87bd1002061c8a181fb83f6104a51ac19f03423912446c09300c228d4061888d148a09fc7104a45829649b44468de8946b22341ef82331c412236247849102960a2c03686a90d66198410c82ef0a0906163be88670fee1dec43c879723ea4b040c28e3e8ffb18a46f447f18cee38ba3e7c08b0df61f3a0a5c08b0df6052c3e7c28d06860d546ba47aba38e030a3b1c5630ec50f2637e809d246e259a0a5c14b07921a0c72143c98296038c1e487ab0cea373437e84690df6022c2d0847b14691eae37e8675065639fc23d847723e239321e4c19f0296024c03083c90f5619d46a280c30efa219c3fb87cf1a0a474c1e4814b0f56067c0498061011619d46a280c30efa219c3fb87cf1a0a1bf437d85a10ae60b5c2d9913e8f9f1bf437d808b146a16823d5c0e30dfa1ac43548483091a12443ef916d1bb21e0e30b857c8793038c37e86fb0cea0f246ee8dab1bc10f260cf809300c2052c1e486751a8a030c3bf885b1056038c37e86fb0f560efc87987cf0fe22e8c3c18ba68fe301bc04587f11cee37dc07d87528fe3067c07185808f9f067c049806101861dec43c88010f7a1e5c07186fd1cf6395c8a680fb037a450c209891b045a10ac0528241016e33ea3d5c0e30dfa1ac435486171c9a15f46c843c98296038c37e86fb0cea35141e48e53090239dc6d58e7a8793067c049806101861dfc42d882b01c61ac435483bf0c2e45e407186fd0792) (ReplayFast.packedGroup 6 0x8cc94a836524d108ce936809305aa0bbc94441fd8182082c0498061021a052c087926d0cb2030c3bd88790f7a1e5c0fe80c101c6024c37e891b030e0034081822d0482091412186731a2a33d46d9916900ae033405841fd853249b437d8df5090a1a82087c20b021a024c03081fd1a8a030c3bc877b0efa21dc43c88670eca1e5c3de87af0466043c07180c1045607ec6a2820b01261bf45d18187001a08b412292150552486c6f042a98416024c0718187000203fc37e89170df62e9c04580610442455c8f0807d05aa0e640b18161250d043e11980c10416024c03081fd1a8a030c3bf885b10561dec43c88010ef221dc3b2810d0296038c04586fd021e390c71e875d1b9237ac879913d044238fc06582a907ca38e401d836f0102104c1ec842b097613d42d1857b1c890aa604e85f10551043e119820b012601840fe8d4501861dfc42d882b01c6043c6f091d30559043e119820b012601840fe8d45021a038c37e86fb044235ac195810f15020e6637e86531745043e0878e6886570274061877910ee1f1c3d5916105aa06dc94a823d04820a92119c20b012601840fe8d4501861dec43c87bd0f2e1de443b8765021a052c1df92c904661aa435886170296038c04986fd0df62e8c5d3891b030e2e8400681030ca608b468b92bd0482091402c8cfb05bb03d4058423383fa3514105810d012601841198dc91bd63644110809d0bea0aa68b081b7047a09048a9423381c6052c06081fd2592082c04980611a8a030c3bf885b10561df443387f7021a08cc6f08dbd05523414156c5811bb90aa606f847f19ae0dcc6ea423381c607f435486b1077e185c105809300c23514061877d10ce1ebc3bc88770f8e04341108233013a454c1558241252a08f416a81b7040908ce37e857d1bf5082e0cf8d7883fb19cc08680c101c61bf40e1c2a91bb10436060814b01c6022c37e8e150386043470e81fd1c1a08cc240820b251a3792105c293227907f67008dc11c3a1bf435886a9077e1e0a0e1c14b01260184702819f021a387414380c30efe216c41581c31c1a381470e819f01c613d42c08e188387052c702819f012601840868e1d050e030c3be88670fee1dec43c880101823854071808b0dfa1bec0e1926d055a462416e41c39c3a38540e184831a0904360a580c10ce63852060c14b01c61bf435a86a9021a11a4060846d08e211ac1f3914d03fa082c119839921e6140c71f832b1ba90e6623680e30dfa0aa46e8432b860e34dc16d8b068553088451f42338dfa4752086c49502961c14383810d0d0d05be110921e821f13f416b8d40821b05bc04586fb021a0a6c1a3810f22d20ba467b410f8296043c119820b23f209dc6688dd08467022c37d829b068e0b5404980610922123c6e88e65044209dc0d09239018648cc6f8410f9c1a123c6688ce104160e8c6f2410d82de052c071809300c21bf437986fb04660aa493691690cb21244245848f146a39747328e3d1be2030c3bd8ba3174e21e4313862b0e4e1e5c3de88012286061c209810f021a10ba154c16f0552067c0ce8a351c7a140c69642a982de08cc154814b0126018437d832b1c7a3724668822104ee37ac0de90bf0cda03440659153048209148b9432b82de08cc328814b01c6024c03086fd0de61bec13c80c30ef621e43cb8ba3174e061c006810f021a0cac5d085c70d9a17e494b88468657181c85f8dd08553038c049806101a6037c248848f146a374471e82830442030c3bc877d10ee219c3e387af22a60aac120929504760b548ab8df0846719440a580e30126018437e86f30df63814706819f21e6123c6688e1119c237946e08bbd037a2e8c5d390bf018618ac5d0877b0d9a21e42fc8797108e061c43f810f021a218a0b7c49502961c14383816f0d0d070e1df86a90d62185c37e86fb1c0a370470e8e19030b1ca42fa8c6e82df08cc1ef80e30dfa1bcc37d865102de0c8414d866d0c3a186c5fc834117ed05be119916901161bf437d816f033e28d42d085a30f0105be1ef8185012601840a5929902dd06160a581c3030a2ef413b8dc8830b070c11983df0126018437d80c30552356c14a8d2303090aa6049806101861dec43c87970ef221dc3b280e31b7a08840408001030d070e0a581c31c0908ce24a814b0e0a1c1c34382a901be022c37d8491046628d495091b88467124415480df077e022c35486fb0d660e64245814b01260184195929901861df443387f707be01841198b871c7d0cae154926d07be0caa154c49502961c1438382a90d0d0ab6702874d1c390aa606f814b0116018437d8491055202fc0d08a351bba38641a1834704420d2416a82ad21d637da156c0df01a608fc11d81b704824662154c14b055208ac15691f9074709f46e042ad8552022c37d80df07460d1c16a83430916024c03080c30efa219c3d782ad258a3752156c09300c24a02154c0df01161bec1d183430692122c06983df0296024c0308657047e08ec0e3824105521d8c13b8d950072088c040876910ce1f2c156476381be052c0308dc11c2236741b98039043e02043b288770fe60f12154c0df01a6022c37d83430692195c11d824109160184061877d10ce1fdc3d78763055245542f8822123ea37523b1c08b0df6037c1a382d501a637046ce821f23b1195e0308de51b7a09dc11092848747))))) (q (q (q (ReplayFast.packedGroup 6 0xab20c2c7090e0e118c1cc81738dfa2c3c583840d160504366bc86831b0a19d435486b10c2e1ad40b98307030a102c6c8810d06de359a086d21702190706007830d194d061635486b10c2e36446b387070e12118c0e08429082105ce019867501b6033c38586b50d521c140d88185046605cc11f82a905fe0d8c8da816e82e7070c6fb4033801e00cc04e8289047e05cc64b842f00660274144823f0042003c0b98c9701ee038433a8d5f1a8e35646a8840b0e121ad435886a90df61c1c30b8d550bea07f41838d1905b610445a984630e52120c6ae41fd82e6003c64b8033013a0a2411f82a91a9d05ce019809d051208fc0078173196a10bc019822b02e614d48df8da5007e37240328675244e364471f8093013a0a2411f81b71c7a0dcc2fa81fd1a5a041c009874f10f21fd48ed41fd8d52003c65a8033013a0a2411f802b0042102c35a83e682e7024c33a8033013a0a2411f80210476090420591bf033e05cc1d1832b03f910be07b80210036105e1f8808883fb003c0fe8cc0874703ec24080e0865700cc04e8289047e00840b9801b01ee03841e8808883fb003c6668477194a01940fe42a981ee0aa20b9c19f012619d46a28033013a0a2411f802108161ad435491d102e60c1c19583c90746375469b8e6d19e203a416b43a38e0e1c242058463013a0a2411d8241047e1aa4358861723ca06dc11583a3082e359c0e0c2db1a7607046674417881608ac37d841108521ddc20b8dd888231bf42088b3e88531bec2fa8e6119da105e2188b2b0ca62cba208cb51081a2ca21d1c0931a8239ec24f87f91cd2041c1d1432b8126067c35486b30a0a05ce354867523a24794019809d051208fc01580210476090420591bf0d6a05cc1e4832b07cf03dc15482ff02c205ac91443c981f6120c07041738cea00cc04e8289047e061407b8172830b1aa43588617001e1bf437d8ca5199a32f48ee818519910e8e1b9803f086203a4053801325261dca195c00f03fa33020b9c02b00421ad435482a905fe05cc0b042a98042006c91241fd801e32946628ca1191e0a0c01f843101d2038e8fb80a680671ac435480330cea350c0cf819d146a38fc6e48deb1b2234b428186290c2e14ac71e4033a36207f433a8d431ad60aa40198d788117012c024922880671ad4354830701c61bec0198dd51a6e39cc03281bd020e0b6c5898b0f0ca61ecc10640338d6a1aa418380e30dfa0c3407b803306562e8c045862905b63782195c30d01ee00cc27a80a38a664ad416d8ddc80671bf447488ed160e2c3c207808b0c5210440838de1037a0b5c0a7878b10b61d543e08013045a00cc0518241016233ea154cd6b0cea1aa4358861706560aa471f432b8d5219d435886170d6a07f4183832b1baa34dc739920505b62c32195cd6b0cea1ad435481fd060e4a9c18683a309060caa1d1c0f700d21bf437d85a10a26143c046436f85b634cc6a0808b0a550cae37e832b17462c1c314836f1bc10cae186832b0733359c1b7c2db1a390cae06680d90e121c1c587840d1606118c22e804921810c360078ca5192a4a2c66642dd80920222086c6b10d5237c430b810d161907f60fe8d42855b34f473f42338df608cc3148bc10e5214c2119ce7f0a6634f20fecd850cea35ac0fe850304650aa66e48e3d1c123642119c6a90d62185c6c8862923de2ee20fecd851b1a14cc69e8d7883f7003c64e41c39bf61ac43548df10c2e0434955418782d60212071c0e304fe09f46e440e381c637aa0b6c5331c65043e186927f06aa0c0a045c10f1a81003e045915d001e350a0a5d2990cb23792087c6291a4904366fd85f51b79038e1418dbc8183462c3b240118186494c3bc400f801e03ac6b787cf001e03ac6b7808b01c6003c07580e501da004434186fd0d621aa437d8e151c8639ec297874d17462e9c73b86290ca639b45d090f3091210a430b4011802219dc00780eb1add004600780ed1b11003e071814b001e00440608d911c02043490c8221021d0306339814b0182003c23480e30dfa38548b481c28023003c07186fd0df639243398011001e11a406080e30dfa1ad43548e4322d237640b68e6121e639b423a913f23fa0b6c1838b0682db003c2349169018211cc23c8e6d02da39da0b7d29524d100460078011256104368eb8e1c8023003c6b584691ab63344674400f8296038c086800f002205bc087c6fd147d0046007810d0182022c37d829b068e004413a810f0ce60b540498dd905f234ec083819d0f99043e086801104ea022c37d800f05360d1c16a83430692040e03092c28023003c14d810d018219cc04586fb068e0b541a1834900c237d404e925922be08fc6ec8241036e088413b9198801f0434060814b01c6024c03086fd0416043c936865901861dec43c87970f7a20040fe8233001e040c7218d911c7a43cc71f83c90c524ab420b8011085608bc120824519ca03d405b410383f6196410580930dfa2e8c48d8187259200340818107045a09041228243242a0aa495b874d0c5237342818e5c801f08cc0fe820b01260184086814b021e49b432c80c30efa219c3fb877b10f21ef43cb80e30dfa1bec5d18ba71236061c007800d020608b4120824504864b24154865307990aa668b8cfb1b72015c16e4233821e49b46f4810f24da37ac105810d02961964071870b0e0a) (ReplayFast.packedGroup 6 0x1bc1eb416180d60582043c069010d0236034808c8167026405940b1813202c205bc099016d0f9e36085ee879f1b0c276408980d202220c4c09b0311063604d818c87371bf42a64085880e02121ccc00f24410d9e02690c486bf03e4865421b80da086a195c00f19990b760078cc885b3003c66242ad801e3302154c00f19790a760078cb88513003c6554233801e329a118c00f194908b60078ca083fb003c64a41c3801e32420e0c00f191d06de0078c96836b1cf4390418f8c961c820c3c0eb240d05ce18e826882db193c1344153a3961ef2087c7cd029e15e43c6810f0659052e2d084cb0a95043e41687e2817b0d9c389835e810b00cc35a86a9010a063c087408580661bec042833f254a02140a9814b017a00cc92686fd1682030c024914b229229f433a816d18d608046b3416d8d621aa420b8616817b350c019828d0df6021405e414b80660a3437d8085068e052c0fd41538066021492686750ffa36420a5d22902f20b6205ec347036649340b6408580661ad435480bd23060c0c0a580f702a60274436801b02b602120a9c14b00661aa435a80bd0606054c07b817282a703dc01986a90d6a0c0c8c191c1006606bc14680f70132038402486b50d621acc12e91cf0112075c0a9803101660f3c1cd838882e7460c914804b030d052e06180bd80660a3437d83550686033c06a80c9017a00cc14686fb06aa0d0c06480d5019e49f438486b50d621c1c35981fb029601248b39261011205dc0eb8123006202cc1cd84ad08b9052e019828d0df60d541a180c902960af205ec40b10da006c0fd80bd0109052e385870704de013487b80bd82ee48a2019c14b1c56052c71080330296030c0b986b50d52063c180809b0dfa02f40c6914500d200ac10980cb234505ce019914500d21c2438381730192022420083fb08b905ce8ae8032829700cc0fd817d228a01a404280c922b9030e0078cb0817b34ac0b982db1b8900ce0198d428117071414c806d0c120852019cd791b0a00cc05e81fb011603e403690c8817b02f4964803303f601b4061808b01f24322061c03303fa0a6405e870b03f6067c936814b236201b4384870722d2034c0668491055235ac119804903821dec3be887910ce1e5c3de87f72286030c044821507fa071422e832a818707f4119806d0be2030c1ec808881870a241e38d80817b35e46c28675006607ec0618d01017a03dc9368d53051601b437e8d910c522e8c0da887910ae196c2f882150036468a061c683006649b48d881c30cea07ec07b819f1aa601b414e81b70186123420b83f10c1a00741eb40c3a3a2030c033892b0c5239a20dbc0f7051601b43bd877f10f2216c3de87e1055a0af41208231045a06dc0dd8215061e01343148db8855b03dc0cf828b00da0d2415b832925060b54187801b24a10a769368d53051601b46fd8df508ee0a746f8842f0c1a085214ec0f700ce0dcc061877d10ce1fdc1e2926d00da0f641ed8089009e37ba144c47308d639820e1cd7903863612119c0671b0107f62478ce0806700cc6a14185813a42c20b8c04f217100ce0198d78821b0a5433640a380d2013404440339b0a043406d80cf0066028c35a86a9030a06c418381fd047605c412c8d671ade34746b182db043a288a0fec6b50d520c1c6b392911ad506160c282dc821b361401980a3177a067c049800f0dfa1bec0868d6f030a07f46b38c9d1b220124078823300ca195404e80df090608ec6c4824104b203bc6b1821d22a507f65de819f0126359c6c8865519aa019407380c305ae1df468e88670a061fdc8ef8d80830b00cc0c282ad03f506160b880d7019607ec6c6853303fa48a4025917682e302743858707231e08ea086c7050066028c383829d05ba07ec034810d013203c4070816f89061a1a086cd6700662ef414440a39b0a00cc086809d052a08fc010801b0df6028c06480dd0cda0c3c0fd40a38e0e1c2c04e8295047608fc0e38271036e008400d80a30922038407881fa814735bc0fd80f101c2121424791e51ace024c0cf8bbd03821df443387af0e0a1c2c1b286b50d5205c4183816f0a66028c6db821d040905c66c6853302e207f2086cd850df6043406e80db0cda032406a818506de07ea0c2c6b50d52043406a80c901ba1bec06d866d073206c4183867303090e6601981fb05520dbe024830f8c3a0222086c10d1b0908ce2d0806904650436086830f05b90cae13480b4861f1bf424286fb22450a26032819f01261c2c383826d1ad606f46b7828919aa09140738ab3045a103c904430d8efe030a16ec03303f60aa4156d1b5009201a4382870b06ca1ad435481fd02de0c1c0b8c171239d0aa6385870704da35ac6b791b505131bf4556824519a904360868d6683fb1c2c35a86a90e0a0bfc1b0816e821b00cc0fd8bbd03fa0432119c5130a1e021a0fec0f100ca067c0498d6b037a07043bd88790f7a08b412091c08383362423580c301de35ba086c0330e121ad4354870708c6043427c830703090436385870704da1bf46c6853317022ab40528cd48067350c6bc8d85021a00cc06d80cf038208fc21781fa838300cc35a86a903fa0c1c33a810d019203540e0823307d60b7435a86a9060e07046b58d910c5248f45b39229061e0b62119c1c1019203540c28049082d07f601981b1038719d46c685330e9a)) (q (ReplayFast.packedGroup 6 0xc7415b83689a9732ac26d4d438e3e0da26a0c63f249d34f614881cd042934ee1458d3294af29bc52f839314ad093e893854d049e0b4a69bc1d303aa1af2699c1c5042910662398373079a1e2420c452b80ca06e4295481386ee204a696c47706e617d41e643cb8bea0f2a695c423254634962b48b289a47025c23a875c9a3b0a0c0d391ec9a33039c7424d1781d603b48244d1583560622688cfa907c23e8a4abc04d010d251685686e8927f251449f839512ad25161cb839112893416218842d1e3d34061c9840d213933ee92090a299ef20644274cf5891e105a678c27704f63e3a676c4f50706105c30783d699d314cc2094ce580ae04f2670c74d0af1337604e829301c1336e297876699af018c8bf4cd58bda07da668c73d082d0ad615a831d0c9e02b4136415384ea0a940a9818a999f0f9c325864d017133361248771014d32e62438cb8999306ac149833c974315645d085a4998b141c28783b4998303cc05a4cbd8b821772448c74d112105062b587208277050400c813a99730dfc1eb4cb58ef2213a658c6450e410ef637a854a87670ecc00e83bc8e831d043904cab8e6e15e2653c5750aa2169a495c6391255329626283ce99430eac1e74c9d82b6325e3718504992b1b8c1804c918a961c9c3194c8f87560f9a637c113031131ae34d82ce97f343ec3734bbd857e0b3a29dc5750a752096412881909b92ee61498342974320c44198817248e137434686e696a32d441674b878b9a172c0184b518d1e1b9a59fc4c507e12ca6265840a961b0ac48d9488d8aa62232583c66701c12a3692e834c832f04c40cb4a458db6104251ac7270a9525ae2be86890dcd259e2ca84109257025c04a88e8922f15740498091032923a62e18632911b12fc29e47fb8526482a004c0650ff647a48b591ed0012081a445c09708ee1d72443c01903e1221638e871f08b9220e2b483fc91030154059487f884a4a8c1bc90cc90fb015c0fb487990f23ad40cf8ea890f306740d18ec090ef1e143b7486f8d8207da436c0e70866010405343c780760f741e380c100fd219e02480b290c7007c85448618b26132c1f8485f835204640c4485d8c9e119242dc6db0851215e07b804f218521560d182db029121462f683f9076d213626585650b060fc2425c0e9008210d405348498312456c09083f0908f101404448458eca020241fc039010120f60b28f6c906f097c39048358dba105a1c0c38307021af2417c56d08b920b624083d69057199420b4827a462081240ec1b923c645bc102481387d20f5a408c35b0e41202636d873d0b161042252c76d0cae1292403c6810e41200e12f80b08d0b15442a4428f851e0af233ec6850cfa1c82400c0df09751ffe39f84288ffb06cc19e47f98ade1c823fbc6f10a4d1fc60d987f08feb0db41e247f386f60ee217dc2fb05ea1af23f8c29b21a50fee1fd91408fdf00bc0fb47ed839607da3f2d21d0fc7439429a47e1890212ea33fc67f0cf21c82132c26504c61c823efc357063500163ae87250eca49dc040800507891f063e0833c8fb7488c04047cf891e1f1e1bb83d68f830a6c20b47bd848202c2135c6db082d099e135871d04cd1ece1bb83e907711ebe2f683b88f570ddc1dc47a98afa0df63ab834c86f70df41bd86bc8f4f1cf436d858b082d1e9607a80b0860b1b8c18342fd85fa1abc18247a1a3ce0f1a0a7c107029d043e0d3810e81c70244071479f80ca4582397c6f50e5d1e6e03790e0820709dc081479786fe438a2c0c47d0b010b5e14182d68f2b0a7c546479180ae43ba1b7c06906dd0c3e034830e874701bc1d1478b81224b2a3c1c05703e10d0637a83408f031bd488c477f8dfa435a3bec00f21750206030808080fb018403e407f80c201fa041c061010518d637b86348c671bdc319462f8dee18ba316c6f70c5914ee37c853a8a6f1be429b420580ca0812053c091014d08be04a822e878f019c1e34415812e10521e2c06707890f3603383cc8797019c1e5420980ca0822106c0650419081e0328206829f018c0a7414d80c605320a4c0630291104e04b84128833025c20c472b8dea1caa29ec6f90a7914e637c85388e5b1bd4396477b90de1e423bcc86f1079153643f854c8eef21fc403476990fe1e6a298c8670a611d8e43387a68ebb21dc8bd452b90ee14aa3adc87710a91d5e3f787ec8eab1fbc3ed47518fde1e823a7c7ef0f291d3641b88348e9720dc4134737906e207239ac83710111cce41b879e8e4f217c428470390be2122379c85f0ffd1a8642f883e8a8f222c2a3469d9116212a33bc88b108919663f2882e8caf1f944084655905a2172315c82d0f51130642d84c08c4f216c415452f90f214ba2f7c8790f4915f644387028af32214381454d90fa1c0a2a5c8830e05152644087028a8f218434e44c190261302009c75b002515163ab80128a6b1d5400945318ea2004a297c74f002514ae3a580128a070a4c11f44ed820e018c8ce449f81e201248ca448580da4942217c6fb226908de04e82368843027c21040b9813202e205ac0990169084e03682128847027c2114427813e109a10bc06d042d08560368214843301b410c423f813a08fa11cc09d047108ee04e823a847b027411e44298df61cd220bc6fb0e65104637d873688171bf42a344018dfa15221fec6fd0a950fc637e854487af) (q (ReplayFast.packedGroup 6 0x34b4789478d8f1a223244cc01f002a04da446c06907b60f7c76a48798bea1972432c19d23011e3679e83d91286127424c83df0f1a1b6c2938163004600541dc86190bca1b0482f8e7709de165435e82bf10c601b403580691d963aac75f8865033a0b5c8c08ed3050a1cc476f486381aa218a432c0970126227444c889b111a17cc2fb86f9097e21923c6c0691dba250c2938023002a0ee42f286c1076a3b0482f80d901ae03540358069003e13bc27b85a10d7a15a4390878d06860d4409f817e8f1b008c00a83b90bda18640348ec901b203542d084ef0a4e058c0118015076a035c036806b00d2427416a90b10a8621e43368ecb00d601a40dc8eab029a1e348b58edf050a17d410650b181aa007c0c48882a13b007c01082caa10f035c06a90869e7b417c79e508786a20d1282fc0d901aa01a437d86fd0b420b7279ec3d91d82139c2758f3d07be417c843508f8fa621aa843c94320c7143418d505f8d861c8406a80c700d2007c00a831d01620624824ce951fdf3a140c88ebe9e7b0f7c72d4ec18046005432385eb076d3a867f38f0492871bc4452c50b114a007c00a85190279229628a89431196008c00a88a51e7a3a82452cec10a3222924a1c9430a323b04465851500de008c00a88a507be0f8430f83b9210d250e28a8fef0262250a7f7cec100d2008c00a85191152187c1dc8fef115d3fde09e8eb49d4301bc7508fb187be0f847d84ea180de01a474fcea107b63a7a7f7c3951e0505160a3814523093f9e1ef83e1210d3d9e3b2918b07893d5601180150bd60ee27a3c64d21d13d0e0fb8f418c9a1c8279ec61f07710f1e1b683c69e67358c1664f27a34e0a9a787c12d11893b060b1850b0de239fc75ac06b1cb63aa67b281651f9139fe00f8015027939ee06c80c70c8e12ea73bc0691db939ce03580691d7a0b6c7874e6f8e9a15742d248938eae224a736d127059d39a60808cd691971bc44654e0d82523832465c5150a16232a732c07b1da13986037901c919701bc036806900460054010861f077207dc465909120c23c24845905307ba087c46048cb802a008430f81f70c3601a43398683119639744678ee7043a3be272ec06d00d23bac82c82232075396e0348ed0919f088410f90429197008c00a83b900de01b446088c51196233c1ca9031201217d48144e57844241c2729c015004207da6cac7191b293936202808c801309dc004479f84ee1e7a724c6b70d76075a722c1b9101f0a1410347db8fb6203a721c04901e2021a1fdc04f07f538fe86f83d69c7b123c1eb482b8e7620aa71cc297254138ce398866c9c5f0de421048058dba10a232dc27b01ce47b232ad1330425105620a865b0caa20120a7c19d029d38ae26683870d7921862b4841d10c1389e07880889c430ec402b83e69c3b2a3437644b1896216f270cc48b070e108a70ac87f21a13846094813113cd383609888a89c1321ac41d85da9c0b197c36c84169bf7130c6fbc6e30d79354631f8d509beb1d248734df3809645026f8c3951bdf170c2ed4daf82b61b8c28b8dcc8d1b1a343478dae9b331b741998d989b9b132c1f88cb90a0935461c985da89b31a5c26c85e0924b15442ba8536921b0c8c1a648ed80aa02e246ed08f1e1a0f7484948cda0ae417c3149062912f248404745a98ae616a2187c55d249d023e46688dd11da354406880c50132005c0138213117e24340ff820112520c3c30c892503ea07847738f3f01ca3f5404d8fef013e4144494889711da0344067808f05b6412c1a3819d0e46197c6e69054921b237404f8099002e027401390571e8a417c122824720b240ec33d868303ea17b4230906120ba10b44864deb864210be36c842e9bd309247a34de599c2169a6e2c56d1b89378639b84da9b6f190c6db4ddd8a9a21ac3764dd9859e37563aa8875214537163238dc491cb18ec4724dc9a20a0b3a6dec651085136e604c8017013a009c0fb826e9b23026404e826d04ce19346be4d6b8bba358e35087d6919b233446e8921863a026404e82b71b2124561608129059d233637889391b723544068802711da084c48a88cd12421574851886b0a9a24c637b8930922b18f449848cd813e36f46b189151ad62334426891a919b23343a488bf0482005c0138dd50e4215b448680a503e2077c04c8f2a919b005c01386c110de23340988d029ad722fc1208017004e0d440f88d6b03be04c47aa82db1ee936f63a488bf0482026400b80270d8636842b5891b1baa1c841a8835b03e2077c6de8dc91b8a24340528f2705b63cf26eac8bf0482027c04c8017004e19143238931124a07d448681e11ba302942068f429b9b11dc9634dc99e82091482248cd83be079c4664dc5813e026425784629b83170c2ee4dbd813a3fda6dcc0d1019e027c37d8347006536de31e89589b43027c04d85671b4136ce20686329b5f13746d5c2cf1b4b1d5440f4da1898a0ff26cec03500f9366639f84109b2b21bc1374d918c9209b26c6c54b0d42176a6c4c7270c5d36162e486bc9b0309bc6bec017004e07da6bcc09f013635be2658595073535ae04c809b1fce3d9c0c88f329acf0dcc66d4d63804a005c09f4d5d89960ff26a9c03500fe1bac3c54d5191da00940678161013e026c28c89390d9613cc27c85130a1a0e6c49089151236157425f86e710d6205c09884dc9a9f) (ReplayFast.packedGroup 6 0x3a4c5d0844308a606947518e8100d201b474c805f0ce61a0c7538e9b1a5a47a432d4ba18122025c740844d1d451e7e3bd83df0f3d23260dc82048ef70b5c3bd8ba085af01bc78f82d71e1523163aa82d285af396c78d82d707b2008c00a8f1f07720e2c3d78e7f0c3e1a0c45988c511a2232437685591cb939fe2898e7e9e370b5c1ec8023002a3c7c1da84530856001c036806b00be3d647c28f1d034a00d407287af1ef6087c1e18f1a9e3f13ac7b24f1b8d063e6216bc06f00d20b5c2758f119d3a3e941ef8fa885af4084788806907be0b5c74e4f1180de3c2e16b8fa49d231aec3578504800303ac11082770eba335c3b2800100f939be1f08e4a8bc7358c2f14cf184fa47ea40ec21f103925d6124878b0dd601f23e4c56d07690a9e0f582a70bde1f224b8c0c7002a02ca1e1c277037209241e1496d818e005405843c381c6029c1e187732462081a4b0d20f2221253601180150d861b041dc493fa35a08ca042c085055923ee78884331d2120ce49f894d07262582003c00711f620ca4b1c5071cfd257681483df20591dee275877a91f7141c16b477b82f639fa26fc4eb02f604e2003c833000e0f644a189710ef623ec4b686c90dce21ac893881712c60f746788e6f0a1a257463584de92c720cc00f8015247e001c4a1897111f625b436486e710d2429443588170ef620cc03680691dd63c2c2fa8f0d0ce63c241ed8f0309d6257427185530e56258c2ca897491f720cc1ec8023002a3c6c00388330ef623ec03680691e3e3bac78183db1e121a0c30c8ef9119208747298ee69e3f230c41948fb87b2008c00a88fb1e3713ac78bc61907713bce10f905291f70f741ef88fa99e305ec67848fb80de01b4464807b115a05ec658905d0d0623ea3bdc83305ae1dec003850d19e11dee419806f00d21dea75ec86b224e4442419c83317413976435881709c52e860378f6a90671e7c1ee800707b220cc20a83dd07be2e847da4cf1915a01ec4644ba1974222bc7bf4ba180da3e3410f88c890671e7c1ef8f710b663dba005c6e70a8e21a2003c5a30016001c3cfc0691d29001e2d180068ef7230c78245ab8b8618e42ee40078016001c4a180690b5620cc923877b02d217dc0bd8ed08bef1bb445a45f38cf6042e340872106b60c6a084c27700be49bc922879f0a5e45ac2fb85f30212042c1028547028a21a437388b491c7150c854400b80162e84461c17b11311dd689382d28017001c4a1800b00da01bc7c48fb90d063e7411088c28017001c1ec83dd082a3ed4005877511c6394c7bf48e380da3e3410f894311873974468477580da3e344a183ab0bda3dfc10f88d111861bb42ad90fc80170f641ee84151f6a01b47c689430f5e3dfc10f800a882b036406384bb0ce6238c0368f871f6e17d4142847b0856035c01087751f660dcc20a8629047e3e523bac06d1f0e1a0c7cd822101d63edc142842b01ae00842238f1f19e208e47ca824523f61dd43c548e388561a0c221845311c63af4678c2411ec603ac1108277054e1f24900878b1e31238e06a806d00d6017c00f8f831eae3e2c78d80eb19e211cc01a88e30482038c0c4819d1fc5238e0368f8f1f16035c01082391f02091431488e29d7b3dcc7b685f5050a11ec06b802106e6105431482391ec12e8600383d901b2035c063806f00da00845d08fa91f4a3e1425d83dd08563e8c22186731f4e3eb42398373050a17d420a8629047e3e4a5d0c3d912862e840b18e6107ba39be29384eb20352e860038943174222d472ec6ed1cde21ca658d09119430f748454ba18a1a0b5a47dc22120dd1ebe01180150f5d22ce4678e5c801723445d088c48013002400583cc85af007c00a813e800f01bc16b800720391ef63de82a6915f17b472948a79fd6064479b400788260f8416b83d9128601bc0038345205108de3608cb0800f001c20982d703ff01bc0358fcd02ca3daa003c41307c20b5c24c849d07b201bc011801511f6229c2868007077240a2003c00707c201bc8144007a0be01bc03680072015053622c8836800f17b42f2806f00d63f3436085d500de22bc11b8241116601bc02f87650ece1e142f7921d029a001c000800d02021d747be81ff03d508de03782370eca22ce8f19000846f01bc02f80210f0a48740a6800702020b6c3ae8faf04fa08dc7cb48af80de007c01080bf200240d410f84f709de207435e82d50595229e1f082d709360f644a188b5114e1bb4435887110d220ec38190a5116622bc29388b7898615bc65048b39d7a22c445986510cbe22dc763c6c70e553af636485c10bfa177c10f889e916701bc03686df0c2e16fc2ed8639116539ce380854f0ab222a426183cf075622bc2ed85c3116523ee4a1817b116a223637688730f1b1d3489847898dbe1892209c06f05ae01a476b434582f613ac29342d7893a126c24c83df0f1a1d1c338873b111a0b5c44e84cb068a150c209434581ae0354037806b00d23c5c28285f50dc61b7c1a28e7311f5104e29480691dbe3b641b98d2d0f12104a16bc49d09320f7c3c687470e7619c40358069113a3af41428eab113a01a475f80d701aa01a40498107033a0b5c3e682d5068a3b4a75ec0691dbd227603680691d95226e376863d2481223606c80d500da01ac034805f004616847798ebd1e2e0a144318ec70126067439292772546)))) (q (q (ReplayFast.packedGroup 6 0x11e466b8d19088e02ca176c069193216ec1a8871301b2035c06a80c7097619cc2238edf08f625d44318e5b0a860d0c17684168b7719e401180d9255e031c2dc84bb088a19fa2dcc5b90b7520ce0348d6706da22cc23d86731dbd00d60ff81870cb6234443c8163000e01a401a883308e60dcc76a88b3820201b4034805f008a3b2c7678ed304ee068c42a82db238a1e1c68c852f11ba06e476692731d9120ce0348ed8806b061c0348ed90cf623540ff81870cb623440b180070202035c06a806906e600d438987190e3e0d4445988c31ace011419e82d51066096c3c384ed89da3afa12dc06d00d2017c297825b1cba06f40dd8ee09cbb01b40348ee903723b8a12dc0d70042096c11c4d6780d23b52459c0d5003e062445942d783e20f9a01ac67b11aa061c32d800707b20364063806905ae00d425d8e7b08ca15a4658c8631fdd25d6034806d1d963b3c75f8d1904ee0674734403591aa16e428e867f00d21c543608cb708ca00d216bc3d912ea01a464c82d692eb036406380690976115464c867e91ab035c06a90ed006516ee2dd872091a3024c04880d500d2007c46881891d0523460498097018e01a400a88c30166111c762465b830e196a445c50306c921e60c386830cb5061e0b181ff000e0f641ee8cb110f209840c386832025061e03682612012040406c80c700be03ac0c382770eca1e143de902f0b6612ec3398447206240ac461888b033a3fa243cccb103fe0f74003803702c60f64036887920123cb44578cdb01ca3fd42158683200a088c4ba487999621a0c65881ff000e21e41ec8cdb0886058c46888d499b703640638023002a12ec28e83b491ab00dc0808f2f1cba22bc7fc48d1806e04040c3876511a23ce4457809706e614ac79548d18202061c3b2878510aa00dc00f8e5d032222bc7fe8d151fc121e60ff83dd000e19ec0b1810120261bc40c3822104ee1d943c2875b11a21ef442a912b205e409c46a8731206211ec43c4cb183fe001c33d81631ace25c61ec83dd07be32c401b810100de01b44ae900f12e23cec4578e5d200525c64b888af200525c6036900f006e003c02f81b912e2116c2268e7f206e405c04b837319b6061a72ec1b9043e024407291e30eca1e148cb852b243a0f0405f82069acf001c0ff83df07ba00dc0b1810107b201bc036805f004600544ae900f09ce232c3d783b51e76400c224809101ca478c0dc8d67206d32c64a68e50974315742d6496d90c622ce0348fee90071cec390467b800e049475a80691da222cc07580e503fe0f7c1ee867b20ea41bc1308f488cf71a0c45980e503fe0f7c03480c307b2031c0378015196238b47a888cb0cf61a0440187209197008c00a84591cb922ce0ff83df00de01b446588b3196241848f188af20a522ce00388cb03fe0f7403688b320ba061c341906e9167001c01b88cb00fa1a0c45788b29197232c0ff83df2041258e080921c919701a4003812500d605fc1ec81ff07be0f7406c80c712da12ec4568fc912c615cc46585f710d621cc41d874d1ce616924b6c06b0b663f244b1c0070eca1e1408090230f7b069490e4261818e005422980b283ff258c003806f203a07fc80a87bd12e225b4130806f1afe01a41548e7f08aa11645d04e818cf639fa5d0d02907c240ca3dec06f01aa007c5d041ff800e01bc06a801f1742001c4b1806f024a07fc036900b030e1dac3ac8277044203ac06380150f79201e33d88069cc3008c00a85691cbb139c1da4e5b81ae035419e4d1388aa19fa16bc5b905ad2e860c488a692c701a40378ed691bb02540de852e9187035400f81888f93008c00a856b0f9120ce00a802104ca07c2408c6b7079d1e7e31e924e8ef7149c392c56f09860f3a32dc06f00d2105676a8edb07b63b5a003c007082a01a44618e9489bf01a476d4457812209dc0738724882b001c72d42d78b761c8422b8970801b09dc006420380d601a475b807387b63aea01ac3d91065003613e8ef4800f001c006806f11863daa006c0071cc1002612480a6800f0f740068f690012001c0b189628013001c0b183df07ba00341ec82d6800f0f7c1ee800708f20034037806d00d2017c03981a5006a32c482e86730d06237483785f501d608840048000806b0f6400683dd07be00d40bd8513040500d61ec800d07ba0f7c01a82d7095e258c7da42d79132080e20a8fb480e701ac7ec88c31eb500d61ef83dd001a0f6406c80c700de3da401a817b0a2612ec658403587be0f7400683d9205a03640638963097500361ec8023002a00341da850d002a0f64011800d05ae1bc41da84e5000e15cc037806b0a0a1b8c18b400d85ae007c00a84df0f3e01cc034800d095e3a92006c2d70de2001c3bd879f00e6080c0d2856d085611e41ec894d00da00d432d8f1908a611347c68d131f3e3eec04b83730019196e1ec894d08f210ac2b68203034a00d42578ba11f3d00d603481c30cf639fc1ae86831e4600d40728e5c840701ac7a940738f3e001c3bd88110cb5003613b822101d6017c00091ed02c601cc8f48109079a003410187cc9cff035c063835d057a20de340883690230f641c584151edd0d761ae88109cbb01b47c680d7018e017c15e867504823efc14280e29743039401a806d1f1a017c00a8021044209dc1e180e31efe09042f681f48cb701a423c806b1d4a) (q (ReplayFast.packedGroup 6 0x25c6ac90f31aaa02546a4926d1a8e356c6af86b10d521e8a403c6fd031a00b48ad80dd254606ac01947638e7e1d8a085c60302151ffe32188e48fef1cec70247c98092389a3d7c739220d1eb62128423098a0de41e747a38bea185c4934771824a0b4a3b1c33310091bce0f08641197919ee14582188cb700ac00c81f68cb31b6c3ff45f7838a085a2f9c6bb060517ae07a80b68b6b12440d987310b4115fe2ca8b2889db015c09f44df872e0e5452a445b83720a0c102445781e2219a225ca0900f62a4a209c4c508150f8e0d68c6e878703a423880e285db174401841098d8e042216dc7470d0d09863038e3c84b70d0c41a833c840712242a185a083ff007409b410b8d561a8c35886b7226603661458214818f0154058405f81ee393201ac6c90b82382437440138bea203a003c01303fe01ac034800707ba3aaa003c03500d601a400981ff000e3aac03583df1fa200dc03583d901b2031c03684bb0856017c1308fc51e4a1a0c45780e51f8e3f0c111824904ee137a02fc06b1f9500d600981ff000e00d408585b300be01ac06a801f1fa606840c48fc080bf0f7401b85b300d601b402f8fcb1f8a3f4c130868308f23c947e3809101ca088413b875d0eca04a403e410b80d601a40098eaa807b1dcc3b181ea806b004c01e806b00d207fc01a810b115e3ab2085c06b002601a401e83d90cf607f40ff8035129a1f2437880070a2617cc758806d1d5e087444f85071e1d00f60ff801300d60f7c7e8403580d6080c1ee83df1fb9004e0ff806f002600f41ee895d006a001c009867b024a0f6406c80c7021612ec39287f6828f15bc1e7410b806a001c01e8165112a07fc1ee80130b6601b402f902f2012069423c86830002404a01ec013006a19ec00383d9007a1fdc09280d5018e01a400f801509860f3c2b78567215202cc7f7403d806a141c085401387b2008c00a825b1e2e141c00381ff0cf600d4009803d0de2051c87d85f684b719ec3788013071600d40ff800707b2008c00a803d116a22c436486e710d621c443988170de61d341f181470f92141c66289711152110c42688ab030f154c25f84da828f2e84456403d8de20f644a6810101b2031c036806900be05947658edb1d8209843418e851d9e00f468c825b0a4e12ec21583ab028e061a12dc06900da3b2c13b8091028a017c2d185b90b6639dc0d2847908ae1f3432c82d505b615fc7698723210d051603481fa821738340034109a24a1caa009c1ff07be0f644a68035000e19ec09280690216004c0fd8e850de2232c74085271d9e03bc0a2842b089a22dc76c809706e604240c3ce531d9104260ff83df00d201b476580ef0cf61bc464d846d006a001c08080430372087429581091016069420984a2828b01a40368ecb04ee031c0118015076e02d42ea85ed04823b2402181b9043a07ac3d18763232e1f2c10282a505aa0d2418a4013821607fc33d80070046005466283df00d2004c021865a802701a41ef8e85089a3b641b9809708b610ac0368ecb07b207ec4a687c91d023b3c13b80ef08da1254080805f030e43fc2f68ec903720874009852f028a1eb41024187812e01a40fd8e811d9e03bc2d1874509461c844068e5304b5042e0ff8035000e040433d803d030e042c27383d900d2008c00a81fb0de20bb41db85eb07850bb6050849507b23b04231410b800e07fc33d8035030e139c074803d07be0f644a680d900da01a401192af05da112c21583ab1d961bc40858e531d9e3b2413b821d1999137e3b8800888970f64176802301b24abc00381ff0cf600d40c384e7007a040400a83b70a160f0e2ea809107be0f644a6806d00d23b2c2f6810b1d923b3c0dc8277043a09240f587a3232e14ac1e0820685db0364011844b0845051e0dc8277043a00241e18773028e209a0c3c0e9007a02841ef849507b2253406c806d00d2017c0118015076a10ac0c392af08920bb43d78ecb1d92137c38985b5100e3b7476781a5043a0f0a26fc4490b7a160c4b642ed87b21fda0c3c3d91eaa008c00a83b5092a43443fb4035800e0f640348187006a13b405082ed1cc232c2176c00703fe061c176803509be13b4050849507b214340118015076a3d5423144ed830e22740ff80070cf6061c01a82ed09be23540b1850d00270f647aa846d129a040406c80d700d2017c76c8e85012e0dcc46587af1cfe3b247678043037203bc13b801319ae49dc0d281a31a5a0f3476e8ed31dbe17c471944df80d23b6c26f81630d0613b2419cce10b5913b603680691d9602840348ecf1db2346413b847309da06740d18ebf1da6007c68a44ed80be0284048810100d2007c8e282db1da634547f744df80d2137c1308e8485db00d41ec8023002a0bb428683b485db0f6401a82ed00460364957818700d210ac224844b089a20cc4318edb000e0f6401a894d030e19ec0b180e9007a0d7406b80d5018e01a400f86f1057a0904053831303121dcc16a91c909d9218e0c380691d0920ce01a844d08560f64176818703fe001c06a8069003e3b6c7678e8508da03bc41981a5033a3b744718ebe906700f4034806d1d9609dc02f80e30492196e4578ec885db110c66d4035830e19ec0b1800703fe21e432d88d105da00d22ddc6a50d3e1412176c83302020f64063806d00d200547658ecf04ee0bb42d98edd034a) (ReplayFast.packedGroup 6 0x37228abc6f919f5002e365800aa15b190431c8adc9b831b9c8568dc0a21b1cec8864f9383ce3e4a6ecc549222620646ec5155871617828a7c6470e8137262e1862e8e5f37243974f7d83ca3df27d7c6f71f5d45361ca81869ee3079c7b84d898a96170c6c4514b85a64526893878ea28b08042fd4f53881a10ea567cf53159d450e0968daaa27f037425d4f899f1215f289ec489084944d626686bca24b101c1c5845ca2471be437b8c209067126c41951218dea1bdc64551198912108a3dfc12d221d14c60dd85310f7e062a883c573082143ee87d86430c762b7287dcc170c7a2b126c2c15b06090ed600d802f076931ce3608d8495d71bdc639496b92d61d5416686950d1e493a564caeb0c7618f45644aeb9856190c57550ef8d2a0b32876ca5d03be2b0a875c6f90dee3112873c6cb0d922cda872c2c10d960b7a871c2a1069543862ac84e296a71b1c36586c916a5437e244848b1efd435e2618e7a83af17340eb4e69a1e610947348504a1a71be437b8c7092d721d44b54e7f9cfe1192401c6c10c8a200a867c3ab18d70de42114afb95f618ec31e8ad295f72bec3218c3c8a7331ac29c50cba19618ec31e8ad0a1972be43218c3aa18712f434d90c2a193077c16650c58b9a172471f50c3a2420f3a860c1cb03e142fe0f28a1c98e71bd437c8c72a177077c7ac4f9d8df23e7285cc7e7069d42de81a8198a167142c64550b184920b4a84ec379084d3dfe39c8f7ea11f1b1c3658b54a10f357c3448695248541d67c6911c9e671a3c799505f9a5a1bb282ec55b0aa2308281ac79d0ea244142be8695059d40c62ae8192a05f079c0f28a16a05704a43af4c6598ca15542a88c2c98cb31942ad8c22a0531b842e886bca04f079c0f28a1ea02b15742ab8c64a02701ec0b4420f8d6e1ab4107500fa01e15442ad8c24a01f30bc2aa8c6695cb18f4572420f841e185a805c55d17b937262a4868f1b9130e636386c9187140260ef8a82a00742bc800c68f1b2935ae6b582d29ffb158c2ae8c2c9fd715742b18c269fa715742b18c2e9fa3159c2628fcd80b6015c1e742d78c8a0b5a7e5c63b0c72304a46ec645084a109c23f848b11ba0b5a7e2c64911b931062ab855d18813f0e87e911c913b157444e49458c7225146f74fc1a4d644727dfcc3122ca3e7a7dbc6410a9937866f08840941f079c0f28a0e9f5f436c6f74fad8426185a26ec12d09b93eae3bc87e89f4f016c1dc4fa18d92493a7cfc6530d9a1caa7cec4bf1a95002e160800a9f3707848574f97825a37c27cac5611d8936ae6d584e29f27079451044858036121233bc67710d13e3e16086d10a8d3e364359127059a1a648574f8b8dea18f444e4f898eae49c26c2c6e31b093e1e0f38eb19d62428a7c2c4af0b793e0640f874f02d13dfe36984169efb0b047b8cf710fae0b327b8c5c30d4217727b0c6510d0d3d6e0f38f5985820b32462c8c50af93d5e2a5872718613d560f382d29ea718e47a942d7805e007416b4c318b8e194c3164af181f60af2567caf10c8218fc5674af195e2190c6184f538c7a18ec56542d7870e0de416b4f3d87ce18841da4f398ac215742b18c109e6f014c0594f2f8ac6305a792c63911393c7e42088430eaa1cdc78f82d08ebf0c8c3af4f1f8d36138278ec63b0c7230ca78dc3870ba53c5e098868d1d053c3e0ec82cc9e1706045944ee988fe122c3434ee183ca32f276ec47f08453b5e05082709dab1f643aa87370afa1a4c2704ed398d61382766c6f11ec93b160988df0995732ac2714df18d1a37c2760c37f090e108a75fc48b0cd93af60f28ebb8dee170c31c8eb5a1b61772758c2c1211d3abe14d86869d5b18e444f4eab8ce6105a753c5c90dbe1af273dc6fb1cf53a4e16782c116153a161608b0e9d0734b43734e81857e365273fd2a3094e119a5fccbf90b4d39ee36d86bc9cef213c3bc8dee948b1cec52248b18e7222c24a5c0071295251e00389469ce70c8c4b64e6981ba0582730c1ab06853976016801d0279396e266803091d318e44744e538636367a396c6cf06461cb271cc387254538ce39f84169c4f1b7c30b4e098e6e2102702c48b052a08fc01792a29bf706a48ac4df18dce21ac456d127102e22b26ecc69b09b9365684786ec8ebf1d7c8884d67a48e1bb26afc54d0a9221ac8828b509ab738ac9514d59995613826aac6f11da1353e03d8ea69a23344474e4d498fa20b326a3c1e51a5b1dd44354d1d899e1af268cc4cf02ba325a68ac653068133b635b815d024533860ae84cf0245336e924834e8e831afc3a04ccd803a07da662c7450b7932c634f87209937129c24582da992343ec3764a8d8b8e194c31a4a5581ae00c21bec37d103d28263aa82ce92eb3af48514971858204c46ec496d951a428a4a6c3af11cb07bc1f348e39f423eb43948faa91bb0adc16d48d582620b4a468c1311197138c461cda505a522ce06580c9047e00ac0c448b18da61042457cbab0ca62ec2455c6f70c7222aa456cc6b09b922ae2e18c90913f1bd444ec6c7249d225627d8cec90a3016c42848798e2a3652433c0651a39040e0758102801300fc00448638c7237c241ac6c31bf50f2e23d83ca8a77154429d4581834e1602101c1ad0405209e3a38d4e901f06bc71c478186461e02406c0f501650dbe078836e8f1703943c5477f801e1dfa3d1c0930dfa))) (q (ReplayFast.packedGroup 6 0x3cca962c0ed01d6384a961cd390d06349a0dfc1b9037e0b32104c1b9043e08223f7c05b0fde0ee2817c2211ac94026817900915d127b634c82cc878b04c44f640c181820f12955c64125554b060568270a57f11341dd52bd88a6220295dc5c11b194ae607682069f5f18e47d752b78b3a20aa3d5c6c10d861eaa370c6e1060d4ad628285091c7945163689144a563158488952ad87c60fc2955c1e71e654aa602880b8a54f07947994d1d9a3a00c276dc6db0b3e10421c2c4cb07091f7e0758eda85870b0c16746ef8dde1f7a76dc0ef1db5405e0769016a54b071443e50758d8e190483a52a1866602f294ec6c30dfa159c390529b8aea3b1a05ac71b0e3e09b2024c04901694a6655881e514194a56210837900654a469488f30822f044c08b840a905f12bc4175293852a08fa449c89312193fa62b0854c9e6b3fa40c88f34a52306447f2528d83ca077c54e528b809a430201ec03f049200f40045289807201fa943c887026d0bc610c821505e244ca942d179026d4a0e40381b6852300641484f29835a0622397c6f50e5d07e602d8031074207e21bdc09501263ca20a9c1bb0486054a148c02d076d084e017802d06f507360e682910425047692f8219023a036c0b050f1809643c2085c10b1a760f9a940c3792231169623e84710b491f8e031806505c105ce324817285bf0b8416f80630fc549fe2b2858508150a6614c82189f1b159c2bf4f339f1a1a2c7994f8d9f1a1ba293ec5611be13c9e0758f270101487623584a083f3016c0fc4f818aba379216fc2df05c2068c90e44e39f02138a93ac5570a9949ae2b1889ea3eb170c350872723ea17728b5c31d056e45aa934cc850c7e30ea05dc0610175497e8998216878b11cc1b983c48827159c209525d86660c5a92cc64921d1494e1909106a4a303ac040524d8ab237c2924c55b0a991e8623d81b90f4149160989110a47f0b04914523d824a490a91dc4cb0b2a141291cc56109c53c1635c86ab06053bae77585f51e09211601c852b108947d66e481d9045609a28f3c6b9060d471640883e68c5b18e43164dc98c723722401c6fb100531062b08c40929b193c4a64def8c7237ba647c64b191d00260738008a17315948fa50b18dea479a087c063021d118603191c488bf118438d845e8f4317d43d08012840f0f8401d807e800701f4001820690cb024c432424fa162093637f824d049e42e2858c54d0a921f9c88290b1069d48de2d288910fa948d639e858b0b7948ce2aa8548a45f43e409c466b8db219ac21452298252490a583c665160d489e20e83f0a44b163c4155221866e0cd407042af84e209bc157823ea43f013c8a0521b8132027c23252198136027c1fe521782ba0c0a68ec0d71a39485635d8c94816b03c405a4f9d8aa63e7252ac0d114a9483e35c86ab0601483625f84e0a41306cc1a1520788fe12ea902c21505f9480e331823ea0b7416c10f8f00a3ff109401951fd8b9a472a8fdc64504de09c41f382b10b9a08fa89ac6e3226947e68c08686a3ef09bc13882b1047d47d62c18b289d533aa476841a9851206a40e051f18a260c6a8f7c3ab08cd479e37b8bc0a3c30e8426383cea3bf190c31e8b88a39719148e54de9a0d637a481f51d1813e47428edc6fd23b524fe1448033127e08b215ec0c501a20af28eec2ff1b0a0c6a8edc0d71bef132c6fb414b829610028ecc2d70845475e06f91d6a27f032489f4229854208a2147d181051d475e06682bc91130b5c95141a9a2be22241228232823306a408c8160a3ab032c06f84bb0d0d474e0d590a8910f00ac44351d186f200c28e7c4270b960de41f351cb803600bc79e51c7856e09c28e0d18105b546fe3a382b72373222c134493fa2be24fa117c629045d10869578032870b0e142104e5b80d6047472d51b78c86298a8dac2ff02ea0c1a897c15b225e32548d9c297042941fe14d866ca0fb12341eb4eff9dfe41f41ee907ea36344641fe51ad9dd21092460c007119e2302547c5f5151d469652e8a87093629a28bec6e101ae1af282cd17d16d120ce2ad8832919f416477388cf20752a0653b81871501468e06580c9068534763718d1ca3332d4c92740d7858e466206ac06d01ae03528cec4ff09e61af28c0c0cb019a19b282cd18120b146661648030a31f120c25d518b8532085289cd139006500060328000a3130c6c06151878ab6461624d85ac98cf30bc2068c66915f22bc5d65183977e194c5dd51818446087477543058dc6133c16486bc836316d42d081b1060944be371912e993b32742935059a0b2233c77c437b85960dea8bfc059027945f61918b10a2f7057c64b5179822a045c35e50d1899a0e227eec2c116113f6e33a826898f72a1c1008c7a81ab01ac06a834305f935ae268842290ff079c6b5441ba1a221fc20d90d49d6f3f7475b83df1fb541d60f39074a0a340fc82a862920a118b62e1862ca2ef1bd437b8c5aa2db0e5c8b651738b161fda8b8d1710aa6155460c5171988e157c611516d872a2faa8b5c74706c945a667d889f169d39a689e8e68a2cf15546154f339e661772176c6df0d7a173c1765155873a0f3a3bcc6410ef13e6e2e186391f351de60f385490ef2441416982cd024a1a648aa83ce9b8318e46e051658c8e119a57cc6410c722be28b0c73b0821457639d8428a2b31cec4024e779cee) (q (ReplayFast.packedGroup 6 0x9fc822414981da1f6c0aa40bf805e07448e583ba8027004c64c82b7017e35c207fc6170c4902fe35f817d0635004e6b882b70d7e0c4c07f82e905aa0c6c0b1801304ae05246b48d6504fa207407680be81ff35c435f82b7063605d468d817b19fe04046bb81a301fe0c4c16a81630d0619d46c393011b1e11c403f40ff8026095c6b4407f812a1182009ccd3045e03fc12080bf01da052401c807f0ece48044258d53002610ac38b86a51b0635ec1bc8206871f1afc978422f856e1afc97940ff8d06361c35f86c107b2189433a814900261b0c15b80ed07c20f7c1c780ff0792058c18d822f1c4a45fc68384fd02ca34a21e4c6bf0d8218948f18d650c1a35fa07fc3df07c20f6436086c304821d943b3882924021e2c215849b092e10c41d98e4f1c96121c85e806f09ea03fc2948e55033615ea1c7c5f1071e33e467581630c1a336410f91e322de39121e3c05b077508be35f822e871f1afc18d8ce2845f0c6c71142078846446421380dd0312102a0dec6bf1ca5054602a86c10d86081a0a4c2b1056e05240728d6124c2334a0a4c6c10d7e1924341814902a20f6433a8625037a09746d38db10f564b2a0decd6107b21c5c120825325ea39442338ded1cb20f7c1408e4b19ce1834760876f1b96393c3dd81bd045d05463418d87029205446b08d7b04a621e436086bf0d860adc120805b077610ac66992f31aa5082602c813e82a3052436086c304ba369c02a8151040f0de495f4151829209746d38055056e054400986c31b5a081c03f8037027e340a103c46b0d821b0c3b68657094210ac1fc83b282931a0c15882b7048205220a8c6bf02a10556216921c82a3058c729414980761afc6b08d8724c20f84669884b0ee6488c979807e81ff1b0438c82b90c922c343a980991b01004e35f82b7002635c40bd831a817f1a0c6c34013856e1afc9788683056200ac00986a70d4a054409181ab0d3e0adc35f884700e205fc1898307042a06b438b870d0d8616f43068c9d056200ac00986a70d4a054409181ab0d3e0adc35f884700e205fc18983070c3a0852009c15501fe1b0432d88470562007c0128b0d07924c042348163005a006436180131b62340c68f8037017e0f6403f87650eda1e1432b87bd094236d42158489077636b42168da6817f11a4360869f0d861a941dc8da707c2081c3b68657094210b46d68489090e1412009c6a70d4a048c15b80ff0d82211c158801f004a2c341e4930102c600b400c802b0d86123400983b908d21b0435f829f0cea18941c780bf0eca4a248f1820707be372c3068e4a817f1afc36086250be211a43c2875b04120f1c1ea85f10d461a7c7d682d5029202fc0d281a30cba44ac29583df1cdd14ae36086bf1802079452e43c78be239646ef83c70c1a399a104d1970f0a087c42a82091c8a33c416a8e47199237e21c7c5f11a7e34bc96182070c1a1d946909197043e3912009c847007211a407f802d003200ac36086c305620a7c12083d907da01fc3b287670eda1e148cb8657094210ac1dd86750c3a08540098d3f1a6234842fa92c28027004c6e587bd085a376c2448dd2802717bc01c80610d86087c0dc81eb0026392c1cb838f118e14ba009c7bd0026396473e842d091239c2246c847007203fc158801f004a2c341e4930102c600b400c802b1a724c0c3b28785091a0fb472f87bd1cea122430e8e6b042a025c1b9852b1bad123623480610d821afc36183b91ca219d43128e790be20f1c72f8487091a18347358e751bae06941428d22a607211c01680190d821afc361928923c60f646eb83b90c4a183472883dd1cbd4c060768d868793007c012869f0d4a0e8c1e492ff82aa1412683c6bf0636341a97ec1311319211e00c82b9108e326297dc6bf062632b26c1c4311b054be669e8d3b04dd4bde18d8c9490f300bc00e88788f5701543d552f58e2e1b0436183b300b6118c1bc83b899cf12542338ce71c963b043c584311c9d4bce0b192f1863635c229fc1ad0a7e456a412c4bf104a14da977c32316114bb62d0814b01c14bae0be91aaa5d3047c0c452e7842a0c1a972c3231601293e5078a4ea5c703dc027c04f01114ac607b808c9fc3006c01783b89ebb15842b18c1492cb04c45a8495f82624ac24a9c64b12a525462b085630aba25446e2895e92ab04a484349538ade0eac90d491b8df2246a449c89312aa15444a948938aaa156c4b2478191261e020a5c6fd01a6033c04f809b02953cb604c809d0e1e1c4c137446184fe1182795c247048a3de277ac3331011110605284409dcb15743d44e8b9e563f840c88f5c9d13064479648a7914e3daa743ce891dca3a1c1218e8a9dcb09141238ee49dc713ac1dc4e899d123b8c1248ef4a5c3132c1cd52df83ca34b6696911ca5bb00bc01682ca8e8319243a048118ade0eac4088c8ea5b71bdc31d85630a993df631c8f7c941337bc4a288430d1e282296cc55d0ac22e42441c02d09a2220c79483f0a5af1c0495351678aae15845c741b58df606d282ec5570aba2e725eac55d0aae2f52631d05d22ce318a472c64d0762239296ac26f25a703cc05952d18b9a07b464752cf8b2a09aa093c2c5024e0b3a966c55d0a991bae375878aa5970f7c6d449a78262269a961d2c31a6234bc07683c6a593009c04e8017013221e404747d38fa61a642ef52c78c7e) (ReplayFast.packedGroup 6 0x1c6438588e52509211618e87190e161ae42e685c90bce211418d8d68908b0f8c18e8315113237cc10b8b0d1ff6233c80d90111f923f9480e8ed1200e0db41ee80eb0126041c4224439a2823aa20b8c71f208a4574285842b2156132c90c831d0e3210e41e791e10a1a43141d885e502e2476c18d80d482e310ac19f831520322074754845702e23cc421b902088731c7c822915d0a1610ac28490ab099627d428690c509d607fc76084390996446464b4439863a0c5430c8cb91be610e419f8ed1203a406480d905907ba303221cc1250e022d4c374886b0ed210e208bc8e5022e04da21cd01b087206628aed0450c3e18ec8ae8b970e023b128aec63b177d455678b8eb10dda21ac89382cd160a0afc6fb511b9b4a0b4288bc3ed0a0943c626585950afe1b6c2088e7b21b306ac97450b3a18a3732822d0450c7e18ec86c90b2a1b7445c72750d98c7e411428c86f1027638447b250c589f2217c59450bd9f2a314a2f7c5ef176d42ce64290af9f2a313a822c63f085641145db90ab899616547c686db167e217c84ecec10a09411628585090a0e18fc5da8ba90c7e1c0488e88730e9a46145ba504197263e545da503d8d5e1a9c35a86bb0cb933d62ce8cf494af295c1fe4883823e0632424c6cd10911eee1c387ba904b154c412441f883e220a0cbc561032d06562ae8194965f1d1c597478588da1e12242c0f7090940b62b791548353464c0d4416b82d643c2417c647105d405e075901682e70adc0b94fef8c923fba258c56d09612cfe2b38b3ea0531b6c95b437b81220dea802c0f525793fe632491be855f0c741574ff58c9247da0d8c49103613cf63228f3c9e2f158478b4f718c7a3dc26fbc6fd1bed3fbe18e91c69cef18e473b4fbb8b9643127d6c2c7205112c63a484b09937191c64d4f8580ae446a7b3c05506f211341db46ad835633721acc35306b21c822f9c6ad0be53a8675090909e830a5c10c4f238c323732790c65f0ec53b8e2cc882a9d9715d491b4ec98c920adc69891c69cfb15742a442278402089a73cc56d036939be2e48c8e9ccf1b047a04d518b8218fc86d8d5082831b0c0a04e598e8a15b47c24e53815a106a1b0c31d0e8e0d82727c1312471391e2b4864b083e0e7c23248498b8e194c2fd47c590921002128c0a50ac61f1412845d18ba208fa722c11b059537e694982669bdb190c9664ddf89d6320a6dac0591dc5362696e83809b070164275922e86031b5c1858d990ec60ccc30d84f906020bf4163918a9b0313ac09d4d6986020c0c14b86149ac707946a944a188da12826a9c54b0afa1a843aa89ec9a7f19040f3883b224e27b64f685dc9a6307cc0fb864924f515de360894d23b5126624c85771f8534ae9108461160d34a630482988cd319a420b4ce98d9248425b1c48916c5295e0c4818d035a0fc226fc4df14ae2992641c0591cba0ee252cc0a1048a37a252bca5709be0e4452c44df89be295a4f4c131025227a2468c56111a1319e23385692546117a3e0c7c1082130be23a8ce88c5718ac2368f66984b152434885da965f0c74324929c93eb4ab46ae480d80a2203223fc0510165112e2b3856f13ea2cbc612844b081a142c63a444b8ade27d461284e709d2159c2b5850b190614342848c0d09363034225847f0849112e6069037089646ac76c447f81ba0334879842708fe00b400e8f6f205a40cc85480b3010e0f747f74c258a1630fa597d0b313eb2f042b3856f0ad62cbc63389f5184a14344f186ed10d621cc3b4874d226214cc2a78129032527d62b3840d1a5227d2597cb2f185e142428689d8985f15bc6178d298a9e18ec4aa4c2f8a122fb2597c56715d6139c274856f0ad6153c3848d2b185e34a431c8c350c3230e437388730f261d3428689e3245248fc09485ad057e2cbc0b4883507c2339c7d94d2b8ace2bac69549f58a1a27d2695c63b1a53153c6ee4d238db64572683c6170ca204222efc1e50bbe0b4a682cd051a0e3b3c10f90049a0f088c10e8eca9a0b3fe476482211fe933e6026914099e306cc2174ce7870e109a671c6470e8a42aa0a0c74502810eb631c8d88828f0eb40a34cd98d2242ba2efcd630bbd334e37681670f2621ca664c64f04ce09c438f8e0508c53256233846316c70de49514b4f8d123772569c3211c3907fe01681fe93df0fb43068cb8895712ac866499b835a42a21b0c2b706c1231e26286c7079e0e2c4a24879a3b60c4a42cc64d07cd215686c90ba909715842ae8c4a85ff1ae435582fe8ebb11bc0d3875c908f058c09d8ea89053113484e481d9346270419189ac800b0184002414980760f840a447db89ce0eca315c3df0ee50306060808083d7087c0dc80390ee607ac315876a8f7b01bc070802907ad1856899821487d30ddc1f446118c22185435e47bb891634aa107c2c7041e40a23d5c22124a11e2e00e80868f0b0f6c3fa465d9a6e08fa313c6270cb908361069175029d1dce0768080890b121404446278c4e21621f4c3e904c11d9e39d80e1160e05bc41543c98dee0f223adc6410c7e2b4a3a9c4c3256917be5b18323161515ee27d84f10d7914ae82c8bc2892f428c5a7448d826227ba238c0d7192911a609481311335118639d8eda87931be45d1427fa5223d92117cd051f69081e1038fbb08663c8a103c435085a3c820e8c1d1207a09e482041d184ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x95481845818f1237620b8c02302e1099635c8d6882e3144428c850b02761bc438f90c50c461b5426587190e16187c30d88911b9a3aa42b98597022e3574203817113fa27dc7df89f882e342c47c04117a5d244040c440238046188c08b8171138a008c25682650e3e107c30085970b2615cc2c08387022e132c90c87130e3a22bc31c894b02121944343892d1619252e7ca8c5a915f188425685730e261c7445786510d0e097c1fc8c66915f042485e4265804618042c185730b020e1c30e826491330e043cd484593ce18e44f5421181ce038a011c2110046045c4228519208218e45df48458e3e21140118601218a165c2c985830b020e1c371811709964864293894311222c344a1831d02761c7c20f92190e321c2c38e86f10c363aa46b480d7015e3a14133805b08ce19cc4de86391c2227fc50186531ee5224638f871d10f3390c90f91ab08cd211610880230c021c7c86285830ae616041c386e3022e05c426588450a32186c09d831d0e321c2c3788d69058e21e40468ea913be18e44ed48798196468c9024845986630b460c8beb072a436c89842118422008c2bbc6e50c490846011871f218a18042b98581070e1b8c08b81710aee084435c884522560c843018306908b42f431c8bc08aef1b9482086391711084630084f50b2e164c2b985810dc6132c38f92190e261c742bb81091a0e19440368211108a442407045778e3e107c18e81170dca18042c18527218a165c2c98581070e132c90c87190e160354003857722fa2c3474280af04ce015c026817e8aef1c7c20f85810e3237dc30084f50b2e164c2659219063a05f41728e270cc619d4339887901c202bc07e40d59f2a2fca011c60109ea1c7c2c185730b020e1c371811702e2132c90c870b0c3e035401189c51122226463985c905ca15dc683894a913322644468f9518992266084911d10e61d3489888ae91231c7c0b881170b020e1c3008023138a160c2b984cb2432251c2bb85c904cb2ebc5e18bbf177644c44488f9e80471604265871f0e3200bc011802d003a172c52b91d104ca37da06ac1170c02187c38f90c50b2e16041c386e302e2132c90c831d0e321c2c06a88990d724ba46ae826506f215dc4e2cb8b1f2a2dfa132c6b90b0205c4265871f24321c6438587130e3a0f9c0ec826503de035c7238e81171522666398d688c031804265871f0b022ca442f8c970dc60fb479147979f2a2f32300c6010b02132c38f8b2910be0fc464b879713de0bf2308c291059d183e38c870b0c220c1a300c4cb0b021c6438f88991b5e2ca442f8519192e045c30090410c72183c0f29155177d226637889dc8f2f1604265871f1652217c64b83f10e321c2c0d592e907da1e5a307ca430c72291a1c3c6e309961c7c38c87130b2a4b3c2bf841121e20cec1f8848b10be0e1c0c48c970056225430786210ba5160618e871f0e2616042ca88990afd160608b831d0b01218609889c48d9f3e5458b45818e0216045b58aff16ba1b3c09888610a3237c45b4486196ba04c4160813b135a48a47668b688b031c0443085190b0204c46f88bbd178516062c08b04977b1d7c5828df116212cfe5cd8f951785218609d8789253e3d923c4c131025226ca2c0cb9b1ce62e62148c131172d09562b98f0a824749145c941178a160954430871f0a12132c38c87130f12045c2ca8f8d21e2217c44a8c96822f0c743c48b3f01aa1c2c38c871f04aa107c14886e3099648645de8117028e431401880d708e20c0c09182111cc1045e5de8b3f0e3e1e242868117099627d43c885811e35189e30883028b0317c429490c509ea2ca48118c6f03560bf480c8613204a1ca42c0847d050e189a78dc255063a1e2459f80d50e261c7c20f88610996486438e8507218a325c2cb8b0d1d0a099c0568447015e4bb4343829b08e13a165dc926d05f92ef628481170c492cfe28689dd863a0c6a3c4c31d06260c7438989dd067e045c3c490190bde18e459f908f02522ef23c4c50d0f112ef67429242967f41646454789863a1c4c3c489dd8b2a3e3444cc6db082221460d587c08f130cfc40e901889ef1c6438586bd0606180c78d42918dc6132c1639133218a0c0a12ac11709961c7c28484f7024a0f3c14881170a1614243c481170e3e142426584f7024a0f3c1bc83b7002a21447b390c504aa099c84e8845899648642c985971619095638f84cb09ee04941e781170e260de438e8255223214242658125079e0de41db8019218a141c594850503120fa489f868689ef05c4284850b09961c643858b8b0dda21ac89384f709ea2cfc5de879689ef1c7c18e817121562d6c27b850d218a132c64b8845079e27d40ff9118908b1c7c08b850909962114148c29114ad211638f831d02e243148558b5b09ee132c9408c9689ef2e343af8b02822f14340b8811707561c7c285850921560e8426587190e16431427588450b2e13dc44c86bd25d244646ae48998ae60eac1d885c9228222644ef89e313c22774329810891330c7418d8ea8908b1c7c59f90c5022e0eac265909d0e3e2cfc18e811709d6431428483ab21560ec428581710dc60c5486780cd010e3aa44e189a513c639cc4f0411789961c7c1e7850d108a1aac27b8116908b1c7c284850b09960f3c28690c513ea486438c870b11321ae42e487971b9a164c2cb88449133) (ReplayFast.packedGroup 6 0xc740118315118e2d7a471c31b1ec9231e46385731119231e44687f70aea2daa18ac02300ee41742c08315115f0d3c66d87e70d1e39b218ac31504f20a7c84387130e3a0904376905f10d621cc0ec87690e9a064c0cc91310b5a067c050803f01ce1254237843701c62424430ccc90d0d21469728b7c8f1310443a685732261183e0c68121005a1b8c441915b1bf603740d6917b0356183c1eb45a790621f9c1a692530b4d160603b85810a1a1e24425c129136d1e26011807720ba0c743d985810a1a1e243898129134626d4371881d0ae615d44e08ad30821207664885a6902b04a44d7458182620c743d987890b2620540118b8f00ee2e4438986ed10e638743a68321194e20142c048158ca2008c5c7831d0f6601dc5c887890b261b8c38986ed10d221cc70e90a50e9a0c8494d9131220e16023c4c131063a1ecc16a80770e2604a43c489b7214625b44398321102a20723c4c6cb0a1a1ba4389831d0f6621ac4388875224e1c0c3ab834d121a0c842c086db085219442178b9505221e24410c5c7228920563a68edb0db644c42b987c08f6704c40948b5d0f3314344d64789a48a28f23a7c09904cd1cbe1a1828d1d5d1cae283813a8d8b00b400e813e8d1b2e945e18bb5177e155c31c872e8c4f1ae46764613a48a2bfa03bc51300ed180690a82970be5121e06880d7090d16a60988b988b2704c4582458182622e6a29cc05b0bda1eca27bd0f90411121e371919b08e10f160728d9c86ff04a409889e486fb04a443042c5886211ac07141718aae064c3ce8799220a208429c407786fa05c428885070a1e008c1e2812906fe40ac8b38325064e01dc5cc8913171e1b1c3738cfd19b621ac43488730d360b143b48823214a1e4c0cc816701ce043c3e68ec708ee14da03bc327064a40ac0948df10d1a24dc5bd8ba5221e205440f90a50e9e1d540b48167024e01dc08787cd0e5611dc412437f82520dfc18a834d174a1f9c20cc817221d0f163c489b30ac237c44df437d82e2141c2888713078a15840988df117861b6c2c58411064204c42b08df100460df45d243ef82d201ec53f437d82620df488743c5878a0c844048b9a878b26cc1bfc12917320c561a687e70fd2449c9238b5082e30c7428381711f2a2d720b8c51116d100d66f88b5c80470c740118171006a0c541bf850704aa0f141f7856116b90fbe44f8b68878b2f4c5e189cd0ac225521bfc51300690c5601a85130a0e1e2418a80350a1e42e442f831d04aa008c38f85070b06132c8438561173644743af8cfd10ea2c1415f87570dc6325c1a68dcd0642183a18ac1710e3e00d428385130a1e42e442f8583063a09542658bc3062a1b8c64b8dcd06360dfa1c3c12907890dfe09d885f0c4e4ba406481ab05fa184c471808d1d520f1218ac33f062a416480c4035863a05c401180350dc60dfc1f78419070e106418e80350dc60dfc5b08b09205614344db4419806a1b8c18e8255004605c4362837f07de2c4c1609229118d0fbe12a8bc307de2f745a3902b0c010fbe82c8b690dea3b921bfc0350dc61b7c0b8831d00460dfc12a8b3f0dea09542ae854d0fce46642c9437f806a1b8c18e81710046095459f86f51fba257c5c8403582e20c7401a837f04aa2cfa1f1c12909190dfe01a8171063a0954011837f0a1a2ec42ae895513810dfe12a8bc2806b00d41bf871f09960fbc205437f86fe1b1c01186f5061d0dfe1bf831d16c10dfe1bf855d0e3e132c01a840b0ae60f8c977912a87c71c7c2658035081615cc0b8831d00463574203837f175a3efc5d592d90d8e1c64385850d1f5a26dc09486e7245221cc15f879318e6059c18d814309ed0dfe011889e806b008c1bf83e3090e00d444f871f0aba158c36384cb25b22e0c1e788b707162ea44a28bac806b121c1bf854307c60c7412a80230e3e16047e984cb0a5215742b08c4d0a1a0f3c45b84f513fa0e2c63b8129006a28247b584191ed916062438171063a0954011892d167d121e0b8831d04aa2f0c1bf83ef8ae605c401186f51f022eba1bfc171063a0954011837f0a12145c1f7884b17861bd42c08b9887df132c42f850506fe145c1f78509063a05c412a8023090e0c6c09d8847091a3d92243d2d9113d0dfe2d484cb0e3e0fc442f850506fe121c037802324321c64385879b10a20afc06b88af0dda21ac89382cf024a252c44f92d90ac6051c4e2c55d1705252e0b8831d04aa008c5d88b3f0aba24b64aa88c78a1a2702457c31d0e32132c385879b04aa0afc0b88023118e22bc5e148c782e20c74831884a915f1bd4889895f025226fc2868b98912315745d74877a54e292a053c877014d189e38c870b0c4d21461bf848710be27bc3cd90d905f916a6265885f0a0a0fb438f885f1b9a186418e8255216205c401185a9176a2ea42ae91688b53095485885a9175e2ec47ee871f113e1b1c921812525b2231c5d646018a1a27ea2d4c2550aba15f42a48757248e1bb42c9cb11178624345b443878aba227a12ac71f0e2616542bf86db04a905c618e871f0e261b5428881710b2a15fc12ac411070e21420b8c02302e2142c2c98b9b0e3e142c96c80230dea15e43a6857d0ea22e4428c878904a9164e38f850b25b2132c2c9813125b237622c9c131206a1bd434a8b8d17620b3c81887d91daa06640c0874d086a16a42054255a262)) (q (ReplayFast.packedGroup 6 0x348a4b2c54d0a9221ac8828964960b15a42bf4af98b0a49fc6b58400945f15a42ca8a2e94973b041cd4a2f8fee280a504c63f0c722fa2501c6db216527f632790e8926b16546cc41b596ea24d40da89fd16da186c5bb85c10df615a48a78b6f0a222dcc2ac8a030c82008c5534a038ec2152c35085dd13ff079451c49fd96de157c31f87611ac628e225fd127248906d65b78935036a1d845ba8b711472186c25f8b7713fa0c0458049fd83ca17041608f8f1a9106d60da8c4116ea28e4488c1e51d762de20dac9350da61afc48886470ada06d4912831f1cb227ee0038dc5095e191c39d8591161a1a1c7298b068aa7154c25f812d2236137249ac93516dd27de11f9293052610a24a1c6410c722b0249acf9516f524464888b6c923b1034463491196ea2dc45b783970c7e3e72477c31d06d122ee098874b1e3122d61d88e21079d22a65f8916d180122962c28cd08f431b6c59481191b991d8637b8b7886af447c2d641458c8e4332003c943000d01be1ee906680db0db43d0406b8d121a4c3b0406983b23ac2003c007117500863238418802b1b2c91f4007800e145c00a88b50a123e5445440158a1200542a78911025a37c449a40158a12005200fc21d1945005603485170042007c00a8139062e38347b24021803e005409c88a500de01b403586e311de325c35d8e0d060e0d5c1aa802113ed01a62878517003e005409c8e0d0ae62474036806922623d7c74a8831043e1dd2010c015004205140f849f780da01a44fb89fb1d32087474d49fb843e088c7c14145914a0c740a28015004221bc7a149f780da01a47ba8e9704423de24f7cf831d36087c7bc494787ba40ca452c8a5128e496a4f3c5671949251e28b8006920b18ec9274007800e241247fc6f9246523063278270914b251c45288c111fe22a2460c5171181229646088a50a2e135470649df81d6336a452c8a51182251c28b850f116a493448e494782c6007c00a8ff711ff142446048ef80de01b403585f3192d2306452894711fe001c4ef88c111dd277e036806b15a60bf2460d0a310ea1d5c758834f03b20a7c46049dd93ba413a460c06d00d223024eec5f520a927363a284b50d0d252e36486cb145d24ce149903c925b480c312491f9daa0b3c34a869b1ab1118619d8460921334ac9108d22918f37bc457ccb50c59064679d81911edd207e31490728ff3029478c47d59c0200ca3d9c2431e7d134e02684d30112032c69981c525651e661b687988f5b44d468e479980ce11ec8f544d3809a071431081f689a31bf435e84d309a200c2255c64f095501fe0d1807e8ebf01340fb474b89da08241f3472d88b2220236fc05303ed1a3625c86868b5305ec6c045818ac204c446245378916108a20cc6c30ff1100e85190a70e590b1639d8687082e03e4201918e82d73cac78c40e9812a09d48f640c788c6031c22e40a7814e30cc3218af2814f190431f8ad080ef2be4579863d190900d60ff87ac804701dc01a82c5175e00d401182c5174a03a40988315014e00d416280e902621c4c8888b110dc6443c40f88170eae20c41a6832102d50c9636685750fa905ae8988ca70ae610445e140e9806a0b14074831d0e321c2c1928a490a1a26fc18d81291eca05ac16787d90f26404c20c416b937e292426182bf05822c443718d6902d63b4403d84198a122dea192c03517320b1628582c5064a14644d942c582c604a416244098c1e189a192c1310a320b1609d8ecc814f01dc18e8b6100460c745af8035014e0c745b440a7863a029c2858b5c814f090418e802300ee00d45ea82c50f1e20c419282d5014e14645b440a78df20ddc40f87370ea21d542bc813105a6029c4d643778262443a192c7b30c260c566d2910e858b205c3d9910e824306348ad8dfb024200b406e83d70a09060e38f871d192905c60d6915a81d30c7401a861b16d200d430d831501d22c443af911108122f0a074c0230c3600d45d28077175e0ddc18a90150e16090420c8bc301d21f643a68ca681d32e945e1857502e2060c37c893309860b4c167869b057e31cc5da8bbf0d1a07a431c83250af240d488a874b033203a416289248833186c01a837709861c643858fad00462e9437c8077175e0c5480a86df0e26102416982cf03b20afc6398bb5177e18e42a68ee5206a1f9c1908199069e10a4050829f1bf10dde18a8077006a008c30d8baf174a2e6420c87e710620ddc5d28ca7167d102689387e706ef37ac1a64315806a186c2d48129006a186c28689be833b4524809410f8db60ddc67a83d6806b160403b802320ba00d45ce86f91abe00d403b819d021e2dca0cec0350b0201dc18a410f863a01dc01a8b61004641742c0810f175218fc376905f10d6079470e8769115e066413c8009239a47ca087c799063a01dc01a8b6100462e7482e85810baa247c28686ed20be26dc43588731c3a334c3b4912710461e4c4578193033209e40ce9111059e0b0c093816901ce1a6c03d810f0f9a00f420485368f3301dc2c08035004641746f88b90862b18743108bab175229046a3912c806b0c543cc802300ee41742c0831d00691e662c0831d062a1e644ba8afe8f33008c03b905d0b020c7418a908704820b544638b650d923a0c373886b10e61da43c9874d0f32029e0b48167032606642d680ed0072053c21b80a6918f) (q (ReplayFast.packedGroup 6 0x8c7fd82410d9644441a7834d00860a7c13c826904e2073424f90071da206e44ef82a683171b2c373886b224e1bdc8888125102224540c5863b1385265e31084d6931318ec50848098cf60a64343434b853e19d4584834a8fc735d427484eb0e4219fc80d8681204200ec80883e10a8b088476043718ad605042a283708f87192406582b9207a09a22ebcb0d04d1135e36586e506321b9c435912709ae002c2eb8e112221175e36586e710d6449c88881251eb221d43ab86e5098620240a3850922820d3c739896d1da218941908223085e2a2a2a2c3fb018514d636586e710d620ec6f78639224e1bdc2eb452d8aba3772005c6cb0dce21ac41d85ab1bde458c31c88690fba449c37b924f1eb6077400544d78d961b9c4359127107614b426b85aa8a5b24544e544d783ca1306888812913110dc60a086b301860f3c28d8df283bb18e485188690dee1b2c16084d7249d062e18789c8820b444409489968017011c49585c30dee1b2c160911103ba002c3f18371020a151429a87c3098214b431688e90502062a21ac59f086933d631e863b152933b631e92cc8baf33ec2a785d6977b477c55945d79d620e2c2eb8bbc98170c249504895981622522c3c5650b0d2db63238b6c93f716144fd468d8e8a1a322edc6890bb502fe0e280be99b306ac8ad4145895e0512605c6db19e9107e2b4841e8e7b1cf467644c7898e40b252cc31d1ff118ae1ef862a875b1bdc1d645db8dfe33622e2c29f14b102fe00d80be871b0e342e285da934b4b6c09489a493eb19240a0406b9bba01ac875454793ea108c06e8c6f1815135e2e1894509ae151a795c03321e62d8c2824f23a162377278dc5610aae2cc254dc55d15353c2e7f48b349dab155c2b18c20985715742b18c2a8b3b19642ce8b289983158c61a470f8e1e1c4c13444038ca6100a12ec25d1981303e2ab8c0e9d9b15847974b458aba2d12764c2c11b553b1e7628b349d8309dc7934eb3835e1042135c59f04d52d2e36586c91695351e18e86491a8e05ca744cf5f1d123f8a757c73b1db62c1c6914ead8dee291a652c56119493a6e2ae85631649306e2b0856318353a562b0855d16653a3e2b1855d14c53a167428a9d0c722a7a742c63d0c822d32643c63d190d313e8568ad90c7a313a740c5610ac62c826afc5611abd39b631e8a669ca715742b08c4898c315542ad8c609b5715840988daa97d32ca483f4abb97d22aec31d8ac097d318f43218be89c8f193c20c4e218e9a461a706c0f504d90bb636182ec9c0340140bd83ce97fb03d479b49db8a1a0c5a2cbc5630aae2c8a1fec4c30ace0fc41fe8bfd0b2e4ba2404c6cb0dce21ac91f92db13b512c6404858b09622ca26f5cd4704d1376636582c1025a490a6e4c2c112bd36be37b8ab29b4b03cc23f4d5d9a7a357209cd179027136760188b3f226935ae2ca85671b990ce619c866722b1357e2b18a5e9abb0854145826895ef1b2457b45878b0e16f26acc1a9006535260d985a082af0c24198815705f9351e79b826c9a57035c41a4d1d85160bc2683c4b3094e038267ec6b9225d33b636e833b0b221042674c63b081a3d5a61bc63f0c7230da66ed13124a60d32669c63f249133462b2872083eb00bc00e81f4994b158c6094c959f2a2b6263bd2150c2931ce26185049817104c24489f5898a159c4fa4c0390be4b825ffc31d1d912ff636186fd098a1af20d4c08503512f9e19c80e097ab008c1374a0997aa28245ff4be182523d9236fc2690dbe09b25eaca090c762f9a5e5c15d026d0946321825089ab13547088df0970f1bd437b8c8696f31bdc5d9411182220c0a5b7c33101c12c0606b86bc93b315842b18be090a321444ec8b0116ea2dbc5978b8696df2f547568b7896032c044ec911d10d6449c9228b6e93b32c0436581b50ec2300c60589d917fa15745e5924e93b306d4365851d247e2762605c1b512e22fca5e5c63918152d6631f926a90a32c040da8851179639cc5ac4bcb92da2f2a62dc63923e921464288b58806b00d488c4c4d84da072c36f4bfb9a6e08f212ac6411f1106d60da850b04aa2dea5b6c2bb221109565ba8b6d128609545ba8b6d0df606d439d831d004228225b6c25517f62db43b08b0117ca33ea5fdc33316d52fd61608ce893f7163c4fd425596f62db439d81b50df62fec2ae855717a62fd4323825508312fee5b681b516ea2d6439d86fb189a192436d802317f610645044c4d8db6250c5fdc73b0ec215343d4886b064244b4217841117f615cc6f249678db6259a600c8390d3a3722176c4c305d92f8e2ab856317c52c762ae8b1c97cb15745b94bd58aae2dc25e9c5630aba2f92501c595140510d62ce80e088632f4c21a8431085a3d2a21ad089086a3d3a47dc8fb085a10d47474bd39ea24254219908a979b3f5c7ea82231d6519a636d859d0cd12f068e98edb21512ef6861800a973b15342d34b8796023e1c5534b83835e14125b6c50703692dae217862496cb0aec484d02912112d7e07980b689a319448a24007800e13423d6c0070f592d460038f84890f001c24346ad800e1ab2176c00705d92426003890888e3001c2384767800e1d9a59fc007170d07e600381f89653001c9104b07800e2c1a06bc00701ad2c5e0038cdc961b001c58647f1800e1fc2589c0072205038600380e08063001c0184b098642) (ReplayFast.packedGroup 6 0xe4461348cd87260e5460846298c522332593c5ed0c492c96734802d084d2c8e2c68589162523de47b904891e323c45484b15914e41241ee8f3516292c6e7d88fb507ba3ee258cc3e107be41e2117ce9f1d49081e103822f1f652c567b483dd1ed52c2674b821d1d312be601683b89057109489e882a874744fc1d149fba45a08c24b6c6450b9a0f9a47bce8b043e3a22039ceb711ee01cc75c44658ade1192222c445240d254e82783df20a51dbe3b79020903f40ec7a2824720ad1d9e19a87668c53207c1108628903f41ac40f9076929f111476e407d81d6088415591a700f90a96838906f07ba3be2037c06f129d000e0758277054a1f2c91192310005253e4a78ef0915f22bc2d5494f9dda0f6c777406f80de0f841ef906480df01bc834490d9df60f6c77e48f787c20f747ef48a59d4222946508f0891eb192c20c48f381f202321c4c6b9071123c6534840d14fd22967f383db1e051dbe1f0901a8d9f46cc1814677967e34aa316c6770dd114d625789fb198912766308c1f0aa230a2246d2db181d0cb62b18557158d0c362b1855717010a8e39e86dd0aca161445287c50916108c57c802d031100f641d91631bde4494316400b8dba4582004c00b001200f47ca850d16710656648918680130024289803c826b18843e4412f8aae2cf2004c12f00120a8c0058e95001600f41d5813303b2157482f8557024a279c59e413392a620446478133026a2cfa097c00900161c0424640098a6a002c0048f951665002629a86f700123774005863d01c73e5454b400980160a8c29a876f1f2a1b3c37688750eae21cc3a6886b0ed2090421588f511ee18841a69131163616b41a78279034e15cc237849d061a49bc9479201001204bc0718195030234941968b308edf14d400586f70dda21ac2a686391d8d0a8e0058e9b00160a8c37b8ddd0c763e5459042a380161bdc1518cf51bb90a8e120800b0dee3774376863b10d621cc43a8b15164a23cc47887690e9a1d5c898834d069e16b42b9846f144a069c13c82a3061a1d74947876f001204bc07181950302104c591832d994e0cb2004c6ed10d61da482f8009033123fe37b8ddc8d2f18e431d8b268c2704c456e45fda48a29ca26ac6e910d6491c41d8c248017002c36586e910d6449c88885350521134634b84e0897f049426a400b807a17f436586e910d6002c25f850d0d961ba443a875709a224345cd44d18a1a1b2c37488710e0618644b683211a462e542688a3c86eb027404c826e801700f41ba85130d961ba443591270dee1434005924f248a313a1bac03d0a2600f41ba85fd0d961ba443591270a1a002c92280230a62191c36586e910ea1d5c37b8cfb0c723ac41a68cdb03b22434190829f18a64b04757400b8016394a2fec03d0d961434374886b224e184c5ae4375807a144c1ba45318c9236e2268c5c709a10dd636585310dee00f40b185351e72493c31d90a310d221c4381886b224e1b2c7589111008618647ca82c10fba1bdc4a78a5f182a23fc09381db0b8e3e3c2fe837505bd14d6286803c8a631b2c29886f71e72135c92745318dee14d47f58cfb0c7218ec5c24281925618b447482810a611abe3579293126610a257fc63b1551277e38f871d2389272e6d088929357155c62f49a5a5b621aa4cbcae1217629da314cf071e1a18a477b48ff982a080452f47e38f92215c13844d79f2a3f2a26ac38b13cd100e37b8cec86e313148d8841285870e2c7d742a78c7a18ec4cc403d807a0b0c4d58a31054e2c62161c03d002a26f20c5ca6711fe29f2082c1e51eb100f608289a306e2041401e818b054f1bb443a875710e61e4c4359127069e05a6094816905a5062e376886b0dee282c31e84030a0e0a9a01ec105007a062c1b886ed10ea1d5c4398793020a13543808f97144e0d3c09482c289ab041437b8ddd0a9e3a5478d87450dfa008c733418b83161c0431c84d51669062e376886b0dee3c2c0c582a79fd2289a01ec6e5063200f432482a6807b135c1b886e50632041401186190dda21d43ab834f0dee21cc3c987e31bba18ec2ea8649007a265c4e583ab0bee1bb443a87570dca0d3c803862104421dec6f98ed0932f1bb443a875710e61e4c43589a5069e0b0e82f8169844605a201ec6ed10ea1d5c43591270ed20d3c094819920be0b0c01e47e38d8619241208e9b25a20eac31086190ef6085c0928023200e1f8c0b444d7820a1bb443591271446062c260c1291d25123637b8ddd168a062c201c52d14550dc60828afe8317170c31c81e52005041626b89970316041436586e710d6449c88883712176141c2344371a24e3d640ec9111024a245492292db131a20444c5418b820a1b9418c818b0d961b9c438870310d6449c888861906e2141c4f485c7228a100c32889150f4e12321b8d1270a0e2454922898c83171b2c373886b224e19140c582a780460dc20c5c37d2221041636586e710d6062c08282a70d961b9c43a875710d6449c37283191eb218641a7821d0446401c768821700364502153c6e50a4e449c7ac911103b20494408891525b6262a082c6cb0dce21ac89384c1217604120c5c0690dca149c32285d50316277c15349cb93963fea4efc6cb0dce21d43ab886b224e1b9418c8f5900460d3c4e5c29f043a09a40e69006854f1b2c37388750eae21ac89386e50632)))) (q (q (ReplayFast.packedGroup 6 0x15cc3288c97105a0b6a2d2d21f09ce24fc11b44db8a0e089a196d0b1065a12f657f924e85c3191477491d8844f1b9400a822705c2149c8fe87470c8a056c89786b905920f9c3a580bd02fe0ccc1e0444181be12ec16d43c187ee3a92170c6e5044e005416fc3090a4d089e32282270e920f9c2e682df063a46e216fc6c1002a089c1f386b90d561ac435b82df1ad2057411383e70d621aac36086b7002a1ae416f8d6902b60b82172c05d00622c5448342df85be089c00a83e7061204ec17086ab0c4e456c2c6812085c3089c00a87491dea04ec1f385cb0b9a3a7c612808d00ba00c44a887ff113e24f216fc1950029089e32280151dea30944408fef0bca005477a8645032a13dc87c87491d3e089c153c18d04fd089e00a8ef50c8a1d2474f86c1032a2bac46e84f70dc60e2c184921f127e0a9c1728883039a306c0f1c2270d921b9c435881703c50a9e57586bd097a073460d82270d921b9c435881709b62e6a113c9e91be2315a0f1c8f715010736363911d10d6205c61641958dc615942c190b282a7056c0bf4015802a18640ca90e702a63a045908b390dee24120a9c00902a600548fe8a5882a7186400a819521ce07342b186e721f6491c0a941cd94be3aac5624195802a25c47408ec482a7152437b8b96802b188400a407d81ee09c200ac07d001200543728fef02e60adc3e481cd13b6233a03ec61912961ba443583c1002a002459785071d1e065403e915714c101f60ca807d0a0e054c75b41958c32252c374886b224e065448a850d1315065603e863b14b6054e30c894b0dd23884439407d8a0e28ac53186cb0dd221ac96d8a84802b054c00a8a950dda21ac96d8a9e802b054c00480150c8a1d1c16f85ff0ab636bc67d401582a601f400a850715922aec30c86cb0dce21ac8938f5903b6078c38082c110d21f74439874d10e246f414f819511be2b341008227122a049c87282e100f20a9c14381a30b4a335a0a9c07d1d56141c0a98643160501f630c894b0dce21ac03e8a1125b6287203ec61912961b9c435807d0783289496d8a3080fb141c30c894b0dce21ac1e09127222204943bb8e8f1bba3adc37c86f700fa0e2c5208a3b093611021e0c989142d010e374886b224e42ec8648e9b0d2a493a00ac0090c8a1d1c00a804305be0f042ffc52d21ea1be494e8ac68783010c16f855b002a010c6d78ddc85bf141c5574043802a010c28381538dda44a40a942a7840221a43ee88710e0617fc1e082de802b010c376886b224e0a9c30c8015159a2a5436489610a1a1baa00ac0430dda21ac89382a70c762a7c376804310d6449c153863b002a14344cf42a78c8642ec581415383be42ec74d896a80870024283861912961d1c74786e910d6449c153924f0d2a490c166850d008501f64f38a7c8087010c2838e8f00120d2437283171d8e37fc65780eb02a6379c0e68dc304ee255403e42a78a1a0a9a4c4ccf51312287267ac6ff1bda39b250bd1b7142d0a9e153801519ea28c26e8c1df1ba13b3632682709d8f487c6f989df06d1151e0ff85469d83448c4e3854c9333153444f86f718791bae0948998878b1bac1e243c3850a0f0a75cc2cb19d93ade3b08bd31bb93abe0d680e09d57077c758447f982211fc065823e972b1d145ca4ea590ae47e40274ea18d06117a610cac70c7a308274fc0b723023492616cc53185a43ec0c38ac70c762b9a74ccafb1bb925767e9895c9d2f28f40c38a3e9d2b18fc3208a94977b2e143218ab094331b1c37a911d249e21ac50c8fb70c7e284257fcbbd23be2bfa50cca190c862992745d05b209527162b189c4854f0a9c4c84e89893e46ac22f478d8dda3774439878d159139fe2b48e389b7319d46dc4e73804e00a42e94be786762f9a5fecbfd016939a63ff8ddc93e727cc20689e09ca705d42824a8394d2029450f488d911a2a0a71cc6fb221936e633980fd160d300660085aa84bb014c12e4db79e3a49a269bc6fb1a6e27da335c73f066a19aa158c64901960ac41498deb04da11543434d7583c23ad26a5c125116d34ae2ab856114d534965af85eb0d0d312e06e8188985b43ec321863d030e30824d5c55d13552c6662583971859243677f8b19121933b62658e7a99a315745764cab853e3b5a653c0c5010d22a660788a88f8313e43e04ca19e6a3da2648c6f7177d31f639d8eab198931860c2915f085106ae8ad81ab035a104262fcf631d9e05947e347a59cfe01443d280b108ba033471c4c5598a61b247ae4c53a49e1b9c246cecd0ac212344354c5182d63dda624c0b101e630924aec89f249e1b2461c8c07106631f23adc75b12b91cbe0d9872e88130c142848408986b1a2c75a4c338ac2155c56a4c298ace14245014c27936218fc4dc4c25a3021a324aecc350c862bd220ac415128f25741f08946983f30245f5840d17ed307608c84f90825272676889c92035304e62c8c550ca631722a5d18317850e2635d838889b3152c6558d4b0d42136256ccad90c7e19045624c11a5aa09a2607cc0f1822314256ccad90c86304a60ac5610aae311a470cb8d014a2ada3ffcdb70ffe2382608c391072a30ca607c393072a3062525c4f514952e5637e8cd093930f7480e49c78aae157460e476f8ede3b4220fc9c70aea27220a5c41f0ad2052c0184b458c8a0f9a4a0c09f013210c44a04b3d9892) (ReplayFast.packedGroup 6 0xff62ed8c35249d0f06112818520ea2d645088363959e4a9a112c185044a2bd454581df0eb633044b54225830a0d8c112911d10d61bd41fe8bbd0a0e0f02112d11d10e61d34112861d08122b2a112cacb044a49aa1b1c18506c6107c88e886b0dea10dc5de851b078110de0c28576883f06141fec3fd223a21ac89386c70dea32949278ad903be23521b1cc95083e2b2c28d8ae90ab64474439874d10d61da437a83c10a1a267409483630b59107e64a8acb223a21cc3a68409957e141c8c38ae887fb2994537855f14310f067f5854c876b041474a434b919a2cf217fce1103ce11a2170c29b068d0b7e96e8e2a8523026c04f8400844b3e5456c41e3914a25020e6cdf709960a420c2c6190029059e0ae8d688153014423f4015802a02a40b38507039a143461481850dda3b0443541858dda26943728c2b1bba0c6c6b940158c420054054850d0dda21d43ab88730e9a1e4c435912702ce141c36e81cd030a08940f18bc4844b059c00a86dd0152141c376873b10ea1d5c439874d0c6e130c360822500460d2c69b8268844b337456441e3938604a48098a4c830b1cec31d81e318f21b240c241e3a30e33745e3418597b627e466d81691509059e05486210c8a073400a86c10dca1b8c28382250b9a1434376886b10e61d340b3818500460ed40f1831b1aba089c17f8d73239e37ec27c832112ba407c7f2902305c22f5a0c2cfd315f61bac4ae89990dee461c6404167802a02a428682250b9a19140e686c10dca0b7c01183b51aba447443987930a0e1b8c37281e30636050c11382ff064244ac0c2889f05c2107c0948166876b008c35886e30c8a1b041d88c11013a054c286815d03c50b7e00a911d10d6089405486210a0e0f041da850d044e0b7a1e0cda113960f021dac3b1223a21ac3718b3f02ba139c1da82df85be0f043808ec087830b7c37a889f0f1a2b242ba8c20876b1bd46e68573138a1e3216fc6f50ac6227c3c68ac90c76190c2ba8ae683c70c6c0f14225802a02a431085070c8a073437283e707620e841da8835058e035c4e5850d0636089416f43b58e0a0f04286918886c710dc0cc4359972e18ec5bf42f58d620f9a170c34d24961fa492386e90d9230e431d8c8885230bd428240a98522008c00a86e30c9a1b0405482e10e76118481488030ae2132c6bc82f19a6e175a054c291004647f4326801505c20ce423087a7047e3fd4608809901510b8614891fd05c21b940e6831b002a0896011864d0d823fd404c84570186089442c835906c508960118d5d0dc6078c17f81af0a06089413442e18522008c00a86e30c9a47f428983b505c20cec39d880313ee3fd42b88c1101324b3c054c0a9160d0b862898f3905c2073414885131e720bc400a91fd15a60ed6011864d1aba361435c87c31fea220442c43638d82216402a87ac86b31f0c44042f18f2e18ec7628bd085230a4432286c1039a0bc4172806b8dda123403542f1863e2e52172c70105c90a461788f3905210cb62b8831f10050a466ee86f70522421a035c06b1bba04c487542f19e720b9676290fa85c32d3c9278ec522ed0ace310852684cb037c89b41e38d6e1ac413241cd8c42013a0a9c3b1074219da081c03306aa030a027c61902060adc081801502a6073408182bb011a191402786c103c60b7c2a780c306b20aca16fcaff1e450ace0e68103002a013c3a381e3057602341598b5f0d820b7c1b183b107421c2c38f8d8305c2183c2048677004e22fc10a88f685c33684862847083c71d1c32286c106aa0d6c94e88dd15d600cc390854f097a1b1c74c41cd8a1a013e08182b7002a040c02781e305c204ec5af864523fa0aec15983e7042a02342e58f0510be0732170c1e3009e005432291fd19fa0f9a16fc3630e3a0f9c08582fe83c7013c00a8b450d56040c1aa86b10d821adc68e86b9060e217c2e585cd061204ec5af82bb011a073627e815d05c9013e37281cd009e149a0a9c6750ec5013e0f184f70206005415d804f02a5078e0e680150dca0b7a0e6c2e121f20ed427b8103002a0aec159804f042a073438f835305fa1a0c27c8cc4839b19143a4838b16be00543608363172a0ccc0c683c9039a306c28981e285c343e41da84f70716040c00a830906aa0d6c90f874916be00543608645172a2374159818d079200cc10a81cd046e153c77a81e2854b0ed44b641038c32040a113c54713cd0616631900f1a2a1272081c01502060c740c2873f06660d920c2c64d063a09c452c801b12da02cc80291c08207005417892a10d82005411382f10e8e0b8422084db0c8a3b1c49f83690e3e0ff437184c3017a061474f834905aa1bac1968de91d0e16945a2896d0d7246cc6b4881f09fa040c15245a58c1e360c13f43fd8dc6130c862826507f91106286822685e3005418482270c8a1d1c17084db08821bec19c83330dba36642d2871f0c4e0f2400a86c109860bc427c83070d722d1445a83a101ae224c73445a59b321b7419983390df61b04184874709860bc42d284f923ce2d12220c4db002a0c243a382e1044e17fc3138776830b08ec0c280cb08811dde8588aff20ba3772375cabb1d6d0cb619686c715ed189e38f870b0d82151c2628a5713be179418245ff8e8e0d9400a8747044e0b8417583210e8e191418486c1098616945a286b10b961c84225912b0682)) (q (ReplayFast.packedGroup 6 0x6460c88fec8217193469e82150216032c6f5474f8e9e0f9a40fc6c10d6e1ac42e58166855f193400d81ef015e0aba0b3c6e301ae059c018448782ba17f42438214900719342e681ed07cd17f637185fc8ff31b7437d84e58d82179427240bf8c8a042c05f82148fd30b2467047c59342278409d8387016e1fe23cbcd0708c51e3609981848eb7131437e86c31fa243023a7c05d167d1d261cf83af01ad13961d884e507422c0238ec4af03051bae0988c588d5f15745434693826229d2345c6f5156d1a2692a81c28cef15a43e24637815a03f2313c1e50c4d13661ca84d88c4f079c50e460f8dae1afc63b82fc82d73c640b582491f210cc6198815f05f917fe0f381e5130917f61649216845f2c6c11744c783fe131a2edce2b084d176637b89bc89b3136434886931bc217822b1c563138d12ae19d8d06874f02bc1d384aa8baf101c1c588c68b33005c01483b9243515d606d80dd0cd9155e04e874e8a5b08ac73b451b8b32489a270c317114913563548cb0896300bc66643c1a5562aaa021c1f3008507763208d7481c7038c004418b8046391a071c3c10316135437b863901c61b0c2b781dd0962193c874851b0d96138228dc1dd031612c432780e30ade1b0c87483c109aa170c31c86f7128a0e2c374886b224e062c2b790c3252e0b04270c52d169112c60ee84d50c721bdc95584b10d962a6c6ee44b189aa077495586390dee0c3c55741dd8a0e038a01ec6510079038e26a86390dee038c25886cb061e3df40ee8a6c8963038c26a86390dee3e542968b3288130c7432782b7095a1022071c18b01c612f426a84b11efa0f0453b84d503ba12c631c86f709624a9c51344b18ac22592071c4d50c721bdc25892ab01c61b2c160830f12be2b5a258c18b011e138481484b089c313541e086390dee4aac5708dc9154513561e0818b09aa193c270856f0d8643a45aa82c1211e48a42868a0689c31bb44359127161e04142fe44d5a5562a7c85f8eb0883b3e5456e43c1a23a21ac41d84d50b56076431c841d063a062c327916310e21b942ea8747056e05cc7f784e118b608ac32888e91f8a101c256845510a2218c1e080210d66209c70083168783447443586f507820c7436386fd0cfe1a941f8857325b22fe45c844e1863a193c15b84af0811135688e886b224e2c3c0828a46883b107488e886b0dea41d45598aaf093b18e4966441d83161274328841d223a21ac36386f509aa155c7db889f0c722aca26acaad17463e6c51f449d831604242b98e58883b12bc24e8dc50ada191c24682db018e1074589412f8aba04ba25fc5570aba2b8a1e0cc410a99062e0c5806b03b23ccc31c8eb11655062e03581d9258d01ae035818b030a2e120c5c06b030a062c1e085071fd6421c09484bf0dee143450044bf83160f04283818500d63fac6ee43c180d606141e0418b80d60614652818b11fe42ba0c5c06b030a062a21bc023063d0a062038280815302a48fb42f1872e1382035c5750bae01ac17889c5086e135425f908685e301ac36185750a36061431b86390bb22b3c4ac8c3d0e761b74261802308c240a417845d980d615d40218587223a21ac3b486c7030a2d6c66d829f0e0218dc0118271014214340cc8129184d175e283806a886f0c348918ddc80d715d40358f390bad0a8e37b86391bb901ae28d84370bb21c0460d82a300d517662ba85d78bae4a9c843813114bd175e31c8ec5182d10de2ba85d70e0210da2ebd11d10d6205c893889f0c72305c2d2c13105a6176476945878c822aa22bac5630c7e4a9c26a8397147a13541c59087024a279c9538ddd0df228fa2a3caeb1bb914d62f886248a37010c00444d589aa1a2c3448d8c89b7227c1f1908689af04c484344bd8ada14d225ac1d30d5d0dc62b38370893b1d242c3448d8e8e2db208bc807022d11fe37b8ce8806b122401a44718e22350a126c70104990ed615b8d4686c71b6c6b541d59a3a0c1a0a0c6db1c65010e021814103aa0896199916a83ab050402181731fde1b940c28225076a3a3c0ea822b06c6194432f83ad1d5a252c6a08a66876b05040218173045607540f283b50ca2197c60092a70c7e30dc5fa8b2a876b0ed40a041d58dca05040218173030a08941da86670cbe4a4c81e8b4b03aa06145bc8feb249e062c220c6c321ad0ed67f7836392423f1407a8908844b089432f8827062e148c312422592420adc3248fc50d1a12a425a8b2916d5010e0a0818500860ed41128f21159e0d8c7478ead25563e8450d43b5808611041da92a688834aac506441f8582288a1dac3b51baa3a52021c141030a08940218d990ae63c844468feb159e2de4927857d0d1e1b243aa90c915dd010e0c282251486061402186cb1615010e0c28acf00862ac2112c14122e60614372850f0c4905060a08225171a18fc43b4225828206145db41418282089420f889f254e3a3a20fc2250c7218fc5c44225828206147f5889f07822e120c5c4d7215d05061128513083e062c22081411475110636389b116fe04b474181e51475062e20f8225223a491c435863f08822cbc0a092db0315110631f8437a54e357c44f441f844a144c0c2841f0282290a20fcca513723e5c5c944099f8a194462d4141863a192415b81731fde0504936845713f60a221e0c63b176508960c2822507821d6c95592a71441) (q (ReplayFast.packedGroup 6 0x43b412842bd818e06143a286450d0e162c74f8621057a1f3c2f284f70c3e188406386c10b5e144c337831b11750af630f84f50a26270a14ac58b0b12031c04e81a10c321d140d486450c3e3a7c3108aeb0b1a0764283888710f613b44a090a907ae06420d4c09d0342031c89e86450d821d143398589097216c434181a9063e16da0d0c58b0b1216343228b0d0342186461241a18b1216345868023018e1914360874501c237ac35982950b621a1a04ec0c7227a19143608745013a005c04c80c50c4202240d0802317aa01043ea41a1818e187c2c58017004e18640f8818512fa260c4ad888d12fd013e062809d076a026400b802703e2013c4b4895b12fe234c6e888e6817f02fc06980cf018a005c0138651018e191436087450c3e162c0d086870c3216c42c786b303e206120d0c6190c3e18842c580c5002e02240688029004e15cc06386450d821d1410a81a10b1e061493282bd00461f562d787208b1f25f44c1865312fd02fe32889e106ba187c2c78619177602fc27a90070bea407205fc619018e0a2c28380be8b1f163c30f91f08b230a2c05f458f964627821aec621018e44f40c2835d04ba0d9c020435d86ba16342c48b0c86bb031c0c2836704ba0d7430c86830bda21ec83e87a7018e1b9489e91f113b10d7630c80c7030a21ec83e858f227a16bc06381850bda1a0c360864506ce09741ae89d88b1f163c2c88b1287ef19143a289da8353191434386c10d621f5401983f7036606a435985ea93c31d14328864513b716cc343498d87ca21ec41646b38046268458b8dea818f15b42579235018d135616b90d488372cdc53890bb15b5098e6198d2b1d563c6a063ce59095e15b432286c10e8a098c30c841b172a1c8426a86b30d621ad401f898b16c6031a20dce590c3212bc3a2856d0046031c322841b11321224058801d0b064a8a20dc745095e396432285830835098e13185ed0289098e4ed856d04c626324edc56d0c8a1b043a28721007e26324ecc431114a2aec5f1889f17d912a625491d89283188412889d912810f9641683e513b5277e77b906b044640fa4edc38307cd275e2e583e6911b22345d249c7a0ee41541118f0c8cdb0344069866c9177008c28383871e220292128c25114b902965f58ac3014a2fc432289a5117509463b0825117d5270e18d88a48b0715942c185bc934b006401688871e79267637191dc931f1b04753498d895e191c2f6861922ca014c624496594663b2453a494da51a282c0f38a2c923f3e4c54581df15e91dfe975817b00b917fe2ff877e818f191c23180c7113303cc8fc485d83b230023c4ce1d0dda0c843c4887290530ce42308d0689570ce439d86470d0e12ac40247fd8402401a316c6b70bd20f3a2fdc6c90c5a17ea3f1cf0d044241da3dcceeb1e1901a603481848eff26740ef898e8cab086436c86548de704c448f46a99ef63e641118e9c82d70e1c103816b15a116760118ecc828316740a044938d9225921e2c43114d2080459643c3940a04ac62c435f89221cc483f42d98c4a1a0c16c432b84920f1216cc5ed119d0ab61f684fb09e222620e3c1c7252509be2948e2e84231ce43698f7f0ffa10a2105cfab0de5070619c80e083431dfc0424135826204a44e8406582522632020c03303521ee4061403f8e121bf4215864d048204d4936803f03da094c2f682590a064a4c42e84671a8a101c879835f0732479414e928305120704195847b0082082c108403f826a49b440387a30e161bf435a86b10d521acc215864d0482262c1d2839f0fc64a0c116823100ca09bc13881c1010a00fc2218e050efe0b6419581a1078509be936823100ca027437e842b105202b4229825700660ab416c828908d603bc13b8f61065609843f882a905ba0dcc61781a1092504d6358894d0e16193409a826f199e05b442b81fa826b1c2c384864d0bda269409a81fa934b09b434184668ea31d5c3a8834f195606624d0d1ff0e41267e1688f1f0fb21784268c73709a12666321854893171b041f387070d79262670880e3070d261630f81b492cb1b443668b569283188430c8941157649024b0c1311675257e6238c2307222fda4aeca6903be2b420b5c16b18a1256684d8f0d07be424a4aad0271512077c5794951990e2bd22d3c619230115663608d9c859f156409685a7224e205c16745a5902e449c7f484dd8ac21692167c2cf0d3613724a5c017194d251631d8c3084a309445e449418dd244743648c06927b07bc0f68030922b1bd41f18d0883ab1aac35c81d5241d241e35e81c983923912482d0531e124184848909b043e2a3a1fbc6210c8a23fc1f383f710ae1a1a47fc35f06ce1a1a474ca450b2a44f246fcc05181a194c60448dd8c32188465c48cd80ce025c23991ec916309dc10e88c88943498c2504671941e293c0ef8ab8835f1b4c39c84f9035e22c2337c6710cdd22fe3308616916b026404f8462912731b45a1820114fd22362aa847e8f831a0c8b2403d895e1d142b68647007a1a1a33ec0230cfa09c219ec0cb01920cf20d7c1af0f8103c607c80f108bd12861ed84a090ef192443b488380322be243bc49f00fa0232400c0cb100121a67a082990f5d0646824819107be229a42ccf4d1d1a0f747a5485197c2275a088c1ff026e035c08842a18592440200ac8110029094656182a104a1) (ReplayFast.packedGroup 6 0x146a21dc9cb25b10fde8ca86fb230218748a043c59ca6149a1e1c9351d71073637181cc85630a6c158412182e204821c1c63b1ea50dde2788a4a80070884001424b8aba092412590b686b304ac456433b809e2dd201fc705007d0b9e0ec875081ab035460642bd98f62d1a154c5ed0e5a3fba153ccf910ed0a5631d8db284bb0cec586418b8e761bec0c5425192a63b9a02cc71300b201448fd416b8d823d1a0b4c16902d6188c5d7416b82d618740b4416b97561b240b482510c4205ac5d442518dd221ac893825111aa2e42128c50902d1081e02a8ff483ab1bc47d4416983aa05a40d4d2d91d8a2e420b4c16916e606a45d78a41040e2eac36486e710e61e4c12881d9030a00540998125202626da128c1a9175e081c5d586c90dce21ac89382d30a1a212a103c61902d107565d781a98c3e05a60d48baf0dda21ac0b481d5175105a60b489b7026214345c841d582d61dd20b4c1a9175e07545b086ed10d621d43ab88730f26449c1a78169148107560d48baf1752038c52081e503aa2abc1128bb10d8e37045d641d5a0ea34fc5d8886b1e421b9c3648baa8353186c5b98ba914822eac28585c117220e5409885de832b0e4c31f81e50bc604120b5c1e5148104e62c287f70a2604e42c285650a1e1e8209cc50f0329031e18d86ce8143323c0c2404f818e1b04322804f172a1d142c1884d004612a2027c04f0142031c76a85071d8a2e5a05fc70118a902962818dea8143031c027818503b2400402786f7018e06140ec850718a6027678b8358809f02740278507018e187c8b88619177618840508a7514ba29fc54885130722264c09580a48143027430f804f0c32141c31080c701410296206920d19ee2512050d1710142302462c83910a2628141e1807b09c5028631d9171177611fc4af86f3188d027630f80c71715013e30f80c71716013c30f8bc2809f013c050822b014a0efc0b5809d0c8a1e9c33a86db0ce631f405f871f04d217b420a40bf8c3e141c02780c70f4e0efc0b580bf0e7a2e6449c8db902624aa4476822e817f0efc289838702760c5c78840a58c3e18845bd40a18a0e031c30f86191776188405280a117ee30245f88c1f0b8e18ec319884f10320dda050c61f177e187c30c8bbb0a0e188406385c70c76028420687a712be1944317884f103202fa050c63b0c3e18645dd85c7009e141c063917102d618cc429873502720f6c1ee843d01421e9c8148673084a23ea09cc04f0a0e031c30f917102d610ec1ef9029084a3b6205fce4f188d02966458c5d18ea30342e3863b07221034319884f1032061a027c5070a2604ec04e82a9052a1a0c3a286210c3e144c27e84fb02721e9c2de854f018e141c30c8591197205ac0278019005a43e496983d7019a02947e289a504a21ae48638316814b0c6c2fe81a8809f188430f851305520a5434181390a0e05ac063804f04ba4b4c5af818500aa3f141c3831b1a222142027c5070c3e027415482950d061d14310851309fa13ec27881390f4e16f42a78619197205ac0638591010a191436082a7009e3f1415d8251062e0d5405f830703aa3c6415f82e7040e17b40c280a51506152c6a7420795d61d3c10381d9171a0af4611855318310b9e57587c5030a07642f682bd040e278a128caeb1d521f140c2825103b217b468882bd07c50a9e18d82a6852b04e43108619197205ac06386450d821d14343868d07ca20b400e80b3008216e4011887a8273188430c8cb90a0e187c0b5809d018e1b043a285a30cea19cc3e7835d04c216f427d84fd003a0e0c26687090e3e144c35e8139078a1294768829505ce0fda14acea90ede0a52252c31705c649e2173d037202e3f3c17384a520190b9e62f82e720f512960d2883d0442228400043c5878a0fdc237903687ef3c4c850909f1f7a0f8409a43c588d611d481c435d8c32022c8fe918a8553144c15442e7a5720f8425242a98c3e0aa4371831720390aa604e85070c4205ac15480c70c8a1b0417385b9004617ac09d861906b90b9e283861f0c420b9c04e85051d22031c0b5874502760f140c283871ed50f1630f813b0c3217b41e28fa5114a04d21e2c6450552133c09d84cd0d82176c18b831b1b32013c49e8e9f06bb048445342e78e56141c30f862102d60aa430c809d018e1914360874506ba06148e791fd078a0c5c18d82e71a32366452c804f233a3a7c2f2874e878b0e1c7d2435d85521b042f3919d203a0b9e1738316857b34b4363925508d218f4629429593a6275420689ce851f27cc50242519d8a274211cc39111a106a600481a183422eea0b5c51302d506861e2900682d7188404e80c70c8a1d14721861f23564ac4046914119f2487c6f985bd235a1a1c065801b030a15ac6fc823902d502fe2349255070e3e2c1f140b78bda0e2449e409d813a02fc06385730c8a162c0d0861903522c8c61280b704a2061444381090bce141c3a5851307c6238478c42518c3e162c04e81a9164618843228171018e068430c8c25016e2dec12886730a0e13d42898e4d02760642128c09d03522c8c1fb41a9817e162c04e81a10352186430f8251051e0d7414a85070c4213d4289831b0276256442842958c42144c95842518c8a18642c58621184a0944289808c84a3141c30f809d034219143a280c7227a18640d48295030a1a1c89c8621057a))))) (q (q (q (ReplayFast.packedGroup 6 0xb5e2f6859c8313043c06b80270e761bec0c480231cce1fe42b8418981ae009c08785ed030a191439d86fb0d820b5c343861f0bca0c140a9835d0312302c1fd917f070e0cb20c4c6fb0d82043c2f2830501ae009c0c4432d8b1a292216bc0d7004e043c81484610df61b0458985e5038b0c140c4c1530659043e07e80d7021e23a41c49159004e187c16b84610bce0714029804d1b71043e16b83390c32044408780fd01ae191439d86dd0df61b041998437046e062434385e706be07342b884c305f631ca0c4c6fb0e760ccc21b8237004e035c30f82d70382118481486dd0d822c34079887b23b2221c0c48d6f0ae2130c2868b51063609fa1c4c5cb21a10b5e310802701ae03f419c86190222043c32283e70c3e0b5c199873b0dba25b44fb90290b96108c35c81850382118437d8437046e0e2491d80c70a1a15c21c4c4371776056c0ae919f200e0e2434389dd161a03cc218895c871319d41348b7b1ff622944ae849f08610b5e36e864507ce1ae419c86190222002c0b8c4f9060d044610a8d3312d9043e087867322b1043e07e86dd08c2043c0c4815d1a3248ec0b8410f8dba043c339873b09f2105a087c02701ae03f436e810f06660c0c339861f02220c6c0bd87e88223009c0e080f50e761b7430f8417063604442f3877f167d044607e802701ae043c36082d6821f070407d80f90c8a1cec36e86fb0d821aec15f86b905920f9c30f867303b210a496782e305f646b41c48b5102fe3aa46ca89be81fb009c0e086190c8a40a439d86210dba1bec360810f07ae00bc00e85cb07020f9c0f8802301fa12d428040fd8e76009c30c862120520f5c017801d0c8a043c2e583e703e2008c37d8e670dba1b041c08461161a0ce410a84cd005a035c46e8687252602d43e481891ade15c427a84110a1a0b8c17d81111d521dbc4d740d7804e070430c864508c20ce4814873b0c42341c06b810f07ae32e4017801d0b96117c1f380ad03e1035e30f84d501fa035c52440fd8672009c0e080fd01e6118430c861f1a0e131c310855889ab118401386190c3e070407e80f30672341c26380ad0c421f2426a80d70ab3302c29340d78d82009c0e080fd0e7602ac37d8437046e159422785590712035a2acc339004e186439d864508c2341c0e080fd01e61a1c360861f086e15942f186dd0df608dc2b483c90c4202b463084c725b202ac3e491dd06be346464e85591c92076420a8ddd0bf63c5c5f745fb8c7a2a9a2f1cd3312da462a26ac4d516f5131e814850d21fe30a426392a289ab2e6455a833908c2341c96c81df0262232c1c588a5045e05ec29340fd804e0ce42308d0720521cec36e86c101fa2c3433a92cf082e135422f85e50e920b5e2778e7a81fb009c19c84611a0e070481486dd0df61b0416b83af075617943a483051bee356c09f90a901fa11fc0be827e88772c342ce42d78c8a0ce436e86fb0d82319c233845f0e3e38ac16b903d04d9009e0138d79013240a439d843b06661d8c339867503060d9221dc9030dba10ec39d878902d1177e01191f68877187c49c4027926235e431080270c3e186421d897312b620cc4a440278ffe008c6c880c5002e188404480990c8a009c8fb9029097600a4012873b0dba1bec36085e70c3217b433a8e3f0852105c0f182e309de1af221dc43b1236493c36489288bb715f43aa82d31492077c55a45018d0638320e2c6fb0d820c1436e80d700621af40e291dd060e14046cc45d987660ee402a88c082db04a44d340b1816202cc011816c8b730adc0f9455f8abe079431f8397133d16de32d8ce48b63108c52b45af825a230a2c8c4c70f49163e58380e108520a34343458d93de2c2411182211ee90cae111832a8b17088c82745899de63c222c1c8cf114a28e22b2c4591c71084633a87af051a08420ffc1ff07ad156e54e80e31541155631d86f70aaa28d431841c982b6072472d86bc856701a44c3861f1372188c4d7850b0b05087686f842280d30acc4dc8069138226fc4de821d061f013c0b442b380d227044df911d10d61bd42d289b3056626fc03489c10d8e1bd418784a98a0e05a2034c9bf00d226e42b284a8838340a423081c089533ccc159c639137901a64df8d67137e0acc034804f13460b0436584a91f2a26ca254d23d095101a615989a300d226fa159c9bf0b1226d409c81690b1626c40c2855b03b20acc4ca864312d50ace09c864d00461cec94e82b28b17228c2c6858b132916362c489b5137a176409c81690c7a39f22c4c8a30df2013c0b485510b12162c4ca85490c7a26f22c5c46120520ce40708023161a02b431084ab054e36e22c4c9bf114618644dd86c90dd221ac893804f02d2154439d86f90a521bec4d8818503b226644ca8023044a07b40f78e670636207c2b882cd057e20d210ec5890c7626c42c486391372495c8938403132a1b1c2d189870b16163445b8619135a26ec0928cdb0b8e194c2fd821d05a5163637285a30565162e372831d007e1d1c47a82b28b131bdc44e420b8416438a2c2c503060d160e4d983950ac2160609884d183ca0b4c2ef84d10fb115960f289868aa70c7401f88f48a3718fc2ad8d62825720ec0f287d280cb04ac03244f78df216021c8c3911b55138e0ec812510220612254c3ab0a121dea178c55f05e111fe1fd8e88870715541c1443d8ad2) (ReplayFast.packedGroup 6 0xc5c41386db0a12011401184c30632051c08c81670316192439d814f253a044c592843900f9059e00c814f8046192439d929d1781051e02283190db6130c7c6814f02ce3d940a38b25025201f20b3c01b0046015c0288ff4810f008c3249029010d053e36184c31f1a011436d85090046053c2b78e38829f0c64592807d203e307c8a08e6511e1041e93d82708153094c445407d86320024147901e80a70c4c0d040458a120032019c9c920363b447b29011008a1512006c05900fa143401980590a1602a401184c3001a20d4083814f0a0e016c02b8fd1009a3f3402981470e36153c0b382b7232245aa0b3c6e323ba0c6c1908f0509fa13e43fb8aeb139228246ee816e829f130c361800d00b21b8c3f68032820f0034054860310690036286803300b21b8c26186b10e12003408388bf02ce4a941e7410780661434261870900b233e40618107254a0ba494a83ce820f00cc28684c30e1200340548059020e00b467c802f0dfa1ac437d87070dc6008c30b8675252621f41368507079e3d9c0d881f718e5041e261814f02ce141c08341678dfa1ac437180cd12ae030c45f82e905de3caa0a7c7090d621b8c2618507079e041c95288be820f1bf437d86e308424abc6a48d1918e633e40fb400d801e1c2437e86fb0a1a00cc16a84c3077e0f4c1ea90f30842053c28383cf1a9244ec27e87a319f2470c0fe839901860b740db82e908ea041c6ac8231010a0964006828924261f320a7c4c300661c247e68059076e108437e90f3077e003c37d850d05aa141c6a48ddf09fa33e40fe83990386030c16e8101012e0ba40d284751ab208c4042825908a6003414491af0f9900ce28685090066142c16a80230986053c3838709079e059c0dc827110ae46220dcc2d502ce390c8c441678e0e09041a482b704d209c49368e43046208b414488b104ee48b490991a0829f19240a780a9106a180c011803300b2142c371816717aa09a407982b7037606e419091dc8377008c3408e468373141c03588811b6e3ff44f390d302df1ea42bc8bdd179238845e7416780460dd40a780a9106a180c26186c30c163eb40a982ed02ce095c8fb4167829e008c283850b04e2390c02a80af00d617445bd88010829054e371815d0b09053e02c807d8a161892019c6490046054c019807d029e1b8c26180a90d8620d402c91330c06174a0a7c1e30dc602a41838033106a3c1401186c309d21bbc390407d815200cc41a81e300461b0c01785cf09d21c8403e8f050dc602a4011816680fb008c01980a9106a173c0178d5c8067078c011807d09d6141c16a822d053a07f4023806300660dac8d487a3036e053c08387870a5e06e40dd823124da08ca019c0c30dfa1bec38284c3040e083486a803305d235241af808502dd08360fe80c30dfa1b8c26185050ea60b7487981a500661e5417480850511081e0fe80c30dfa1b8c16a85f1040e1414879803305d244ec1188085036e06e414482770419081e37e86b10dc613d486a803305d216d430b41f78186467c01941e380462f2c0a9c01b00a247da02cc50d02a6057402c919f0a160e220b3cd5d0dde0c1a0a9c0a9098607dc4c788350a1a054c011864d00b2173428586e3063635742c2817282a702a40fb88350bd2188402c85cb0986263c285831b02a6279c0b389211279059e37181210fd1054e02c850b063607dc01184e90e8e399a02cc509015207dc41a85cb0b9a130c4c7864d0a161b8c01186c31ad244bc0ae80590ad615bc2b38ce703c6059c0a9893d1aba0a9c1038051104e05e2103c023015207dc41a85cd0986263c897850b0b961b0c3718d6902ba01642b5856f03c60a9c49e8153002a13f40fdc9c910a1078e3268017018a034c4a583751f7612ec2f481e280b31b0c37180a9098607dc4c78d6902ba20d4326802300b20f3c316837502a501660fb80231cce1b0c37180a90986263c6b4815d106a1734897813700ae01620fbc50d0a121ac4472914103f502a628580a9040e1ae432683e705ae2394286914103b207dc28382c9058e0afc01184c30c3204dc08583cf0e22096c41382e322d5096e18d8d9516f627243b784fd09ea200489f867304b60bf216bc6210153142c28480a903ef081c16482c705ad02a628682070a0e0b2416380230986089c2b1818d015207640fb8d7d19f23f3438883fd056e0c6c1ce835c87fb0b1c0fb80530f22129413f43a3858e1b8c01181c113ee0ae436f4389a2d60c6a054c207058e008c2618389079e192405443898a1a081c283806b16f60b1c011871b23ee0dd4721838904ae03cc1ce83b506350e763b789c910020e8a1c4c7110e36141c16386b50dc6008c26186c30dbe197494991d486bb28245ba83fd16f50b5e16b850d026e1c92103c207058e0b241ae809900621ad40a984b1073a008c3e180b286bb008c10382c719aa3fd2103c2c70046016c10342d78046130c32780af028e015c8fb41c58a1a04da0c4c67d08cd021e586827080fb390c03e808682f301ac18d900720363fec768901f1e62087c2198a6881fb0e1c7b240c782ba0b2401586e3018e4bda06bcd810b520b240158025005a133c00c85171b6a05e436080c3131e059a013c0d720521b7407e810f18d6009c07dc595180648ea013c0d7021e009c0e086fb0d82062407d80f505ae19cc2f287630389)) (q (ReplayFast.packedGroup 6 0x6e40fd89a0800f193415b80a905b6001c2d341fb808a15c20fcc64d056e02a416d809303f20ad40568e051fde17b422f41f9816a248406a81b922d5035632682b701520b6c32880b50c42001c30f8747063a013c36080cd091e072401f8553055e1c8404482a901aa0c2417840d586c222941908b7b068203520e4cdeb252602ce00d80b3020d02a631082b7063a013c32681c9100602a440081f9019a08fc6f540a98392200c15b8747063a1934360803f1a263fbc054826c83f3188415b831d009e193425d916b023f03d48c840b5a2d6047c149918d016a3f140e48803023e013c310831d0c9a1b047f783e70d62344c400823e839317b48028fee83631f247f7411f800e0adc18e864d02e609b408f8f37228e45aa08fc64d056e1b0418e826d007e344c16d80b5800e18642ba82e122d5024e31087470c9a1b0418e86fd0e42063c00382b7023e02d41da81fb0125047e3a3864d0d820c7437e872122d60ac4597818f03f1001e3a382a512ce0a9436081b1165e24840cb86fb066a188436d81f90c3e05cc413831703de07b42f381c9000e0f0c91d811f06ed0a964908909029e013c3609259056e0c743268571056a02b4083850322d507ee15b8bfd02e507e6281918d0549059e37c8684809b40a435f80231cfe0132029c59f17063b6a024c73b0c8a0b14024843725390126162804f004e00240b3861f21963194869804911fa239c42a88d280931b6c37d84c30d82013c013861924be18840fc861f02ce40a48ec82c50012014c30f850d09d60124954817880a7013c01382c5062600240b386db0df6130c360861924be18840fc902923b21cec2868049062a07ec00c811b088202e42f28178809301248d5921f00a507ee27c8eb302c107e630c82c5009e009c00484c320521b6c37d86c10396221c20a928b10f607e41eb850d0a160c640fd43bd8012014a0b3c619075615bc322804f004e40a4392850902ce222422e8465096646ea162c4c30a1a0b141cc861f0bca0ea430c8b270142487c37d86c112721fe432a831712120aec1e942c58c3230a40278399058a199436d8889004e023c48480c90c420ef41ea84c3009e009c33286190c8a1b0430f8673082a0f9c0c285cb0a1a2dec1eb8df309c1105602b83fc87ab130c1e7850b0a1a013c013808f12120aec18b8470877b341c87f42c5877a1d8c047861f009e0e6430c81110c8a1cec36086db205209ac48484c31626123431082c505b634944c683fd07ce06141ea43fd8df643021eac5e70a1a0c5c5bd88cf150621621dec763011e187c02783990c320444322873b077a1aac2148337205224242868b13091a0c5c16285e7030a0f4e4678a48877b1d8c00d8019059611021cecaff1bb90e6619a86670cb10e2632591ee8323064447b8a38812302443f2438581221e62002c09100090dee048875c8177024405d4001812200021b1c09110cd0046048801086bb02448f6432f8122454a18acea902fe01a209ac9ff0a0e058c18a911d10d604d43ba43158baa06d45f9812d20bd0bc6022852685db0e1464b418b9cb21fc40c542dd94aa085216bc0df04ca0f5497342d1872e079431f855f0d321a6c2f08e0905e10b1e098831505a10a3e67887f685131bc4452404d8e72013458686490e721b4c37d86bf0196199c2c787af0526008c689826c809b2c343248d0701c218dc34380ad1992060c0268d3084af2e9c12b8289036a188c6388c6914fe143c80a8ebc851318844c28bf684af095c0da85090461096e7ca8ad484b33e5462142578c422dc2129c1f300d5091e7ca8c4484671ba4435912704620b4c6a5822c84633e545c7422d8dd221ac5d192db170108362d2886a840f37a42e28247208507f6083875e83ef0794642418f8ad2063a0f1c87b110e16c20ddc4831d5d03e641680f90f1503f624082ac812f12e432480ad1c29025618d813b01f9024604881bb125e24ac6b3884e812306ec04a809113024474435876912f2013c48b896e812b02440dd8095109e491c88e86e912f61b241064095812202544938619124502560dd8097012a1b2454686e912f621ac0278769122e25da048c923037602441a48009032f013c0134091837602440fb8197046207f20cbc1bb040e024448080e303c644740cb8980840f07dc0dd8207045a08c60dd8091223a07dc480897b032f3c840cb422d83ca079c0dd8091223a240446b8225117107de04881f70375083630c8926840f038c04881fd91f21b2c37481ba83ef18640cbd12d124d0246480809110d6248c8b1892b125d024e30c8898812321ac41187690126025c04881f70e8e1914027816903fa0c74112893b0a76246494e819683ef208c3b481f703fa024c04b80911276013c0b4853b12322cbc0cbc197122507f646d804f02d2100c49741f7a24e07dc46d88eb217622f20fbc73f0d82458c0498097012a05ac0fb86b70b7e1aac69b892f0c6618d431d86511c6614fc1bd8ff1089e242a0fbd1270ed206ec049809111d63d640cb81d90142244a0f1c5ab196a24aa0e1c727077906ee0dd8511126d06ee49b8169012e0254497855d1156187c49141b9865e2dba0d8c56913f9068619b82b70c921d9a0c5c647245505be01189f482cf143460e8362829f142c03e4147989a09a203ec04500fa0024089c50d062e209a03ec50d008a) (q (ReplayFast.packedGroup 6 0x284099856f002a0eac2c8410f8df249d2085cf9521cd0356758859681a302d4027808501a20f242b182e51bb9034616280b4819f43f437640b581a2021439180b507b2095c37c80cf0dda089443581690aa215347ca810b189d033e06a80cf01c62d2c08580e30dca2624373886b224e3a4a085c5090169035628b80b481a3143c05a40cf8c3a02d205bcfa70bb102d62bb80b5016e10bc44b865f0cd61b640358043231a0c7432482b71f8a38340d040b7816a15dc44b865f0db21cfc3348094816b3c842bb40af8df60b7c95140958e7e10a42468b28810b165404a80b51b32038c042813900d63fac05781d91d621a5c5a640b58e7e15a44fe82910d4a1a7c21e840b08222ca445982b4815f2de467d8b0a812b02141298569012a15fa054ce8512e2313a04ac7f70ad2217c36d84cb0a0a0fb46e64085810a1b0439f89350a2e4b3c4b38337014a02542b48a030b9243c2052c6db1ade03ec974889519d9025636d86c10df60b7c29b4085812a021409c86e50a4e24d42ca84cb0db61b0437d85e7120e445a04ac185010a04e43728095074a149a04ac1850ad2192c04286e507ce1adc35581390a4e16548629116810b159c0b582c480fb159c262887b110e078c6258370807f3d645814027804a001c01385ed009e00fc0878008807f009402780070c32187c01380b5177617dc189807d200d009630f8007004e186404a804f000e187c01f80270bda179c0f681ef03b2188430c8025010a101c0528bbb1ffa2efc5e18b8b128a18ec0e140a59972101c0ec86c10dda21ac893882302d20b34169869b057e1a3c09289c51bee08b421289250a7a03345be81811e6e028c58a4025804a00a406780d105ba0d0c49c8d95057e2672042c61f007e009c0ec86210c32011404282bf059202dc1df8d95014a30fc606839118b902965dd82cd0fae1c0c05288df0ca6304c11c8c3a814b1b342fc85c7177d021630c803f004e17b40f680230216179c0f786210c3e001c32686c10f5a26743829139014a23fc04240a5a346029201fc0af004e0764054803f0bda179c0f681ef0d82008c6ca82bf0f5a026404f8ea11b2102d62f6810e815f187c01380a9007e17b42f381ed03de076402786c1015e043c5e140af92721c8c02283050f5a2e640a582bf058e2e92054c61f000e009c30c80958bee0c4c8038009177601f658882011491014e15c92c0804f009c01f86210c321934360805300fa0254054802b0b9a25b405780b50d02215c0118bd525f2063c0e9818d0af61d2c0c840b584e2099c389871f046a1a1c75f8462815f01f405a40a980fa008c7fa4095804e00fc32686c10ade0eac0c4407d80a6009c01f8621000e1b0404c80af00fa02544018b450b962cfc06a80450151035635586b90d6e1e6c0ae82d68153009c04a8b450d561ae435b8803000e188403e80530c3e1864027864d01521c4438f84551aba0bc464e872f236902a601380af01322d1459f86b9100602b401f86190c9a02a401180b11aba054a054c64d0d8220da04ac023004e0eac22684590bca01f404c87490716001c31087c9015a187c029803f0c32193411b86810e1e34f44ce82650d5a140c5dc81b3005610043a58d05012a1a4c19640958dda21ac40b8e9680fb009c01f86c100fa008c689407d8c3e014c00380090a560cfc31087c9004e00fc30c864d0d8201f433d868104be0534390844f0626420c8428e8b21020524780407d8c32193403e8d3d0e1e202203ec61f000e002418983d280a71cec013803f0c42193436080230db640a41ba807d0aca02b45a286b7112a014c689858e80fb1934011837520521cec2ce843b0cea09aa02ac59b001500ce39d880504ba1a1a013c0550066061430f8619000e013c32686c10046009c022809523fa056c6ae807d168a1adc35886b90e4236142b882b104ca398490482ad05da0e6a03ec033008a47f402780270046015430c864d1fea401403e4055800e186430f80330d021c3c69e8045030a02548fe8055168a1ae42818d8480ab00cc32686810e2609c402291fd1e5a1c1436085e500aa22043e187ac812701146fb857080fb226444040338c3e001c189864d009e18643108093006601f497187c90b39024e69e8d29043219ec38791d480fb188402781850c3e18640199007057a024c1c580a900f902d6341859c8153053c4b24093a00e2eec10082d9163e2cb424d858880fb0614027861f1ffa186415e8621000e28cc52991a515260c8c1ab40338c32187c0c28bbb0c42001c2ea824110062d1410b85cb0626401c04987c9006602a403e8cb913ba22943dc81eb120901f631086191006085c5a285cb0c3e001c18980930f9209040c280330152401c35b8bbb0c9a01f405a868704be369494e80d504022c7c4b08d1081ab28e43498d10816b1c4439d868107e2233c2b98a3314a61e04549407d8c4218644018217168a172c30f80070626024c3e48241030a00cc05490071776224c03e873b0d021c3c467822b152229a454986530aa900ce3e490070d0620b44068032815319d4130858280fb187c30c8185000e2d1440182170626401c449804f1ffa188404987c9057a1ac45dd864d0d821a1c12f87210ae201f4249844b0a560cfc7658e8b2349024e32688030bbd001e027864d0d82248418e8747012602d406a81f9000e) (ReplayFast.packedGroup 6 0x1e141b691e90c5606440c78e170442376a0c8c0131b8e0884701418f8026069c1b1835d04f236fa0c3c013258a1afc73a8e2d09fa397c23c8187026a0fe418b8e5105d60bbc3fa8e411bae47a41b141878e2e1c3435f86c307b205962de85268153004c38687150d0e042c0af851709fa05d4054414989fa05220afc69f0d4a34e488b85bb026a0fa41f08d2e82b7202c13c837a8293392c72883df196d050e0098e1319520524707410b8286004c38687150d0e1b0434f86bf0d4a445c2dd86070c49041e00992c501de32a2076c1311669039675882050dda44a40df401f81ca007c64f82211b25007e111801e81cb004c6548d9b043e36fa054c13d026902260448e1a80db32dc65d8c9f00da328a044c0131c0e382c6cd806d1b7d017e00980eb01ca337a023c05f196e011c64f405b80b6004c36087190d861c540f984b110de0eec229810680bf00ec01c8da680270224351805f002613f433a8e268027017c009815f01121a7c353830306aa1b8202fc15f011217c4304860d0152058c0858d7106aa017c6bf8d8f1a3635dc0b28287034633fc0ad83d907f20ffc6bd8d8701da0e120adc6c10d8604d46418683128d017e0b1805f1931042e009815f0d820bbc08585b91b3d042e009815f011218243b181d9056e061a054c0130d7e02a40ad80688153004c0af86c10216063c0c880a91959064638b86c10d7e215c20282b70f9225543e08042831f004c0af86bf00d20c2428b8d9f06ce32b2085c15f00261afc038810b00d20c240bf92671b3d042e009815f0d8235c4054c309056e17fa009c15f0d821afc00982bb03e64b244848d71062e144c6b0891f0d821afc4aa86f50d821b0c054810a831314ac07185ee8303087c803415f80261b040f9829f0d7e1b0c6b089550ce2025c7e0891e8113022436086bf080a189207bc9551a05022607b838f0d7e0aec044803112722422044c6bf0d82004c0f9808912aa3582044c0130d8207cc6b08013011203dc0c086c1123e0b540448c9902be401c198818882bf0b54044869f0d4e0d54183815f1aca062600986c100860d2410f818902120d040d3828308b61ec494783288313087c01c828511921ed48cb92770eca1c5c36086bf0e2a1a0c31288b507b22c4c1e5877307a2397a0c0c6bf0d8207cc3618317195a367c8038955129a17fc10f80e31bb229ba09ece2d07be389207bc6c10d7e145c3124089811234ec14586c30432085400d802b01b2145c09e8c990a1e145c00986c301ee025c33a818707da06020c3c6c105de0be427c8d9f1c6a387c7188729123d06062dd85730d864b6440e816881ef004c36086bf12aa01a46cf8d0302ca0bbc68d40d98d821afc312408981b203dc00d80890a2e43da09ac13503022dda09ac187026a28e430f891116e9061e38081350c3e2dd451c8ee103ca210c3aa82d317ca149440a41818c3604d65bd8181030e0cec3b086ed10d6153431c8135135e169428e8bee830f2dec0c7804f03032dec0c48b7503224b640c98181008a2c720c0c18916ea064496c8b7b0dda21ac8938bd3030e22dc092818105a5064e75884e312e906465bd819103121d84376886b224e153455d85fb16ea2b047ca8a3917de077c3b888b6832306240138b7483132dec3b080e30dda21ac92381890a92250c31c85a5008a2fba0c4c18916f5063e5ba8189a5ae28e20c3c55d157906060ef8a38820b04142ea8181036a4b641ca8581148d060604b86230dd60f6408292d91522175439181f705a20b4c61d87d90e661cdc0c9910f03022c1412b4105830e025c62c818924aa14540c489eb0baa06d404b8c59060229cc59c819d0209062604b851918b1061e04b818718b214640c3809718b2175492a89eb14e6079416987d90f26404c31181b4830f061c37f80970db6062463f8bdf0b4a1cec3f3883119b906260c4851924a9062639c85d525b21b6c31181b5072a13445428a51059e14644c84187a5b2061c52381e521de358a0c3c7d70eaa1a842be86910bba05ae0f28a4682a7065c05a4097812e00c436d815317222d7439d878882a7025c96c8ec48247048c2c9414d8d2a1bdc308410ba5b23772068d029006502fe6d792ab16f1025e04b809d895e15b491a409782720c3403581d9012e013c567896a812f00c40278097086e14c204bc649016a0ce436d92250e7a04e458680e10d1a025c32f86ed10d604e41e480bf0a9a01ac0ec809c816b00c400440af8b82171c642408f9bd2081c3d98f48806300c400380b4806302d40cb80d10db6023c0188085a05219cc04a4031816a188405a80d1011e021436d86c1205202bc87f864b0dca1cfc37d8031110a117c22e8909012a19d408580ab08e20d9415f83170e62054c5a281d90582164c82f410b810a1b6c05a86c1205202bc068864b0062117422f8885011e43fc372873f0df6186448480950cea02ac2388365062e1cc408586e710d6449c0a681531e1e2d120a9c6c10d6e172c59f879b25fd053636086bb0d720ff45a24031816a034404780850db61b0481480af21fe098c1e4873f18c2192c37d838b073e0ebc30c8809012a042c2f285ed0ca21b9c4358871224e205c3818031057e05340a58ddc80631b0435e81d7099e00c20a6d0c9083a096c0c38a971042106a0a5ca0d0c7a393c53940a1891602ba00ac64b1cde)))) (q (q (ReplayFast.packedGroup 6 0x188c09a80370072188c09a8a2914d60b041ca91428077142c311813513ca26a41608dab072a187c4f840398c3e29ea01bc37f20261e3c893835922222cc200fc1e10451004e50a8a7d009e100c53c401185aa0022002c0ef0b59000600280011ae205f400f8d710002004c36087190d7e1b0c38a8cf91c8609c41c3801101ed007e6b88001000a05f400087170e2a33e443c806a8023000436181770275001620280018002004c386871501b6019c00280010c3a0d7a002c00501161a9c35f8011133a033a008c013000a380c0458dc704ee32cc075819100020f6436086c306920aac3e592230f5620fc04180371b46058c2db8d0c800b1c64009870d06ca00e403385951a4619cc00f80010022022c02d83d900261a9c35f899d25f60c4c9628e2d1bfa35348038e251c5211ac13c819f000900e634f808b00ce1a9c0b8871900261c341b280d8803f101c03380130e1a1c5434384910ca2022c36087190d7e1b0c04b92a30962381400f826915122a444aa88ae80231b0c000850f0022101c03385730a860f64101872304ae1afc28b809700d22e640968824802300ec01c800100da022c008801f008e0f6400992c501021db432b80a90e1a1c5434386510482019c2b980bb1ac100e6000806d0022011c045801f0076019c04d805b07b2004c25b84ad037619cc13980390bd6090479380888073022c00f805b00020f64009805f007203047058da900c233aa008c00100220ffc009870d0e2a071c343406d87f2000201cc08b003e00041ec80131c1e374c6d68cef04ee00e4030c2491e4d00ee008808b0456000430e806700261c5c360870d0d861c5401d838b07ea1a1c3288491021a025c030801f096249cc23183c680c31b0435f8a911cee2a2201dc0010d7e016c045861d197e0f6403387170d861c5465b803b003e01b466584910ce6043422e8cc3012e10b4534403b8002016c65d801319521b0493981f3191a0904073886d086612841ff8cc28023019c0d687170d821a940748651002200ec033857300261c6438a8c9f04d202ea008c01100c20fcc00040618e32000430e80670e2a03a41af8651035a15cc009806104d2039405d8d9a81cb019c0d6810701ca03fa083c037007231bc68140e584ee004c38c871504d2022c00f8001258a0f6403385730d7e02043b291970176039452440ff8116007c00083d91b8e36ec13c8d930072090c79340618e2e1b04352803b8cb6295c854401180c2000402d808b0c3a019c074835f0ca206b41ec8013007603fc96281070212373c6e58dd71b8e374c2368279085a00440d184f91a410426045800107b2019c2b986c10d3e1a9c35f822104ee15143d582410ed607cc3ac82ab0692292405d8009236a06f2083c00100b6022c30e806701d20d7c1ec80131c26382c7038e031bc6383c6df846d04fa10b400881a309f2349a07fc67301d100ee01b803b18de343a074c00100261c3438a80db87fe1a1a06cc6c10d7e0622045c00107fe016c00083d900ce15cc00986c10e321c3436187150d0e187404586512316202469e8269003600bc05d8c9f1b62366c6d48d171b2e367c030846d04ea0bbc1748d1f1b46068c074801123d210ac1dd87851b4d02ee36086bf0d86255404b80ba819f0c4c70f40bb8212247a054c00107b2004c0548e070a8a372a054c013258a00041ec81430a8a374c0aa8dd68003000464c405b89ea019a000c06709ea04d403385730d821afc361800100b60f841ee8c0f1cbe16cc96c80cf0695016e36086c3076635ea000c135000235ec1ee8d7e800335fc09a83df000212bc6c340018d861b0409a83df0856019c00986bf0a4e13e40b1805b1c2634e40008e6b06f205447d38cf3065636c2000c13507be004c709870d0e2a1a1c0b186c10d86220c203847301b218240548dd703360002054c06709221c5c352865f14ae168202dc4b300ce1afc36186c10e2a1c5c2cc86a30d3e19cc02d8d23086a0a5c07f405b8ce6114c02f844300ce120c35f86c30a4e058c27c813507be1b044418573017616846a4899b01b6066c08380a90d864b6400986c10e321afc38a805b04e208ec0e8895520123f0c48f40a986e611cc36086bf01522332083c0131c1e39c469a8d5704f611ec43240bb88861b0c36088830e2e1a9452b406781761b0c360810b1ae21a9434f86bf00ce0ecc25783c5068a3264293816309fa041c6c5410b80ce02ec64c8d7b021612bc09a80131ada0f746bf86c10d7e1b0c31284df0c1a40ba085c0bb1932019c6b88d8b0d3e1afc36186a5078a149c27e816302f6041e03080131ada346c67f80eb0ce606944b18d8f239209ec23e835c81770ffc03340a9a3d214d41e64067815232b4054810b192613f465d80671986331c23781070d7e05d405d8cb70f0a47a418b82eb05de063c65940bb8152042c64981750e2e1c3435f86c307f20592054c10b00261c3438a86870d821afc3618061258a057c054818701760f641ef83e102920ecc44183e9085604f47318e0b0a4e467c23785a31c76056c25140bb826a0fb409a801307f202ec7128e231bfa0db401d862b044608846cf808b200d02ee00986bf062e0bac17780bb1c96381c72a8e371b9611b413c81a7000b088400240bb802600ec0ce8e631c1638ec6e7846f034e09e411080ba833b00ec030801308da) (q (ReplayFast.packedGroup 6 0x1260028a74807700145df4031800a065c03b40258f920d9c0fe4011859600ea004c02b003200b4243400580620014008804900120094310806b1f2a2aac31e8b9680d704d437688730f261b9445b8125202614340344049804e2bfa008c0310dda21ac00890b10a990046008855d02d100460278005800a01ac0088031012d0016008806b113e0014024406b8aba12a403540978dda491c0028b8712a21522035cf95000a2e4a008c005002200147ca8045172501265d9863d156100c60a980b50dba025c01886fb009215ac39e809b00d605bc0f9409ba44a04e439d864701b612bc6e2871d063e02b42c7404982d2025c0a7804880ab2f9c02a80e0809302d437692470dba025c04d801302ce012404b8031159e15bc085409b812e00c42b3875b021601aa004c09b0c420434376886b224e00240ec82d3024a038c439874d026a22dc8c38a3a8013038c086862100121bb443585a30dca1e341788a4708062832086cf951479038e187809b800a290a01ec571008d0016071809b021a00f40ec8005258e2dfa01ec06b000b038c0028045021e1bb44359163023a1c040028f33107637bc1c5803d026a218c0f4838d224e090496c890f024e045a08ec2a3021f038c376886b224e0014022814d0b4a2e5a04dc0450009010e32782710e26218201ec5170a121bb4435883b10e20014372810f074e048418d811d1bde00f41c590f70086030c04d4121874e12b4284813b0c9e019c15b82db08120fdc344410f8a121bb44358871000a043c204811da4aa05ac3ba410f8a121b9404b92d90636136c09d863924aa3d92021c14504be00f2002d2ab0baa4a6400285d500861bb44358775141a04ac1c5812502621c9455540bf87e2004a02cc4130025001608e831f0dda043c2d1886b000a1bec39d8021017d001637688750eae043c9558aa5069a0d3c13c855d11b20474439874d0dca2adc1938509026a143424c8069000a0164197411da556025c34583c1041a1bb208bc281105d02fe2ea92ab017e05a46698aa8821f05a408786390c822aca087c117063e1bb4435810f0dfa026a087c10f0025045e376886b224e20ec03581d9022e18fc4f6411780d60764376886b224e20ec2c389ec821b1bb44358817224e13742b084d682170c7c06d41038dfa44f40814109a30e04d2083c107049e42da083c701049a06643ce8733220a1fac169824b069d019e327856d00cd03fe0f9813b04a20bfc788406580ca4bf2050c3930705000600080a08127000404940a58002029207ec00105bd03de00080fc81df00040a340ed80023622075c0010cdd03a600082a081cf000430a40e58002073206dc0011c710366000919c81ab00045fd40cf80024962060c0011cf102ee00082fa8153000408b409b8002338a045c001041d022600082128107000408e40818002497a03ec0010fe501b60008e7a80cf00046fa406180020e0202fc0010cfd016e00081ca808f0004390403b80021af201bc01b003a174a004c037009e0024013803b0b92025c37692d903523e54023917714e6226c509403b806e186401b80270012013c322805b07ce076404b8b530dce21ac893805f03523d6401d8a3080bf025c5a986e70352011e7ca804680b700dc0278009071606a4013809721622d4c373886b102e013c96c8ddd0296011c09890e0808f21ac893841b008e2ce42018a96808f21c4381886b224e025c100899712ea42ec4248612801300dc02380490c322d4c027800900b615bc45b91bb0712125437388730e9a2e840b4405b806e013c0238049030a01f43bb4009801200dc02380490c324604246818503b201f457580d50739011e01380368077100c505403781c6004658580110062038c01d803710d500ee88e8496806f038c01b91270dca130403440378a1a00dc07186cb0dce21ac89381231d2500de0718b3501da49f200ac8a50269004e009804f008e005402f8c68802b004c01d8047002a149453f4015806e079400a803b008e004c28e8523182a311c26c8134802b011c01b805b0029017e292803b8076004c2888068808f08c428380128077011c09a850900c2004c01d805e80c3017c0238257026a3e5409492df0a1229aa02fc047026a188c5d240478026141c023405b809e004a023c16306fe00dc1188c15188e0d643c783ee80773e540278c42806f1444009c0370566004c023803b026a28fc02cc12903ca452c809403b8c46004a01bc519002705a45d2803700260024376886b17463e542018b8f00b22ab201bc6ed10d60f245d1849d173d005601b8c68802700540b4801300762e940188ba7009e2ab483a8b9e8027004c01d8ba5008a08c200ac5a300762e940188ba70026016c2a392d9008a12fc00a90751355016e01d8ba500622e9c009805b008a00545d187010dea3c94572401580762e940188ba70d8e08cc0ec801500d5016e380803b174a00c45d386f5048e3c9431e805b000e096a02dc03b04b22e9201dc5190075011e30f8b9e8077142c09d801306161b5c311861b026a0484159812900723a7403d8a3e80731f2413f40378c7231c2009c013006e038c5cf4037802600dc5a18c6914fe3df46384013802600dc5d2401380622e9c36386f5000e013c01c8eb10326447412d81df002621aa01cc12f15321e7c5a040378a22146428592d90076) (ReplayFast.packedGroup 6 0x187c03b83b3002e21a402f80670ae2033c0f986f1119e137c28c813b00ca3e8a043c89716c9017e01f8623007e021c04586d3002e1cec37d92cf00be03ea045c6d30df603f410e4087945e01de311803e80bf03b471e403f802e1cec01f82991e82216a01fc017030e00fc0018313200e017c03b406f8c7200ea02fc20101c500fe01d80770db6042c00b81870b8e038c00b81870e761b4485d87d70fa21c0c3ee910b064236f48a2402983be1ff404b401780ce1cec32f87f7085e017c00b861900520ccc30e813500de186c053800503e60614967803b0026052c89e85c30b5620e442088430d3a1cd43aa803f0726103414a80a1208e10fc122817d032a156a037c0290c36000a014c05f0e76197c00b86190052192430d806f0d0e1fdc033861d231e03d40628005051e00ec75d81d9010d01be0338146805300a430d81f3008f06147fd402983e6186c0c2831b0c36187402f850d026a0ecc0af8ffe802f187432f873b259e40a400b86190c36001402f8067029610bc00986f9026a0a7c190828f161a2c4c053818521ba0e4c0234017826a017c03380170052027c06280d3097635e4009861b0c32050c01d8145000a0edc24d8d0080bf10bc037828d00be191c14787f700ce1cec37d861b01160ae4011841925b2186400285311a0e0384244845f058600ea045c42f00de0a3402f865f0e76022c1a991d715e24b3c0c1408b8c36019c37d873b0c8e106496c861900e700140c28ebb007501be02f8647085e0a3c32f80670e761bec34384a70966186c30c8b17000a00ec37b86390b8601bc20c826d25b2061475a406f8c8e1cec32f861b0c32001414786870076170c37b861d00ce1c7c0378d07028616646be81271b42155c00981170aa20772037c6470e76197c30d828f0d0e129c21784b3162e017c30e833506720c4c03780a3011e099c085406f8c8e1cec32f861b067210bc19a8313052e0a3c34384a709662c5c30c805f004607cc04788cf00d5017e323842f051e197c39d86fb0132186430d800506de01bc25586871a0e1154223805f066a0a5c1498313007618a420f8f71004601aa037c099085e1fdc14680f30869019e04e85070a22013c002806700de04b40f38511027204bc01d863909ee004a037c511097a0434033c5110272004c01d840d0a2200ec02780050a1e1e9c0338651115d019e01d81d9026a175409c87a70a0e004c3288067013a057c48e81e70259019e09a87a70ca2141c01d85d50c92008c060815f1cee08ac7ed4053893604d2023d0b5025500962ea86f925b215246c68819072a2e44002914d1dca2d72006c7a90255001e26480e880071d1c15b89210006001c033916b232602b40c54007a2d6001c029800d076605bc324831d026a0adc3a380250d0e0a6c03780c911de011c0b9826d0c4a115c32d865f0c0e13b41a3822f0612056a023c2b70e8e19243438651000e011c002406f856e1d1c32480250d0e19440038053001a05bc002831d1bd6011e1158e7700750096001831d056e192425c8deb0166140a001c053004a00340038005063a0adc3a38649000605bc1d9829d008e15c403786870ca2189430284cb007614b4077406f8006014c0068747063a192400383b3004a05bc14e80470ae219cc967916b0ce6014c0038625000600343a3831d0c920ecc012816f053a011c2b882b700de37ac8c787e1088a01cc045850280e71fec970406f863a0adc324811e8007000c0068053063a0adc00387470c9202dc017801d0dbe2ffc802892d0d0d000e0298025026a001c0028003072a003402492d9000e001475e803a804b0c740038649004a06c2001c0530226058c09a8007000a0c7449082b70e8e0d243248241053a011c2b4801302ca115405686871212194431285f10cc6181c304866101c200ec486806f02ae0564463800304ee0d943ef920b00e6103c4328ec282cb3fbc0038bff00ae0adc18e86490e8e0a74023856906ca33646504113801a014c293400d80a600340894141826a0c5c27388a480a700ec0038005063a0adc3a38649028212b4343865102ca0ad40c9805282cb001c0028747056e0504324861d030e12b43438409111e206c284816501ba199464d849122d60c8433b80131cb2145c0ad8169221e0c940874165856e1d1c3248141095a1a1c30e892117d245aa0a0c1911f8a12dc0b289210281059615b831d0c9206447e284b71bd608ac4e681470c3a001c00281650759064630e831d056e1d1c324916b11de064492e91810391064615b874711de0c7400380050ca2192462d87d70612064492280e2832708ac42e41918a1202d2002c005176902be00280ae831f00142ed4189800a0af20c3c00517750616002895482fb00148d2417b800a1aba0bbc005163105d6002889082e30014668416f800a22a20b5c0051921059e002900a82cb00142a5415f800a303a053c005014d056e002838682ab00142954153800a2f0a0a8c0052241053600290ca829700146324149800a40520a3c0051ff90516002895a828700144b9413d800a2da2097c005183104b60028ad0825700145e74127800a234a091c00515bd04860028aec823b001457e4117800a239a087c00518b904360028b8a8217001455a40e3800a2c4205ac0051731026e0028938812f00145504077800a2922035c005143d))) (q (ReplayFast.packedGroup 6 0x1b8c00d802107ce17240c385cd0d720144006803b0dee01a40258509079e4504092813700021d1c11b815d00120354035835b06a200e418381112316032c0588e87023a194c76f40518e0e0bd2010c88703e204dc02d8709079d006e03b862100ee0ec400e806900960114261800102a2006c010915100a2004c1e7401b808a006c0008151003a01a42618fcd19f21e0c009c56f0026003401d8035025201ac01c803b00e63a8a010c00d0762006c034803b047a0084479868300ba049403580391d0e042a035c06b0c7a063a010c3b10c3219140068021029a01e402e8085824a063a03dc03b1e2a194c0a9407980024ac48e0808c809701dc03d85070a1a01a4042804b00ae014403c8087092a008418d817d00723b42043c3b10c8a186418d901b20423b441f2805f20390216286808480f7143403481290a1a01ec471408580d204a4471407b80ee1b8c02284c3038a045406b807b0b92221c4c5407b838a143406340798c4201de28580790ade011405380050a12011400986f90ade15ac2a785790e9a01dc0908109025901de00986f90a9e1524882850d00ee01a203cc50b000205440068045000a130c3bc810a80ef04a47aa4075826202d2039c40d0219019e03390948057006c015813e80db144c283851102b5019e84c85331fe5018e00688c4806300c405f406187b604d202fc3dd026901361ef813480870f8409a403f80ea04d201ec079026900e603d8134806b14a421340338a520632009c567002500c62658012804b1bf400940218ade0e2200fc3eb01f1005e0318090802304ec48a400d801a141c0ba400d8ac202d2005c01f1f6e1eda003c519235500060008017032e003400383010c49001e00586fb000e03ac008831e800f003409a800b0022065c36e801700ce1cec37d8763082e0c7c06d8acf004200c40128bb3020a189c0038521006a0f246a940258df6019c00b86dd0022065c006873b082e20140058763063e036c09a802100622b3c2b98321004a1bdc3d48bd90dee3792012c6f70df6019c00b86dd0022065c006873b082e20140058763063e036c09a802100622b3c19080251d7500c696c8563000e148401a4025a0123b943384021830e00140b58147009900360088197002e019c39d8623030e00ec0028185001a20143b18ebb064205c40b3820b02f50036008800b0df603ac18f86230022065c00281850cea005c0c38031197a210c3aa8c0b0019002e00881970a9e002c3118072801b0b4c0948068801700e400b86dd08c200440cb802520520f5c26680a91ade1bec03081f5003a0ce43de88130e3e019c39d84f509fa105c6cc800b0ce619d419082e305e6003401080f10d8a00ca012c039026a1c7c0cb80170e761bec01e80130086017c01084f9004a1cc43128339002e1bec378860e804b004436e873b18c2065c0338763004a146437881f308fe00fc42385ff20a1009639d880506421d8c0088197002e019c012405f807200f40338571002e065c00986f9026a153c2858187000a01366a8810c808700e401e8013026a1c7c36e80670df6002c021804d0ae2130c05d8c72809b002c1908d990022065c00b80670e761bec010804d004b061c00280af00620092026c73b0dba105c3398011032e146423f86f101fd010e00583210e761b7420b86731b3200e401e81350e3e00440cb801700ce1bec35b86b91ce600dc64b81c105d600340108c9d00fa03c4144400d80261be42a78acf0ae202e43ed850b0862003201ec6dd01f500e600b873b197200e44b38595259e15043dd80e48073005c65c809f2052065c36e882b254620a4224801d026a189428c91410511004636d8011000100ce467817f108e261a008c027002e019c02f86f7009a061c002863900723b8c00881470c4a00f4019851f044d00ce08692bb02ee0e5c28d80488023009c002809b0ad20ce43248829002200cc06480ad0ca245942eb8796807b0e2c95d4039804e00f4033804d000a017c0a48ebb03b201b43398675008602b401c406d807a009c02680170c4a1924256809b01a100f603386490e761bec02280230079013631180270c92019c39d86fb008a008c23087410a620e8c026857101264b3c70c80a480bf009c0338bb3029e041202ac6f1203900fe5d992d90df200fc02a8a1d150a29443208b9c80ab4b6437c8ab304aa2d9a01fd2d9007e07940b4863905661be45ce8b5d0b5e1efa01fc63925b21be40b48b9d146d00e60118531038100d62b384c5006a295a008c6dd1dc60ce402a4001800200fc36980170e761bec3119029010a06bc036801109de105c522833d00be04d430f86f10ce6393401c88a480bf00fc36980010e76021437d80170c4640a4036801109de105c266813500ee187c0118311054e017c33980b7114901b607683d6802300fc369808500da005c31181350c3e1bec3788087114a450400d80190021021e8d589c880db00fc31180770da6187c00b86fb0112220c1dc801b059600dc03640858a3200fa03bc50b007d017e0008211007d004601b8010800300fc2858000807307cc09a8ddf07f63aa42ff8250800340a401f86d3112e00e404286f10c46191c02f83990c3e1bec04a80010cea02f4238833716521e5c22e80ab01120ee201cc05f0e7600fc36981ab00ee021c3788519027600e2043c087007e) (q (ReplayFast.packedGroup 5 0x183c0014041800e0df201dc6d7000500d637880028067008c6ae403180061bc402a8d5500be406a016c023054d001e00186f1000e006c009802182763d92003c0030c3e004c00d800702520194000806d25b2004401088451ac5006630f8002800f000c31180290262000c00d80130276006400381d48033000c009801b027600ac00e8e9d1a161b5402180191f4613c4409853901be3dec0738180803b487c8d5808d22823e8c7d480cd003a01841eb8fa48057186c00140258a22000a010c0030026146470840078006000400987430c3e186c4138025000e07cc3418369017a1c2c01488cf2366203c0e78021108e03dc0bf85ff003d00a600180130a32009e09d80651ec9001e0038002804b000c009861f0766114422188830412401413f8f29006600c2010c0130055007e827904d00be3b9a00dc5190005006674e804d1f4900363118002800b3c04825822320d9000e0098075000200140018151001a4b6400c818e801b0004002806d009e000c0c281510032018a002c13d0002003400d800502d2042c03a8151020d001600f801b009e0614002800d0262000400c88c50dea1a4443f811c803f006c00681230032000408786f50a9a1f9c9388048803700040a88649001a00642a4857d220a01d4169802305cd006600c806f00090066013810b0c7a00ea009c50b0026000c285850d0035004e00c81f30a1a142c00983170a16007c0018019008d007e285801b80260c640008155067e406200cc50d0026142c284801b0a0e22dc30c8019003e046490f83170186179406c84ff09f2046c041805902c2401c06e913f031209bc03380530219007e90f83170629006630c86450a12142c000801b0026130c28683cf062e1c4400c801f0042050404692b123f100868d58314803f004c2858509003622dc30c850d09860f3c00c8709062e13ec46e80810042007c18a4021862e0c5472192b108e20ef200cc01b09860f3c384850d0c3222dc28385090a16004c27f84fd01060064064913f1c9a050200cc317004e058400c802d0172450444381410d06253c23881788037143400d8057004e4a1a00dc50b0036009c0a6800102a20034042401b8a1618640c386450002003427481250a12004c1d5813312da01a418b80270076054443c821700d600e40148ee6802701dc30f850d009601dc022806900260ea41d583a1243e141c47680210036009440381b7006a1df40208103127d008600080c501a618640a18145024e19b425d818700a600e403d401b80ee1b8c272401380ee191426180450dc601dc00d802100761bdc03489d700a213a428491410025014603b84c3008a) (ReplayFast.packedGroup 4 0x1a8001004a00ac0018ed100360034016801b001a37cc00e80190006004c96c801b0022009c708846900160102001c01b001a004c038800f005200e401f8005204201340218019000600541d987ef1fc2191c827821f0bfe00cc80340038036003427e84f500061f1c0ff83d71fb242347d1836b09620694080904d03b6005a002c0210052002400780710036004c01d80190cf219cc341800509fa13cc0038ce503e6016c01186df1a7a011c024400789fa003c038800d0026008401d88cf008a0bdc02f80d9000e00dc03e40058d0619cc33c8019001a00f401c800f00e2006c009802f00620114002805f1bbe001e003801e8063008401d804b03e6016c011804f0dbd001601e803900e2008416a89c7119e2f343548d3d0202277c022847b00fe00140188fe1236500be01086830ce6006400d800d00260b5427a8cb9105a00bc72e84b1009e1aa44e388cf179a277c8d98101000a01fc23e8477212d013e010803b24da0c0c49982fc800f3c0c111906e8007008406f80070005012e01086011a6617ca024c9e91ec90086009801b001a00ac0138001004227a40b680490402401c0258f410cf617dc002404b9c86086c2698485011e099c234404987c605b41918040808f401c3f187b90bea395a022c58b20e1001e00382648007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38096 : (runProg 6 (evenMask 217) (s38096,get4 s38096 0) p38096).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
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
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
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
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h29 h30 h64 h78 h80 h84 h90 h93 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s38096 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,(R (R Z7404 u16 16) u80 80),(R u1 Z5 1)⟩,⟨Z926,(R Z4890 u117 117),Z926,Z926⟩,⟨(R u108 Z1862 108),Z5696,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u116 Z2642 116),(R Z6496 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z164,Z3876,(R Z7733 u28 28),Z164⟩,⟨(R u7 Z1145 7),(R Z5171 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2010 71),(R Z5849 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u120 (R u116 Z2922 116) 120),Z6713,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4371 u29 29) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1390,(R (R Z5419 u29 29) u93 93),Z1390,Z1390⟩,⟨(R u107 Z2228 107),(R (R Z6112 u16 16) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u62 Z3191 62),(R Z6839 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z599,(R Z4719 u117 117),Z599,Z599⟩,⟨(R u65 Z1700 65),(R (R Z5534 u29 29) u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2427 u43 43),(R (R Z6324 u16 16) u80 80),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3388,Z7095,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3733,(R (R (R Z7448 u16 16) u28 28) u80 80),(R u65 Z26 65)⟩,⟨Z976,(R Z5072 u84 84),Z976,Z976⟩,⟨Z1919,(R Z5728 u117 117),Z1919,Z1919⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6536 u28 28),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨Z247,(R Z3979 u84 84),Z7834,Z247⟩,⟨Z1193,Z5220,Z1193,Z1193⟩,⟨(R Z2053 u56 56),Z5976,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2950 121),Z6741,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4396 u29 29) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1553,Z5454,Z1553,Z1553⟩,⟨(R u108 Z2284 108),Z6182,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u126 Z3210 126),Z6895,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4782,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1746,(R (R Z5561 u29 29) u93 93),Z1746,Z1746⟩,⟨Z2451,(R Z6364 u28 28),Z2451,Z2451⟩,⟨Z3458,(R Z7128 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3782,Z7503,(R u1 Z42 1)⟩,⟨Z1076,(R (R (R Z5108 u29 29) u84 84) u93 93),Z1076,Z1076⟩,⟨Z1950,Z5761,Z1950,Z1950⟩,⟨(R u62 Z2790 62),Z6582,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4142 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5254 u117 117),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R Z2105 u43 43),Z6008,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6770,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4472,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R Z1602 u93 93),(R Z5484 u117 117),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2330,Z6232,Z2330,Z2330⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6950,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4825 u29 29) u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1768,(R (R (R Z5583 u29 29) u93 93) u117 117),Z1768,Z1768⟩,⟨(R u57 Z2509 57),Z6408,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3522,(R (R Z7173 u16 16) u80 80),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3833,(R Z7592 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1118,(R Z5140 u84 84),Z1118,Z1118⟩,⟨Z1973,Z5818,Z1973,Z1973⟩,⟨(R u120 Z2857 120),Z6636,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z333 71),Z4212,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1365 u28 28),Z5276,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2161 u58 58),Z6060,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u121 Z3059 121),Z6793,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z540,Z4566,Z540,Z540⟩,⟨Z1654,(R (R Z5514 u29 29) u93 93),Z1654,Z1654⟩,⟨(R u62 (R u14 Z2367 14) 62),(R (R Z6294 u16 16) u80 80),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3337,(R (R Z7070 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z877,Z4857,Z877,Z877⟩,⟨Z1831,Z5653,Z1831,Z1831⟩,⟨(R Z2585 u58 58),Z6448,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3610,(R (R Z7293 u16 16) u80 80),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3677,(R (R Z7415 u16 16) u80 80),(R u1 Z13 1)⟩,⟨Z941,Z4903,Z941,Z941⟩,⟨Z1873,(R Z5703 u117 117),Z1873,Z1873⟩,⟨(R u116 Z2646 116),Z6504,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R Z190 u84 84),Z3880,(R Z7742 u28 28),(R Z190 u84 84)⟩,⟨(R u71 Z1158 71),(R Z5181 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2018 71),(R Z5865 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2938 57),Z6719,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4377 u29 29) u93 93),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1426,(R (R Z5424 u29 29) u93 93),Z1426,Z1426⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z6131 u28 28),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R u126 Z3198 126),(R Z6843 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4755 u84 84),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1706,(R (R (R Z5538 u29 29) u93 93) u117 117),Z1706,Z1706⟩,⟨(R u107 Z2432 107),(R (R Z6332 u16 16) u80 80),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3425,Z7100,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3750,(R (R Z7461 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5094 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z1923 u117 117),Z5733,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2735,(R Z6546 u28 28),Z2735,Z2735⟩⟩,⟨⟨Z285,Z4010,Z285,Z285⟩,⟨(R Z1206 u56 56),(R (R Z5224 u29 29) u93 93),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u120 Z2064 120),Z5986,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z2954 121),Z6748,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),(R (R Z4404 u29 29) u93 93),(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨(R Z1574 u29 29),Z5459,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2295,(R Z6194 u28 28),Z2295,Z2295⟩,⟨Z3231,Z6920,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z742 71),Z4805,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1752,(R (R Z5566 u29 29) u93 93),Z1752,Z1752⟩,⟨(R (R Z2478 u16 16) u64 64),Z6374,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3495,(R Z7132 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3789,Z7517,(R u65 Z62 65)⟩,⟨Z1088,(R (R (R Z5113 u29 29) u84 84) u93 93),Z1088,Z1088⟩,⟨Z1955,Z5768,Z1955,Z1955⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6600,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4162 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1277 121),Z5261,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2119 121),Z6020,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3020 57),(R (R Z6779 u16 16) u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z514,Z4508,Z514,Z514⟩,⟨Z1606,Z5493,Z1606,Z1606⟩,⟨Z2345,Z6248,Z2345,Z2345⟩,⟨(R u126 Z3306 126),(R Z6982 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z845 65),Z4831,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1789 u43 43),Z5596,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u121 Z2535 121),Z6416,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3546,(R (R (R Z7192 u16 16) u28 28) u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3858,Z7613,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1124,(R Z5146 u84 84),Z1124,Z1124⟩,⟨Z1977,Z5826,Z1977,Z1977⟩,⟨Z2868,Z6652,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4313 u29 29) u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1372,Z5292,Z1372,Z1372⟩,⟨(R u108 Z2175 108),Z6072,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6806,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z4644,(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R Z1658 u80 80),(R (R Z5519 u29 29) u93 93),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u126 Z2382 126),(R (R Z6302 u16 16) u80 80),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3353,(R (R Z7074 u16 16) u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u26 Z884 26),Z4863,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u116 Z1847 116),(R Z5659 u117 117),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2596,(R Z6456 u28 28),Z2596,Z2596⟩,⟨Z3616,(R (R Z7299 u16 16) u80 80),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3696,(R (R (R Z7434 u16 16) u28 28) u80 80),(R u1 Z17 1)⟩,⟨Z961,(R Z5062 u84 84),Z961,Z961⟩,⟨Z1888,Z5710,Z1888,Z1888⟩,⟨Z2655,Z6512,Z2655,Z2655⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3885,(R Z7749 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5188 u84 84) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2023 71),Z5960,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2942 57),Z6726,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4382 u29 29) u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z5429 u29 29) u93 93),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6140,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R u126 Z3202 126),Z6869,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z4764 u84 84) u117 117),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1723,(R (R Z5544 u29 29) u93 93),Z1723,Z1723⟩,⟨Z2437,(R (R Z6348 u16 16) u80 80),Z2437,Z2437⟩,⟨Z3434,Z7107,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,(R (R Z7467 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R Z1047 u29 29),(R (R Z5098 u84 84) u117 117),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1928,(R Z5739 u117 117),Z1928,Z1928⟩,⟨Z2743,(R Z6558 u28 28),Z2743,Z2743⟩⟩,⟨⟨(R Z294 u78 78),Z4030,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u120 Z1212 120),(R (R Z5229 u29 29) u93 93),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2071,(R Z5992 u28 28),Z2071,Z2071⟩,⟨(R u121 Z2958 121),Z6753,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),(R (R (R Z4408 u29 29) u93 93) u117 117),(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨Z1585,Z5465,Z1585,Z1585⟩,⟨Z2308,Z6206,Z2308,Z2308⟩,⟨Z3257,(R (R (R Z6936 u16 16) u28 28) u80 80),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4815 u29 29) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1758,(R (R Z5571 u29 29) u93 93),Z1758,Z1758⟩,⟨Z2482,Z6382,Z2482,Z2482⟩,⟨Z3503,Z7145,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3806,(R Z7525 u28 28),(R u65 Z66 65)⟩,⟨(R Z1102 u30 30),(R (R Z5123 u84 84) u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1961,Z5777,Z1961,Z1961⟩,⟨Z2825,Z6610,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z325 71),(R Z4182 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5266,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u121 Z2126 121),Z6040,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3033 57),(R (R (R Z6783 u16 16) u28 28) u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z520,Z4516,Z520,Z520⟩,⟨Z1633,(R Z5499 u117 117),Z1633,Z1633⟩,⟨(R u62 Z2351 62),Z6260,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3321,(R Z6996 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z853 65),Z4839,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u107 Z1796 107),(R Z5613 u117 117),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u121 Z2548 121),Z6424,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3563,(R (R Z7197 u16 16) u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z141,Z3862,(R Z7690 u28 28),Z141⟩,⟨Z1128,(R Z5152 u84 84),Z1128,Z1128⟩,⟨(R u7 Z1987 7),(R Z5833 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6670,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u71 Z361 71),Z4325,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1376,(R Z5299 u117 117),Z1376,Z1376⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6080,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u116 (R u108 Z3117 108) 116),Z6813,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨Z580,Z4666,Z580,Z580⟩,⟨(R u1 Z1668 1),(R (R Z5524 u29 29) u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2396 u78 78),(R (R (R Z6310 u16 16) u28 28) u80 80),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3373,(R (R Z7079 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4877,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u116 Z1854 116),Z5670,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2613,Z6468,Z2613,Z2613⟩,⟨Z3632,Z7337,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3710,(R (R (R Z7444 u16 16) u28 28) u80 80),(R u65 Z21 65)⟩,⟨(R Z968 u84 84),(R Z5067 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1897,Z5715,Z1897,Z1897⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6524,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3935,(R Z7760 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1174 71),Z5214,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2035,(R (R Z5970 u16 16) u80 80),Z2035,Z2035⟩,⟨(R u57 Z2946 57),Z6735,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4391 u29 29) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1445 u84 84),(R Z5439 u117 117),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6172,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨(R u126 Z3206 126),(R (R Z6886 u16 16) u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),Z4773,(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨Z1735,(R (R Z5549 u29 29) u93 93),Z1735,Z1735⟩,⟨Z2441,Z6356,Z2441,Z2441⟩,⟨Z3451,(R Z7118 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3775,(R (R Z7480 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R Z1072 u117 117),(R (R (R Z5103 u29 29) u84 84) u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1943,Z5746,Z1943,Z1943⟩,⟨(R u62 Z2777 62),Z6572,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4123 u84 84),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u120 Z1224 120),Z5241,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u120 Z2076 120),Z6000,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z2962 121),Z6757,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4416 u29 29) u93 93),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1597,(R Z5469 u117 117),Z1597,Z1597⟩,⟨Z2318,Z6214,Z2318,Z2318⟩,⟨(R u126 Z3291 126),(R (R Z6940 u16 16) u80 80),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4820 u29 29) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1762,(R (R (R Z5577 u29 29) u93 93) u117 117),Z1762,Z1762⟩,⟨(R u108 Z2491 108),Z6400,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3512,Z7153,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3822,(R Z7578 u28 28),(R u65 Z70 65)⟩,⟨Z1108,(R Z5132 u84 84),Z1108,Z1108⟩,⟨Z1968,(R Z5784 u117 117),Z1968,Z1968⟩,⟨Z2842,Z6626,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4197 u29 29) u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1353,Z5271,Z1353,Z1353⟩,⟨Z2145,Z6050,Z2145,Z2145⟩,⟨(R u121 Z3055 121),(R (R Z6787 u16 16) u80 80),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4540 u117 117),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1641,(R (R Z5509 u29 29) u93 93),Z1641,Z1641⟩,⟨(R u62 Z2360 62),Z6272,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3326,(R Z7043 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z864,Z4848,Z864,Z864⟩,⟨Z1818,Z5632,Z1818,Z1818⟩,⟨Z2579,Z6432,Z2579,Z2579⟩,⟨Z3569,(R Z7249 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z160,Z3868,Z7705,Z160⟩,⟨(R u7 Z1137 7),(R Z5165 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1995 7),(R Z5843 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z6686,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u71 Z367 71),Z4347,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1384,(R Z5308 u117 117),Z1384,Z1384⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6098,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6829 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u108 Z587 108),(R Z4679 u117 117),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u65 Z1692 65),(R (R (R Z5528 u29 29) u93 93) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2415,(R (R Z6316 u16 16) u80 80),Z2415,Z2415⟩,⟨Z3382,Z7084,Z3382,Z3382⟩⟩,⟨⟨(R Z915 u90 90),(R Z4885 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5686,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R Z2634 u52 52),Z6490,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3647,(R (R Z7400 u16 16) u80 80),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3665,(R (R Z7406 u16 16) u80 80),(R u1 Z6 1)⟩,⟨Z932,Z4893,Z932,Z932⟩,⟨(R u116 Z1863 116),Z5697,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2643 116),Z6498,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z166,Z3877,(R Z7735 u28 28),Z166⟩,⟨(R u7 Z1146 7),(R Z5172 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2012 71),Z5852,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6715,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4372 u29 29) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1391,(R (R Z5420 u29 29) u93 93),Z1391,Z1391⟩,⟨(R u107 Z2233 107),Z6114,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z6840 u28 28),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u14 Z603 14),Z4732,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R u65 Z1701 65),(R (R Z5535 u29 29) u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u107 Z2428 107),(R (R Z6326 u16 16) u80 80),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3390,Z7096,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3735,(R (R (R Z7450 u16 16) u28 28) u80 80),(R u65 Z27 65)⟩,⟨Z982,(R (R (R Z5088 u29 29) u84 84) u93 93),Z982,Z982⟩,⟨(R Z1920 u117 117),Z5730,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6538 u28 28),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨Z259,(R (R Z3996 u29 29) u93 93),Z259,Z259⟩,⟨Z1199,Z5221,Z1199,Z1199⟩,⟨(R Z2054 u56 56),Z5978,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2951 121),Z6742,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z436,(R (R Z4399 u29 29) u93 93),Z436,Z436⟩,⟨Z1560,Z5456,Z1560,Z1560⟩,⟨(R u108 Z2286 108),Z6184,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3211,Z6896,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4799 u29 29) u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1749,(R (R (R Z5562 u29 29) u93 93) u117 117),Z1749,Z1749⟩,⟨Z2454,Z6366,Z2454,Z2454⟩,⟨Z3488,(R Z7129 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3783,(R Z7512 u28 28),(R u1 Z43 1)⟩,⟨Z1077,(R (R (R Z5109 u29 29) u84 84) u93 93),Z1077,Z1077⟩,⟨Z1951,Z5762,Z1951,Z1951⟩,⟨(R u62 Z2792 62),Z6584,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4146 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5256,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6010,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6771,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z493,Z4474,Z493,Z493⟩,⟨(R Z1603 u93 93),Z5486,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2336,(R (R Z6236 u16 16) u80 80),Z2336,Z2336⟩,⟨(R u126 Z3303 126),Z6953,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u1 Z830 1),Z4827,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1771,(R (R Z5586 u29 29) u93 93),Z1771,Z1771⟩,⟨(R u57 Z2512 57),(R Z6411 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3524,(R (R Z7188 u16 16) u80 80),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3835,(R Z7596 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1119,(R Z5141 u84 84),Z1119,Z1119⟩,⟨Z1974,(R Z5819 u117 117),Z1974,Z1974⟩,⟨(R u120 Z2858 120),Z6642,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z334,(R Z4238 u117 117),Z334,Z334⟩,⟨Z1368,Z5285,Z1368,Z1368⟩,⟨(R (R Z2162 u44 44) u58 58),(R Z6062 u28 28),(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6794,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z546,Z4622,Z546,Z546⟩,⟨(R Z1655 u80 80),(R (R Z5515 u29 29) u93 93),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u62 (R u14 Z2368 14) 62),(R (R Z6296 u16 16) u80 80),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3341,(R (R Z7071 u16 16) u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u26 Z878 26),Z4858,(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5655,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R (R Z2586 u52 52) u58 58),Z6450,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3611,(R (R Z7294 u16 16) u80 80),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3689,(R (R Z7416 u16 16) u80 80),(R u1 Z14 1)⟩,⟨Z942,(R Z5058 u84 84),Z942,Z942⟩,⟨Z1876,(R Z5704 u117 117),Z1876,Z1876⟩,⟨(R u116 Z2647 116),Z6506,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R Z191 u84 84),Z3881,(R Z7743 u28 28),(R Z191 u84 84)⟩,⟨(R u71 Z1161 71),(R Z5182 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2019 71),(R Z5871 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2939 57),Z6720,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4379 u29 29) u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1427,(R (R Z5425 u29 29) u93 93),Z1427,Z1427⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z6132 u28 28),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R u126 Z3199 126),(R Z6845 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4757 u84 84),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1712,(R (R Z5540 u29 29) u93 93),Z1712,Z1712⟩,⟨(R u107 Z2433 107),(R (R Z6338 u16 16) u80 80),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3427,Z7101,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3754,(R (R Z7462 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z1023,(R Z5095 u84 84),Z1023,Z1023⟩,⟨Z1924,(R Z5734 u117 117),Z1924,Z1924⟩,⟨Z2738,(R Z6548 u28 28),Z2738,Z2738⟩⟩,⟨⟨Z286,Z4018,Z286,Z286⟩,⟨(R Z1207 u56 56),(R (R Z5225 u29 29) u93 93),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2067,Z5988,Z2067,Z2067⟩,⟨(R u121 Z2955 121),(R (R Z6749 u16 16) u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u14 Z453 14),(R (R (R Z4405 u29 29) u93 93) u117 117),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1578,(R Z5460 u117 117),Z1578,Z1578⟩,⟨Z2299,(R Z6196 u28 28),Z2299,Z2299⟩,⟨(R Z3232 u64 64),(R (R Z6932 u16 16) u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4809 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1755,(R (R Z5567 u29 29) u93 93),Z1755,Z1755⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),Z6376,(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3498,(R Z7134 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3801,(R Z7522 u28 28),(R u65 Z63 65)⟩,⟨Z1089,(R (R (R Z5114 u29 29) u84 84) u93 93),Z1089,Z1089⟩,⟨Z1956,Z5772,Z1956,Z1956⟩,⟨(R u126 Z2815 126),Z6602,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4166 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5262,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6026,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z3022 57),(R (R Z6780 u16 16) u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z515 u43 43),Z4510,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5494,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2346,Z6252,Z2346,Z2346⟩,⟨Z3317,(R Z6993 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z847 65),Z4832,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1790 u43 43),Z5597,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 Z2541 121),Z6418,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3547,(R (R Z7194 u16 16) u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3859,(R Z7633 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1125,(R Z5149 u84 84),Z1125,Z1125⟩,⟨(R u7 Z1981 7),(R Z5828 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2869,Z6654,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4315 u29 29) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1373,(R Z5294 u117 117),Z1373,Z1373⟩,⟨(R u108 Z2177 108),Z6074,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6808 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z574,Z4648,Z574,Z574⟩,⟨Z1659,(R (R Z5520 u29 29) u93 93),Z1659,Z1659⟩,⟨(R u126 Z2386 126),(R (R Z6304 u16 16) u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3357,(R (R Z7075 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z887,(R Z4864 u117 117),Z887,Z887⟩,⟨Z1851,Z5661,Z1851,Z1851⟩,⟨(R u116 Z2598 116),Z6460,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3618,(R (R Z7300 u16 16) u80 80),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3703,(R (R Z7436 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z964 u84 84),(R Z5063 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1893,Z5711,Z1893,Z1893⟩,⟨Z2658,Z6514,Z2658,Z2658⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3886,(R Z7753 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5192 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2024,Z5962,Z2024,Z2024⟩,⟨(R u57 Z2943 57),Z6731,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4383 u29 29) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5430 u29 29) u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6151,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨(R u126 Z3203 126),Z6871,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),(R Z4766 u84 84),(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨Z1724,(R (R Z5545 u29 29) u93 93),Z1724,Z1724⟩,⟨(R u107 Z2438 107),Z6350,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3437,(R Z7108 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z35,Z3760,(R (R Z7469 u16 16) u80 80),Z35⟩,⟨(R Z1049 u29 29),(R Z5100 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1931,Z5741,Z1931,Z1931⟩,⟨Z2744,(R Z6560 u28 28),Z2744,Z2744⟩⟩,⟨⟨(R Z295 u78 78),(R Z4034 u117 117),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u120 Z1217 120),(R (R (R Z5231 u29 29) u93 93) u117 117),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u120 Z2072 120),Z5994,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2959 121),(R Z6754 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z470,(R (R Z4413 u29 29) u93 93),Z470,Z470⟩,⟨Z1586,Z5466,Z1586,Z1586⟩,⟨Z2310,Z6208,Z2310,Z2310⟩,⟨Z3258,(R (R Z6937 u16 16) u80 80),Z3258,Z3258⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4816 u29 29) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1759,(R (R (R Z5573 u29 29) u93 93) u117 117),Z1759,Z1759⟩,⟨(R u108 Z2485 108),Z6384,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3505,Z7146,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3808,(R Z7526 u28 28),(R u65 Z67 65)⟩,⟨Z1103,(R Z5125 u84 84),Z1103,Z1103⟩,⟨Z1963,Z5778,Z1963,Z1963⟩,⟨Z2836,Z6612,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z326 71),(R Z4184 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5267,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2128 121),(R (R Z6042 u16 16) u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3045 121),(R (R Z6784 u16 16) u80 80),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z522,Z4524,Z522,Z522⟩,⟨Z1634,Z5502,Z1634,Z1634⟩,⟨(R u62 Z2354 62),Z6264,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3322,(R (R Z7038 u16 16) u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z854 65),Z4841,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 Z1805 107),Z5616,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2556 u117 117),Z6426,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3564,(R (R Z7199 u16 16) u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z156,Z3863,(R Z7691 u28 28),Z156⟩,⟨Z1129,(R (R Z5153 u84 84) u117 117),Z1129,Z1129⟩,⟨(R u7 Z1990 7),(R Z5834 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6672,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u71 Z363 71),Z4327,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1378,Z5301,Z1378,Z1378⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6082,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3124,Z6815,Z3124,Z3124⟩⟩,⟨⟨(R u108 Z581 108),Z4668,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u1 Z1672 1),(R (R Z5525 u29 29) u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2401,(R (R (R Z6311 u16 16) u28 28) u80 80),Z2401,Z2401⟩,⟨Z3375,(R (R Z7081 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4881,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u108 Z1855 108),Z5671,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2629,Z6472,Z2629,Z2629⟩,⟨Z3642,(R Z7357 u28 28),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3712,(R (R (R Z7445 u16 16) u28 28) u80 80),(R u65 Z22 65)⟩,⟨Z969,(R Z5068 u84 84),Z969,Z969⟩,⟨Z1898,Z5716,Z1898,Z1898⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6530,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3943,(R Z7762 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1175 71),Z5215,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2041,(R (R Z5971 u16 16) u80 80),Z2041,Z2041⟩,⟨(R u57 Z2947 57),Z6737,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4392 u29 29) u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5444,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u108 Z2279 108),(R (R Z6174 u16 16) u80 80),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u126 Z3207 126),Z6888,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z705,Z4774,Z705,Z705⟩,⟨Z1739,(R (R Z5550 u29 29) u93 93),Z1739,Z1739⟩,⟨Z2443,Z6358,Z2443,Z2443⟩,⟨Z3452,Z7120,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3776,(R Z7491 u28 28),(R u1 Z39 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z5104 u29 29) u84 84) u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1945,(R Z5748 u117 117),Z1945,Z1945⟩,⟨(R u62 Z2780 62),Z6574,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4134 u29 29) u84 84) u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u120 Z1228 120),Z5247,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2078,Z6002,Z2078,Z2078⟩,⟨(R u121 Z2963 121),Z6759,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z4419 u29 29) u93 93),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1598,Z5471,Z1598,Z1598⟩,⟨Z2319,Z6216,Z2319,Z2319⟩,⟨(R u126 (R u120 Z3292 120) 126),(R (R Z6941 u16 16) u80 80),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4821 u29 29) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1763,(R (R Z5579 u29 29) u93 93),Z1763,Z1763⟩,⟨(R u108 Z2497 108),Z6402,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3517,Z7158,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,(R Z7588 u28 28),(R u65 Z71 65)⟩,⟨Z1110,(R (R Z5134 u84 84) u117 117),Z1110,Z1110⟩,⟨Z1969,(R Z5785 u117 117),Z1969,Z1969⟩,⟨(R Z2848 u56 56),Z6628,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4199 u29 29) u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1358,Z5272,Z1358,Z1358⟩,⟨(R (R Z2157 u44 44) u58 58),Z6052,(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R (R Z6788 u16 16) u80 80),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u107 Z529 107),Z4548,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1643,(R (R Z5510 u29 29) u93 93),Z1643,Z1643⟩,⟨(R u62 Z2362 62),Z6276,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3327,Z7045,Z3327,Z3327⟩⟩,⟨⟨(R u26 Z866 26),Z4853,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1819,(R Z5634 u117 117),Z1819,Z1819⟩,⟨(R (R Z2581 u52 52) u58 58),Z6438,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3570,Z7265,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z161,Z3873,Z7706,Z161⟩,⟨(R u7 Z1139 7),(R Z5166 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1996 7),Z5845,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6688,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u71 Z370 71),Z4350,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1386,(R Z5309 u117 117),Z1386,Z1386⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6100,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6831,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u108 Z588 108),Z4691,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u65 Z1694 65),(R (R Z5530 u29 29) u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2423 u43 43),(R (R Z6318 u16 16) u80 80),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3384,(R Z7085 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z4887,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u108 Z1859 108),Z5688,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2635 u52 52),Z6492,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3649,(R (R (R Z7401 u16 16) u28 28) u80 80),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3668,(R (R Z7412 u16 16) u80 80),(R u1 Z7 1)⟩,⟨Z938,(R Z4899 u117 117),Z938,Z938⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5700,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u116 Z2644 116),Z6500,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R Z188 u84 84),Z3878,(R Z7736 u28 28),(R Z188 u84 84)⟩,⟨(R u7 Z1148 7),(R (R Z5174 u84 84) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2013 71),(R Z5858 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u120 Z2924 120),(R (R Z6716 u16 16) u80 80),(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4374 u29 29) u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1392,(R (R Z5421 u29 29) u93 93),Z1392,Z1392⟩,⟨(R u107 Z2241 107),Z6120,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3195 126),(R Z6841 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u14 Z606 14),(R Z4751 u84 84),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R u65 Z1703 65),(R (R Z5536 u29 29) u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2430,(R (R Z6328 u16 16) u80 80),Z2430,Z2430⟩,⟨Z3422,(R Z7097 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3737,(R (R (R Z7452 u16 16) u28 28) u80 80),(R u65 Z28 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5091 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z1921 u117 117),Z5731,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6542 u28 28),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u14 Z267 14),Z4002,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1203,(R (R Z5222 u29 29) u93 93),Z1203,Z1203⟩,⟨(R Z2055 u56 56),Z5980,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2952 121),Z6743,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z440,(R (R Z4400 u29 29) u93 93),Z440,Z440⟩,⟨Z1562,Z5457,Z1562,Z1562⟩,⟨(R u108 Z2287 108),Z6188,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3229,(R (R Z6902 u16 16) u80 80),Z3229,Z3229⟩⟩,⟨⟨(R u7 Z723 7),Z4802,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1750,(R (R Z5564 u29 29) u93 93),Z1750,Z1750⟩,⟨(R (R Z2475 u44 44) u64 64),Z6368,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3489,(R Z7130 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3784,Z7513,(R u1 Z44 1)⟩,⟨Z1079,(R (R (R Z5110 u29 29) u84 84) u93 93),Z1079,Z1079⟩,⟨Z1952,(R Z5764 u117 117),Z1952,Z1952⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6592,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4150 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5258,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u121 Z2115 121),Z6012,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3018,Z6773,Z3018,Z3018⟩⟩,⟨⟨Z496,Z4490,Z496,Z496⟩,⟨Z1604,Z5488,Z1604,Z1604⟩,⟨Z2342,Z6240,Z2342,Z2342⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6961 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u65 Z840 65),Z4828,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1787 u43 43),Z5587,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u57 Z2515 57),(R Z6412 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3531,(R (R Z7189 u16 16) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3837,Z7605,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1121,(R Z5142 u84 84),Z1121,Z1121⟩,⟨Z1975,Z5821,Z1975,Z1975⟩,⟨(R u120 Z2859 120),Z6644,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4240 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1369,Z5286,Z1369,Z1369⟩,⟨(R u108 Z2164 108),Z6068,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3071,Z6795,Z3071,Z3071⟩⟩,⟨⟨Z548,Z4624,Z548,Z548⟩,⟨(R Z1656 u80 80),(R (R Z5516 u29 29) u93 93),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u126 Z2377 126),(R (R Z6298 u16 16) u80 80),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3351,(R (R (R Z7072 u16 16) u28 28) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u26 Z879 26),Z4860,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1845,Z5656,Z1845,Z1845⟩,⟨(R u116 Z2589 116),Z6452,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3613,(R (R (R Z7297 u16 16) u28 28) u80 80),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3690,(R (R Z7417 u16 16) u80 80),(R u1 Z15 1)⟩,⟨Z943,(R (R (R Z5059 u29 29) u84 84) u93 93),Z943,Z943⟩,⟨Z1879,Z5707,Z1879,Z1879⟩,⟨(R u116 Z2649 116),Z6508,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R Z192 u84 84),Z3882,(R Z7745 u28 28),(R Z192 u84 84)⟩,⟨(R u71 Z1163 71),(R (R Z5183 u84 84) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2021 71),Z5954,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2940 57),(R Z6721 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4380 u29 29) u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1430,(R (R Z5426 u29 29) u93 93),Z1430,Z1430⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6134,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨(R u126 Z3200 126),(R Z6847 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4758 u84 84),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1715,(R (R Z5541 u29 29) u93 93),Z1715,Z1715⟩,⟨(R u107 Z2434 107),(R (R Z6340 u16 16) u80 80),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3428,Z7102,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R (R Z7463 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R Z1044 u29 29),(R Z5096 u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1925,Z5736,Z1925,Z1925⟩,⟨Z2740,(R Z6550 u28 28),Z2740,Z2740⟩⟩,⟨⟨Z289,Z4022,Z289,Z289⟩,⟨(R Z1208 u56 56),(R (R Z5227 u29 29) u93 93),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u120 Z2068 120),(R Z5990 u28 28),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2956 121),Z6750,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u26 Z456 26),(R (R (R Z4406 u29 29) u93 93) u117 117),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R Z1579 u29 29),Z5462,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2300,Z6200,Z2300,Z2300⟩,⟨(R Z3233 u64 64),(R (R Z6933 u16 16) u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4813 u29 29) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1756,(R (R (R Z5568 u29 29) u93 93) u117 117),Z1756,Z1756⟩,⟨(R (R (R Z2480 u16 16) u44 44) u64 64),Z6378,(R (R (R Z2480 u16 16) u44 44) u64 64),(R (R (R Z2480 u16 16) u44 44) u64 64)⟩,⟨Z3500,(R Z7136 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3803,(R Z7523 u28 28),(R u65 Z64 65)⟩,⟨Z1092,(R Z5116 u84 84),Z1092,Z1092⟩,⟨Z1957,Z5773,Z1957,Z1957⟩,⟨(R u126 Z2816 126),Z6604,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4168 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5263,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6028,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z3029 57),(R (R Z6781 u16 16) u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z518 u43 43),Z4514,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5495 u117 117),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2347,(R Z6254 u28 28),Z2347,Z2347⟩,⟨Z3318,(R Z6994 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z849 65),Z4837,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1791 u43 43),Z5598,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2542 121),Z6420,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3550,(R (R Z7195 u16 16) u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3860,(R Z7688 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1126,(R Z5150 u84 84),Z1126,Z1126⟩,⟨(R u7 Z1984 7),Z5830,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2877 u117 117),Z6656,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4316 u29 29) u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1374,Z5296,Z1374,Z1374⟩,⟨Z2187,Z6076,Z2187,Z2187⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z6810,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z575,Z4654,Z575,Z575⟩,⟨(R u1 Z1663 1),(R (R Z5521 u29 29) u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2388 126),(R (R Z6306 u16 16) u80 80),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3359,(R (R Z7076 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z897,Z4866,Z897,Z897⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5662,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u116 Z2602 116),Z6462,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3619,(R (R Z7302 u16 16) u80 80),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3707,(R (R Z7437 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z966 u84 84),(R Z5065 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1894,Z5712,Z1894,Z1894⟩,⟨Z2659,Z6516,Z2659,Z2659⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3895,(R Z7754 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),Z5211,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2030,Z5964,Z2030,Z2030⟩,⟨(R u57 Z2944 57),(R (R Z6733 u16 16) u80 80),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4384 u29 29) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1443 u90 90),Z5432,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6152,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R u126 Z3204 126),Z6877,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),(R (R Z4770 u29 29) u93 93),(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨Z1726,(R (R Z5546 u29 29) u93 93),Z1726,Z1726⟩,⟨(R u107 Z2439 107),Z6352,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3439,Z7110,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,(R (R Z7471 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z1050,(R Z5101 u84 84),Z1050,Z1050⟩,⟨Z1937,Z5742,Z1937,Z1937⟩,⟨Z2745,(R Z6566 u28 28),Z2745,Z2745⟩⟩,⟨⟨Z296,Z4042,Z296,Z296⟩,⟨Z1222,(R (R Z5233 u29 29) u93 93),Z1222,Z1222⟩,⟨(R u120 Z2073 120),Z5996,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z2960 121),Z6755,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z481,(R (R Z4414 u29 29) u93 93),Z481,Z481⟩,⟨Z1588,Z5467,Z1588,Z1588⟩,⟨Z2313,Z6210,Z2313,Z2313⟩,⟨Z3259,(R (R Z6938 u16 16) u80 80),Z3259,Z3259⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z4818 u29 29) u93 93),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1760,(R (R Z5575 u29 29) u93 93),Z1760,Z1760⟩,⟨(R u108 Z2486 108),Z6390,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3506,Z7147,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3818,(R Z7530 u28 28),(R u65 Z68 65)⟩,⟨Z1104,(R Z5127 u84 84),Z1104,Z1104⟩,⟨Z1965,Z5781,Z1965,Z1965⟩,⟨Z2837,Z6618,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z327 71),(R Z4186 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1341,Z5269,Z1341,Z1341⟩,⟨Z2136,(R (R Z6044 u16 16) u80 80),Z2136,Z2136⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z6785 u16 16) u80 80),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u107 Z523 107),Z4528,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1637,(R Z5505 u117 117),Z1637,Z1637⟩,⟨(R u62 Z2356 62),Z6268,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3323,Z7039,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z856 65),(R Z4845 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 Z1808 107),Z5625,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2560,Z6428,Z2560,Z2560⟩,⟨Z3566,(R Z7205 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z157,Z3864,(R Z7692 u28 28),Z157⟩,⟨(R u7 Z1132 7),(R Z5155 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1992 7),Z5837,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6678,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z364 71),Z4329,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1379,Z5302,Z1379,Z1379⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6084,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6818,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u108 Z582 108),Z4670,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u1 Z1674 1),(R (R Z5526 u29 29) u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2404,(R (R (R Z6312 u16 16) u28 28) u80 80),Z2404,Z2404⟩,⟨Z3378,Z7082,Z3378,Z3378⟩⟩,⟨⟨(R Z913 u84 84),Z4882,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u116 Z1856 116),Z5680,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2632,Z6476,Z2632,Z2632⟩,⟨Z3644,(R (R Z7398 u16 16) u80 80),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3713,(R (R (R Z7446 u16 16) u28 28) u80 80),(R u65 Z23 65)⟩,⟨Z971,(R (R Z5069 u84 84) u117 117),Z971,Z971⟩,⟨Z1899,Z5725,Z1899,Z1899⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6532,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3955,Z7803,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1177,Z5216,Z1177,Z1177⟩,⟨Z2048,(R (R Z5972 u16 16) u80 80),Z2048,Z2048⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6738 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4394 u29 29) u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1541 126),Z5447,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u108 Z2281 108),(R (R Z6176 u16 16) u80 80),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u126 Z3208 126),(R Z6891 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4778,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1743,(R (R Z5559 u29 29) u93 93),Z1743,Z1743⟩,⟨(R u107 Z2444 107),Z6360,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3454,Z7121,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3778,Z7501,(R u1 Z40 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z5105 u29 29) u84 84) u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1948,(R Z5749 u117 117),Z1948,Z1948⟩,⟨(R u62 Z2781 62),Z6576,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4135 u29 29) u84 84) u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1229 u84 84),Z5251,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2083,Z6004,Z2083,Z2083⟩,⟨(R u121 Z2964 121),Z6761,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4420 u29 29) u93 93),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1600 u93 93),Z5481,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2320,Z6224,Z2320,Z2320⟩,⟨(R u126 Z3293 126),Z6946,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4822 u29 29) u93 93) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1764,(R (R Z5580 u29 29) u93 93),Z1764,Z1764⟩,⟨(R Z2504 u80 80),Z6404,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3519,Z7160,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z87,Z3824,(R Z7589 u28 28),Z87⟩,⟨Z1114,(R Z5136 u84 84),Z1114,Z1114⟩,⟨Z1971,Z5788,Z1971,Z1971⟩,⟨(R Z2850 u56 56),Z6632,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4200 u29 29) u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1359,(R Z5273 u117 117),Z1359,Z1359⟩,⟨(R (R Z2159 u44 44) u58 58),Z6056,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R u121 Z3057 121),(R (R Z6790 u16 16) u80 80),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u107 Z535 107),Z4562,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1650,(R (R Z5511 u29 29) u93 93),Z1650,Z1650⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6284,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3328,(R (R Z7068 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u26 Z873 26),Z4854,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1822,Z5636,Z1822,Z1822⟩,⟨(R (R Z2582 u52 52) u58 58),Z6440,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3572,Z7267,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z162,Z3874,Z7707,Z162⟩,⟨(R u7 Z1141 7),(R (R Z5168 u84 84) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1997 7),Z5846,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 Z2920 120),Z6706,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R Z386 u80 80),Z4364,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1388,Z5312,Z1388,Z1388⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6108,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6832,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u108 Z592 108),Z4704,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u65 Z1695 65),(R (R Z5531 u29 29) u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2425,(R (R Z6320 u16 16) u80 80),Z2425,Z2425⟩,⟨Z3385,Z7088,Z3385,Z3385⟩⟩,⟨⟨Z917,Z4888,Z917,Z917⟩,⟨(R u116 Z1860 116),Z5692,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2637 u52 52),(R Z6494 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3651,(R (R Z7402 u16 16) u80 80),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3672,(R (R (R Z7413 u16 16) u28 28) u80 80),(R u1 Z12 1)⟩,⟨Z940,(R Z4900 u117 117),Z940,Z940⟩,⟨Z1871,Z5701,Z1871,Z1871⟩,⟨(R u116 Z2645 116),Z6502,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z189,Z3879,(R Z7741 u28 28),Z189⟩,⟨(R u7 Z1149 7),(R Z5176 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2016 71),(R Z5859 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u120 Z2928 120),Z6717,(R u120 Z2928 120),(R u120 Z2928 120)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4376 u29 29) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1393,(R (R Z5423 u29 29) u93 93),Z1393,Z1393⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z6130 u28 28),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R u126 Z3197 126),(R Z6842 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z625 u29 29),(R (R (R Z4754 u29 29) u84 84) u93 93),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u65 Z1704 65),(R (R Z5537 u29 29) u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2431,(R (R Z6330 u16 16) u80 80),Z2431,Z2431⟩,⟨Z3424,Z7099,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3739,(R (R Z7453 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5092 u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R Z1922 u117 117),Z5732,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2729,(R Z6544 u28 28),Z2729,Z2729⟩⟩,⟨⟨Z270,Z4006,Z270,Z270⟩,⟨(R Z1205 u56 56),(R (R Z5223 u29 29) u93 93),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u120 Z2059 120),Z5984,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2953 121),Z6747,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),(R (R Z4403 u29 29) u93 93),(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨Z1563,Z5458,Z1563,Z1563⟩,⟨(R u108 Z2294 108),Z6190,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3230,Z6903,Z3230,Z3230⟩⟩,⟨⟨(R u7 Z725 7),Z4803,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1751,(R (R Z5565 u29 29) u93 93),Z1751,Z1751⟩,⟨(R (R (R Z2477 u16 16) u44 44) u64 64),Z6370,(R (R (R Z2477 u16 16) u44 44) u64 64),(R (R (R Z2477 u16 16) u44 44) u64 64)⟩,⟨Z3491,(R Z7131 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3786,Z7516,(R u1 Z45 1)⟩,⟨Z1082,(R (R (R (R Z5111 u29 29) u84 84) u93 93) u117 117),Z1082,Z1082⟩,⟨Z1954,Z5766,Z1954,Z1954⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6598,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4151 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1276 121),Z5260,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2117 121),Z6018,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3019 57),Z6776,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z499,Z4506,Z499,Z499⟩,⟨(R Z1605 u93 93),Z5492,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2344,Z6244,Z2344,Z2344⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6972 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u65 Z843 65),Z4830,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1788,(R Z5594 u117 117),Z1788,Z1788⟩,⟨(R u57 Z2518 57),Z6414,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3545,(R (R Z7191 u16 16) u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3854,Z7607,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1123,(R (R Z5144 u84 84) u117 117),Z1123,Z1123⟩,⟨Z1976,Z5822,Z1976,Z1976⟩,⟨(R u120 Z2860 120),Z6650,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 Z337 7),Z4248,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1370,(R Z5288 u117 117),Z1370,Z1370⟩,⟨(R u108 Z2173 108),Z6070,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z6796 u28 28),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R Z4636 u117 117),(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R Z1657 u80 80),(R (R (R Z5517 u29 29) u93 93) u117 117),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u126 Z2380 126),(R (R Z6300 u16 16) u80 80),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3352,(R (R Z7073 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u26 Z882 26),Z4862,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u108 Z1846 108),Z5657,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u116 Z2590 116),(R Z6455 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3615,(R (R Z7298 u16 16) u80 80),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3691,(R (R Z7418 u16 16) u80 80),(R u1 Z16 1)⟩,⟨Z958,(R Z5060 u84 84),Z958,Z958⟩,⟨Z1885,Z5709,Z1885,Z1885⟩,⟨Z2651,Z6510,Z2651,Z2651⟩⟩,⟨⟨Z194,Z3884,(R Z7747 u28 28),Z194⟩,⟨(R u71 Z1165 71),(R Z5185 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2022 71),Z5956,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2941 57),Z6725,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4381 u29 29) u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1439,(R (R (R Z5427 u29 29) u93 93) u117 117),Z1439,Z1439⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6138,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R u126 Z3201 126),Z6853,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4762 u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1718,(R (R Z5543 u29 29) u93 93),Z1718,Z1718⟩,⟨Z2435,(R (R Z6346 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3433,Z7106,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3757,(R (R Z7465 u16 16) u80 80),(R u65 Z33 65)⟩,⟨Z1046,(R Z5097 u84 84),Z1046,Z1046⟩,⟨Z1926,Z5737,Z1926,Z1926⟩,⟨Z2741,(R Z6552 u28 28),Z2741,Z2741⟩⟩,⟨⟨Z292,Z4026,Z292,Z292⟩,⟨Z1210,(R (R Z5228 u29 29) u93 93),Z1210,Z1210⟩,⟨(R u120 Z2070 120),(R Z5991 u28 28),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z2957 121),Z6751,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u26 (R u14 Z457 14) 26),(R (R (R Z4407 u29 29) u93 93) u117 117),(R u26 (R u14 Z457 14) 26),(R u26 (R u14 Z457 14) 26)⟩,⟨Z1584,Z5463,Z1584,Z1584⟩,⟨Z2304,Z6202,Z2304,Z2304⟩,⟨(R Z3234 u64 64),(R (R Z6935 u16 16) u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4814 u29 29) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1757,(R (R Z5570 u29 29) u93 93),Z1757,Z1757⟩,⟨(R u108 Z2481 108),Z6380,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3501,Z7138,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3805,(R Z7524 u28 28),(R u65 Z65 65)⟩,⟨Z1095,(R Z5121 u84 84),Z1095,Z1095⟩,⟨Z1959,(R Z5775 u117 117),Z1959,Z1959⟩,⟨(R u126 Z2818 126),Z6606,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4170 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5264 u117 117),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6036,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z3031 57),(R (R Z6782 u16 16) u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z519 u43 43),Z4515,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5498,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2348,(R Z6256 u28 28),Z2348,Z2348⟩,⟨Z3319,(R Z6995 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z851 65),Z4838,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1792,Z5606,Z1792,Z1792⟩,⟨(R u121 Z2547 121),Z6422,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3551,(R (R Z7196 u16 16) u80 80),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3861,(R Z7689 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1127,(R Z5151 u84 84),Z1127,Z1127⟩,⟨(R u7 Z1986 7),Z5831,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6664,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u7 Z344 7),Z4322,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1375,Z5298,Z1375,Z1375⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6078,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u108 Z3116 108),Z6811,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u108 Z576 108),(R Z4659 u117 117),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u1 Z1666 1),(R (R Z5522 u29 29) u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2391 126),(R (R Z6308 u16 16) u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3372,(R (R Z7077 u16 16) u80 80),Z3372,Z3372⟩⟩,⟨⟨Z909,Z4867,Z909,Z909⟩,⟨(R u108 Z1853 108),(R Z5668 u117 117),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2611,Z6464,Z2611,Z2611⟩,⟨Z3620,(R Z7310 u28 28),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3708,(R (R Z7439 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z967 u84 84),(R Z5066 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1895,(R Z5713 u117 117),Z1895,Z1895⟩,⟨Z2665,Z6522,Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z3918 u29 29) u93 93),(R Z7756 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1172 71),Z5212,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2031,Z5968,Z2031,Z2031⟩,⟨(R u57 Z2945 57),Z6734,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4390 u29 29) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5433,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2277 107) 108),Z6168,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨(R u126 Z3205 126),Z6882,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4771,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1729,(R (R (R Z5547 u29 29) u93 93) u117 117),Z1729,Z1729⟩,⟨(R u107 Z2440 107),Z6354,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3443,Z7111,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,(R (R Z7474 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z1070 u93 93),(R (R (R Z5102 u29 29) u84 84) u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1940,(R Z5743 u117 117),Z1940,Z1940⟩,⟨Z2772,Z6570,Z2772,Z2772⟩⟩,⟨⟨(R Z297 u78 78),Z4046,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u120 Z1223 120),(R (R Z5234 u29 29) u93 93),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u120 Z2075 120),Z5998,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 Z2961 121),Z6756,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4415 u29 29) u93 93),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1589,Z5468,Z1589,Z1589⟩,⟨Z2316,Z6212,Z2316,Z2316⟩,⟨Z3260,(R (R Z6939 u16 16) u80 80),Z3260,Z3260⟩⟩,⟨⟨Z811,(R (R Z4819 u29 29) u93 93),Z811,Z811⟩,⟨Z1761,(R (R Z5576 u29 29) u93 93),Z1761,Z1761⟩,⟨Z2488,Z6392,Z2488,Z2488⟩,⟨Z3509,Z7151,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3820,(R Z7568 u28 28),(R u65 Z69 65)⟩,⟨Z1105,(R Z5128 u84 84),Z1105,Z1105⟩,⟨Z1966,Z5782,Z1966,Z1966⟩,⟨Z2839,Z6620,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z328 71),(R Z4187 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1352,Z5270,Z1352,Z1352⟩,⟨Z2141,Z6048,Z2141,Z2141⟩,⟨(R u121 Z3048 121),(R (R Z6786 u16 16) u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z525,Z4530,Z525,Z525⟩,⟨Z1639,Z5508,Z1639,Z1639⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6270,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3325,Z7040,Z3325,Z3325⟩⟩,⟨⟨Z859,Z4847,Z859,Z859⟩,⟨Z1814,Z5631,Z1814,Z1814⟩,⟨Z2570,Z6430,Z2570,Z2570⟩,⟨Z3568,(R Z7238 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z159,Z3866,(R Z7696 u28 28),Z159⟩,⟨(R u7 Z1135 7),(R Z5156 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1993 7),Z5842,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 Z2914 120),Z6680,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z366 71),Z4331,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1381,Z5306,Z1381,Z1381⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6092,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6819 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z586,Z4671,Z586,Z586⟩,⟨(R u65 Z1689 65),(R (R Z5527 u29 29) u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2409,(R (R Z6314 u16 16) u80 80),Z2409,Z2409⟩,⟨Z3380,Z7083,Z3380,Z3380⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z4884,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1857,Z5685,Z1857,Z1857⟩,⟨Z2633,Z6484,Z2633,Z2633⟩,⟨Z3645,(R (R Z7399 u16 16) u80 80),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3715,(R (R (R Z7447 u16 16) u28 28) u80 80),(R u65 Z25 65)⟩,⟨Z973,(R Z5071 u84 84),Z973,Z973⟩,⟨Z1902,Z5727,Z1902,Z1902⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6534 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3978 u84 84),Z7805,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1182,(R Z5218 u117 117),Z1182,Z1182⟩,⟨Z2052,Z5974,Z2052,Z2052⟩,⟨(R u121 Z2949 121),Z6740,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4395 u29 29) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),Z5452,(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,⟨(R u108 Z2283 108),Z6178,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨(R u126 Z3209 126),Z6893,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4780 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1744,(R (R Z5560 u29 29) u93 93),Z1744,Z1744⟩,⟨(R u107 Z2446 107),(R Z6362 u28 28),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3456,Z7123,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3780,(R Z7502 u28 28),(R u1 Z41 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R (R Z5107 u29 29) u84 84) u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1949,Z5752,Z1949,Z1949⟩,⟨(R u62 Z2789 62),Z6580,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4136 u29 29) u84 84) u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1235,Z5252,Z1235,Z1235⟩,⟨(R u57 Z2089 57),Z6006,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6764 u16 16) u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4470,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1601 u93 93),Z5483,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2325,Z6230,Z2325,Z2325⟩,⟨(R u126 Z3294 126),(R Z6949 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4824 u29 29) u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1765,(R (R (R Z5582 u29 29) u93 93) u117 117),Z1765,Z1765⟩,⟨Z2507,Z6406,Z2507,Z2507⟩,⟨Z3521,Z7166,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z88,Z3830,(R Z7591 u28 28),Z88⟩,⟨Z1116,(R Z5138 u84 84),Z1116,Z1116⟩,⟨Z1972,Z5817,Z1972,Z1972⟩,⟨(R u120 Z2856 120),Z6634,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z332 71),Z4211,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1363 u28 28),Z5275,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2160 u44 44) u58 58),Z6058,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z6792 u16 16) u80 80),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u107 Z538 107),Z4564,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1653 u80 80),(R (R Z5513 u29 29) u93 93),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u62 Z2365 62),Z6292,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3333,(R (R Z7069 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u26 Z875 26),(R Z4855 u117 117),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1825,(R Z5648 u117 117),Z1825,Z1825⟩,⟨(R (R Z2584 u52 52) u58 58),Z6446,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3609,Z7273,Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z163,Z3875,Z7713,Z163⟩,⟨(R u7 Z1143 7),(R Z5170 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2007 71),(R Z5848 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u120 (R u116 Z2921 116) 120),Z6708,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨Z387,(R (R Z4370 u29 29) u93 93),Z387,Z387⟩,⟨Z1389,(R (R Z5418 u29 29) u93 93),Z1389,Z1389⟩,⟨(R u108 (R u107 Z2225 107) 108),(R (R Z6110 u16 16) u80 80),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u62 Z3181 62),Z6834,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z593 u80 80),(R Z4716 u117 117),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R u65 Z1698 65),(R (R Z5532 u29 29) u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2426 u43 43),(R (R Z6322 u16 16) u80 80),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3386,Z7090,Z3386,Z3386⟩⟩,⟨⟨Z922,Z4889,Z922,Z922⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z5694 u117 117),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R Z2638 u52 52),(R Z6495 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3656,(R (R Z7403 u16 16) u80 80),Z3656,Z3656⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38096 ok38096)
