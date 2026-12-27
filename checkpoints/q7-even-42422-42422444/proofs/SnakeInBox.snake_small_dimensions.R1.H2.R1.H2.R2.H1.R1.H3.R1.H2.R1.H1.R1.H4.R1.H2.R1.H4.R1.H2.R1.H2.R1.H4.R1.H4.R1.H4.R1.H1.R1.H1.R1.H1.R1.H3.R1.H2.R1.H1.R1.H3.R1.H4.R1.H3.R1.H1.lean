import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s36560 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136348502523944) (lf 972878685588357156) (lf 90117)) (node (lf 1035923583015338118) (lf 100067101294632) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15101206673) (lf 9150593979034708475980) (lf 15101206673) (lf 15101206673)) (node (lf 2007269) (lf 134703730999344) (lf 2007269) (lf 2007269))) (node (node (lf 9740061028098951421958) (lf 126450683035659) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1499191) (lf 123152416636968) (lf 1499191) (lf 1499191)) (node (lf 53332287348821) (lf 1035953265735155812) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244303) (lf 1103512764549021776) (lf 3244303) (lf 3244303))) (node (node (lf 3422773267) (lf 14227767320) (lf 3422773267) (lf 3422773267)) (node (lf 117111747289283) (lf 105565330817078) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101321433) (lf 1103464382010146836) (lf 15101321433) (lf 15101321433)) (node (lf 3195211) (lf 5682263784414951669772) (lf 3195211) (lf 3195211))) (node (node (lf 121506572230805) (lf 10469851176) (lf 121506572230805) (lf 121506572230805)) (node (lf 44535388872717) (lf 15033172058) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030076604459) (lf 1130494776941264932) (lf 61030076604459) (lf 61030076604459)) (node (lf 3187075) (lf 101165002260500) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597573) (lf 1026920779659116598) (lf 882806693175001126) (lf 1597573)) (node (lf 783720904639398026) (lf 1026920777309929512) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 963886882651390098) (lf 8412724220483030745172) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 16577781975) (lf 134704134553680) (lf 16577781975) (lf 16577781975))) (node (node (lf 95118293082253) (lf 1080990361923141643) (lf 95118293082253) (lf 95118293082253)) (node (lf 9076653869361651925142) (lf 1573036) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272279) (lf 1130493675550572552) (lf 15101272279) (lf 15101272279)) (node (lf 3162395) (lf 666607514862911496) (lf 3162395) (lf 3162395))) (node (node (lf 5704458261) (lf 112156226453528) (lf 5704458261) (lf 5704458261)) (node (lf 12027664488512300269574) (lf 954863183674900534) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15504023779) (lf 1130512368053829652) (lf 15504023779) (lf 15504023779)) (node (lf 3277145) (lf 7453160222693544607756) (lf 3277145) (lf 3277145))) (node (node (lf 12886179984) (lf 1008906382558887990) (lf 12886179984) (lf 12886179984)) (node (lf 130305886822541) (lf 131956831289446) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856897071) (lf 1130525563267301412) (lf 62129856897071) (lf 62129856897071)) (node (lf 1105944) (lf 6125057705276382412822) (lf 1105944) (lf 1105944)))) (node (node (node (lf 1409392645) (lf 16644104312) (lf 8781650069469870669862) (lf 1409392645)) (node (lf 4228259887) (lf 123158187999272) (lf 4228259887) (lf 4228259887)) (node (lf 9003002017000365523092) (lf 1117010363385856086) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1941725) (lf 1130525565012131902) (lf 1941725) (lf 1941725))) (node (node (lf 253959) (lf 10469851160) (lf 253959) (lf 253959)) (node (lf 12886466742) (lf 131954281644144) (lf 12886466742) (lf 12886466742)) (node (lf 15101304989) (lf 1130514566271811592) (lf 15101304989) (lf 15101304989)) (node (lf 3244331) (lf 7010501413119470108680) (lf 3244331) (lf 3244331))) (node (node (lf 47832447000599) (lf 1008923970718318616) (lf 47832447000599) (lf 47832447000599)) (node (lf 1777863) (lf 8855473083357955145782) (lf 1777863) (lf 1777863)) (node (lf 1892455) (lf 137998776008726) (lf 1892455) (lf 1892455)) (node (lf 3424613) (lf 936849886958714892) (lf 3424613) (lf 3424613))) (node (node (lf 15235113123) (lf 116561118724180) (lf 15235113123) (lf 15235113123)) (node (lf 7449731143) (lf 1080981571198910550) (lf 7449731143) (lf 7449731143)) (node (lf 62129856716849) (lf 1103496269055787046) (lf 62129856716849) (lf 62129856716849)) (node (lf 11544002695) (lf 972878684648833046) (lf 11544002695) (lf 11544002695)))) (node (node (node (lf 1105927) (lf 116555346771975) (lf 999917876880851032) (lf 1105927)) (node (lf 62125695639569) (lf 1008922871206674472) (lf 62125695639569) (lf 62125695639569)) (node (lf 135804250415303) (lf 123152416637018) (lf 135804250415303) (lf 135804250415303)) (node (lf 3547567) (lf 1103500669249847366) (lf 3547567) (lf 3547567))) (node (node (lf 1140957193) (lf 126455380754456) (lf 1140957193) (lf 1140957193)) (node (lf 14161600707) (lf 1117015864433901664) (lf 14161600707) (lf 14161600707)) (node (lf 105784551419033653416149022) (lf 1130494775330652172) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522871) (lf 972878683709308936) (lf 3522871) (lf 3522871))) (node (node (lf 1261056275853262868) (lf 1080989262411497496) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 58829040083011) (lf 13691076684) (lf 58829040083011) (lf 58829040083011)) (node (lf 16577781927) (lf 1130534358420930582) (lf 16577781927) (lf 16577781927)) (node (lf 3408241) (lf 7231862348601457147924) (lf 3408241) (lf 3408241))) (node (node (lf 1368103) (lf 117658213892182) (lf 1368103) (lf 1368103)) (node (lf 62127843418129) (lf 8412670172889455689804) (lf 62127843418129) (lf 62127843418129)) (node (lf 2056437) (lf 1103492970789290026) (lf 2056437) (lf 2056437)) (node (lf 12885229579) (lf 828753601907441700) (lf 12885229579) (lf 12885229579))))) (node (node (node (node (lf 548871) (lf 12886310923) (lf 8191237164420267802660) (lf 548871)) (node (lf 26940786663461) (lf 117659287601192) (lf 26940786663461) (lf 26940786663461)) (node (lf 5839167571) (lf 1035940071595622476) (lf 5839167571) (lf 5839167571)) (node (lf 8121147495) (lf 134704670638128) (lf 8121147495) (lf 8121147495))) (node (node (lf 221195) (lf 136347495645195) (lf 221195) (lf 221195)) (node (lf 11437512780695877238806) (lf 1080989262411497512) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287348761) (lf 1117019159479009382) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178773) (lf 1103512765085892696) (lf 3178773) (lf 3178773))) (node (node (lf 12013707411) (lf 15301640216) (lf 12013707411) (lf 12013707411)) (node (lf 13758931077) (lf 105565330948150) (lf 13758931077) (lf 13758931077)) (node (lf 15101272273) (lf 1130493676355878932) (lf 15101272273) (lf 15101272273)) (node (lf 3211601) (lf 666609713886167052) (lf 3211601) (lf 3211601))) (node (node (lf 121506572181645) (lf 12886311068) (lf 121506572181645) (lf 121506572181645)) (node (lf 121510062301387) (lf 16107044954) (lf 121510062301387) (lf 121510062301387)) (node (lf 1630363545428901930) (lf 134702523777060) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3383707) (lf 936849887495585812) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1204363) (lf 13691347020) (lf 972878685722574886) (lf 1204363)) (node (lf 95119232770189) (lf 14362001448) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933972254741) (lf 9150593983432754987092) (lf 48933972254741) (lf 48933972254741)) (node (lf 2039929) (lf 138003608961118) (lf 2039929) (lf 2039929))) (node (node (lf 112710479093893) (lf 1117024658043895920) (lf 112710479093893) (lf 112710479093893)) (node (lf 136902151184567) (lf 1409114) (lf 136902151184567) (lf 136902151184567)) (node (lf 136904298930389) (lf 1130496974085505032) (lf 136904298930389) (lf 136904298930389)) (node (lf 3309861) (lf 8191020976244990836744) (lf 3309861) (lf 3309861))) (node (node (lf 117108525670533) (lf 112157300195352) (lf 117108525670533) (lf 117108525670533)) (node (lf 98531217821735768159698950) (lf 8486466144289054965814) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15504007331) (lf 1103500665894404116) (lf 15504007331) (lf 15504007331)) (node (lf 3473755) (lf 7453178237092054122508) (lf 3473755) (lf 3473755))) (node (node (lf 1335331) (lf 1080963976596946998) (lf 1335331) (lf 1335331)) (node (lf 8707854109071898132620) (lf 136355548954736) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 61030076833871) (lf 1130496976098770982) (lf 61030076833871) (lf 61030076833871)) (node (lf 12886007832) (lf 8191093041535610290198) (lf 12886007832) (lf 12886007832)))) (node (node (node (lf 4630814725) (lf 125357211574372) (lf 1071965570347876400) (lf 4630814725)) (node (lf 7449468971) (lf 131954281152552) (lf 7449468971) (lf 7449468971)) (node (lf 52232775721031) (lf 8855446079352376918102) (lf 52232775721031) (lf 52232775721031)) (node (lf 210014640652350) (lf 1103492972534120516) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 81605370723245044590002182) (lf 327704) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953575609) (lf 1008922876307046484) (lf 12953575609) (lf 12953575609)) (node (lf 1826911) (lf 1130522262853320712) (lf 1826911) (lf 1826911)) (node (lf 3211569) (lf 7969732104954111623176) (lf 3211569) (lf 3211569))) (node (node (lf 84023517546404981246148614) (lf 1117010363385823256) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1712325) (lf 14362869846) (lf 1712325) (lf 1712325)) (node (lf 65427854647335) (lf 1130507970141470742) (lf 65427854647335) (lf 65427854647335)) (node (lf 3359079) (lf 6051207677487115059220) (lf 3359079) (lf 3359079))) (node (node (lf 6778298403) (lf 126456723374182) (lf 6778298403) (lf 6778298403)) (node (lf 14966989007) (lf 12885770330) (lf 14966989007) (lf 14966989007)) (node (lf 16175194349) (lf 1103503965637296166) (lf 16175194349) (lf 16175194349)) (node (lf 12886179975) (lf 8191210135125922136086) (lf 12886179975) (lf 12886179975)))) (node (node (node (lf 581639) (lf 117656804606038) (lf 8191327250706466537534) (lf 581639)) (node (lf 11216124826914795094032) (lf 1080980466318344232) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122609976631447) (lf 125351439925338) (lf 122609976631447) (lf 122609976631447)) (node (lf 3227913) (lf 1130534361642156102) (lf 3227913) (lf 3227913))) (node (node (lf 5435957257) (lf 105565330522136) (lf 5435957257) (lf 5435957257)) (node (lf 8338874188302428700867) (lf 126455380787302) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15034212558) (lf 134702523580428) (lf 15034212558) (lf 15034212558)) (node (lf 3547567) (lf 7453367386077380771848) (lf 3547567) (lf 3547567))) (node (node (lf 1270031589404983306) (lf 1117024657037197336) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 99739700883462732043010058) (lf 123159530176596) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135805726941383) (lf 1130496975293464602) (lf 135805726941383) (lf 135805726941383)) (node (lf 3506545) (lf 7969732111551181389844) (lf 3506545) (lf 3506545))) (node (node (lf 56628003282983) (lf 117658214023254) (lf 56628003282983) (lf 56628003282983)) (node (lf 101553901350691461298487312) (lf 9150539935839179931724) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2056439) (lf 1130522265135022122) (lf 2056439) (lf 2056439)) (node (lf 116553870016519) (lf 765702099828031524) (lf 116553870016519) (lf 116553870016519))))) (node (node (node (node (lf 286739) (lf 11543863402) (lf 8191291207615796346916) (lf 286739)) (node (lf 1333091880732508196) (lf 126455380754472) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 6107619411) (lf 8265105231896812109908) (lf 6107619411) (lf 6107619411)) (node (lf 974935) (lf 134706147213360) (lf 974935) (lf 974935))) (node (node (lf 1269899) (lf 123154362876000) (lf 1269899) (lf 1269899)) (node (lf 105015777091735) (lf 131948912394280) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426865689) (lf 1130480481410842632) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211543) (lf 6051162634893771505672) (lf 3211543) (lf 3211543))) (node (node (lf 14161207443) (lf 16643981336) (lf 14161207443) (lf 14161207443)) (node (lf 125908377247941) (lf 8412634131997808754742) (lf 125908377247941) (lf 125908377247941)) (node (lf 7181475939) (lf 1130496974890811412) (lf 7181475939) (lf 7181475939)) (node (lf 3391829) (lf 7305577262904345001996) (lf 3391829) (lf 3391829))) (node (node (lf 6375596059) (lf 126455381196902) (lf 6375596059) (lf 6375596059)) (node (lf 112713566560397) (lf 15033253984) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676941) (lf 1103489671851704356) (lf 15906676941) (lf 15906676941)) (node (lf 3506559) (lf 7674728321559367811092) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1597587) (lf 1106010) (lf 7969876236634862157862) (lf 1597587)) (node (lf 95119165653132) (lf 15435874344) (lf 95119165653132) (lf 95119165653132)) (node (lf 1531272257522401300) (lf 9150611997831264501844) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 25233924184) (lf 1130511271360757822) (lf 25233924184) (lf 25233924184))) (node (node (lf 7526974222789667537028) (lf 1277976) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16644513974) (lf 1409130) (lf 16644513974) (lf 16644513974)) (node (lf 52232909905995) (lf 138001058430984) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260711) (lf 675614714117668872) (lf 3260711) (lf 3260711))) (node (node (lf 116558232961156) (lf 116554273030168) (lf 116558232961156) (lf 116558232961156)) (node (lf 8486466157489704943750) (lf 8412724203990356328502) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 195719848542244) (lf 1130534358286712852) (lf 195719848542244) (lf 195719848542244)) (node (lf 3375457) (lf 828753600296828940) (lf 3375457) (lf 3375457))) (node (node (lf 11208532131) (lf 14362574934) (lf 11208532131) (lf 11208532131)) (node (lf 5436465227) (lf 1008922877649223764) (lf 5436465227) (lf 5436465227)) (node (lf 110620845065368920025317422) (lf 138001058676774) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 9328869400) (lf 7969741119849947774998) (lf 9328869400) (lf 9328869400)))) (node (node (node (lf 13221568645) (lf 131954281341040) (lf 909831590682116158) (lf 13221568645)) (node (lf 11745452199) (lf 1008918473160097832) (lf 11745452199) (lf 11745452199)) (node (lf 47834326425623) (lf 8855464093750886432854) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195139) (lf 1103500669115629636) (lf 3195139) (lf 3195139))) (node (node (lf 1695889) (lf 7113867288) (lf 1695889) (lf 1695889)) (node (lf 5033730115) (lf 1117009267364134996) (lf 5033730115) (lf 5033730115)) (node (lf 6510338135) (lf 1130534357481406472) (lf 6510338135) (lf 6510338135)) (node (lf 3375413) (lf 7969741112153366380552) (lf 3375413) (lf 3375413))) (node (node (lf 100065692762246) (lf 131948912263192) (lf 100065692762246) (lf 100065692762246)) (node (lf 1613961) (lf 15436611686) (lf 1613961) (lf 1613961)) (node (lf 13208400242012120989734) (lf 1103492969447112726) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3359083) (lf 7969669061156398088212) (lf 3359083) (lf 3359083))) (node (node (lf 125905692565667) (lf 963886878959517780) (lf 125905692565667) (lf 125905692565667)) (node (lf 16040714443) (lf 123158188081248) (lf 16040714443) (lf 16040714443)) (node (lf 974947) (lf 134701583302698) (lf 974947) (lf 974947)) (node (lf 136349911810059) (lf 7969930271034297679894) (lf 136349911810059) (lf 136349911810059)))) (node (node (node (lf 1630343) (lf 1035945568885194763) (lf 8191327255104513048646) (lf 1630343)) (node (lf 417827) (lf 1026938369496236072) (lf 417827) (lf 417827)) (node (lf 135804653068439) (lf 131948912394330) (lf 135804653068439) (lf 135804653068439)) (node (lf 3178765) (lf 1130522267282505802) (lf 3178765) (lf 3178765))) (node (node (lf 14026940557) (lf 100061598367768) (lf 14026940557) (lf 14026940557)) (node (lf 55530505150469) (lf 112162400469046) (lf 55530505150469) (lf 55530505150469)) (node (lf 53332690018385) (lf 1103490769752735756) (lf 53332690018385) (lf 53332690018385)) (node (lf 3342661) (lf 8191246156226359771144) (lf 3342661) (lf 3342661))) (node (node (lf 85772310036618) (lf 12886179880) (lf 85772310036618) (lf 85772310036618)) (node (lf 927853687049044106) (lf 136353669906516) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1892581) (lf 1130511268944838682) (lf 1892581) (lf 1892581)) (node (lf 3252619) (lf 828753600833699860) (lf 3252619) (lf 3252619))) (node (node (lf 88858040197222780681601030) (lf 10469851226) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16174948559) (lf 8486466156383682871372) (lf 16174948559) (lf 16174948559)) (node (lf 2056419) (lf 1130534359763107882) (lf 2056419) (lf 2056419)) (node (lf 117653515862027) (lf 855774093315014692) (lf 117653515862027) (lf 117653515862027))))) (node (node (node (node (lf 1106053) (lf 954863185621057590) (lf 101166210220070) (lf 1106053)) (node (lf 10994736874783047434250) (lf 12214255656) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14295916739) (lf 9150548947436481200212) (lf 14295916739) (lf 14295916739)) (node (lf 7986667575) (lf 134703463465030) (lf 7986667575) (lf 7986667575))) (node (node (lf 1206973497100812292) (lf 1035953267681312868) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 105015642841239) (lf 954863188104085558) (lf 105015642841239) (lf 105015642841239)) (node (lf 12691900407449987498008) (lf 1130485978969063432) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3326231) (lf 8190984947447971807240) (lf 3326231) (lf 3326231))) (node (node (lf 1220629) (lf 125357211287576) (lf 1220629) (lf 1220629)) (node (lf 8412670172895966150788) (lf 9150503894947532996662) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6913024067) (lf 138001058529300) (lf 6913024067) (lf 6913024067)) (node (lf 3539285) (lf 8191020978444014092300) (lf 3539285) (lf 3539285))) (node (node (lf 12953297041) (lf 918834390011314230) (lf 12953297041) (lf 12953297041)) (node (lf 114912724033677) (lf 15301689444) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856929895) (lf 1103496268921569316) (lf 62129856929895) (lf 62129856929895)) (node (lf 10470088728) (lf 8191327227616722354196) (lf 10470088728) (lf 10470088728)))) (node (node (node (lf 872488965) (lf 15301959780) (lf 8191264187117543702566) (lf 872488965)) (node (lf 129753983254668) (lf 112163071557672) (lf 129753983254668) (lf 129753983254668)) (node (lf 119311307415701) (lf 9150666041026793046100) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056429) (lf 1103496270666399806) (lf 2056429) (lf 2056429))) (node (node (lf 647185) (lf 10469720088) (lf 647185) (lf 647185)) (node (lf 4228309039) (lf 117660630483030) (lf 4228309039) (lf 4228309039)) (node (lf 1558295504352788506) (lf 1130511267736879112) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3457321) (lf 8191029983444245594120) (lf 3457321) (lf 3457321))) (node (node (lf 30238247673875) (lf 116555346771992) (lf 30238247673875) (lf 30238247673875)) (node (lf 13356277897) (lf 8486529194683838267446) (lf 13356277897) (lf 13356277897)) (node (lf 15906676933) (lf 1103473178237517846) (lf 15906676933) (lf 15906676933)) (node (lf 3490145) (lf 936825693676109836) (lf 3490145) (lf 3490145))) (node (node (lf 11476983971) (lf 15436316774) (lf 11476983971) (lf 11476983971)) (node (lf 5302214727) (lf 1008923977160851542) (lf 5302214727) (lf 5302214727)) (node (lf 131957436039342) (lf 1103490771497566246) (lf 131957436039342) (lf 131957436039342)) (node (lf 9060565016) (lf 891795194289455126) (lf 9060565016) (lf 9060565016)))) (node (node (node (lf 11074183301) (lf 963886877550231636) (lf 999907981276201030) (lf 11074183301)) (node (lf 16040452263) (lf 1080976068271767592) (lf 16040452263) (lf 16040452263)) (node (lf 119311441748119) (lf 9150621006130030886998) (lf 119311441748119) (lf 119311441748119)) (node (lf 3318163) (lf 1130534361507938372) (lf 3318163) (lf 3318163))) (node (node (lf 1695879) (lf 12886310936) (lf 1695879) (lf 1695879)) (node (lf 13624713411) (lf 11543593050) (lf 13624713411) (lf 13624713411)) (node (lf 6376087639) (lf 1130485979237498892) (lf 6376087639) (lf 6376087639)) (node (lf 3522869) (lf 101164196954120) (lf 3522869) (lf 3522869))) (node (node (lf 13745439023113) (lf 1080987063388209176) (lf 13745439023113) (lf 13745439023113)) (node (lf 1777801) (lf 116561923440716) (lf 1777801) (lf 1777801)) (node (lf 16577847527) (lf 1103500666028621846) (lf 16577847527) (lf 16577847527)) (node (lf 3506539) (lf 693635709696950292) (lf 3506539) (lf 3506539))) (node (node (lf 1026915284114751620) (lf 1035944472997576788) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8781650092566125297862) (lf 126456722964582) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 811059) (lf 1103489672254357546) (lf 811059) (lf 811059)) (node (lf 1105960) (lf 738675004505620506) (lf 1105960) (lf 1105960)))) (node (node (node (lf 79790579942186610048679940) (lf 1080981567373705302) (lf 8781650096957661364312) (lf 79790579942186610048679940)) (node (lf 417829) (lf 125351037190184) (lf 417829) (lf 417829)) (node (lf 9076770979996205891734) (lf 9150612004428334268512) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293453) (lf 1103500669920936016) (lf 3293453) (lf 3293453))) (node (node (lf 1204243) (lf 100062672109592) (lf 1204243) (lf 1204243)) (node (lf 11953940565910645915652) (lf 131953610063926) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 193520556769360) (lf 1130517865075179532) (lf 193520556769360) (lf 193520556769360)) (node (lf 3260743) (lf 8191327221019652587528) (lf 3260743) (lf 3260743))) (node (node (lf 10537361557) (lf 10469720104) (lf 10537361557) (lf 10537361557)) (node (lf 1679437) (lf 126458199326806) (lf 1679437) (lf 1679437)) (node (lf 1974501) (lf 1130522264061280282) (lf 1974501) (lf 1974501)) (node (lf 3449251) (lf 7674593213570546450452) (lf 3449251) (lf 3449251))) (node (node (lf 88859811120685952352403462) (lf 1035953269090599012) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 132506252353741) (lf 112157300310092) (lf 132506252353741) (lf 132506252353741)) (node (lf 1859763) (lf 138001460478000) (lf 1859763) (lf 1859763)) (node (lf 126452897726504) (lf 855785095276511268) (lf 126452897726504) (lf 126452897726504)))))) (node (node (node (node (node (lf 155653) (lf 1409031) (lf 999900283352629284) (lf 155653)) (node (lf 1035927981061849222) (lf 1409064) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16174948497) (lf 8486529206778466173004) (lf 16174948497) (lf 16174948497)) (node (lf 2007253) (lf 138002265882672) (lf 2007253) (lf 2007253))) (node (node (lf 79174032212100) (lf 7114276875) (lf 79174032212100) (lf 79174032212100)) (node (lf 34638307581975) (lf 1117015860944044072) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882133) (lf 8855473108646722584676) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260687) (lf 1130534362313244752) (lf 3260687) (lf 3260687))) (node (node (lf 5570256915) (lf 14362001432) (lf 5570256915) (lf 5570256915)) (node (lf 125908377182403) (lf 1008911881861857334) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101321425) (lf 1130485979774369812) (lf 15101321425) (lf 15101321425)) (node (lf 3293515) (lf 6051198665889813790732) (lf 3293515) (lf 3293515))) (node (node (lf 10537312397) (lf 131951865233448) (lf 10537312397) (lf 10537312397)) (node (lf 1495239061920104516) (lf 15301640282) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 58830516477995) (lf 1103475378200330276) (lf 58830516477995) (lf 58830516477995)) (node (lf 3219847) (lf 972858889278455828) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1204359) (lf 1080963975187660854) (lf 891813892429758502) (lf 1204359)) (node (lf 95669055742090) (lf 1572904) (lf 95669055742090) (lf 95669055742090)) (node (lf 1744981) (lf 8486511196778003169364) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 138002669437008) (lf 16577781943) (lf 16577781943))) (node (node (lf 112710479126669) (lf 1117019160485757030) (lf 112710479126669) (lf 112710479126669)) (node (lf 9076626847213796245654) (lf 13691617356) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136904298930391) (lf 1103473177297993736) (lf 136904298930391) (lf 136904298930391)) (node (lf 3195163) (lf 828743704423596040) (lf 3195163) (lf 3195163))) (node (node (lf 5704425477) (lf 1008918473160097816) (lf 5704425477) (lf 5704425477)) (node (lf 12027736546106338197510) (lf 8855392018564662329398) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15369789635) (lf 1130514567077117972) (lf 15369789635) (lf 15369789635)) (node (lf 3342681) (lf 7674521151578461880332) (lf 3342681) (lf 3342681))) (node (node (lf 15033663632) (lf 1026920781068402742) (lf 15033663632) (lf 15033663632)) (node (lf 8707854109071898132676) (lf 136354877866086) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584211023) (lf 1103512761596231716) (lf 7584211023) (lf 7584211023)) (node (lf 196619) (lf 738672805482364950) (lf 196619) (lf 196619)))) (node (node (node (lf 2483134469) (lf 117660630179926) (lf 118759604551728) (lf 2483134469)) (node (lf 7449485359) (lf 125357211287592) (lf 7449485359) (lf 7449485359)) (node (lf 9003002018649834291348) (lf 8412724221582542372950) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 137455329968348) (lf 1130534361105285182) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 385055) (lf 131951865233432) (lf 385055) (lf 385055)) (node (lf 12886466734) (lf 136352328155256) (lf 12886466734) (lf 12886466734)) (node (lf 14832804045) (lf 1103496267042521096) (lf 14832804045) (lf 14832804045)) (node (lf 3260715) (lf 7305649318299359805448) (lf 3260715) (lf 3260715))) (node (node (lf 47832447049751) (lf 1035945568885194776) (lf 47832447049751) (lf 47832447049751)) (node (lf 14564253833) (lf 9150620988537844842550) (lf 14564253833) (lf 14564253833)) (node (lf 61029808365639) (lf 134702523662358) (lf 61029808365639) (lf 61029808365639)) (node (lf 3457381) (lf 8191246158425383026700) (lf 3457381) (lf 3457381))) (node (node (lf 8338730055520019054755) (lf 117660630351958) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449862223) (lf 123158187999322) (lf 7449862223) (lf 7449862223)) (node (lf 202317723713616) (lf 1130517866820010022) (lf 202317723713616) (lf 202317723713616)) (node (lf 100066028216374) (lf 999900282413105174) (lf 100066028216374) (lf 100066028216374)))) (node (node (node (lf 73735) (lf 116555346771979) (lf 1071975470918910040) (lf 73735)) (node (lf 1369121227842846736) (lf 1026937269984591912) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 119311441649815) (lf 1080987063388209242) (lf 119311441649815) (lf 119311441649815)) (node (lf 3383707) (lf 1103503967784779846) (lf 3383707) (lf 3383707))) (node (node (lf 3288473613) (lf 131952938975256) (lf 3288473613) (lf 3288473613)) (node (lf 15235342531) (lf 1035953270164340836) (lf 15235342531) (lf 15235342531)) (node (lf 123710025162959) (lf 1130496974353940492) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211583) (lf 999900281473581064) (lf 3211583) (lf 3211583))) (node (node (lf 1261056275853246472) (lf 126450951569432) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 58829979623499) (lf 136353133035596) (lf 58829979623499) (lf 58829979623499)) (node (lf 15503777959) (lf 1103472078994309146) (lf 15503777959) (lf 15503777959)) (node (lf 3441009) (lf 7305649324896429572116) (lf 3441009) (lf 3441009))) (node (node (lf 30239321546787) (lf 1008923974744932438) (lf 30239321546787) (lf 30239321546787)) (node (lf 62128917192721) (lf 8486457149184428113996) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007267) (lf 1130514568553513002) (lf 2007267) (lf 2007267)) (node (lf 112155286634503) (lf 7305658340891777351716) (lf 112155286634503) (lf 112155286634503))))) (node (node (node (node (lf 155659) (lf 117659288002646) (lf 8191246171619522560036) (lf 155659)) (node (lf 22542605918217) (lf 11543461928) (lf 22542605918217) (lf 22542605918217)) (node (lf 6107603027) (lf 8855473095452583051340) (lf 6107603027) (lf 6107603027)) (node (lf 8121147479) (lf 138003205521456) (lf 8121147479) (lf 8121147479))) (node (node (lf 352267) (lf 1026943869403299936) (lf 352267) (lf 352267)) (node (lf 101717107957927) (lf 1117018059967332392) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426882073) (lf 9150666050922397696102) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195157) (lf 1130534362850115672) (lf 3195157) (lf 3195157))) (node (node (lf 14161191059) (lf 15435874328) (lf 14161191059) (lf 14161191059)) (node (lf 15369674949) (lf 7822338321638029361206) (lf 15369674949) (lf 15369674949)) (node (lf 1013431976714764496) (lf 1103473178103300116) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3244369) (lf 828743704692031500) (lf 3244369) (lf 3244369))) (node (node (lf 990878240020267148) (lf 112161730035788) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 130306155323595) (lf 16643981402) (lf 130306155323595) (lf 130306155323595)) (node (lf 1630361895557480490) (lf 138001058660388) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3408255) (lf 972878684514615316) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1335435) (lf 14228185172) (lf 999900283486847014) (lf 1335435)) (node (lf 130303739125925) (lf 737320) (lf 130303739125925) (lf 130303739125925)) (node (lf 1531272257522516036) (lf 8486529211176512684116) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 206716307161176) (lf 134706147819630) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 112711552835717) (lf 10469310488) (lf 112711552835717) (lf 112711552835717)) (node (lf 12886417590) (lf 15033794656) (lf 12886417590) (lf 12886417590)) (node (lf 16711885013) (lf 134699301601288) (lf 16711885013) (lf 16711885013)) (node (lf 3162407) (lf 8781316786604770230280) (lf 3162407) (lf 3162407))) (node (node (lf 85771907383428) (lf 1080976068271767576) (lf 85771907383428) (lf 85771907383428)) (node (lf 14430101703) (lf 8855401025763917086774) (lf 14430101703) (lf 14430101703)) (node (lf 1035953273856082082) (lf 1103503964429336596) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3490139) (lf 828752500785184780) (lf 3490139) (lf 3490139))) (node (node (lf 2617548835) (lf 1573020) (lf 2617548835) (lf 2617548835)) (node (lf 8707854107422429315212) (lf 1026932878112227404) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 61030076833839) (lf 134701314867238) (lf 61030076833839) (lf 61030076833839)) (node (lf 116557292929048) (lf 747680004737122326) (lf 116557292929048) (lf 116557292929048)))) (node (node (node (lf 9463472261) (lf 126456723202150) (lf 999910174259494960) (lf 9463472261)) (node (lf 4228243495) (lf 954875276826345512) (lf 4228243495) (lf 4228243495)) (node (lf 52232775720983) (lf 9150593984532266614870) (lf 52232775720983) (lf 52232775720983)) (node (lf 210014640521278) (lf 1130514570298343492) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1187979) (lf 12885229592) (lf 1187979) (lf 1187979)) (node (lf 12953567416) (lf 1026937274816561236) (lf 12953567416) (lf 12953567416)) (node (lf 53332690034775) (lf 1103503963624030216) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244337) (lf 8191093033839028895752) (lf 3244337) (lf 3244337))) (node (node (lf 84023517546408279848181766) (lf 123151745499160) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 14027366537) (lf 1572954) (lf 14027366537) (lf 14027366537)) (node (lf 13208400242012121219142) (lf 1103489670912180246) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3408231) (lf 6124994653782087483412) (lf 3408231) (lf 3408231))) (node (node (lf 6778331173) (lf 12886179946) (lf 6778331173) (lf 6778331173)) (node (lf 16040730831) (lf 131954281152602) (lf 16040730831) (lf 16040730831)) (node (lf 16175194321) (lf 1130525563401519142) (lf 16175194321) (lf 16175194321)) (node (lf 116558702633044) (lf 7453367393773962166294) (lf 116558702633044) (lf 116558702633044)))) (node (node (node (lf 1122439) (lf 1008923973335646294) (lf 7969930296323065118788) (lf 1122439)) (node (lf 1369155862660448272) (lf 1117009263874179112) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 118211661586583) (lf 1080989262411497562) (lf 118211661586583) (lf 118211661586583)) (node (lf 3260681) (lf 1103496271471706186) (lf 3260681) (lf 3260681))) (node (node (lf 5436219409) (lf 918834384642424856) (lf 5436219409) (lf 5436219409)) (node (lf 1613893) (lf 1080990365949755494) (lf 1613893) (lf 1613893)) (node (lf 123160269340878) (lf 138001058463756) (lf 123160269340878) (lf 123160269340878)) (node (lf 3178821) (lf 7674728314962298044424) (lf 3178821) (lf 3178821))) (node (node (lf 10404368998033136959498) (lf 11544002600) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 99740291179273090748661770) (lf 126458065109076) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407143297191) (lf 137999044444186) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359091) (lf 8191093040436098662420) (lf 3359091) (lf 3359091))) (node (node (lf 56628540153895) (lf 1080981568782991446) (lf 56628540153895) (lf 56628540153895)) (node (lf 12396716473473078771728) (lf 963882476483821644) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2023651) (lf 1103503965905731626) (lf 2023651) (lf 2023651)) (node (lf 116557292929064) (lf 7010528450110397169700) (lf 116557292929064) (lf 116557292929064))))) (node (node (node (node (lf 548883) (lf 136350985551883) (lf 8191327236412815376420) (lf 548883)) (node (lf 1333088032240467976) (lf 11543593000) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 5839151171) (lf 8412679184486756958292) (lf 5839151171) (lf 5839151171)) (node (lf 974903) (lf 138004682096688) (lf 974903) (lf 974903))) (node (node (lf 1400971) (lf 123152416636939) (lf 1400971) (lf 1400971)) (node (lf 101717107859607) (lf 136347495776296) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769369) (lf 1103463281693196296) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227927) (lf 7231754255613330292744) (lf 3227927) (lf 3227927))) (node (node (lf 12013756563) (lf 117660629778456) (lf 12013756563) (lf 12013756563)) (node (lf 117111747289221) (lf 8486421108292781178934) (lf 117111747289221) (lf 117111747289221)) (node (lf 6778806339) (lf 134700106907668) (lf 6778806339) (lf 6778806339)) (node (lf 3424597) (lf 7453151215494289850380) (lf 3424597) (lf 3424597))) (node (node (lf 4228112407) (lf 11544002666) (lf 4228112407) (lf 4228112407)) (node (lf 121509793849485) (lf 131956428636256) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906676909) (lf 1103490771363348516) (lf 15906676909) (lf 15906676909)) (node (lf 9060024331) (lf 8191246162823429537812) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 1597603) (lf 737291) (lf 8191237165519779430438) (lf 1597603)) (node (lf 129753983303844) (lf 868392) (lf 129753983303844) (lf 129753983303844)) (node (lf 119311307530389) (lf 1035944469642133588) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712130745) (lf 1103490773108179006) (lf 16712130745) (lf 16712130745))) (node (node (lf 7527046280383705464964) (lf 12886179864) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 136352328261814) (lf 16107536496) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232909840411) (lf 1103486371437723656) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309863) (lf 828744803935240200) (lf 3309863) (lf 3309863))) (node (node (lf 954848892909928580) (lf 1008922871206674456) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 14027382981) (lf 8486511180285328752694) (lf 14027382981) (lf 14027382981)) (node (lf 1603336999258325028) (lf 1130488178931875862) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408225) (lf 7969741114352389636108) (lf 3408225) (lf 3408225))) (node (node (lf 11476967587) (lf 1278042) (lf 11476967587) (lf 11476967587)) (node (lf 5436465223) (lf 1026937276158738516) (lf 5436465223) (lf 5436465223)) (node (lf 131957436235982) (lf 1103486373450989606) (lf 131957436235982) (lf 131957436235982)) (node (lf 125353386082328) (lf 8191102048734865047574) (lf 125353386082328) (lf 125353386082328)))) (node (node (node (lf 10000375941) (lf 136352327852152) (lf 909834889216999492) (lf 10000375941)) (node (lf 12819226795) (lf 1026932871938015272) (lf 12819226795) (lf 12819226795)) (node (lf 52232641372183) (lf 9150611998930776129622) (lf 52232641372183) (lf 52232641372183)) (node (lf 3219847) (lf 1103503967650562116) (lf 3219847) (lf 3219847))) (node (node (lf 1433739) (lf 131948911853592) (lf 1433739) (lf 1433739)) (node (lf 5033746499) (lf 1026938374328189014) (lf 5033746499) (lf 5033746499)) (node (lf 53332690001951) (lf 1103463281961631756) (lf 53332690001951) (lf 53332690001951)) (node (lf 3391797) (lf 8191102041038283653128) (lf 3391797) (lf 3391797))) (node (node (lf 117657878806662) (lf 1026943867054456856) (lf 117657878806662) (lf 117657878806662)) (node (lf 1777873) (lf 1572970) (lf 1777873) (lf 1777873)) (node (lf 16040911075) (lf 1130514567211335702) (lf 16040911075) (lf 16040911075)) (node (lf 3391851) (lf 8191029990041315360788) (lf 3391851) (lf 3391851))) (node (node (lf 125905692565637) (lf 116558702264404) (lf 125905692565637) (lf 125905692565637)) (node (lf 14966972615) (lf 1035953271506518116) (lf 14966972615) (lf 14966972615)) (node (lf 974931) (lf 138000118186026) (lf 974931) (lf 974931)) (node (lf 100059182333959) (lf 8191327228716233981974) (lf 100059182333959) (lf 100059182333959)))) (node (node (node (lf 1122313) (lf 117656804737110) (lf 8781623065464292442182) (lf 1122313)) (node (lf 417811) (lf 1080981565829988392) (lf 417811) (lf 417811)) (node (lf 9076798002144061571270) (lf 8486529217773582450784) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195149) (lf 1130525565817438282) (lf 3195149) (lf 3195149))) (node (node (lf 1187977) (lf 1008906378532012056) (lf 1187977) (lf 1187977)) (node (lf 55531042021381) (lf 12214550582) (lf 55531042021381) (lf 55531042021381)) (node (lf 1585320401457315920) (lf 1130512367516958732) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162439) (lf 7674755336560062316552) (lf 3162439) (lf 3162439))) (node (node (lf 10470252682) (lf 112160655638568) (lf 10470252682) (lf 10470252682)) (node (lf 113263389532298) (lf 14362034262) (lf 113263389532298) (lf 113263389532298)) (node (lf 16712081639) (lf 1130512368456482842) (lf 16712081639) (lf 16712081639)) (node (lf 3375481) (lf 7231871355800711905300) (lf 3375481) (lf 3375481))) (node (node (lf 88859811084653856798556166) (lf 131951865233498) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15101206733) (lf 9150548943038434689100) (lf 15101206733) (lf 15101206733)) (node (lf 2056403) (lf 16443179056) (lf 2056403) (lf 2056403)) (node (lf 123151745089543) (lf 891802890870849572) (lf 123151745089543) (lf 123151745089543))))) (node (node (node (node (lf 1138821) (lf 963870384875814966) (lf 891803990382477350) (lf 1138821)) (node (lf 1342130966160039946) (lf 918834384642424872) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 14295916691) (lf 1008922871206723668) (lf 14295916691) (lf 14295916691)) (node (lf 16712130791) (lf 138001998348358) (lf 16712130791) (lf 16712130791))) (node (node (lf 9887797105876965343236) (lf 1035953265466703883) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015642742935) (lf 963870387358842934) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709622509781) (lf 1103466580228128776) (lf 123709622509781) (lf 123709622509781)) (node (lf 3408153) (lf 5682263782215928414216) (lf 3408153) (lf 3408153))) (node (node (lf 1677893651) (lf 12885770264) (lf 1677893651) (lf 1677893651)) (node (lf 1630279) (lf 7896161326730020814902) (lf 1630279) (lf 1630279)) (node (lf 6913024035) (lf 1130507970007253012) (lf 6913024035) (lf 6913024035)) (node (lf 3359063) (lf 8781316788803793485836) (lf 3359063) (lf 3359063))) (node (node (lf 15100780689) (lf 954863187030343734) (lf 15100780689) (lf 15100780689)) (node (lf 121510062301325) (lf 131956697071716) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584211051) (lf 1130517866685792292) (lf 7584211051) (lf 7584211051)) (node (lf 9060024344) (lf 7010456384819777716246) (lf 9060024344) (lf 9060024344)))) (node (node (node (lf 1409359877) (lf 1106026) (lf 7969930279830390702118) (lf 1409359877)) (node (lf 1433647) (lf 116561118134312) (lf 1433647) (lf 1433647)) (node (lf 9003002018649834406084) (lf 1026938369496268886) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056413) (lf 1130517868430622782) (lf 2056413) (lf 2056413))) (node (node (lf 253963) (lf 123155772080152) (lf 253963) (lf 253963)) (node (lf 1432179319744348190) (lf 123158188621920) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 12765570287405265141786) (lf 1103490769484300296) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3522857) (lf 6051225685288554807304) (lf 3522857) (lf 3522857))) (node (node (lf 47830433718291) (lf 1080980466318344216) (lf 47830433718291) (lf 47830433718291)) (node (lf 14564335815) (lf 1026920777712959542) (lf 14564335815) (lf 14564335815)) (node (lf 15906676901) (lf 1130494776001740822) (lf 15906676901) (lf 15906676901)) (node (lf 3514795) (lf 999876089398820876) (lf 3514795) (lf 3514795))) (node (node (lf 12013854883) (lf 1278058) (lf 12013854883) (lf 12013854883)) (node (lf 6375989323) (lf 1026938375670366294) (lf 6375989323) (lf 6375989323)) (node (lf 1080995317645164718) (lf 1130512369261789222) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 131950455947288) (lf 972859988790083606) (lf 131950455947288) (lf 131950455947288)))) (node (node (node (lf 13221666949) (lf 116557292978260) (lf 936859785516154954) (lf 13221666949)) (node (lf 16040583343) (lf 1117004865827602472) (lf 16040583343) (lf 16040583343)) (node (lf 122610110881991) (lf 9150666042126304673878) (lf 122610110881991) (lf 122610110881991)) (node (lf 3350935) (lf 1130514570432561222) (lf 3350935) (lf 3350935))) (node (node (lf 1695919) (lf 116559775957016) (lf 1695919) (lf 1695919)) (node (lf 14161584323) (lf 131952938975322) (lf 14161584323) (lf 14161584323)) (node (lf 6376087631) (lf 1130488178260787212) (lf 6376087631) (lf 6376087631)) (node (lf 3359031) (lf 891787497708060680) (lf 3359031) (lf 3359031))) (node (node (lf 48929945346069) (lf 1117015860944044056) (lf 48929945346069) (lf 48929945346069)) (node (lf 972891882010476680) (lf 117661435084876) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 16040911047) (lf 1130522263792844822) (lf 16040911047) (lf 16040911047)) (node (lf 3244399) (lf 6125057704176870785044) (lf 3244399) (lf 3244399))) (node (node (lf 125355399856260) (lf 116558702395476) (lf 125355399856260) (lf 125355399856260)) (node (lf 1712209) (lf 131954281152618) (lf 1712209) (lf 1712209)) (node (lf 679987) (lf 1130511270018580522) (lf 679987) (lf 679987)) (node (lf 1138728) (lf 7969732114849716273178) (lf 1138728) (lf 1138728)))) (node (node (node (lf 9739988966106397196292) (lf 1080981565829988363) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 417813) (lf 7114276904) (lf 417813) (lf 417813)) (node (lf 9076798002144061472918) (lf 1035951066711900256) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326221) (lf 1130522267685158992) (lf 3326221) (lf 3326221))) (node (node (lf 1543675923) (lf 1080963973643681816) (lf 1543675923) (lf 1543675923)) (node (lf 13758931139) (lf 918839889314283574) (lf 13758931139) (lf 13758931139)) (node (lf 123710025212121) (lf 1130525561656688652) (lf 123710025212121) (lf 123710025212121)) (node (lf 3293511) (lf 8781623031379431981064) (lf 3293511) (lf 3293511))) (node (node (lf 10537361549) (lf 123155772080168) (lf 10537361549) (lf 10537361549)) (node (lf 44535388921925) (lf 14362165334) (lf 44535388921925) (lf 44535388921925)) (node (lf 2040037) (lf 1130525562596212762) (lf 2040037) (lf 2040037)) (node (lf 3473785) (lf 7969741118750436147220) (lf 3473785) (lf 3473785))) (node (node (lf 127005875298467) (lf 126454307045478) (lf 127005875298467) (lf 127005875298467)) (node (lf 123709085556881) (lf 1117004865827717196) (lf 123709085556881) (lf 123709085556881)) (node (lf 1728691) (lf 134703328297008) (lf 1728691) (lf 1728691)) (node (lf 126450682626059) (lf 891813892295540772) (lf 126450682626059) (lf 126450682626059)))))) (node (node (node (node (node (lf 286725) (lf 1409163) (lf 1071957877390688292) (lf 286725)) (node (lf 1035927981531652230) (lf 12886310952) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8855446076609906966672) (lf 1026932872340865100) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2023543) (lf 134704133701680) (lf 2023543) (lf 2023543))) (node (node (lf 1138699) (lf 131950724382810) (lf 1138699) (lf 1138699)) (node (lf 11437512784544503578662) (lf 1035953265466703912) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48934106603545) (lf 1080989262411546724) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293455) (lf 1103503968992739416) (lf 3293455) (lf 3293455))) (node (node (lf 10134659219) (lf 737304) (lf 10134659219) (lf 10134659219)) (node (lf 14295867589) (lf 1026926280371372086) (lf 14295867589) (lf 14295867589)) (node (lf 15101305049) (lf 1130488178797658132) (lf 15101305049) (lf 15101305049)) (node (lf 3490125) (lf 6124985642184786214924) (lf 3490125) (lf 3490125))) (node (node (lf 14832345237) (lf 100067102130230) (lf 14832345237) (lf 14832345237)) (node (lf 1495239061920055308) (lf 15435874394) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1630363545429098570) (lf 134701180649508) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3416479) (lf 999880487445331988) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335431) (lf 1116992772206690358) (lf 909828290939273254) (lf 1335431)) (node (lf 94569476931722) (lf 13690830888) (lf 94569476931722) (lf 94569476931722)) (node (lf 48933972369429) (lf 1008922871877861460) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577650871) (lf 134704671424600) (lf 16577650871) (lf 16577650871))) (node (node (lf 112711552868493) (lf 1117019159478976523) (lf 112711552868493) (lf 112711552868493)) (node (lf 9076653869361651826838) (lf 14228488276) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711885015) (lf 1130494775062216712) (lf 16711885015) (lf 16711885015)) (node (lf 3277083) (lf 7674512142180183867400) (lf 3277083) (lf 3277083))) (node (node (lf 10182981044251920580612) (lf 1026932871938015256) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12027736550504384708614) (lf 963870381855916086) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15369789603) (lf 1103496267847827476) (lf 15369789603) (lf 15369789603)) (node (lf 3391835) (lf 7969669056758351577100) (lf 3391835) (lf 3391835))) (node (node (lf 15033958556) (lf 1035927980323160118) (lf 15033958556) (lf 15033958556)) (node (lf 8117504253868195217548) (lf 16107044970) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584210991) (lf 1130534359360454692) (lf 7584210991) (lf 7584210991)) (node (lf 1138712) (lf 828752501456273430) (lf 1138712) (lf 1138712)))) (node (node (node (lf 4630618117) (lf 12886007898) (lf 999906875724562480) (lf 4630618117)) (node (lf 3154468903) (lf 126456722931752) (lf 3154468903) (lf 3154468903)) (node (lf 1761367) (lf 8486511197877514797142) (lf 1761367) (lf 1761367)) (node (lf 7449862207) (lf 1103490773510832196) (lf 7449862207) (lf 7449862207))) (node (node (lf 647199) (lf 136349911810072) (lf 647199) (lf 647199)) (node (lf 105565935550638) (lf 1026932876770050124) (lf 105565935550638) (lf 105565935550638)) (node (lf 14832803997) (lf 1130517864806744072) (lf 14832803997) (lf 14832803997)) (node (lf 3309867) (lf 7453223270889304653832) (lf 3309867) (lf 3309867))) (node (node (lf 84022336846697872777953286) (lf 117654858416152) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1630345) (lf 13691781196) (lf 1630345) (lf 1630345)) (node (lf 56631493189671) (lf 138001058545686) (lf 56631493189671) (lf 56631493189671)) (node (lf 3506533) (lf 7969930265536739541004) (lf 3506533) (lf 3506533))) (node (node (lf 1351717) (lf 123158188490848) (lf 1351717) (lf 1351717)) (node (lf 14027448523) (lf 125357211287642) (lf 14027448523) (lf 14027448523)) (node (lf 202317723713584) (lf 1103500667102363686) (lf 202317723713584) (lf 202317723713584)) (node (lf 1278087) (lf 7305766419586253045782) (lf 1278087) (lf 1278087)))) (node (node (node (lf 188423) (lf 1117009264881107028) (lf 7969885257028256448574) (lf 188423)) (node (lf 11216124826914795094032) (lf 1035944469373550632) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804250415255) (lf 1117015860944044122) (lf 135804250415255) (lf 135804250415255)) (node (lf 3178761) (lf 1130525565549002822) (lf 3178761) (lf 3178761))) (node (node (lf 5435957261) (lf 136350985551896) (lf 5435957261) (lf 5435957261)) (node (lf 14161633475) (lf 1080989266438127716) (lf 14161633475) (lf 14161633475)) (node (lf 123160269340878) (lf 134699570036748) (lf 123160269340878) (lf 123160269340878)) (node (lf 3309887) (lf 1071957875511640072) (lf 3309887) (lf 3309887))) (node (node (lf 1269787) (lf 1080990361923141656) (lf 1269787) (lf 1269787)) (node (lf 58829979639883) (lf 117661971955796) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407143526599) (lf 1130493676758532122) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457393) (lf 7453223277486374420500) (lf 3457393) (lf 3457393))) (node (node (lf 56627600613411) (lf 1026938373254447190) (lf 56627600613411) (lf 56627600613411)) (node (lf 12396644407632502292496) (lf 954875278302806092) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007251) (lf 1130517867088445482) (lf 2007251) (lf 2007251)) (node (lf 112159246352424) (lf 7969741127546529169444) (lf 112159246352424) (lf 112159246352424))))) (node (node (node (node (lf 286731) (lf 125355869397092) (lf 8191264186018032074788) (lf 286731)) (node (lf 26940786663433) (lf 123156845821992) (lf 26940786663433) (lf 26940786663433)) (node (lf 5704933443) (lf 1080976068272013388) (lf 5704933443) (lf 5704933443)) (node (lf 8121147447) (lf 134705073340464) (lf 8121147447) (lf 8121147447))) (node (node (lf 614411) (lf 1035951068658057312) (lf 614411) (lf 614411)) (node (lf 101717107957911) (lf 126450951569448) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769429) (lf 1117024657037197418) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227925) (lf 1130534363252768862) (lf 3227925) (lf 3227925))) (node (node (lf 10403111059) (lf 868376) (lf 10403111059) (lf 10403111059)) (node (lf 14295801989) (lf 7896125297933001785398) (lf 14295801989) (lf 14295801989)) (node (lf 1859683) (lf 1130494775867523092) (lf 1859683) (lf 1859683)) (node (lf 3342673) (lf 7010429357724455305228) (lf 3342673) (lf 3342673))) (node (node (lf 2080595991) (lf 116559776546900) (lf 2080595991) (lf 2080595991)) (node (lf 114912724082829) (lf 125359358771296) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175177933) (lf 1103486373316771876) (lf 16175177933) (lf 16175177933)) (node (lf 3441023) (lf 999900282278887444) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1597579) (lf 14227767307) (lf 1071957877524906022) (lf 1597579)) (node (lf 130303739125901) (lf 15033172008) (lf 130303739125901) (lf 130303739125901)) (node (lf 1531272257522515988) (lf 1026937270387376212) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 25233924214) (lf 138004682702958) (lf 25233924214) (lf 25233924214))) (node (node (lf 112711552966797) (lf 11544002584) (lf 112711552966797) (lf 112711552966797)) (node (lf 136352328261814) (lf 15302230116) (lf 136352328261814) (lf 136352328261814)) (node (lf 16711950553) (lf 137997836484616) (lf 16711950553) (lf 16711950553)) (node (lf 3211559) (lf 6051207670890045292552) (lf 3211559) (lf 3211559))) (node (node (lf 954848892909928580) (lf 1117004865827602456) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 15503843527) (lf 9150548930943806783542) (lf 15503843527) (lf 15503843527)) (node (lf 1876069) (lf 1130525562193559572) (lf 1876069) (lf 1876069)) (node (lf 3277151) (lf 7969732107153134878732) (lf 3277151) (lf 3277151))) (node (node (lf 2885984291) (lf 13691486284) (lf 2885984291) (lf 2885984291)) (node (lf 8707854109071898083468) (lf 112163071803468) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449960527) (lf 137999849750566) (lf 7449960527) (lf 7449960527)) (node (lf 117656804573208) (lf 828753600967917590) (lf 117656804573208) (lf 117656804573208)))) (node (node (node (lf 10000343173) (lf 126456722931723) (lf 999913472794427440) (lf 10000343173)) (node (lf 7449468967) (lf 963882476215304232) (lf 7449468967) (lf 7449468967)) (node (lf 65426915254343) (lf 8486529212276024311894) (lf 65426915254343) (lf 65426915254343)) (node (lf 3162371) (lf 1103496271069052996) (lf 3162371) (lf 3162371))) (node (node (lf 1187975) (lf 116553870016536) (lf 1187975) (lf 1187975)) (node (lf 1597507) (lf 1035944474071318612) (lf 1597507) (lf 1597507)) (node (lf 6510338139) (lf 1130525561388253192) (lf 6510338139) (lf 6510338139)) (node (lf 3309873) (lf 828753600028393480) (lf 3309873) (lf 3309873))) (node (node (lf 84023517546408279781031942) (lf 125351037190168) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1777861) (lf 15033958496) (lf 1777861) (lf 1777861)) (node (lf 13208400242012121219110) (lf 1103490770423824406) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3424615) (lf 675621311187435540) (lf 3424615) (lf 3424615))) (node (node (lf 6778298373) (lf 1035940074951065676) (lf 6778298373) (lf 6778298373)) (node (lf 13893198023) (lf 1026943873228505184) (lf 13893198023) (lf 13893198023)) (node (lf 16175177937) (lf 1103512761730449446) (lf 16175177937) (lf 16175177937)) (node (lf 117658214260822) (lf 7674728322658879438870) (lf 117658214260822) (lf 117658214260822)))) (node (node (node (lf 1237127) (lf 1026938371845161046) (lf 8191327254005001420868) (lf 1237127)) (node (lf 1466419) (lf 117653784674344) (lf 1466419) (lf 1466419)) (node (lf 135804653068487) (lf 126450951569498) (lf 135804653068487) (lf 135804653068487)) (node (lf 3293449) (lf 1130517869235929162) (lf 3293449) (lf 3293449))) (node (node (lf 9731940489) (lf 954863182198259736) (lf 9731940489) (lf 9731940489)) (node (lf 55531042021443) (lf 131952938975338) (lf 55531042021443) (lf 55531042021443)) (node (lf 14967029966) (lf 1103486371706159116) (lf 14967029966) (lf 14967029966)) (node (lf 3195205) (lf 8191237149027105013768) (lf 3195205) (lf 3195205))) (node (node (lf 1270064574955216906) (lf 100066027552808) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 99740291233317385788735498) (lf 14227947604) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 135805189808295) (lf 138001058578458) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391859) (lf 8781388850795878055956) (lf 3391859) (lf 3391859))) (node (node (lf 56628540137507) (lf 123155772080218) (lf 56628540137507) (lf 56628540137507)) (node (lf 14027448525) (lf 8265105227498765598796) (lf 14027448525) (lf 14027448525)) (node (lf 2023635) (lf 1130525563669954602) (lf 2023635) (lf 2023635)) (node (lf 117653515862023) (lf 7969759141945038684196) (lf 117653515862023) (lf 117653515862023))))) (node (node (node (node (lf 548899) (lf 12214951990) (lf 8781623046772594769956) (lf 548899)) (node (lf 1400875) (lf 131952938975272) (lf 1400875) (lf 1400875)) (node (lf 5839151123) (lf 8486466160781729382484) (lf 5839151123) (lf 5839151123)) (node (lf 7986798679) (lf 138001461477438) (lf 7986798679) (lf 7986798679))) (node (node (lf 1663115) (lf 1080987064931844192) (lf 1663115) (lf 1663115)) (node (lf 135802102669479) (lf 12215222326) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691792317210438565912) (lf 1130484879457419272) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3277079) (lf 7453115184498247565320) (lf 3277079) (lf 3277079))) (node (node (lf 14161240211) (lf 12885639192) (lf 14161240211) (lf 14161240211)) (node (lf 125907840311429) (lf 918834386655871030) (lf 125907840311429) (lf 125907840311429)) (node (lf 6778806307) (lf 137998641790996) (lf 6778806307) (lf 6778806307)) (node (lf 3473749) (lf 7674512144379207122956) (lf 3473749) (lf 3473749))) (node (node (lf 6375596055) (lf 131952939335792) (lf 6375596055) (lf 6375596055)) (node (lf 130305886871693) (lf 136354475212896) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906480301) (lf 1103492970386636836) (lf 15906480301) (lf 15906480301)) (node (lf 1138695) (lf 7674755343157132083220) (lf 1138695) (lf 1138695)))) (node (node (node (lf 7158066364012550996100) (lf 15301640199) (lf 7969885243834116915238) (lf 7158066364012550996100)) (node (lf 129753983303820) (lf 16107044904) (lf 129753983303820) (lf 129753983303820)) (node (lf 117112149942421) (lf 8855473099850629562452) (lf 117112149942421) (lf 117112149942421)) (node (lf 16711884985) (lf 1130512370872401982) (lf 16711884985) (lf 16711884985))) (node (node (lf 7527046286980976582794) (lf 116558702215192) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16644571321) (lf 16644407416) (lf 16644571321) (lf 16644571321)) (node (lf 1558297154224275530) (lf 1130507969201946632) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326247) (lf 7305586267904576503816) (lf 3326247) (lf 3326247))) (node (node (lf 116558702747780) (lf 1026937269984591896) (lf 116558702747780) (lf 116558702747780)) (node (lf 14564253893) (lf 1008906379203444790) (lf 14564253893) (lf 14564253893)) (node (lf 195719848296484) (lf 1103472078725873686) (lf 195719848296484) (lf 195719848296484)) (node (lf 3440993) (lf 8191102043237306908684) (lf 3440993) (lf 3440993))) (node (node (lf 12013838499) (lf 15033663584) (lf 12013838499) (lf 12013838499)) (node (lf 6376005711) (lf 116561118314580) (lf 6376005711) (lf 6376005711)) (node (lf 131957436235950) (lf 1130507971215212582) (lf 131957436235950) (lf 131957436235950)) (node (lf 126452897726488) (lf 7969759134248457289750) (lf 126452897726488) (lf 126452897726488)))) (node (node (node (lf 11074117765) (lf 112157300195339) (lf 936856486981271620) (lf 11074117765)) (node (lf 16040452267) (lf 1035940071326973992) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215151126) (lf 1035945569153761366) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227907) (lf 1130525565414785092) (lf 3227907) (lf 3227907))) (node (node (lf 1695883) (lf 100067101294616) (lf 1695883) (lf 1695883)) (node (lf 6644359235) (lf 1035945573582946390) (lf 6644359235) (lf 6644359235)) (node (lf 6510338127) (lf 1130484879725854732) (lf 6510338127) (lf 6510338127)) (node (lf 3473717) (lf 8781397851398063046664) (lf 3473717) (lf 3473717))) (node (node (lf 963870385950048390) (lf 1035951066443415576) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 14564335753) (lf 16107700336) (lf 14564335753) (lf 14564335753)) (node (lf 15504007367) (lf 1103496267982045206) (lf 15504007367) (lf 15504007367)) (node (lf 3441003) (lf 6051225691885624573972) (lf 3441003) (lf 3441003))) (node (node (lf 94569074278532) (lf 1008922875233304660) (lf 94569074278532) (lf 94569074278532)) (node (lf 16040714439) (lf 125357211336804) (lf 16040714439) (lf 16040714439)) (node (lf 974899) (lf 138001058709546) (lf 974899) (lf 974899)) (node (lf 100064618266664) (lf 8781623039076013375510) (lf 100064618266664) (lf 100064618266664)))) (node (node (node (lf 22541666164741) (lf 117654858416139) (lf 8781650087062056714310) (lf 22541666164741)) (node (lf 12282388643) (lf 1117010363385823272) (lf 12282388643) (lf 12282388643)) (node (lf 8191327264458147414166) (lf 1026943867457142880) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3244301) (lf 1103512764146368586) (lf 3244301) (lf 3244301))) (node (node (lf 14026940553) (lf 1026920777309929496) (lf 14026940553) (lf 14026940553)) (node (lf 11953868503918561476612) (lf 123157516910646) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 193520556818520) (lf 1130514566540247052) (lf 193520556818520) (lf 193520556818520)) (node (lf 3211591) (lf 7969930263337716285448) (lf 3211591) (lf 3211591))) (node (node (lf 85772310036618) (lf 116558702215208) (lf 85772310036618) (lf 85772310036618)) (node (lf 112163810721930) (lf 123159664394326) (lf 112163810721930) (lf 112163810721930)) (node (lf 1974503) (lf 1130514567479771162) (lf 1974503) (lf 1974503)) (node (lf 3408249) (lf 7305658332095684329492) (lf 3408249) (lf 3408249))) (node (node (lf 88859811120682653817520134) (lf 1035951070067343456) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16174948557) (lf 1026932871938129996) (lf 16174948557) (lf 16174948557)) (node (lf 2056371) (lf 16845832240) (lf 2056371) (lf 2056371)) (node (lf 123154362794024) (lf 936838887815643172) (lf 123154362794024) (lf 123154362794024))))) (node (node (node (node (lf 1204357) (lf 100064618561590) (lf 972868784883105830) (lf 1204357)) (node (lf 10994736874783047434250) (lf 954863182198259752) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14430134467) (lf 1035944469373599828) (lf 14430134467) (lf 14430134467)) (node (lf 16712130775) (lf 134703731900490) (lf 16712130775) (lf 16712130775))) (node (node (lf 9887797105876965343236) (lf 1117018060974129252) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7010591510958326464662) (lf 1026920782142144566) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564384981) (lf 1130488177992351752) (lf 14564384981) (lf 14564384981)) (node (lf 3490073) (lf 6051198663690790535176) (lf 3490073) (lf 3490073))) (node (node (lf 5704425491) (lf 131954281152536) (lf 5704425491) (lf 5704425491)) (node (lf 56630687883331) (lf 8412670160794827784246) (lf 56630687883331) (lf 56630687883331)) (node (lf 7181459523) (lf 1103489670777962516) (lf 7181459523) (lf 7181459523)) (node (lf 3178841) (lf 6051207673089068548108) (lf 3178841) (lf 3178841))) (node (node (lf 15101075613) (lf 963870386285101110) (lf 15101075613) (lf 15101075613)) (node (lf 130306155323533) (lf 136354743648356) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584211047) (lf 1103500666968145956) (lf 7584211047) (lf 7584211047)) (node (lf 100064618266648) (lf 7969687076654419230742) (lf 100064618266648) (lf 100064618266648)))) (node (node (node (lf 2483101701) (lf 868363) (lf 8191291208715307974694) (lf 2483101701)) (node (lf 3288719403) (lf 117660629778472) (lf 3288719403) (lf 3288719403)) (node (lf 9003002018649834406036) (lf 1035945568885227606) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007277) (lf 1103500668712976446) (lf 2007277) (lf 2007277))) (node (node (lf 385035) (lf 125354795368472) (lf 385035) (lf 385035)) (node (lf 106115691372719) (lf 125357211877476) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101305045) (lf 1130512367248523272) (lf 15101305045) (lf 15101305045)) (node (lf 3162411) (lf 6125057697579801018376) (lf 3162411) (lf 3162411))) (node (node (lf 30238650343447) (lf 1117009263874179096) (lf 30238650343447) (lf 30238650343447)) (node (lf 1712327) (lf 8855464076158700388406) (lf 1712327) (lf 1712327)) (node (lf 15369543845) (lf 1130496975025029142) (lf 15369543845) (lf 15369543845)) (node (lf 3375461) (lf 882806691430170636) (lf 3375461) (lf 3375461))) (node (node (lf 15235080355) (lf 16107405424) (lf 15235080355) (lf 15235080355)) (node (lf 7449731147) (lf 1035945574925123670) (lf 7449731147) (lf 7449731147)) (node (lf 131407076245678) (lf 1103492970520854566) (lf 131407076245678) (lf 131407076245678)) (node (lf 136348502523928) (lf 999881586956959766) (lf 136348502523928) (lf 136348502523928)))) (node (node (node (lf 13221798021) (lf 1035944471588290644) (lf 972891881070067792) (lf 13221798021)) (node (lf 1071961176664260774) (lf 963886874261880872) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804653084887) (lf 1026943867054456922) (lf 135804653084887) (lf 135804653084887)) (node (lf 3482023) (lf 1103496271203270726) (lf 3482023) (lf 3482023))) (node (node (lf 927837190414745734) (lf 123156845821976) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 15235326147) (lf 1026943871886327904) (lf 15235326147) (lf 15235326147)) (node (lf 6376087583) (lf 1103472078054785036) (lf 6376087583) (lf 6376087583)) (node (lf 3408183) (lf 972852292208689160) (lf 3408183) (lf 3408183))) (node (node (lf 48929945346057) (lf 1035953265466703896) (lf 48929945346057) (lf 48929945346057)) (node (lf 1663051) (lf 125358016593996) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 1103503964563554326) (lf 16040911015) (lf 16040911015)) (node (lf 3285391) (lf 738671705970737172) (lf 3285391) (lf 3285391))) (node (node (lf 1026915284114751620) (lf 1080980469271363668) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 62127843434573) (lf 7896161338824648720460) (lf 62127843434573) (lf 62127843434573)) (node (lf 1666396739890462770) (lf 1103490771766001706) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 12885229575) (lf 828753601236353050) (lf 12885229575) (lf 12885229575)))) (node (node (node (lf 9740061023700435124228) (lf 1117010364392734806) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 303125) (lf 131948912263208) (lf 303125) (lf 303125)) (node (lf 9076798001593970114710) (lf 8855473106447699329120) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162383) (lf 1103503968455868496) (lf 3162383) (lf 3162383))) (node (node (lf 1812111379) (lf 1572888) (lf 1812111379) (lf 1812111379)) (node (lf 14295802051) (lf 954868686333313078) (lf 14295802051) (lf 14295802051)) (node (lf 123710025212113) (lf 1103512759985618956) (lf 123710025212113) (lf 123710025212113)) (node (lf 3342663) (lf 8781650052977196253192) (lf 3342663) (lf 3342663))) (node (node (lf 14832345243) (lf 125354795368488) (lf 14832345243) (lf 14832345243)) (node (lf 44535388921869) (lf 131955757547606) (lf 44535388921869) (lf 44535388921869)) (node (lf 2040049) (lf 1130534358689366042) (lf 2040049) (lf 2040049)) (node (lf 3506553) (lf 8191102047635353419796) (lf 3506553) (lf 3506553))) (node (node (lf 127005875364007) (lf 1080990364876013670) (lf 127005875364007) (lf 127005875364007)) (node (lf 132505178579089) (lf 8486511192379956658252) (lf 132505178579089) (lf 132505178579089)) (node (lf 9224480056518695862450) (lf 134703462531120) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 9329000488) (lf 909828290805055524) (lf 9329000488) (lf 9329000488)))))) (node (node (node (node (node (lf 548869) (lf 12886310919) (lf 7969849213937586257956) (lf 548869)) (node (lf 8486322024707295297670) (lf 116559775957032) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1728595) (lf 8855464088253328293964) (lf 1728595) (lf 1728595)) (node (lf 991351) (lf 138002668585008) (lf 991351) (lf 991351))) (node (node (lf 106507) (lf 136348502523994) (lf 106507) (lf 106507)) (node (lf 11437512784544503578646) (lf 125351439925288) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769431) (lf 9150666049822886068324) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326223) (lf 1130525566756962392) (lf 3326223) (lf 3326223))) (node (node (lf 10403094675) (lf 15033171992) (lf 10403094675) (lf 10403094675)) (node (lf 15369609413) (lf 1035933479626129462) (lf 15369609413) (lf 15369609413)) (node (lf 15101305041) (lf 1103472078591655956) (lf 15101305041) (lf 15101305041)) (node (lf 3178833) (lf 6272559594774731063308) (lf 3178833) (lf 3178833))) (node (node (lf 14832345229) (lf 1409180) (lf 14832345229) (lf 14832345229)) (node (lf 114912724082885) (lf 868442) (lf 114912724082885) (lf 114912724082885)) (node (lf 1630363545429098538) (lf 137999715532836) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3359103) (lf 891813891221798932) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1597575) (lf 1572875) (lf 936849888703545382) (lf 1597575)) (node (lf 95668988559498) (lf 14227767336) (lf 95668988559498) (lf 95668988559498)) (node (lf 46734814781461) (lf 8855446078252865290324) (lf 46734814781461) (lf 46734814781461)) (node (lf 1117028512710705334) (lf 134705074077790) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 95118293049477) (lf 131948912394251) (lf 95118293049477) (lf 95118293049477)) (node (lf 9076653868811560468630) (lf 14362706006) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272277) (lf 1103475376321282056) (lf 15101272277) (lf 15101272277)) (node (lf 3293467) (lf 7969660047360073564168) (lf 3293467) (lf 3293467))) (node (node (lf 117108525670547) (lf 1035940071326973976) (lf 117108525670547) (lf 117108525670547)) (node (lf 12027736550504854511622) (lf 8412679167994082541622) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15504007363) (lf 1130517865612050452) (lf 15504007363) (lf 15504007363)) (node (lf 3440987) (lf 8191029985643268849676) (lf 3440987) (lf 3440987))) (node (node (lf 15033958544) (lf 100066027978806) (lf 15033958544) (lf 15033958544)) (node (lf 8707800064226900869260) (lf 16643981418) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449960551) (lf 1103475378334548006) (lf 7449960551) (lf 7449960551)) (node (lf 12885098503) (lf 7969732112650693017622) (lf 12885098503) (lf 12885098503)))) (node (node (node (lf 4630683653) (lf 125357211287559) (lf 999907975236206640) (lf 4630683653)) (node (lf 4228243499) (lf 12885770280) (lf 4228243499) (lf 4228243499)) (node (lf 48934106587207) (lf 1008923971389489238) (lf 48934106587207) (lf 48934106587207)) (node (lf 210014640652382) (lf 1130512371275055172) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 647215) (lf 11543052312) (lf 647215) (lf 647215)) (node (lf 12819284142) (lf 1117004869317623884) (lf 12819284142) (lf 12819284142)) (node (lf 14832738461) (lf 1103500665089097736) (lf 14832738461) (lf 14832738461)) (node (lf 3178801) (lf 7674584199774221926408) (lf 3178801) (lf 3178801))) (node (node (lf 84023517438318590189256710) (lf 1080981565829988376) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 14564335813) (lf 14228652116) (lf 14564335813) (lf 14564335813)) (node (lf 61029808136231) (lf 1103486372377247766) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539301) (lf 8191327223218675843084) (lf 3539301) (lf 3539301))) (node (node (lf 55528088969251) (lf 125357211746404) (lf 55528088969251) (lf 55528088969251)) (node (lf 14027448519) (lf 126456722931802) (lf 14027448519) (lf 14027448519)) (node (lf 202317723467824) (lf 1130522264866586662) (lf 202317723467824) (lf 202317723467824)) (node (lf 1278091) (lf 7969849206241004863510) (lf 1278091) (lf 1278091)))) (node (node (node (lf 319495) (lf 1117009263874179083) (lf 8191246185913173721150) (lf 319495)) (node (lf 1369155862660497424) (lf 116555346772008) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 122609976631495) (lf 1035953265466703962) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211529) (lf 1103512763877933126) (lf 3211529) (lf 3211529))) (node (node (lf 3288473609) (lf 12214255640) (lf 3288473609) (lf 3288473609)) (node (lf 15235375299) (lf 1117018063457157220) (lf 15235375299) (lf 15235375299)) (node (lf 15034212566) (lf 137998104920076) (lf 15034212566) (lf 15034212566)) (node (lf 3350935) (lf 7969849198544423469064) (lf 3350935) (lf 3350935))) (node (node (lf 50029859659795) (lf 131948912394264) (lf 50029859659795) (lf 50029859659795)) (node (lf 58829979607107) (lf 14227816532) (lf 58829979607107) (lf 58829979607107)) (node (lf 127008828350631) (lf 1130494776270176282) (lf 127008828350631) (lf 127008828350631)) (node (lf 3482023) (lf 7674584206371291693076) (lf 3482023) (lf 3482023))) (node (node (lf 30239724216359) (lf 1035945572509204566) (lf 30239724216359) (lf 30239724216359)) (node (lf 12396716465226540220432) (lf 8855392030659290234956) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2007219) (lf 1103500667370799146) (lf 2007219) (lf 2007219)) (node (lf 112155286634507) (lf 8191102056431446442020) (lf 112155286634507) (lf 112155286634507))))) (node (node (node (node (lf 548875) (lf 11543592971) (lf 7969930278730879074340) (lf 548875)) (node (lf 26940786647049) (lf 125355869110312) (lf 26940786647049) (lf 26940786647049)) (node (lf 5704933395) (lf 963886874530332756) (lf 5704933395) (lf 5704933395)) (node (lf 974951) (lf 138003608223792) (lf 974951) (lf 974951))) (node (node (lf 1155211) (lf 1035951066443415563) (lf 1155211) (lf 1155211)) (node (lf 105015777091751) (lf 1080990361923141672) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287332377) (lf 1103458883646619656) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162391) (lf 5460866824533992112136) (lf 3162391) (lf 3162391))) (node (node (lf 12013723795) (lf 16107044888) (lf 12013723795) (lf 12013723795)) (node (lf 15369543813) (lf 918834385582129206) (lf 15369543813) (lf 15369543813)) (node (lf 6913040483) (lf 1103475377126588436) (lf 6913040483) (lf 6913040483)) (node (lf 3375445) (lf 7231790286609372577804) (lf 3375445) (lf 3375445))) (node (node (lf 4228112411) (lf 125355869569124) (lf 4228112411) (lf 4228112411)) (node (lf 121509793849541) (lf 126458870415456) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175177901) (lf 1130507971080994852) (lf 16175177901) (lf 16175177901)) (node (lf 3473791) (lf 7453367392674450538516) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1335443) (lf 14362402902) (lf 7674728331454972461094) (lf 1335443)) (node (lf 130303739076749) (lf 15301640232) (lf 130303739076749) (lf 130303739076749)) (node (lf 1531270608053633044) (lf 8855464092651374805076) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 206716307161176) (lf 1103489673596534846) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 6346382602072256233604) (lf 100066027552792) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 136352328261814) (lf 15436447846) (lf 136352328261814) (lf 136352328261814)) (node (lf 1117015867454570708) (lf 134702523547656) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3227943) (lf 6124994647185017716744) (lf 3227943) (lf 3227943))) (node (node (lf 116558702747794) (lf 963886874261880856) (lf 116558702747794) (lf 116558702747794)) (node (lf 15503909063) (lf 1026920777310224438) (lf 15503909063) (lf 15503909063)) (node (lf 195719848542276) (lf 1103512760522489876) (lf 195719848542276) (lf 195719848542276)) (node (lf 3318163) (lf 8191093036038052151308) (lf 3318163) (lf 3318163))) (node (node (lf 2886000675) (lf 14228357204) (lf 2886000675) (lf 2886000675)) (node (lf 1695823) (lf 963886881375436884) (lf 1695823) (lf 1695823)) (node (lf 7449927759) (lf 134702523793446) (lf 7449927759) (lf 7449927759)) (node (lf 9060433944) (lf 7674593214670058078230) (lf 9060433944) (lf 9060433944)))) (node (node (node (lf 11074084997) (lf 12886007914) (lf 999917870841004080) (lf 11074084997)) (node (lf 7449600047) (lf 112156226453544) (lf 7449600047) (lf 7449600047)) (node (lf 48934106488855) (lf 1026938369899003990) (lf 48934106488855) (lf 48934106488855)) (node (lf 3187075) (lf 1130517868833275972) (lf 3187075) (lf 3187075))) (node (node (lf 1433745) (lf 125351036780568) (lf 1433745) (lf 1433745)) (node (lf 4765294659) (lf 1080980470345105492) (lf 4765294659) (lf 4765294659)) (node (lf 53332690001999) (lf 1103512759717183496) (lf 53332690001999) (lf 53332690001999)) (node (lf 3326257) (lf 7305658325498614562824) (lf 3326257) (lf 3326257))) (node (node (lf 118209782145171) (lf 126450683035672) (lf 118209782145171) (lf 118209782145171)) (node (lf 14564237449) (lf 15302393956) (lf 14564237449) (lf 14564237449)) (node (lf 13208400238163494748198) (lf 1130512368188047382) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3457383) (lf 828744804740546580) (lf 3457383) (lf 3457383))) (node (node (lf 10773348921001831055364) (lf 112160655884364) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14966972619) (lf 1035951072483262560) (lf 14966972619) (lf 14966972619)) (node (lf 132507124990160) (lf 1130534359494672422) (lf 132507124990160) (lf 132507124990160)) (node (lf 126454307012619) (lf 7674755344256643710998) (lf 126454307012619) (lf 126454307012619)))) (node (node (node (lf 1368199) (lf 1035945571099918422) (lf 7969930297422576746566) (lf 1368199)) (node (lf 450611) (lf 1008923970718318632) (lf 450611) (lf 450611)) (node (lf 122609976533143) (lf 1080990361923141722) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326217) (lf 1103500669518282826) (lf 3326217) (lf 3326217))) (node (node (lf 1187981) (lf 963870381587218456) (lf 1187981) (lf 1187981)) (node (lf 55531042086981) (lf 12886392886) (lf 55531042086981) (lf 55531042086981)) (node (lf 1843297) (lf 1130507969470382092) (lf 1843297) (lf 1843297)) (node (lf 3227973) (lf 7969885227341442498568) (lf 3227973) (lf 3227973))) (node (node (lf 10404368998033136959498) (lf 1277992) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 927853687049044106) (lf 131955623329876) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 9076870067985174806694) (lf 1130507970409906202) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424627) (lf 747678905225494548) (lf 3424627) (lf 3424627))) (node (node (lf 56628540203047) (lf 126454307012698) (lf 56628540203047) (lf 56628540203047)) (node (lf 15101206735) (lf 8412679180088710447180) (lf 15101206735) (lf 15101206735)) (node (lf 2023603) (lf 1103512761998884906) (lf 2023603) (lf 2023603)) (node (lf 117656804573224) (lf 101166076002340) (lf 117656804573224) (lf 117656804573224))))) (node (node (node (node (lf 77978150488493595035746308) (lf 105565331185718) (lf 828755801064947750) (lf 77978150488493595035746308)) (node (lf 1342097980609806346) (lf 136350985551912) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 14430150867) (lf 8855401042256591503444) (lf 14430150867) (lf 14430150867)) (node (lf 7986798647) (lf 134703329247300) (lf 7986798647) (lf 7986798647))) (node (node (lf 1155085) (lf 1117015861950873696) (lf 1155085) (lf 1155085)) (node (lf 105015642841255) (lf 918834391085056054) (lf 105015642841255) (lf 105015642841255)) (node (lf 12691900403601495457816) (lf 1103464381204840456) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3293463) (lf 7674476113383164837896) (lf 3293463) (lf 3293463))) (node (node (lf 7748434236364146507923) (lf 123158187999256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 125908377182341) (lf 8855355989767643299894) (lf 125908377182341) (lf 125908377182341)) (node (lf 7181492323) (lf 134702523645972) (lf 7181492323) (lf 7181492323)) (node (lf 3490133) (lf 7969660049559096819724) (lf 3490133) (lf 3490133))) (node (node (lf 6375858207) (lf 12215091254) (lf 6375858207) (lf 6375858207)) (node (lf 130306155323589) (lf 126459138850916) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 1130514568150859812) (lf 1957999) (lf 1957999)) (node (lf 136348502523915) (lf 7969930269934786052116) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 1089541) (lf 15301640203) (lf 8191246172719034187814) (lf 1089541)) (node (lf 1062944631225090188) (lf 16643981352) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510599237781) (lf 1080980466318524500) (lf 121510599237781) (lf 121510599237781)) (node (lf 1121531563521802424) (lf 1130514569895690302) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 253969) (lf 117658213859352) (lf 253969) (lf 253969)) (node (lf 1564735) (lf 116561118855252) (lf 1564735) (lf 1564735)) (node (lf 1558297154224209946) (lf 1103489669972656136) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3408169) (lf 7969669054559328321544) (lf 3408169) (lf 3408169))) (node (node (lf 1237015) (lf 1035944469373550616) (lf 1237015) (lf 1237015)) (node (lf 1630405) (lf 8855446061760190873654) (lf 1630405) (lf 1630405)) (node (lf 15369789605) (lf 1130493676490096662) (lf 15369789605) (lf 15369789605)) (node (lf 3473761) (lf 7453250294686092181516) (lf 3473761) (lf 3473761))) (node (node (lf 15235063971) (lf 15302099044) (lf 15235063971) (lf 15235063971)) (node (lf 7449747535) (lf 117660629811286) (lf 7449747535) (lf 7449747535)) (node (lf 1080995317645164718) (lf 1103489671985922086) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 126450682494987) (lf 101165136478230) (lf 126450682494987) (lf 126450682494987)))) (node (node (node (lf 13221601413) (lf 1080976068271767563) (lf 972886383511928902) (lf 13221601413)) (node (lf 12819226791) (lf 112157300195368) (lf 12819226791) (lf 12819226791)) (node (lf 119311441748167) (lf 8855473100950141190230) (lf 119311441748167) (lf 119311441748167)) (node (lf 3252619) (lf 1103512763743715396) (lf 3252619) (lf 3252619))) (node (node (lf 1433735) (lf 1409048) (lf 1433735) (lf 1433735)) (node (lf 13356277955) (lf 1080981569856733270) (lf 13356277955) (lf 13356277955)) (node (lf 6510338079) (lf 1103464381473275916) (lf 6510338079) (lf 6510338079)) (node (lf 3506485) (lf 7969759126551875895304) (lf 3506485) (lf 3506485))) (node (node (lf 117659959222406) (lf 123152416636952) (lf 117659959222406) (lf 117659959222406)) (node (lf 1712265) (lf 16644571256) (lf 1712265) (lf 1712265)) (node (lf 15504007335) (lf 1130517865746268182) (lf 15504007335) (lf 15504007335)) (node (lf 3457387) (lf 6125012668180596998164) (lf 3457387) (lf 3457387))) (node (node (lf 125355869642914) (lf 1026937273742819412) (lf 125355869642914) (lf 125355869642914)) (node (lf 16040845519) (lf 1080989267780304996) (lf 16040845519) (lf 16040845519)) (node (lf 811091) (lf 1130507971483648042) (lf 811091) (lf 811091)) (node (lf 100059182333963) (lf 6125057707475405668378) (lf 100059182333963) (lf 100059182333963)))) (node (node (node (lf 22541666230281) (lf 1080981565829988359) (lf 8191327257303536304202) (lf 22541666230281)) (node (lf 12282388627) (lf 123151745499176) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061571222) (lf 8855464099248444571744) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260685) (lf 1130534361910591562) (lf 3260685) (lf 3260685))) (node (node (lf 1712273) (lf 1035927976698888216) (lf 1712273) (lf 1712273)) (node (lf 11953940561512599404548) (lf 12214681654) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 193520556818512) (lf 1103496267310956556) (lf 193520556818512) (lf 193520556818512)) (node (lf 3227975) (lf 8191291192222633558024) (lf 3227975) (lf 3227975))) (node (node (lf 10403070090) (lf 117658213859368) (lf 10403070090) (lf 10403070090)) (node (lf 113263322349706) (lf 125358687682646) (lf 113263322349706) (lf 113263322349706)) (node (lf 2040039) (lf 1130517866014703642) (lf 2040039) (lf 2040039)) (node (lf 3424633) (lf 7453232284685629177876) (lf 3424633) (lf 3424633))) (node (node (lf 88859811120685952419553286) (lf 123155772162144) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027432081) (lf 1035940071327088716) (lf 14027432081) (lf 14027432081)) (node (lf 1859795) (lf 134702925594672) (lf 1859795) (lf 1859795)) (node (lf 125353386082344) (lf 972867685371478052) (lf 125353386082344) (lf 125353386082344))))) (node (node (node (node (lf 1335429) (lf 1008906381149601846) (lf 855785095410728998) (lf 1335429)) (node (lf 96218878664867) (lf 963870381587218472) (lf 96218878664867) (lf 96218878664867)) (node (lf 14430134419) (lf 1080980466318393428) (lf 14430134419) (lf 14430134419)) (node (lf 16712130743) (lf 138002266783818) (lf 16712130743) (lf 16712130743))) (node (node (lf 95117487743109) (lf 126450951569419) (lf 95117487743109) (lf 95117487743109)) (node (lf 9076653869361651925158) (lf 1080963977670688822) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136903762043093) (lf 1103472077786349576) (lf 136903762043093) (lf 136903762043093)) (node (lf 3522841) (lf 6124985639985762959368) (lf 3522841) (lf 3522841))) (node (node (lf 1677893637) (lf 954875276826345496) (lf 1677893637) (lf 1677893637)) (node (lf 56630687948871) (lf 8486457137089800208438) (lf 56630687948871) (lf 56630687948871)) (node (lf 7181459491) (lf 1103490770289606676) (lf 7181459491) (lf 7181459491)) (node (lf 3227993) (lf 7231799293808627335180) (lf 3227993) (lf 3227993))) (node (node (lf 15101075601) (lf 100066027847734) (lf 15101075601) (lf 15101075601)) (node (lf 121509793800333) (lf 15435907174) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856897103) (lf 1103503965503078436) (lf 62129856897103) (lf 62129856897103)) (node (lf 196615) (lf 8191048005539336503318) (lf 196615) (lf 196615)))) (node (node (node (lf 4630585349) (lf 1138794) (lf 8191327237512327004198) (lf 4630585349)) (node (lf 3288719399) (lf 12885639208) (lf 3288719399) (lf 3288719399)) (node (lf 9002984002601856041108) (lf 1080981565830021206) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007261) (lf 1130522266477199422) (lf 2007261) (lf 2007261))) (node (node (lf 647179) (lf 126454307012632) (lf 647179) (lf 647179)) (node (lf 105565935550638) (lf 12886311018) (lf 105565935550638) (lf 105565935550638)) (node (lf 15101305037) (lf 1103492968507588616) (lf 15101305037) (lf 15101305037)) (node (lf 3195179) (lf 828752500516749320) (lf 3195179) (lf 3195179))) (node (node (lf 47830836387863) (lf 117653784674328) (lf 47830836387863) (lf 47830836387863)) (node (lf 14027382921) (lf 1035927976967716918) (lf 14027382921) (lf 14027382921)) (node (lf 9003074083391570215076) (lf 134700241125398) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391845) (lf 909828289194442764) (lf 3391845) (lf 3391845))) (node (node (lf 12013887651) (lf 16644276344) (lf 12013887651) (lf 12013887651)) (node (lf 6375989319) (lf 117660629942358) (lf 6375989319) (lf 6375989319)) (node (lf 1974385) (lf 1130514568285077542) (lf 1974385) (lf 1974385)) (node (lf 136347495104523) (lf 909828289865531414) (lf 136347495104523) (lf 136347495104523)))) (node (node (node (lf 7231862348606289805445) (lf 1035944469373550603) (lf 999913478834339920) (lf 7231862348606289805445)) (node (lf 62125695688745) (lf 116554273030184) (lf 62125695688745) (lf 62125695688745)) (node (lf 122610110881943) (lf 1035951066443415642) (lf 122610110881943) (lf 122610110881943)) (node (lf 3514795) (lf 1130517868967493702) (lf 3514795) (lf 3514795))) (node (node (lf 1187857) (lf 125355869110296) (lf 1187857) (lf 1187857)) (node (lf 13624729795) (lf 1080987067414872160) (lf 13624729795) (lf 13624729795)) (node (lf 6376054863) (lf 1103473177566429196) (lf 6376054863) (lf 6376054863)) (node (lf 3424567) (lf 891813890416492552) (lf 3424567) (lf 3424567))) (node (node (lf 48929945329673) (lf 125351439925272) (lf 48929945329673) (lf 48929945329673)) (node (lf 58829174317131) (lf 126457528238156) (lf 58829174317131) (lf 58829174317131)) (node (lf 16577781959) (lf 1130525562327777302) (lf 16577781959) (lf 16577781959)) (node (lf 3375473) (lf 828752501322055700) (lf 3375473) (lf 3375473))) (node (node (lf 125355869642884) (lf 1117009266290393172) (lf 125355869642884) (lf 125355869642884)) (node (lf 62128917192781) (lf 8265096220299510841420) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023669) (lf 1130512369530224682) (lf 2023669) (lf 2023669)) (node (lf 12886007848) (lf 8191210137324945391642) (lf 12886007848) (lf 12886007848)))) (node (node (node (lf 9740061028098481635332) (lf 1117010363385823243) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 169328146415636) (lf 1026943867054456872) (lf 169328146415636) (lf 169328146415636)) (node (lf 1777753) (lf 1080987063388291168) (lf 1777753) (lf 1777753)) (node (lf 3211535) (lf 1130525566220091472) (lf 3211535) (lf 3211535))) (node (node (lf 1812127763) (lf 13690830872) (lf 1812127763) (lf 1812127763)) (node (lf 15369543875) (lf 963875885588070454) (lf 15369543875) (lf 15369543875)) (node (lf 15101321437) (lf 1130534357749841932) (lf 15101321437) (lf 15101321437)) (node (lf 3162443) (lf 5534689831825006821388) (lf 3162443) (lf 3162443))) (node (node (lf 86322065875085) (lf 126454307012648) (lf 86322065875085) (lf 86322065875085)) (node (lf 42336231399437) (lf 136353804124246) (lf 42336231399437) (lf 42336231399437)) (node (lf 136355549855972) (lf 1103473179177041956) (lf 136355549855972) (lf 136355549855972)) (node (lf 3539321) (lf 7969759133148945661972) (lf 3539321) (lf 3539321))) (node (node (lf 819750800901554310) (lf 131951865233514) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16175079633) (lf 8855446073854818779212) (lf 16175079633) (lf 16175079633)) (node (lf 2040053) (lf 138001997414448) (lf 2040053) (lf 2040053)) (node (lf 131950455947304) (lf 936849888569327652) (lf 131950455947304) (lf 131950455947304)))))))
set_option maxRecDepth 524288 in
private def p36560 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23c8a251b785a6114c19451b58a8e0c8a8d9d11504a646c60178226a35f019c0f8912f0352374c8d6c253044d469e14091a7058146ae0ce84e8a35311bc27651a7859237d28cfc3bd0782466670190d71bfd2bae57585a715d9259e4b285a712cd204686b8e6485d30ba48b59135233220446ea5193876e0f0c6f290a11bd9464607c80ff222a35a2675cd7321ae35d2408d19f1c5a0ba48cc916b04ae0b0c163828105362044675518f80f2000c0a2516f81d60edc8c84adfa31e0322408cd450492022c037916f031a03fc4084adba3260edc662481180ca038c124808b10222b6c06e83af019219f4340864f0cae1b1c3498267029a170471183c9078e38a42298e1a95b718e406880f7033e173c71184e90b8238a456d84cd15bd204604a88110b02387a8b7c06f1ada44548ac801d005e066404181d51b16038c021916f234b026413191a38ce646863c186c8a33f46646fa519d809a020a8cdc095078a03728ccc25722ad234e3b8869291a323442cd88d2a32f1a4c8cac7710d0145d62af814485d3095c17481b100aa01bc8ba51938486284c6629191819217048c7c685231b099c366c6590d99462e8bb8d7b032a34ca8bbc18d0322357a89dc00706454326044808b1ad1284e07580e719890ba612b808f227601bc71686390bea17cc1198a13058e0a3c14d80ef01ba45ec8bb9125022e37546a28df51ada09240c68089075e023c2f985f100ca44ac07580e71c4632c402583c5078e02cc864839905d146266b5818d1a81461e6b4818d1a7944960478183224945e63c0868ea2ef095c163828f22f2012c8bb518580f2460e0649127a24e19928c0c453029945fe12b806f051e07fa509c01f22f2284a8bec75d0d4945e612b806f058e0a3c077808322ef362c8b7cdf5041e32c2509c63904ae023c89d82331c5a45bc0fd8a119426169c508516f84ae0b1a89dc1b9044d444e14091729c5b44ec88986390466094c8ab8e2ca2d308fc033912aa297452c355513ba2f20a048b791131c2645dc66880e700c608a46f8823d22d244ec16181a104ae060c6e78d31041a44bc01d86ab0c9e199403c8e2d02b20a446b0517b82f645628bcd13b058145de8b78055216d45d6100857103b545ce13190cf03e145c63c086aaa2df45ac889516d8f061a8a8b5c639046a08e4049825322c945a688986390196033c077823522cf08e48b2c1b3044d42b61bc90d707220e347348e591d0601a41d982cf22c23a341e784e909da13bc22290aca2c71e043795161876601a40c880c90cfa1a0432786570e0e1bdc1f284cb0641457e064915d8d46456e3c1867ea2b302440b9511f8bea17a4036806f0546447a8abc2c9058545560768082a2a704140a851518d2a1d74358514f828a01e48a6c68f22971e0433251498f061a2a889ce2d1c26280c88981d71b4a08246e79149051e0b1a8a4ca032226095c6e78e130412075c6d251478f121daa89ac093226945161c68372a187025486151438cb21aca8a0c04b010544fe3c5913d8f0a1d4a89dc2c91c5944e61488150a26f1acc06486590d0944d6129822283bf428474641d783ae007c0ef5133852244c616482c0a25b024489640c181860304897c1af03e144b60868176a257098c894c0c90d8e449e3c0867ca24b014c0575123877e0eec890ce6921ae39da88fc0d7058d1d9603782570362080232ec65d0ec9446e30390ff0c91444e889911aa23b008401981d4a23715ec55a51178c7617cc2f09116a23303cc0415117861610ea88ac09102ed444e15b90858c0e4212331c7870cc61dcc888c6070c59443e3c386630ee618b2370c603060a130c21d46618cc21b82886c603093e18da885c1bb037a17f2884c14103d63ec2883c42d0e2e18bc32fc65f0ef943fe87f8786a20b028c1d651038c0e192a880c7750da71e1436950ff8cc61dcc31750fd8c3e17fc1548636a1f7181c31750f9a18e00d239ac4f508121cd487bc71308591b6e3c486daa1eb13cc38887850e6543ce205842ca1e30504143476f8ede1772389c7790e251a7632f869ca1df1c3c38dc7890e3543b601780310a5543ae30c848902821152874c2510441439e261859106220e8a872c2f5002e1bac3c0864c8ebf191c2e187870f121d7a871c62b09e643863bb87790e69437e204842aa1bb11bc2338116a1b712f40d150d9821204aa1b7c2df06dd435e04a83cd05be0dda86ac1050255434e095802f03b5434613290cf8d561e0436350cd81a2068a865c6f90abf1d7434a45558aaa157c2fe50c981aa036401a50c7836a06dc2fe50c5812a3334861c3cf06ed430630e84e6a17f0f5c06e50bd879213927a9cf991ea6113c7c950bb87620fa285cc0f3034542de07990b580d6020a859d0a1214d42c6082812ca15f165432150ad86420f94855c6f308f71e04383436f812a0f341b7447588f617b423a50a98a0e190a853ccc109663332852c1a309fe190a851c33308e9427604a82d921394286281909f879213a284ec387078a0dba84dc60d092618ba84cc595212f17cc2f29095898e190a849c255044542461b18588a11f18b4298908d8eea1cfe3c2873ea11717cc2f28595211312fc321508787de100406e50858c5a19243b990838f121e1a840c60b091618ba0b8c11502e141fe20c841b006941f60dc8251040d41ee26584110969) (ReplayFast.packedGroup 6 0x8246c552259ada44548bd802f003a45ac0ea5223812218e40bb817322f600bc011801d033207540418235196a089c10682511b6923464688dac8e4b1e1439250e189ea438431747778ef21dda910c6850191487e6b7912d1a9135166a2912d1ad91c463c28710a43b35f46b586390c8a35ec8508d770b9e1b262e08ba48d83087436086bf0ee21e0c35786c92372150413485bf0b65486e2df85b48c971844268864aa41738dc1de8e42a403024411291f7805e445289cc03f00f905fe048817ea26b024401c803b19de346c0bfc10702fe05d2892c0ef2249447e12d91038796388e2e585b88f0f1e243c391028d171a2c3c18666817302e45014aeb9ad216046ba40b9a23e0ba471680b91b62083465885f10bd218e41ab85cf1c460d142e0856f15d5447e05c825b223e280c6d88209041a362c658804f2271429e8538c9ca23f096c16380b9223e44d414d855d0b6a16f410085bf075e0f2c1eb802f222a43248c582c7053635140328dd51c4608f40758adea3e70f2c06e5191847a08fc6d4518187ae13a2358c0651bda377c8c88195230102e605c86b111a147c60269138a3b30efc1dd9200a3a713646af51b385220b1a8c9c20f1b01461e07691d2a2eb041c88a513980d6020c06891338b7a15d42dc50b380da44e25e4c5b50b7a16fc1d78ade9423096c11f806722d20ebc2de85b90a8216fc86891b8817302e4358c25b22ad02e690580b88caf007488c40b9956202e405d80b71c5a44d4899915701a6036c32b9187195208348f94657847e078403385f10bd2160432b820d142215042b7859b21ae476232bcc99198206341bb8c9d00624452327d17500ce1a0c35880c90b5e07e210cc7810d7905ae6f190d71bbd02fe033824301921a0432b86af0cfa193c36380be8173234405c8e2c817f47c48dc40b9a41644cc12191570592033c06980db04a60b040d08281017208648b580ad22f60dcc05f816b01ce284c6548c9d216616045e4416ba19247da05fd0c91aea354c66080ff01ce05aa05cc0b9017e0edc1de83c30782464c8a091b30c9e19c490c8e6d214239ca90cc37319e60de4907c0390135086616482c10502455c12980db01a6019c121821906ba435c1bb91fb0062445486480c90d02195c357920f041a32a48a09217835e151c0fc520f80ce44bc0fb85471bbd086616482c10502455c1298067048608646608de301ce083404580c923eb465489746538ee21aba10cc2c905820a048ab825301b644cc0338243011a08648bd91f50b02194c8fbd20f041a326464e80ff02d5194e0738a13193a42cc56c416b80ce032490792030cfe08342228653193a13b435190a702d547d669e919123ea47da10cc08d00ce090c90880c90cfe1a0432986570d7e1a4c10c8d3d232247dc0bc92148433023412181af0b02086290acd3d1a2232a4909c1590289484607380e31921483e864806701921a0432b86af225e34f48c891f71bc54836104820d1941482e03582c901e606840419207a3a247e600e9114a3df1dc433451b380ce090c33e86ab01920ef41e09141041a16bc8dc51419982435c65e4aed80ce08348f748d1a2660ba48d991411c5a18e469d88d1031a06546b38dcb22ae024488a917b2142036c129803122d6173c6e18da906ee17046df858115d946ce04280890116359c8d98da8a283037c0738ca500d64502468c8d105d234ec8fc8e2d240a090c31c92071b52455c16480cf01b60b041409203088a47fc2768dbb034e372c86b844b1b7e371c2c085090b9e370c2e084d918e148262c08dbea40f024c1298223044e45ac00f80250366360410791551949234617488d11b52094c8f648d185d2234469d52019b7e435c6dd48d181160ba48fc8e2d0486455c16480cf01ae036c1608281228248044689203240b0edc1e18dc32142372a468c639031a06546b38dcb22b205e485084e90a0234342e78dc702b62342901c0650192465c0a65201888a47fc2768dbb1b96435c6df858109b229ea8a0c0e701c632948a08ce0a3f303e407f91f8a3ff111422984ed1b9547f607580c8a3f7039c0718a13228a32428fcd1151acd33ce04a90d706e633cc1c68e5ea3ef02348c38d69019219fc34086530cae1a8c349816b029a12cc22284ed1bd947d689a80df01d6039c0718de51952338c164804b011e02cc1f981a6a3e744d488a81071a22019c12182c922f60b0467182810082026433886730c9e194c35586c903ee47c62ce8264a3df00ec03c51ed8bea17a48ab82a3058d47ae6df85471cb5468e8d1809ca3d31e0c3395129a25209928f3cd671aea151c86b8d72a3cb420c39e51e39cbe476c73f51e18a62451e2ee91470e79477e3c186bea32b465435751dd80ce46e28edc3d3235147666df8cc12372039c86851d78b362baa8eac0c9013619f43c08670a3a7023c02580ae973f166c5cf51d18c76012c026818aa28b0f148a2513b877a0f0472d465b8dfa032432d86868cb31aac359864f0cb2199437d913aa39f195c8e6c681019146fe8df8de4a397032433e86810c9e195c33286f7227744ec03e51c981920c8c34091c78ee21bda8e2c2290445470e359872f0df5470603380691b7546f612191bd237f17045d051bd9b86397c8dc83c10d66196437d8323064e0b4c2228e6d079e13b28ddd1331c5146e60d781f2a28b)) (q (ReplayFast.packedGroup 6 0x32433e87810e0e0f9a961c19101124b0c6e18e071cbe083407383bf23954b0e0c8808900c603a41da91611b7637fc0d792c1841a44da95cc0631cda380c6df80e9076a06bc10692ad81924a4689b867d0a821e042d986c7256d387e8819133255a4ae4259819101120ebc1ea83d11cb638dc70f8e6d058e4a44074828101fe114c901823d1c054ae6259819101124ae42de92c1012a0dcc952837706f237940b582cd22c2374c2ae9190a58339b46f180e9076a024c8f88dbf1c0608348b452b9811203541d783d11cda378c07491f1044e36fc0d98d97041645a470152ada2064ab2957c09506ee009c95552a78126089c01292a6a55b18ec31c92af012a0f441b98377004e4ab2957d2a3048e4abc25981910112018c9488e6d01fe03a41da915ca54712cc0c8808925724a8c04a83d1004e0dda957c63900da4abc1e592a701ee037404792bf846a2012955c09525560dca953c6390126088c11380dd03664a9a957c06d0c7618e49518247255e12cc0c8808900c639b407483b5019219f434087810ee21c1c37b92bf0b7216f42df85412582156c72d52c1876a03a403183eb09960c9a95fc089096639b4074819100c60ed406486810ee21bdc33f87830d7e01b41ea8e5b248f491c10b52bd86424aee2228152a48f018c0d48015035e0c8c9238dbea54712cc0c8808925724a94951816aa57339b41da92a0a56f16fc13452b5804e0372959d1b31c514ac673f83b1011245a470752af812a0f441b98377255b037416c80ef0759387e71b825b1c3d4aae1fe80dca55303bc06e4e1fa366387a953c0f104714a960498255044e00cc1e88376a5470efc25980890c7618e4950809507a20dcc1bb837900660b3416c83ad254603bc8b080dd04aa3792950c0631bc639b404991f104aa03a49504e23879609547115161811203a48b052a3847609041138dd2a543089c6df81b304964a7e6cb92638192082c01e9262a53b493c6ff529b9d1a114c6b0529999f6451473f529799fe4514741526d9c8238ec67784b324d94a566f68ce31bca12cc8a28de2a527032433f87830d4605b203dc063000e01ea93dd27b1bad1a1e34380c8a523357c2598d52a5174924945528f9c6a390486b84b31c6d4a360b584b31bd94a2e6eb82491c854a260088216a4f749ec6f8528786f20dca942c15900f54a0e1bc83e4a50305640a3527f88a6354a93ec17315d72bac6be436d8b020db293dc6451bd949261239248a4f30a040ff5277a3de1c2a93ac58104350d9e1238013002a05bc1b3821ca4e7191470751cb80c6472a938c453240544ee89d8e69077239da937c67d019149b68a28e36a4d749441208dd699d70eec1df8ceaa4d3156c6ff5267a4ce09341278db4a4cf373c1258e429023204473952658192498e33e87810cca01f2930c331068211da89bd13703e5497e2c08b86a1a343440fb525d8c6a0aba92dc7850edb1db42ee408180c6020292cd1ef0d95460e8c18080a4af111427784e6a4ab15042de525380c601ea928c247047a37e2927c56b0b79493601c803b19c205fc686524b80c600fc03d5249849e37c2923c541040149162ae85bca29f018c8c7872f0d6607c40088005229d463e031866d0d2e463a891c3c3224546568ca81f6a48719146f852419bf20a0c6a0515b802e03248ad8650a2cb032434282170d8b1cbc3624d879b0e374c0499164a47f01b422f81528ddf1dc4377523d83b648ee0d98234a473041485946fd8dce1bf286ac18321a948de02a82290366075291ac67f01914576064915d02d148ce06483eb08f619f2918c09323e145fe0d8917ea45f0414916c06d02a147e603180e123f148a60ac8d18a3f3026403d91f7a3de19d269bcc6706c6300a684c40b085520ee045821682e720ec2f08173225a02442fa85e90c7245ec8b582a723e208d20b9c5e1225a48a48fb8d37012205cc0bc8d0902b224328fbc5e123f247dc0ea522b82be057468152298bc207148bd8ab122a718e411c4d058eba1b0a2f0c5e11a0a454c64e921d80d6013488c5153946620ec6b58d6d22a635bc1068d67052634cc0c9824101ce018c41e921d0aba09645e452278dee0c8a912c6451af5488e38686e70cf519e6362872f0cf1454e1479152a3a7013c85b45e1a3a632746b6883b146624342f08d651ad608246b382931a66056c1ac8d788bc3474c2f08c9ca3e306e412882268bc3178485b51d3907635b4519890d02b234cc14991539ace08346b545e1823218ec2f085f300ba0154220818b2263230409089da8d731d9c35c51278192441e893807a9b170b4c190483b9076362c8838d3322a6362c8838d3316a618ec2f085f323a635ec8988b9109ce117c21e8d7916da123c48651d3970e2d4c2668b91226306744dd5107907e05cc0bc8d8b225a18ec2f085f3220e10f489882b11a8944c65c3849f09522dec27391d2a20f2db48968d8b1a0604844864e1588161244883465f8cbe1c5a6c5caf71b160a0c41d8b53146638548988d051ace48746b5825923e207fc64e81b1041e3592898c83f2262041c0bc8174a2633854686883b107e2e1c0bb8173005e06740ff8b9101b613342748d2c9c2b2bdc486814116f618ec2f085f3023204845b6849d0879362e5198d8b1ade385415586391bf2488c8bd82391561362e51982c704ae44c49128db11bea) (q (ReplayFast.packedGroup 6 0x1b041f483fb252a42b407080e905d249b2856c3e902ce1b041fd92951c86092404a91230322022403180c90cfa1a043c087710ce21c1c37b82e9251e42b471d922724d94abe04a8063250616649575283812a018c94152af87d60f9c265837906420b341ba52958322022494a8645255d4ad61fb80dca5074ac419382cd09964a0c1ba52afa246091c03180c90d021dc437b867d0f021c1c33890d71cd242b404a92971d06489e1e291b5a50e483a1fdc6c125aa059c36083e907f6489c721809501b60ddc166823b21ae448c0c8808900c6032434087710dee46d495c92cb0a8e23428dac1671c86018c94791b51b69489e04a80db06ee0b3411d90d7224606440448063244e032494ac0e101d2191494b52278c8a1a043b886f72246018c73484d906410fee36092d507d2059c94a8e4304921b0486b91230322022403180c90cfa1a043c087710e0e0fec95c48d191a236c21fdc6af0dee025426690ad256a0f14957837306ee009c16680dd244e0fec2d3859d18fd4ae67218dbb017e37fa95ac24900c6370c71d81af0a8e0b1c14081f8a52b059c36083e9032202243229294a55f0f149575295a52a03840749296a52b373c0d782472246018c8b2528da56a0dda856c063012a1364266832107ca0b341bc837487d3059c85683e91bab48c41748dd687d3059c8568e43224606440448dd507d208ec129928f1b6a37e42a380e7041a472a1f4cdd502ce42b472186c125720fa48e7c243049a36b21f4c095044e00cc1ba837906ee0f142f490d70be215bc89181910112018c31c80c90cfa1e0438385cf099a45845d083e91b86151c72f51618b3a2e7a721ce2d1c85375685686c121ae059c89181910112018c6f88da91bae09348b092b9239e37528b0c1671be236a4126928d0d82025406d837306ee0de41669161258d375634982c705021ac469e91b31ba942b6360809502ce448c0c8808900c642b406d823b06e60ddc1bc82cd05b24b4c918928d1bb6374c8b0803f01ce475494a52d38d8242b406d823b25a64b5607380e92592451470352d382ce1b0404a837705b2448c0c8808900c6032433e87810cca191489cc0631b9e384c72c820d227142b63608167257242b49189242a573025406f80e701c203a494a8227004a03741e28e06a15b059c15b92670d82448c0c8808900c6032433e87810ce21914856529f8a8e082c8e550ad812a02246f88227006606cc1ba8da506f242b401e809d19fd1b062598167224606440448e77253e4ae46f186c11c6e095c96a92d28d8312cc0b386c0a5a311140ab52b9a53e059c25992d0a53f059c2598e77224606440448063253e378c12486451c6e4b5406486810ee21abc17492b8a53f059c2598e7722460644044929f25ab039c70152d39b7e380c05fc20d017d4b4673b82530c8a38da95cc2491b7e191471b82c70502395294fc063012647c41138dbf0366093494f4e5580c644bc70fc20d1c051b063228e7682cf02240318e1f02ce025486b83d106e64a941bb8e6506f237b416682d91caa00fc3608e7f228a33ec07092ab047609647078dcb035e083435e52ab812a0f441bb8027255616e2360c08900c603a41d986c10476096412d8e0f1b963904106818f24c91b061d980e90b7216f42df854107ce42ac95841679c3e02240318e7302ce0f2c968823b04b2096c12a8e0f1b9639046f680e7035e08340c792b91cca4b4c1b286c0a5a7018c064867d0f020ccc33291391ca94ae61e583b9257244da968d10302cf387c739808900c639fc07483b102ce036c11d825904b609547078dcb1c8237b410681af031e4ab2959c5b324c716fc89441679c3e39fc074806302ce16e42df92631bda4acc061818f22ee390416382810536383c6e592cd841a09a4867912ea56716f42a08e1f1ce64b3495992cf8762018c1698322a567156c73252b180c60c8a931ce1f0c72024c8f88223044e372c01281b301ba36841058239014225ba0b3ce1f1ce639fc06a83d51cca0b4c9318e4102ce37b495892b322ed4b0e89786ab0cb24ade3c085410d8e4adc2da52b19c3e39cc16983b101d2022403192cd064615042da85bf25620ec4064867d0cfe1e043c187070d7e4b0a966ce73076203a404480630dee1dc434080c9256308f470741679cfe03a4044806323e2089c6e581a903663684105803d00fa19943c0864d002e059c95852639c3e0f5473282d301aa0ec4074808900c6063c9318ded048e032433e867f0d021e043c187710e0e1afc37b83230a8216d42df92c387ce086e1b1821aa4c7018c8f882271b9606cc12592631b414ae62a092a38b9616ca70fd2a307b6387c12a82590476036c06984b30322022496190d706e645141bb82cd258e4b241fa80630b6615049658dbb1bfe083495c52cb80c60efc8e79226a593039c0708ce6a44f018c91352c7896606440448063252a374c0b58da901c200e41df820d24c94b0e12a82590476036c0318de31c0636fc073820d0b964ae235ec07d0cca1e0435e8216a57306bc2d9854109b644da951ce1f04b608ec06d80d309664a8c9478e371c760dcc1bb8379059a4582951ce1f04b208ec06d80d309660644044806325464ae486b837306ee0de416682d9258615042d985bf258e370c7038e5f1c9e083407383bf007e4992963c1910112018c07483b5258b) (ReplayFast.packedGroup 6 0x36fc1418e1f229d371e0b3821b0a920ec41b283af09da1324969845b21422434960815d1cf515261dc83b32389086e04e8247031e059c0448063019219fc34087830ee21afc349821b1b8e152472d91db07a6354c27680ff088a116c0a3815d1ce1371e10d809d048e02240c7806301921a043b8869302ce491c276844524ea468c6e390bb07f6396c8ed8d52a4eb491c276844500c639a493a845b01fe051c0ae8e8aa5ab16fc1f550bb82ce491c27484ef09da111404e82470112063c03180c90d021dc4349867f0f061afc33e87810e0e13246e381af043a0d8c1fd9275252e16cc2df90bb07fe4b068f18d56a52f018c2a09137041a49a293ace6923b635821fdc18f01120fea923c3d307ae39a210dc09d048e02240c7806301921a043b886f70cfe1e0c0b3821b09da111419086a30112004c0b4421b813a091c044818f00c6032433f87830d7e086c2a4927500de1a043b886f701b6491a93ac21b063602741238089031e018c064867f0f061afc2a48dbf23d606bc70f91368a93091c04492748437059c2a4821b1cee4a561eb91a384b249122a4c09d048e02240c7806301921a043b886af0cfe1e0c35f816709924a546df8e03035e083410e91b90a2e16142a487538ea61e143c5864686cf13bc1f5421b813a091c044818f00c6032434087710dee19fc3c186bf0d4619f43c0870702ce0d9c8d1821b19e54a5604e82470112063c03180c90d021dc437b867f0f061afc351867d0f021c1c0b383672346018c679832106c6111410e84ed035e0f5c6e751a380c64b04705c3c907ae3a0a679c0630642495c1f2409d831e059c0448e0b06ba025486b83cf06e60ddc1bc82d9252a4b448f892a5013a44846dd8dff1c8e0edc106803f19e6468c96a409d87820ecc72c9297227200fc8fb809ca5a302541e784e906e60d740b583b307e6379294ac3cf09da111404a837705b20b3486b82b700c64a548f892a524ce032433e86810f021dc433286f722724b2c96b8dbaa597018c1905295879e13a4277809506ee0b341b9837906ba018c0b592c70de61bdc3c087710e0e1a041f280c91bca08ec95592489c17059c94a8e0b076e0ef48e2d0a11cd9382e94a824f031e059c0448063019219f434087810ee21c1c37b86931c1648c46f191c51bbe476c1e98d3d09da03fc222845b028e05746f451c585a64714963c06325814716169923100c60f246f292cf0642111427384ef0b3a0faa705d29502ce47149638167031e093c044806301921a043b886931c16371e0318dbb23b60f4c69d84ed01fe111422d814702ba371a705c24f00c6032434087710d2619f43c086c7056e4b4406d84ed088a4b5c8ed845b2596018c9208e0b1a8205740a552d78cfa1e043638dff041a4b5612782650b824b4e8508e5ea5a3024c31c8223044e00940d9823925a20f4c95452d18cfa1e04363824f1bfe4b2e1068262a58f024c1278089031e018c06486810ee21abc37b831b257236fc8f58e03041a07cc0fb81a9002a0a0414182270652354c06b92d0a573022403180c90d021dc437b82d3254236b495c80db258313b42228320a573024c33e87810cca018c11381b31b0200f4107807ca5430b4c049806301921a043b886f70a8e4b3c194844509da036c1e482271c0e06a496051c5849e02240c7806301921a043b886f71bc636a49508ddf23b60f4c8e28d3ca543018c169854706524b3c2228de525330f24276529582ce1b0473b92950762428474152959be2024c8f88dcf056e499c0c7808900c6032433e86810f021dc433286f71c2608348568e6923b60f4c6b091c589da03fc1418445240542b6169809300c60c8403e8445007200f42768cff1b4a036c8e246c1831e022403183d7215a48c412c924f1bbe489c36086f70ee21a0406482411ba542b61eb84ed031e46d4856922723b6116c6d08da91bd2374c69e815d041a4a3e141914ea44f46ec72d8ddf0762388c72f51bb87720ecc6f18e231cd946d6120824b1b5942b61eb818f0112018c06486810ee21bdc35786c1215a377c6c5825524a942b61eb84ed088a063c04491db1b4236a41fd8d3c9b4309542ad85bc9b17018c6dd8ddf1bfe024c12a8227041a06a40f946c187ae13b422280631b16378c71192a087f703fc1f4c2832405059e0b383e907f6435c73286c1236a368472090ad237645da856ce8d215a09241e0808900c606bc2a39227226d36868da8089031e36828dac0e101d24a626d0ce8d0492435c73283c1012a018c064867d0f0219c47078da124da39fc8a283c5236a33ea936c63907b617042e785a71749368603180c90d021dc437b867f0f061afc1918015042d1b060b383e91d1a0fec86b8e65078202540448ded23e2372c12685471b421b04720818f24d936861f48da0a4db02548f88dcb21ae39948e59227841a383a1fdc3e907f636860738e0e87f7059c1f48e8d1ce60fec72086c11bda16046d090ad85d2372a6d0c3e91c1e083451946c180c6024c8f882531b96089c163824d035206cc1408da1041607c435587810d8e098c70743fb82ce0fa474683bd0112018c0c7824f019219fc3c186a30d7e0fec9188ded0b020874008816887f70fa46e581671d1a0ef4044818f00c6383c10683fb0b8239fc360833d1cc91b062f885e90636151c2b78b9e87f7093c89443e982ce)))) (q (q (ReplayFast.packedGroup 6 0xf9c2e0913899e70c6c2f485f10ade18e42e78cf31be146ce6d68d87253e384a135c0db00c60f5c13580c303224b846e58e0f058e08341408669258637b2334c0db01aa089c0d4917284d70f5c06d808900c64b7c163828104d6372c707820d047e03248fa92f284d709ac10a8669232239561228dac8cd309ac06d92df058e0a041e8808900c6032434087710dee1abc3348df51caa36fa6fac08900c6360606486810ee21bdc9678541179119a606d80631c060b4c1908df508a646cc6a0426b81b64b7c1e880d50112018c95b8227005e06cc97992f5047e36fc6c0803d041e01f433286690f021dc437986cb259e09ac2a0921aa5eb036c06c80631b5a380c6c382d3007a082c03e86650f021bcc190844508a6054c6a052f381b60f4403180c90d021dc437b86af235e2f248958541041a4b3c6df51af81b60b1c14080d51b5a361c10591aea56f018c6e98da9047e4ada96fc3d7013a4b7c6e58e0f25df083451552df87a2036c06a808900c64b7c977822703664bc46da8df91b1e08fc106803d24c94bc60448063236a032433e816704361e042a087070b6a16fc26883eaa5bf0f4406d808900c64944064867d02ce1e042a087070b6a16fc1f592df1b6a37e41069128a5df036c04480631ba6375c6d48241256f08340649183256e19f2976c3cb07aa397a975c3d7079639fa974c4ed09d2128423c52e79cca37b474690d724be39ca70dc3d51c350db6169836ca5cb0c8400982d3029a354a971c4d116e54a26944816ea5c3063c0c88e40a5bf134410d41678d021dc437b867f0f061a8c96792b102ce38da8cad19501914b76122912ea58f0ebc274913b1cbe025496352db9cfe191474152d98a8e2e1296bc08900c64b4e064867f0f061a8c04e816ca48b1e0c3805233812a0dca2a4c0630a91469e1da83b11021460e03180c90cfa1e04332807d000a44da71fcdcb173f19146e7454986360c8419382cd05a646fc8f58e768437018c33f86810f061dc435186f70642059e0c7809d0112004c0b7409d82ce086c2a4809d2306095c92282e8813b38fc5cf81670992027485080891b86381c72f92c1041a435c0c68e6d077a45a204ece3f173e152404e8e43230646246e18e07047e43428c4d11f1c85460e0b3809d217638fe2a4809d2306468c72183b705d237e41218e3ea3070f6c5cf81670a9213a427784ed088a027431c91831c860edc96985cf239e4b5c8ed91890b82469c0c68d3b041a28d28d3c5c1076e02240319232a31302240b291891a8203fc8d39202a5af0f6c31c85cf0be217a46dd8dff0ade08342e08a8ea5a7499c71fcb9f02ce15242768445013a02240318e3523b6116c6a48e3f01fe06340ae92198192465c0a35183973e15248c1823b0b7a156c934823f1b75460e04e8549173e434471a918321ae0ec471b50d180c6096c16385b90b7a0a042df85410ab649a46dd820d21a1460e5cf81670a9213b404e808900c636d471a8df9041a476c22d8d491c7e06340ae9182973f059c2a4809d173e48648d182e9217548665cf809d02ce486472190a10bd20c6c2f8856f0c72370c2e792cb8a8e39c2963c3f306e54ae611d85b90b96370c11f8e06a4332e7c2a4809d02ce44cc12d90bba14238ea5cfc1670a9213a427784ed088a027403183b3173e42ec72182e91bf217041f5870b0ee21bdc9368326a177096490c4b9f82ce152427484ef09da111404e806324ea390c2f4831b0be215bc85d8b9ea4eb0ecc03192190476096c12a8dd71b6a37e40d7820d249e0c8416682d3237e38da927c6f30df61e0439787070d660fac0f985bf0a8216ca923c29b058d48661d985b90b7a16fc6eac5411ba942ae1e0831b09da111403190ab059a0b4c8df91eb064d46fe04a8376a1570f049634b9f87822e7c6eac327152342ac1f54549813a059c2f885e90c720f241e983d71c86375471a85491bfe173c17485c11b7615bc1068a8f951e169c5484dd5813a059c1eb8e4307a60f242f885e90c72375471d8e070b9e0ba46e1856f0a8e0834546859b151d375604e816707ae390c1e783c90c7237542e791bf05d238dc6fc86c98b021b228dec0631c0636fc8f5820d2379471634087710dee19f43c0870700c60b4c96783210a8e11146d684e70b820d9a6eac16707ae02746ea91bf82ce0f5c1e486390b9e027472183d30be217a42b78e712177151c9368dac9ce32e7c5d04e4fa39e022403192b91c0636fc6e3c20d0b8244a2679cdd31b52151c8df46bd80720b4c1be809b0cea19cc3b887830dee1c24679409d82ce027410dc0e701d2086a2a4c3c907a6397a10dd0a11c0d02760b3809d048e086c1ae90d7079e15246e386bd25a6391e1db91a322411af604a8167079e0ddc16c90d71c8e02246dd8dff041a06bc01f80630d79371e2a4816704360f3c04e83c10766371c8d18e1f812a0f3c1bb82d9059a00c401384e906e60fcc123808900c6370c7038e4f035e083401f807d0cca1e0432686ab002e44bc07f828102a2355a6e3c09502ce0f3c274837307e63a0a2a4c21b012a059c1e7837709d20dcc1bc82cd09da111404e82470112063c03180c90cfa1e0438386810ee21bdc965867109de0f9490c421b813a063c0b3821b075e13b42a48dc71cb6476c22d8d531ce2057470f8e7b1cee0edc8e24e7b84b2493a70fcd53048e) (ReplayFast.packedGroup 6 0x4ae46eb818f0d6109ae10d81011b8638ec125818f1109086e080809d1c0e086c1358e130a9237fc8cc83c70e02497c6e9470184a64a9a2a4c2e9215909ae10d8101223e381a10dc1011c0e086c19e8dfe843737e40c7808900c609ac709824f01921a043b886f702021524918821a8a93384c7038e4f079242aa135cdf9031e040470383cb04d648c412c821b253909ae6fc818f013a022403191b52525086e1358dd2820302742fa85e902020ebc06383b3076e0ec48d391211c8e43448cc854921ae476c71b821b1b7d15261d9809d25de36ea10dc2a71aa6059e1418af282030f6c04e86390202173c0b382e91c5a086c2e08a7d06db0834468416787b618e408085cf013a086c6c3810106da48c4945808900c602740b383db0c72173c10d8d8b031e032433f87830d7e1a8c380436d8eda086c1ed86390202173c0b3809d06da33cc0c7818d0a924b82679c10104360f6c31c85cf013a361c08092670112018c064867d0f02199410d8dcf041a01f40448063019219fc3c186a3013a44e23b6c21b07b618e408085cf02ce027467992312516362c0c7876c9b17390c71a8dd70b82435c6fa476d8112018c064867f0f061afc351923107b618e408085cf02ce02746c583d30ed9362e7348d878b822e22679c21b07b618e408085cf02ce02741b683d325c2040410d92670112018c6798e431b8e36d2679c09d02ce04041ed86390b9e0db41e98e3f110b02243c2c063041a44aa3b6d2e70c8a1c066ed8df086db17c42f48e690ade46ba10dc3db0c7204042e7809d19e504060b3810104b60b1c10d91a3051e386a10dc21b06da43448c8823f1b4236ea1b6c08907ae0f546dd8e65041a06448b4421b9bfe0f546d08e7b21a239546e9410182ce027404480630436040491891a324d60f5c1ea92e11bbe032433f87830d461afc944410182ce086c1b68101031e06349708e350a9346a46a4410182ce086c1b6808900c6040471a8db51b42083411f8dd7035e040e94b92b28203059c10d8597013a02240318241019219fc3c186a3170e05bc0088103020215245c285170c1e152c2c1d25b0e9515262ad92971b750db6044806301b60f5c1ea92e11b7638d4125820d01921a043b886af06da150493185b486db36ec03191b91b15086e2cb809d0112018c6fc8dff031e435c1ea8da11c0639ec6e98dad236a06bc5c392970192160c5c2867f0c1e1e0c2a586a30e9605bc3c2810302021db20b3c3db013a17c42f486390636059c2e7821b05d238b42b791af1b0e36b42a3859b18d9086e1ed863902ce173c10d809d00c633cc1b6818f25c2390c27684e90b8246bc22284ef1ba90db60b3854924624a2c04e83db0c72173c679821b0112018c064867d0cfe1e043c187070e0245dc7218dd70b820db444283e7250e38da8bbc1670a9248c4945808900c6032433f87830d7e1a8c33e87810e0e02741ed86390b9e33cc10d8ddb1be217041f5864509de13a46f6454987b618e40b385cf04360c6c04e808900c617c42f492670ade1524064818f1c8646bc6fc4549863617a42f8856f24ce0f6c31c85cf0cfa1a043c087710cca1bdc3578549088a13b472791af253601b48bb51af8b82361a8bbc44500c6373c94d820d00fa00140f8828102ad393e6fc8e29a4e6384a0b3c21b02ce096c89941678436468c0b3818f25c213b4274844509de49d20b3c08900c6059c92880c90cfe1e0c35186bf1bb509ae044806324a2032434087710dee19fc3c186a3013a20c40b780f9002603fc19092bb1a81059e1358167236a08fc6da416784d6086c044806301921ac4952825524aa059a358c08900c6032433f87830d4619f43c08665013a46cc6d4426b9bf2374c95282550d824bc4707421b87b6027431c826b2462086c17485cf19e61ac40c792e11c86375c1e785c11beb38dc2c08c708d630274135923104360ba4945808900c6032433f86810f061dc435186bf0dee1ac46edc09d01124a22679ce13170e166c5c446b187b618e42e78dd71ba637c42e08c710c8a169c6f692cf079e378a10dc26b01b60f5c10d92e1248e45da10dc3d107ae09ac91880db0636027403185e90be6086c1638281051e0a6c23e86b119e608f45cf8b7299e7022403180c90d021dc437b869325ca2e7c7148df524fd2e7e70784531a811ac618d8ded1bc634f416986b108a61a6437e832084370274044806304364944949421b87a20f5c1359231013a02240318dd71bda374c6f1824105a6032433f821b0f0611243808de906d20dec1a68dda84d70c6c1ed809d0be217a431c826b0b9e15bc7278b9f031e06447218d870b8237e46d68e0f19e6151c1e78c6d0b0246f26c3cc710b4e31ba679c0db00c636b46c391af0a8e082c32c4b9f84d6393c06d808900c6032467986810ee21abc5cf82c71c5a0a0490b88d0973f09ac727808900c6032418d85e90be215bc1ed86390b9e02745cf90ad239e372c6e783cf238a47ac73850ad863617a42f8856f1b5a4b647094b9f9c9e42b48e78b9f1b69473e0448063019219fc3c186a30cfa1e04332809d2367083403e9139800605ba856cdf90c8a384a727d267239e38b2679c63901b603541ed826b19e6088c11381b3047200cc18d808900c6032433e86810f021dc433287070dee46cc89c83d91c9e373c73b820d215944e61ba83790722)) (q (ReplayFast.packedGroup 6 0x34846968bc91aa639a46914d219a9e39a46904d2d8bd217cc9304bc9835e022c0318541252e46e41dd86b31abe34b4397828302b2463a135ce031bfe49046a0826b011a480c5e48445066136868da85bd0ab649a46dd8e651a9e3a2c6904d799a2239a469e4bc99ba609ac0d79296820746d404e8d6b1aea35cc6b380e7041a040c276846f08b634cc6bc8193050605748a74103813a35cc6d08d69035e02346b5820d01ce018c10d8d7b19d6040a357ca112346284418d8bc9225a39946ea809102ee041c8da913304aa1abc70190ab9b7e354c6918e8b841a39a61418159229d399604e85e90be64ba410d4dd5a2f64b22357c2d3077202348da809102ee041c07c912d00c6032433e867f0d021e043c187710cca194434986af1b02375472fcd3b1a1a47fc9404dd5812205dc08380f9225a018c0d7801700763454681820d050644ba6c0c09102ee041c8968dd31a2234f46ea8da89793284404e8d7523460b4c1dc809d1ad609040738d67041a44cc12a8d69035e2f2427484ef09da111404e80630642493c8508d76979302746b3820d226609546b481af0772023412080e700c6086c9564a11813a018c06a80d901b60ebc1e583d707aa284410d8d81225a05dc01780f9020e089c72a8bc91bfe396c6a78d21011a0564064867d0d021e043b886650d262bb40a292791b752f2606d80d51b0205dc01780d9179239662ae82009cab49449358dd29c9f28440318d111a7a376e01d92849793036c06a8d8102ee00bc113810701f244b404e83d704360f2c50883af00c646d46ed808b019219f43c086651a4e2f247018dbf1aa637546914d279422370c6ab8d271c0e37560ac8aec97930b4c1d791b5013a0f5c10d83cb1422018c06d80d51b0205dc0178227225a03e40838ddb0116032434087710dee3754190854117922e7a6c0c09d07ae086c1e58a1107aa0ebc06d80631ad635d46bb8d73048202346c04df589da35846988e69032600ec0ac845b1bea3a2c34787810d12049421483371cb1204632288109c8f02440bb810701f244b404e817300c602341de85811b52344469e81590506051434a875d0d0603240708e3fa2f6338a71dc09d043602440bb810701f244b40318df11d1a37d404591230d2a1d7434180c901c2362a70fc09d24f9382e04592029bcb036c06a809d02e60f2470583cf1aee39b40bb8581005e089c6f24e1b875e02740b980631bb6022c06486810ee21a4c6fa85811b7e354c53e8d229beb018c6b08d3114fa373a6edc3af01b6035403180730d0a36a469e808d050603248cb92149bab03a41d780db01aa018c0b586851b8f354c691864f811600ec0ac912687d3036c06a8177005e089c08380f9225a02740b983e9079e193c6c3c1931ac2354c358c5811a79193e92480e9075e02740b980630c9e361c04580c90d021dc434986b100c6151c6b08d3114fb0a0c909464f81d20ebc06d80d500c605ac73b8dbf0d0a354c3278d2287d344b42f4831b01b603540bb802f044e492408380f9006203a41ed83af013a018c2f9821b07b211f41ba837914fa0fa493d808b019219f43c0870725c60f926c5d17b19fd29f604e821b2492018c7468ded1b96357c696864f811606bc14181590c9d0fa692480e9013a05cc0318a7d1b0e022c064867d0d021e043b887070dee0f9495784cb1ac20fa46e74d879be2151c6d44a7da49203a40319243011629f2679c3cf244929f6064867d0d021e043b887070dee4a0a515c4532501284604e80e101d233e48bd8d7691a3114c9408d26910b0c843b6d1630cc9196e04e8d6f1bae024432d4685813a35d46f1865ba36205da10dc193032e357c8968d7a82d7018c046865b259d04068b686f4813b02745158101013a01dc4824101813a086c0b581011c5a0ba434292ef240904060b5911f02011b0603192cc84d7380c1dd8e0e8203040410d816b04d60ebc06280891c0e468c6e1820d142109ae2cb82b7075e09ac8c4876c82d7086c04e816b22461b045c385ad03bd05ae0b5888504b2440a442c16b2142234404e888525de372a468c21b110a4764106809d145505ae0b5821b075e040404e85f50bd238ec8d18dc311a2397c86b8e6d07764b048f18283054e2bca468c21b075e468c08083b9077e39b470f8e7e910b086c1d781011c0e221412c929d25560ee470148859bf20404703816b043622148cc83bb2142383a442c21b02020ee41df8e031c3e383a0b5c21b02d6448c36081df07820ef485088108d83086c89181011d0639fc1e083bd258e435c7364685a33e384a0b5c21b06da375c342816b06ba0eec3608dec8d0b0efc8dd92d11bd90db61d792a51b42489a135ce071ba60954953421b813a086c135868505d20db4515466980c60834334476d9bca094c3b6468584d6086c080825b058e221411e8685223e0a040448dc30536468c6ab92ed25d603fc0c692708d0b086c442823d04d6096c163828102020224031820d225e1acc355872f0f021a1436380c904d206442df92eb0b71221610d810104d6096c88f876d858e0a040318de5012647c41138dc30352083411f91728e031114276426b820215240448063043609ac918926b25a51ac69048dce84d704042a4808900c609ac93392d284d704041358549831e42ec970426b84d6494496b426b8436040413583cb1c46) (q (ReplayFast.packedGroup 6 0x35aa05fc0bb017e08ec0ef912d23d9077e04e8d67047e35aa05fc0bf017602740b981df0b5a38b20efc1df07d302ec896825b23d902fe0ef80bb06e6094c05f808b011a378a05fc09d02e602ec0ef837304a6096c34a8e2d00c6032433e87810cca36042c080bf1b7d0dce89691ed0175077e05d82b7013a35ac6ba8d6703be0ef41d891891aed077e106809d1aea02348b440bb813a018c05d8d6f1bf2487c048912d02ee3754017803101f2041c0ef8e3721ae0ddc1ba8e3501b60ebc1e883c5079e0de432d82272516390c720808b032a1abc06441df813a02ec90f8d6f012205dc0838d1b02b203e4011802f1baa05cc04681df1b6a48c46eb8e550b02390c12c83e906e6065494a8e4086e7018c1b980c887d30ebc1dc8e7b1c690dce03186810ee21a4c93c814483bf023404e80bb243e35bc0488177020e346c0ac8dd5226a37e457686670f0619cc0ef81951c8242ec8bd8cef06fa026a0efc0bb1bf2027490f8d6f012205dc0838d1b02b2375457686650f021a3c33e823f011a03e403180c9028e0ebc1dd844509da390205dc09d00c602ec04a90d703be01bc9188e5504d60fa405b80c504360f3c27684e9237e0dcc7328445059a0de48968d6b1ae635f428183211aee1bcc23d86aa87d3435c04a835d013a0fa48908d7302ee00c41bb83cf10210fa604a80630d2e0fa40bb8dd5006203e4083837706ea0ebc1e283cf06f238a432786af0192022c0438e3e8d5f018c33e86810f021dc438386930d56355c4688e7e8d5717041f3464f80c637c46b0864f1a610fa604e80631ad634cc8648d7d01ce0f0406486810ee21bdc1f491bf059a0c84222845309da35ea34bc09d00c644b46b590c91afa039c1e080c90d021dc437b83e9237e00c416692bc87d302746798d7c84d70f448d141df8176435c04e806303be02dc062821b079e13b48df8e65088a0b3416c912d1ae235ac6b98d67007e0834442807c83bf46d405d90d7012a0d7404e81df233235cc6dd80e7225a05dc10681071a41077e05d91b5020602540ef817700620ddc1f483c5079e4b6a0efd1b502060d7404e80631afa35ac6b391e70782039c10691830cb200340f94103a1ae027403183d1254a46fc01882d9222a35c46b58d731ace43246b4803f01ce083403e86650f0219f435580c923720ecc2a092a31aed02ee04e8173017609ac9188e1f225a361c05d826b2462387c0488177020e3754896809d02e64924081806303be44846a98d231bc600ec0ac808b0d2e16b4064469780c6441a0efc0bb04d648c470f809102ee041c6ea912d2492018c046869703be032234bc09d02e648c435780630cfa1e0433286970b02376c68846978cfa1e0433280631bb634c2135c1030176027431d863924ce1a5c048912d02ee041c1358193043635046b08d4f1aa60f4c27690a122f6116c2e78d57075233646ad85c106fa48ac495426b8176040c9338697012205dc0838dd5225a09ac855919884d702ec93381030d2e02448968dd502ee00bc07c810704d61ac435e81df87760ef41d881df1d051af6900808d012205dc08380f91baa44b403180c90cfa1a043c087710ce2199434986bd0f0a493469d8d0d0132056467080790452464a3c2c08d0f091af60318d411a2a29f46d646b1812205dc08380f9225a391c6fa8e3a8d2f02746be8d6b1aea35cc6b3808d077a1a5c0c9821b23b634ca34bc0e70f09040e05d809d02e6040c9188e1f225a37546c38e1f012205dc083912d24920c6c89d80630d2e1ac46e38de28d6344b418d85e90be64ba49248063011a032433e87810cca02740b9912d012205dc08383c91bca393c35e85811b151a5e70f809102ee041c07c912d063644ec04e817300c61a5c04680c90d021dc434986af0d62160494d92811a611ac60318d11145637b2357c6b11ac11a5e0318de31aa6348c739808b02b2114c90c46959c06374c2c08e1282070c6c05d809d24ce040c8968695043639941f48de48d2b02ec9338103012205dc08380f9005e17a48968dd5063617cc13592e90176499c0818091225a37540bb802f01f2041c135831b2276018c34b80c90d021dc43498e5f0176499c081912d0d2e02440bb80f91baa0c6c89d87850d291a5e2f985e9063611f42f8856f011a39dc6a98e7323d6114c43846959c0649046a08b9f011a480a135c0db044e386a081c31b0bd217c42b7913b013a18e46be8e1f1aea359c2a38103043642842e78e708207023404e8d6b01ce4a8491240bb9422468c3578a11013a040c048912d02ee041c13580bb0326086c7328d0309da116c01d917b1ab6336491591f884d728443578103012244b46ea8177020e368412a80f9236a018c13584ed088a1a5c6d48d3b1a1a36fc0458159028e1a3c34a87810eba19943418bc901911a5e508826b09da111427486af0206024489691591baa05dc0838da104aa03e48da86390d2e16cc693820d22f6067411a8a049a4f380c9208d41011a480c1ff83b11c0d1a5e508826b09da11143578103012244b46ea8177020e368412a80f9236a018c2a09269041a35e48dc808b035e1acc94b872f0cda1a5c5e48d53050605325e4c3b12142349a135ca110d5e040c048912d02ee008c018826b1b76156c696426b94221abc0818091225a37540bb8023020e368412a80f9006246d4135820d1af2) (ReplayFast.packedGroup 6 0xd947184225844a03cc05d923100de18e48e98083046647444c3415180de0a4c0a8436d80de03cc041801f04b23962112c0bb24620db4112447b836211ea1b6c36d0175089604e8cad198218e466883732142173c112436da4620db4077808f013a01bc31c825908f606c41198aa9217e429a23dc25906ef01bc72c436d813a330431d8639046a1a3c850865a86cb0eac1bf898a842f01bc027911882e706c40ed4103865e11e205ec3d51cf502ee05e8d750176085c081809d02e6327210bcd671ade46d41eb84e909da11142778d6b214235dc07583b1013a3274033808d1ade474c6b281ab041244ac0c98d3323b60d946b940bb817a35d40468d6f1ace46d46b7821b1ad6019c6bd8ceb013a327403591d31aca082423d80bb19b505b60499092817b18e404480bd1c6e36d46fc82171c86482c0b690a12176173c07585c106da390c6da85f10bd206346a491db0ade4b2c71a436d813a32d48e98d8f041208fc0339128842f36d46fc809d196a05b485d821723a6363a10bc3d709da111427484ef01d60ec411f8067011206ac1048217031a35248ed8e3506cb0b4c9278320842f08240d580eb076208fc03392910d0105b66da8e41096637e404e8cb523a6363c10481730c7208cc505416784aa16f205ec089031e46d405e8167214205b46df8e031cee39b403383b701d61704064867d0f021b1c701809d198209a48e982091b2d05b605e8167214246d40c7808902da085c1b28173013a32940338ada842f02240c791b502da18e485085cf042e08948e9823306da370c2e08ab286db428411291d300d60ef40c780890176019c8b78cf91b36082423d4225813a32a43648cc4842f097431c90a10b9e02742f885e9195a1a5403580f3107e2e9406e916107a615ba0b6d0a1013a33447098e8323a60ec4075816c82e703cc035809323a60db40414167817a46d40c78089013a059c6608dbf1c0639cc03591d300ce448c6cb820908f602ec67a4167817a085c1bb81670c9e0dca0b3c0930c72059c06b80cf06e6474c11c8173044911ee071912a86e702741b9437786ca46d40c78089013a3344746806b23a6448c1bb80bb19fd0dde071816c86cb024c04e8cad01e6474c1b2836d803e012c8a9822486cb027485a8cac842f02f410b864f06ed085e10b80bd06ca49ea10bc09d195a1a142f0416d9b9e369403382092255059e049863922ce088a05ec639017a024c12a8223044e06cc11c80ef004a007c10a91b5031e02241b680dd07960f548e0816722aa09540498227036602746528a13241a44aa0b3c09d22aa32b205ed1b5031e022404e80bd198236fc6f18067035e193c6f18e03013a330431d8639046a33d40718aa9042e1afc3c1867f0192136c73990a11cda0ea41d98aa31cb60e0419c8e4a817b16b485086830d0a0d9432790a1236a063c044809d194a059c8538ccd035e02f43c186e300da063c04482bb0502054407c816f02da1a921b2d1b5031e022431c82350cae038c5548803156212cc1b2847b1b951a3e04e90a715511a16850809d0c7232b470784b323a608cc5544683a14246d40c7809d1952374c6d48ded00ce0eec259864f013a32a48508ded01ee022467180e301921a0c3ae872d0d0a068c277850909c237a4224833f1bbd1a168e890b68cd31a0c06445ad8b5a193c3344681876247f2334c63b0c7208d432dc3a915622aa41b18aa28bc31784327c04b00d645522f0c63b0c7208d41d486570bc2193c73f46578c7208d467d864f89662aa22f0c37d154516b68da818f011202746528cc5195232b403380eb076211ee0d7916487d30f2406e4377813a33441b9c6451999077e2298bea82e7007c041416d8eba1b0c10b41678bea17a4153809d194a326465a90a702cd040e57585e08183195c0a840bf80da195c0a940bd8d4612cc0b640bb8096455204ec0bd013a040c05d40bd817602fc8bd916b0172027405d82e9017e024412b806f22b20b0c163819901ba0f5c14d80bd1a82065470740bf8176027412b82c7053648c405e918b252a387a04ec0bb017e025404e912d02ee00c41bb80db23d9027605f8095017a02dc06180bb013a359c6b580c11ad2094c1638227050200cc3348376818302746b58d67041a02fc86b8d7306ba02f406280b7018602ec03180c11c5a479c32c91b8818302f405b80c30176096c1e882c70b720a042df86c0817f02ec05f809102ee00bc8d680bf017602740b983e90d2a45ec8b580b8817f02f405b80c3017602740318d671ad6083405f809304a6089c16381a9222502fe106809d1aea02f405b80c30176387c6b4825b058e0a0436080c10b7e1acc2dc85b50e5e0f2c1ea85410df635dc9678d72817b02ec05e81df017e040e13582e8817f02f404a80bf02ee00c41bb80db06e502fe05e90d7017602742f885e91ace35cc6b5820d047e040c716856f0782151c3fd9168817b077c05d80bf04ae0b1c14d923108f616b48ba917b22d6193c05c80bd1a2a339c01d815923f1193e6a0823d1a7916b604e8d69047a35aa23dc0bb017e095c161806f00c611ec048915902ee45d407c819901ba0ebc2d680c90116023434245ad8176095c163828f0502018c34087710d2616b491481448b5b02ec12b82c7051e02746a2447b817602fc12b82c7051e02746b640bf817e077e6ea80e7013a))))) (q (q (q (ReplayFast.packedGroup 6 0x134439a4dbf8a1e14c26b5c409090210b26b3c449085922962ce902c91431674820489f8a9a226e391873c911f1cfc29848818a1e478242fc4f50f9f1ce43c84135897a10ea097c135003a04ba3acc7590f9d21362cd86488f6f0c1422147599b7e226c6b3888f09821edc440884d114a0224046808b0afa228444f85890a221d543ac873b0e5614bc6ab82eb10be35ac21d4dc38bd2190a6b3c08d011222046bc87290e92359c6dfc84d0af622923dbc88108fe21344528dbf111e12a43db885f024235da6dfc47f011202342668d791b771c9439984f49b6b14bc39d87549b5b133427a4da98eea43ea6d2c77522213686388873f0a5e175c21544bb89b212ea6cdc6010c85365e312847c9b1f0c2c6c5c417087d361e18584429b03105c21e4d7b862214fa426c7cf1af6223c0ce884c8b13166c2c44d7d8e6613ca6bdcd7b09261eda6bdc6070112023431587750e4a35ec25b88809af713344404d79899a12da6b5c089011a101c6b54d77811202346ab840b21ee1c9a6bac253058535ce32a87089ae31dd43174d6f8a4a148c01a4d6d891a10ac17583ad07b613e26b5c4b91101066e0cd80dc9ad3129c2854d67913e226c6afc08d0116357a6b2c7770ea9358639387770c5d357e288858a9aaf102c25c4d5384a60b1a6a7c0670df6471c8a191cd001a07ca6a4c08f2551351600e81d48b07160c2a64d4180ae02c269ec05903b534ee69e818d1a7534f669e8f9b032a3f7a69ec193031e065c7cf4d3b8322063c7e44d33a3d21bd2698c0e901c2039c79c4d2d8646349e3b6807c82e30f4c2338171033613921f4c0f707d1348e03284530ede432c0a64d218c02076a68dd2211a2b16b415d4d11807e0c8c3b692529a1b012c0584d05821a48b2681c595075533fe06880cf0b7132560728045192933ee332807c99f314143214cf5807a01f22b4c0310212042c19885658aca15a42fe4cf38a5617f2677c4c319d7180c3214ce7898a190a671c4c701650b8e17182e10bf9338637e832099b7022c123915c99b3452c0f9436586ca4142668c74d0e4e12d2666d14b03e133261e98330998b00e41c08cc1a4a632f68fb809a997319bc38683ea996b01b406e4cb1831e05a2656c49d082e1b82654c2cf064132962228152994300541914c9d87ae2baa64cc25b217d32561c0809a9923130c21e4beb8ab60cc22e6c5cd0c8506260788189073602c25e4c6ff0d0e199437e807d000e0c825cfc5ff0c852bb6229814c95d7096c2dd4adb8852049253ec22f0c85077686381dc945747bc03e4a11809e42d24c5c281055523461678322910b096c16242dd830e190a16dc2dd05b617f2438c055045e0e840594811809a42d2401c73909e51fee07180430f090a960188152853b0a742f782a48f13470c1914785810e46923c1c08723a91e0603391368ef3019c8ca46ab81d61aaa0b5c3b902d51b0611f86c08cb301a432c477181d20f921fdc24b07f51dbe1dd91b68ed7021c8fc4767898a436a3aec05921a51d5e1d992b08ea3021c907407d80c601f203cc06300f101fe031807e82d302240b441f180ce07c20b7c08902dd0c960348324864701a41914099810e02621b5c08d06d50c860348320865301a4194432780d20c9a0fac06703e907e603381f883e7019c0f941f780ce07da0a6c0650299051e0328146829301940a4414b80ca052a0a2c06502890da604683688137021c04d438387be0e0a10ec08b04391d3e036919c8e9b1de43b747418ef21d3236fc7790dbd1cee3bc8740802f1dc400b471f8ee21c7a346c7710d191bfe3c0926e8c9b1e0432646e98f021bfa36cc6e90db11aee37486ba8d3f1ba434f47398e761ce2395c73b0e551c5e39d87168e0b1cec38247498ece1d5a3a1c7670e9d1cbe3b387428bbb1e242ee472d8f121d42391c7890e911b9e37387228e1b1b9c38646f18dce1bc2354c72f0d511c863ae872c8ddb1d7439046518f06194232ac7830dd917763b585dc802f195400b46518ca2005a326c64d002d1bde03392dc8de7187488646e5812643a2371c05921b102ce04780b283ff01bc0ff4371812a0dc21bac09506e9081e0378206840701bc101420180de0802102c06f0409089e04982268443024c11042238126088a21ec6030879055e03681568163023c05840af811e02ba05ac08f01690556036815482a701b40a9453f8c0214fa221c603088510fe301843e8877180c21d44418c06110231bc5ff0c6d05c6048817082eb02440ba421b831e086a364c09d22811b1e037907c8d87027466846bf813a333235ec09d19911ace04e8cc48d63027466046af813a32f2352c09d19711a8e04e8cac8d4302746544697813a329234ac09d19411a4e04e8c988d1f027464a4685813a3242341c09d19391a0604e8cb48cff165411940c180da030233ec04b00da4552339d1a10d7d196e2ca83a28bc302242f046578a02068a198c071066110de21b81348bc305bc10e8d050d4916b639786e486cb40941418fbe82ef0fd41d140c98f021a82041c083012202740bb8023003a44646608cb5011a45640bc917b225a02746568c992422324464a824100ca064c02080990ce61e0c33f8681019233141dd90a11999089604e8cb08177072c8474083844a02ec04e8cb501e648c471b806f0c7618e48e980830466012c8e8805119de) (ReplayFast.packedGroup 6 0x1ffc3fb87f907be143c3f2852f060a1d143f58717024210c2436c7ef019a01ac77c8ef1034e01b40358eb70046006487e886d220e1e6c89981310fd60484753486d80de01ac7688019004a15ec0ed8ec904123b723f7d12721fa21b430e861b0c661fbc889882a90db43f4436905f0aee448c8b09120a2cf113c7d04d11859e34428b2c1cb1091406e7f1820f2035458630e9132a2bb09bc8aac1cb1101208641081eb11314546104820b1db9450692c8264a27708340af8f5ca2733ac40ad8ea0a26f1e6c0378019004a076c3d981cb1fc921b6038806d004600643f784792266101c09891350aee15ec436513580de01b403591351d5e057c7a5513580de01ac0ae815b1d3d21b63cd879d0f661ed440fc26f0396143c6df8617228d1fbe038806f00da0064012857b03b61fbc40f879b0f66072c7d0844f1fc5207e00c802503b601bc0368489103e1fd4445814103963e823f7c019004a076c037806d00d61eb43f7886d03963af40ae8fa0a26701c4036841708f1417e2bb882b20be44cc247885d90ba07ac40c5133903e07ac446505f8fea123c3f54ef181b21874275461f8c3e21be06c84e88c3f187c82f807100de01b400c802508ea21bc7698ef11fa640fc89382a9220e082c88c90129de33bc4893512f8caa0bd2893c0cd034d3bc6037806d1de23ecc437861f055215dc891c82b091240de40f888d03d61fd2415c79b10561e72778c86f089e417c769815d0f3601bc0389037041a411a769c07100da01ac77c8eb9089e3bc2437d05f0c3e3b4c036807108ea448c154881b8fde206c0f5857710dd448e036905f00e211d44214ed380da01c423a806f00d640fc7698fb302ba1eb288cc57b03b5187e82f911900da01c423a806f20c241647e1902b089e18dc30d861f224321bc40d81eb0fdd446606c9118a227036403691132242057488c8fc2a243036483091199cb213aa889c0d900d63964886c4eb1dc505360fc91510299417e06c84a509d6417a875c06f00da01ac01180191da63ecc0ac81311ef9417e31a835320bd371e6e387309007200c3c8471b8e3643aa415c1eb0f691f2e3e58798901b072c40647a1905604843d051078f361fbc0a087d4a20701bc0358ecd2032083c7f04fef841a082c7f75101803200940ed471b8e361cc2877c4091ad643bc8754d6b824235aa03dc66b0df201ec19050f7847e1e0232cc65903e543c62fb85fb038543a62318152a1b706ac86cc24d03e5434e098812b21a3131421d40c78646031c0f950c987ca28ae515870aa17f0084013802d006641fc21f50bb8ac6392a353c0d1019e16f233cc39102d30b641b840038d4e05a400180110cf11a9e353917d0d8a19dc41d8005013142b6259816e8cf308f433c50ab85ce17f2853c01f0255424e12281f8a0fb064c0a650518942142c70190868e531d2439449d7917a04844eb47cb82421f2a820cf631ed2113c7a44ffd80de080401580dc9e571dd439f852e9cb7105c31285fc9b6b12ac370483f8bb209fa3a9c5110a5d17562ea872f0a6217442ec862d220209fa2eac6d50ef609fc2ea862c8e57133439585d70ba61d4c2c2472b899a1cac3ed46d7839609fc36a86d70e5e1c5c29885d7085914ce2eb84270a6520e638287449053189423948158b3620162888db50b091f6e26684b48f4b166428b85848f2b1654056823486c3405c812858120590d7e2cc902c82731cec3b14085810a2014047801b012600ac0ed8593046902163d28795102a20143e38e5b01a6032c04a808f010a006c049802b046e16542c981ff0fb642d4414883f1072072c7fe8fe11e563e9475f836106be079c0f1813d0272038401c915a9f9b046413f4cd999b201f222ac70f0e361152791c4a51cb13c7e7e68f2306f63c7a7e6c37d06fe3f327fac4a31cb13f7e38b842a9f7f023c014801b012204c40c54f9f898e0ea23e3c7c705613e6e0478093046a08c42c98e5e9e73129c21d4e8d8e5e1b52732c08f01263992745c6410469040e31081029d0712f424d8d809cff144429847c78f8e025416480830bfe39fc2628643100a006c0158e6d0b26076a73fc08f0052006c04980910262062c32092be9cf7123c8794e778c3243c2739c409090a10b2738c3630b1539b60478093046139a62a985fc9ccb163c11a4e5f803600ac0ed46618c1a0a1c31786610efd330601c8cc09cb700a49164e598c3a18da72ac251037208020e0c057016506fe0df81c10bf9393e045823d2441392e0d882009c8f14042754e4380ce06ac3264e41877a0b4c2a383289c7f02341dd86fe9c77092c0cb91cc9c6f039c0748ff49c6b05740a54e318c1e19223c3c7870ee538a6846862c9c0701b47014e1f86fa0dec7874e079c0e0aca6b2cd650b0d386e2e28e138cba1dea703c61d1c0d383e78b815d1dfd381e0d384a3055618da701c07108e937fe07b80ef1e2937e61d98d27064d262e164898a9beb00e46f8c37d013537b625983689bd301640984679813219e441d4de5831a03fc0b44de3a3ee026256dc04715b5377e049825301b91a2e21492530d1604921cec39d0166163c2024ddb8ca2199a6ebc0652431375602e853d03b5374e02e80349b9f149c31185fc8ce708f413186731075372e0868154857f094c15f472b8e561e4439487490b3616142e886469b8f420c32347358902)) (q (ReplayFast.packedGroup 6 0x1cae1b1872a9afb132c6be907aa327464c87d53078b36170a982c41723c14c0e203843aa603136469652ff9c36444297ec417093e10ea97dc59d0b854be6268848721fd4bde26c86468973059425c52f585b20dd2944c41725114bce317877d0e72133427952f180a602ba61dc4cd18754bbe0e58a0ca513127c94452ed8c4614a42fe52eb8396285a974c4d9099a312a973c4d918854b96846862a8eab1d543a0854ca5c7017402c8440a5bf163c2e752dd8c0e47d495d4e299c521d4a6b0c4871ac144fe95d913f25b13f7e7ef8744940b072c5025105898e441296dc12108594b662d3860f0c8d44861379120a5af0bbc6d052c385de4b0c38a842a9edb3d6c7b685471ec54b4e07780aea52f12fc94b52b3a5661d12968c4d10c8d4b363918772a597143c304908ea59309bc30b85dca58f18841978472a5871cbc3a952c18c1218b295fc3db0b2e173a855c2e521554af6241848d18854aee28b85a70b094ae602a80b0a56f423487d52b38e2e10c2920c3c524814ac61e2837092e3072c4b852af98f2120462950df85de437a956c40b22254aae1c986428eb315c43ac438789860e1c1e2843b083246fa8f1d1e308e94aa6310856ea54f46fc1e283aca54b00c48df4c3b89a230ea39dc7550e761d4a951c47308ea107c91652a1805e00c411380db237d35f63928d7ca53f37a494ed11503154a6e137827ea52f0fe42854e15824238526b6c48d1ada18c294ac2b51b114a4e17391be9adb131c3ba877d0e221ce46b65291869a142a945c4bf173d444e28b860922254a2630e8472a50f10bc942c7170e894a0e2b889fca503198c939527f8bee17ac239527d8bb610b293dc7750c5949e689e92758ec2170a939c60f0b3a191a938c51123d549be0e58dbea4db36fc2e2926b84121532934cc370b3a30ca931c59b0b4e31f2930c59b0b4e30d292fc4cd09a2303a92ac40b0fb5494620f85fca49f1364622524d80ba076a924c0eb2589491e28880baa48700840ed524187a2173a915c1cb0ba948a66df8b8ea44f009406b8226a44b134427a521f8e2e1df487d521b87e612b42855219860e14fa90bc59b22350c5618a921583a614fa718c59d1c6147d68fa8754a427181c8475211867a15bc2bf520f890e24ba905d1ed0c85432607490c8800709040014cdb831e336a3c2c0e30f0948261e891bea31f183c8c7407b81d201ea71dc0671c7537e60748df89a470654691456987aa15a2902c3b70d5505ae074816a8d83039c36040438086026a395c59b0e5542b60c890ac9cb7180c72d439d81e20e7225dc411097533160728cc4a403091c41d51d58b2e49b23b7c0690edd1dae01c876a9e7312f479c519783764752874c3b1232d2176263885ca18b0434874475181c21d4204ec09d218947b606b806d004e03648df806f23da020a8b0c49f22c106260298188a3ff151c32c51fd87ae095406e51f987be13ca6bcc089011a35e4441465f9ce6197c84051f58eee18b28f8c1b103fd39ce0908e72a3d7072c29851e78c8210ec2f6863686670ccc85191e3905248ba6b0cd6120f5478624e843aa3bb023404585890eaa1ddc88851db842636fc39f86b6a3b300bc00e81daa3ab0a2c10151d18362080a709ce130c61473e0738658a38b17ec1514e078592381a8e1c2cf064946f61e882550b6d196630f8658a12706bc84951bb80b204ca686c4bd087924ae4b0892b05de24ea604cdbf0a62144460440ed81da34328dcc04d216146de2948034a1ff181c87f519785a20dec1b446e583721b9280dd01b041a465a8dac3cf09d146ce08690b2931f25ac0e5898e82fb05f40ba5169898245a22dac02105b2434a2d9c5b301b616d28d8c59d0c921e3436f8741050a17642a6489f8a1e36fc2ce889e9ae70e0402280e507660b3c6b98ca90dea471c32a870b05ea123c1f24d7387020114072848509120bd46b983e498531214244848b185146be16783b30702011464a87830cea04fc8e383209e5718242878f2b0c59444e889862ca1b3151c86c4ce3819a006467180aea35b130c22051a98bca177c23e51a782f602c287fd0ff0c8d43de0d590f6a34b450c0f94e4f90761b1472751a3841a20028d0c5fb054d467e1c78642a33b06542298146a33306743e5519784163fca8cac5f70881464e70985c29de30e7c7785191835607c28c7c59d0a95462e2fd85ef08f94626305862ea2af455c04151779c2644428b9c1af0f0145be12291dc8f0f1e1c88851698b1e190a87bc20921ed448e01180190c0604c2779cef306fe3a5a890c62b222717743b9510d8df2471c2af91cd0016051a35cc6d50d72084a875c5f70bd611e282fc24b251d3bc61d086429a5b181c323485d8b2a02b41d647b98e7213d230fc015000a34b21afc61f0c6a0d7a3d0c50f0a5d0d7e42e87a10c3e036406b806f094a15f42bd85770f761ed477887b90b6e0d7a778c7a10f36036400c8025041613ac0ed900290bb187c25280d900d644323d0c61f094a217430f863501b213ac2bd90eb003200940ed8023026201ac3ec87a11fde3aa242ec4ab0c3d1fae42e87ea9d4f19948b1832090db34cc04d407580ea456a3f7c1db0b26190a30fc57b0c3e21b43f7806f003200940ed8ea71fca083c80e4ea784161f961068ff68c3f1fbc30f83db00e201ac3fa879b06b615f42bd857705d6) (q (ReplayFast.packedGroup 6 0x117403a41e989a20d7a03ac075038d018622e81c700c20d7c03ac4d1099a21a2030c45d01b201bc036887d063a01847d684eb1dbd018618e88010f7a117475c887d0f2e071c06c807100d601840a0813b027e209431188a309d620c40f281e91dc601d482c431d9002117443e8797038e0364038806b00c200640128eb9063a15d42bc88a3113a076c0e588a103ca07a43de84eb106204ec09f900b00ea3b2a450c0d900e201bc7f1845309d63f9a18ec45d063a0ac445481c701b2035c0378623114613ac41885bb11410c76454845d10023ae443e8797038e036406b807100d601847d988250c46228c3de84eb106216ec2ce81e503d204ec09f90751dfa01d618e831f00ee01d27d9c28105613ae60e380d900de01b403584eb10623ecc75c820d1f7920c6268887c88bb117406c849d10613e4e24690e088bb036422e883189d2380a22ec6210c4a1874302845d1062228c412826f038e2194038806f004600643de8131110e04842668e7b08163df47c9938b0e1d20c6302847f038e18bc9b28830a06f12748994edf80e201bc81184532055390e037806d0bf217ac1514ddb9d9a151c76f4cfb807a390c67d4897869a11023facddb00f9071e0e387f49117129470141c7838e222c2be8896911b40dc9a6488b838e15e4446888aa06f0714448c21504652236448888d112b143c30480ba912315d40e3c1c701b2035c2dc41c7a24e22540e38897112215ec44548918aee2234307859d0f4a38c415b8891206e3b560e5889e912301bc03682a905391e96287878b0f1a1e3c39f87410cba49b20e3c895038e2234304862d0ee6420c3bd865d0e861dd489e92731c62065c3d2486b8b26465429f47a580c2224426fc59d0c121e9428b858725f64bfc1dd854d035e4f320e3c89500e201bc030857111163b54954886b112244443b990830ef619743ba913d0e7e181c288859b109a4c2473f92ff0b0e170c0cb84df038e4f360758e4e9dab181c0378571111601ac286908f1122166c97f820f04123b529e5c6230add4f262b58c40a43712fc90d489f8c1e227a03dc3b300f54e3e056938e82ef130c0bb43158b2a0c526bdc5911af5010e0718042a35f04140a945b585ca16d289dc065235d4436032910c874f082c89d43a5874e19041d247898a8e1e2486c53c7809e43e29e2c73f0a6947ce07b91f2a7873e2c77081591f81028605082388757023c04a83aaa4a3497c928400381c6000a9e0d16d0ccd4ba68b5808298cb033c0d34c1ba5d2306c63253bf89ce0f62998d23301054ca63129330a4ab4ca492a53bd89262f7a05cc0b90d454eee18883aca7734e740d353b7812a4eda94fd2a1253d35160178d44a76f0b6401a452386ea148c16c853ea76b03ec0a353b3891a24029d8c253044d4ebe2c0821ca75b46fc04153ab85ca0dc29d4c15305454e9e2f98642a74b3b84821820d205121be4378e02a747096c2de53a1a48248ca7f7c62324be17f276cc03b24a53afe76c8ebf1fde3f829cfc2a3022217f29cec0cf058549463129250a4bf09d492f539b851a17f276cd39b1db1497e13b8034988309641004c1b89a23102584d25f18352c1e58485a7160d4e6e10782091d994e66262907f006a049c21e4f9f815a3e7a9cbc8290c4a4d3e2fd829e9837304426c8c1a92834d3c4a584d912814e5626884cd14d93b6680c8fef1db14e4e02d8130a723042408585fca71f131c681538d8c6a41529c5c5450bb9198e3318d2ca713130432153878032009c035807106320d6a534c0bb14d14e16245893a92d330e44b4848518b54e0e55b849111b10e2e1c58642a70348b423c537f89820c141f986e108861064260850b0306430c1d2537d842a0d742c542c5819e0b129bdc2b505454de62888584a6ef0f44946537582823f029b9c59b1c3643ea93ac73f24e94dc69228708a6df0344276536da28e36fa9b5c4c508794da62438c12a36f18842fe85278a4e46da0bbc58d060a05da981c2eb26054d9e1808440a6cb1df439c8daca56f4adc2985363848203ac8954ad995b2181c28880bb14154d8624e8d808e9b09bc309874ca6bf16341d6535da4460f929adc0eb0ce54d6637486708e771cec9a64e4f847a393a890c60d22414236315908d1cfd1c86248848312811386334872109c14a3604a928ca6af127c6c0507b8902437a6ddc4891b7641ea9aac4c525f94d4e0ac8fba9b8f18442cd8dc709e94d4626684d1187d4d3e26684d1127d4d362888586a697281473f53498a2e185c2cc934783d615329a2c3cf09c942ae1e890ab237d4ad61f692b48e531ca42c25343806610829a0c2ab1e450b8e1718330a67f4a1429a533d88ee11e41e984e8a677014c0984455881211528fac60923ea1e9299cc3d709c94cde0888154a66b4c94279471b8e3613ca999c3cf24654cc620e85fca65f0f14919532d8b364bfa995c35d05d60e8a8a4d1490de94ca639387131a114c9e2689272a64b1ce43b453238b36184c323510f8c0e443c9845321879e0dc298fc77b0e86153273dc1211cf5239624788e4a63b193437582f6a637062c07780b2a6330f7c9834d659aca18b298bd0d708e54c56266875ea363184c8d8531384de183414250a3a45e428a988c4d121dd4c3e28b85990b0d4c361ef84f8a617032c0d352a7a54e0eaa984c59b1a59478620b84c523c1) (ReplayFast.packedGroup 6 0xf041944e69835a20ea2acc5591cd111b645a88bb091a2312230c4910926308222bc46108ae17f2233c46708da442a7f8c56b24c9239646e88e49fd722b4090898c9f23387c7c84f959fd63e541bf8f149fd70e041bd8f129fd33fc47f482411fd53fc611e82471fe1516e120887c945703a451591cea8b332dca0e8cbea7930f549e441738c0205ca9e4d3c90ad600cc1985457889e24baa2ac05d063133060708cc0a8a7014c099541d80ae1804301941ca8a30dec8e78581289f1c24922836aa83b0b64a0e52958bfe4a528e7c37b239d50c607483eb24ee494a63cc92f15bb18042ff8add2862120c63c81cb15052b7630085ff0c0612042438adca89b38642298e26a81735347308d1f281624baa25c5ff055a32baa24d22307cd511e2ff82b5195d0e361c6836ea7cb03a49f2924b1b2151166eb910d2887004c1905441917e04844ec543f822605d2a1ec38f262d50ee0828130a8731024241842c862316442618311075550de18593049b0f12f42538d868e530d8c39484b4a12b165484a478580721e123b7c0cb003642d2080c76f020242b235cc6b904fd1ede25587b6a5cb163c5cf519589860c448ca8d7a902b4b943a943a9875a0ea4175835d102950d66da830508324a9a6cdc5931b3548562c98317242950ce6fd83371bf950be1778752a85b03ec0ca8146910b0b2444252ef81d2039c702527b81f605220fac1ab041607d256ecc31039629aa41cd2ef15b90e161c288390a69308e3008603140e072c565492f925e50bc248849302be18f4611864f23a650b4a18927b047218044c7527b8c9e17fc0ce927b056a33a41ab83451c4235cc70c54318c02180c61081cb14c150b6079942d2861308e23f892f285e1244249815f0bbe17fc30185e5195e0ad4a199435033a3044611835b214211ca611c6030c02308453081cb065e4b2c6115435925e50bc2489434a86717fc497815f195e0ad4a178491092650cca1ac603135d50ce3008603033a308453081cb286550be090942ea867327c0eb805d03b600cc0d98795063150c685a91d300a23642a17c6030bfe2dc2a16c64f23a633741ab83451b3235cc6c9527b8bfe067415a8e1706a232ba497c92f0bfe2442497c47f0bbe180c2f2942d24f6233449781cb285e24ec9658937065e11cc2648603221e24e2a17c603119a072c2ba92cb126d49ee214842524f650b63008908a8570cf4285527b8c0e228493d54298eda202aa13c27d2595451e8a3852ea34b1bec0d5823f23495096126823f1c21508e0d59421847e07caa0fd1630dd550761c88318a8370e646a0486d81ca202c1be886ca833064c9da5417866e385aa0ac0e9249541462719050a827308c2498936a8231234248895493bf04844ef540f891a12444ac540da45a00bc103540b889e112c73153478c2e4d1a6b2c5170b323592673c60319cd502617291bea71b4e4401a506ba71a41aa6d0cda11ae10a5e2fe856f2216095c14b81fea80f130c188843aa4a3494401a54058c020b741d0859303813ad6031806500d23ad2824c3b3076e4122a01c1b11a7934b62668d2ca803182c26590e2a7ff13040ba4efd898a3bf29fec1cb14054fee02d843aa7f3166c2c353f78c1a18b29fac6530d96098a9f9c4c508814fc62ce860f0ebd4fbe049825523e54d3e2f6934ea3ff0f048ff53ed81c201f29f5c255044d4fa626184428f130f040d582cf0f114f9e0e58a9ca7b300f49ec53e5807a494a9f1c02f025503fe07f8146a7c3431c69e4ceb897a33aa9efc1b906ed4f7692c8262a7b7155c2fe53d9841e01e28acd1590d054f5e2278494a7ab0b4c1dc8322a7a700e49294673835a19ca9e8c08b047a44aa9e7c6f10cf54f364d0897b03d627d29e0c1b904a207fa9dbc879022248b29c5c10d02a54d960268130a6c70f3416f83308f03003c00a8780a62f0b64990527980ca019c14445a38b1e08ca26ac5a309aa191a936c10502a9499612c8204a44b1c44739521f81ce450403e44f5899613d28e7c3b107cd2b4625e83ff1ad12b262048483243e10b246ecac911ba123446d48e595a223945704ac98926124456451a38b3649d473f4eb9a0ea3ae209cc5c3027214ba899d0752109449e2cd8e2926f20dec2e15075856e0b2a7f3c4c307593bf683f843a9dc70ed40cb93629dbf1d0c3c742b9832e0ae44464ed3883e11e275cce3123ca36fa26fc59b0c0e145c88890850cc61dd43bd8197227a1d0c32e854b00d2137a446c0eb076a44aa3a4c5110e5e1d24446853099f749e42c24aeda1864c5a454c05d276d228e11f91ce91431cfc388853504fa10ba44ec3e9078e11ca43ec06324c921e688582028d9f03ac13283e70e1a1b3a439c16f2782494a171d19706620b8c0198295040521a60ca844b276921061df8ca890630ecc2278ca8905f024c12880dc90170ee416983208d1700ec3454801832a2bb23cbc0e700f9117626484f483d3082c67d407588ba07a403a81c708fe46243be8739244901d60f4845d08fe071c87d87730efa420c39c880b00ea43fc279859707b64b7c43c930910e507a63cb884103d2071a3cbc87d00ea0d7a22ec82f00ea117406c84eb1da60d7c0e3806f0f7a122481f91a3209d11760e38487063b184487041ef83de1532030c45d063a071c030860521c1117622e8061038e121c24987ac863b)))) (q (q (ReplayFast.packedGroup 6 0x884783810d1e020ff478883d3079a0f5478c8f131e3612cc2c08a7a87fb15b478282c504423c1c1d78067021a3c04044837701f20ff4703cf1b07ae0f4478c8f130cd30644334917d21590ff60d783af021a3c041bb90d90a8e1ad48b986fd0322534478c82d3079e3c4a162c2c51d1e039c78442c5a97651ba110c3fd1e1a08847858291058908861d7856d1e0a019c0868f0101120ddc66a8cd30cd247348be91c729363c6c70383cd1e22151ca6882cf1e1e00c4017822106ea16548cf54d1875e0c8a703c10d1e0202241bb83af0ada3c14033866922fa526c78d91cd238e03e478990ad1e320f4c78885471c0d526e07c94d087fb043478080f92936535c8be83fd29a30f5c1e894db1e310ff6a4d8111021e3354669855907f9336e1dc91bf1e250ff6018949b29a20434780856d1e0a019c014802301ba0ff407c802f044e336c78354dba15a3c4a1fec3fd1e320eec2dbd2091e250ff6a6c8f1107663c541fe83b91e250ff62db83fd26415366237947aa9af526ca68810d1e02063c2b68f0500ce0224088810f06ee3354669866929a63c64a6b83b307623c44789846f0aca4d8aa6bd49b021a3c040c7808906ee15b4782806729a219a40148023075e53566ff80dca9a70ed41df94871e215346011802901be52ec06e83cb1e29526e01180291e36534406f94bb01ba3c541e4949aa9a33c6c0868f01031e15b4782806706ee00c401782271e0e06bca68821d0b023c4c861949aa9a302241bb91df246a52b61e083bd1e22435c789456da8be52b22b3c5670ada17f2a67c02f040152b601781fe86ef533c11d802f03fe533c1bb8f1b049e52b21bbd4cf047600bc1bb54cf9e0a0914783823b005e089aa64c4f1076a52ec38694c8a98f3a3c27883b529760cdc787924b0cde1c34a338770a36706540c881971dfe3c048d98f0ca89f018c27883b529761bfc383877128ce531a22bc1531dfd06eea678cd519a6119c78c81bb037a115c78b84f11e3606e478383371e1e435c1db83db1e263e54a63858105a2513aa67c03306624d8ca3d83af07a63c4c78d8f19299e3c140dc8f070b020d041a283371e2e3a3c7878e1f09e20b44a278770a99f0f4c78c83af06820d1419b8f171d1e3c3c70f84f105a200fc3b890c90e12082c9228f0306d606cc2c08f06a99b0edc12791cca99708343cb54c9a8ce0f92a63d4bb07b63c4c7ca83b107c9530ea618f05298b51cc78454c3807e0b3c1e0854106461bf433791c700d211fc78480e7041e494c7818e0f22fe0a4c78693c1058a091c78354c19e1e427478953af84924ebaa5fce551e0944368868320a97b492ca5c54bb81d252baa5cc3371e1d52de01f8f0ea96b0d6474754b3867a3c42a58c0e7295f0db474754ada8ea3c32a55c563040152a61da887ca93b0efca4e54a78c8a3c6aa52c3c11e35528e865814aa943470c787549f86763c52a4ec453064d526e3228f18a93315742db5497a782022c7835495850207faa49c0e910f951ee1ea83309c0f0b4c191436d868a3c44784836d076651ba1b6c3511e1e0db478293df28f632a470386fb1dfe450c0608281292606ac0f882091e11524e8e98f02a92315041288f0700ca091c8e38563064e3c42a3bc2591e36036c322814d89da3c62008c19300ca0a0c0a691cd2406194c00881f8829b002c006814ca19f1704075823b04ae094c7828f0728da51cc781916f219e51da924c5c12491523e77f829b1e19452e8a5807c86cf0d9c275548da45a3bfaa45c44508a639a271fc195032238faa44c46f1e31521e19e8f14a90b06fc11342478116091c8e65481a29607daa3ec3b307620edc7888f131e36156c9b14dd385b6374aa2dc1931e160a4c77f53df847608f411f82431e0e3c149ef8f1aa81b08240d5823f01d60f5c1e88f191e2602341d9806928fa1bec8e39143239a07c40ca8191050238fe77f8d051e01372e0348f0901d6083c01e807d0cca458c8b8940d1e0a08fc0d5824d03e23c6c14083d707a23c647898e3f101606540c884451dfe372c780540d9e1203ac107803d00fa19bc386866d0d9a19948b183af29021504a418f1b07ae0f4478c8f13011a202c22284531dfe50349c5829b1e023c340c7945aa9073c2410780eb048617041325481875e03ac9678f1307a23c6c2e091b5a36a0faaa3fc03d28f139a60aa8efe9c0f0db4782823f06b20d4478b8f0f1e16474c78183570356082478a88310dea1bec8ef914303e20a041418f0d1cd20b2415f8f0686db381c1b68f1a9c0f3c2407990b506a23c3ca3d83c100420d6478b835719523c548e385c101d61c2c1f383eb06f23e542788e06a8fb202ca3dc44528f602fc77f547b889e0d6478b547981d201f2a3bc20904c9517e1498f0aa36b0f043ab92cf064e517c78984d3236a3c62a04c3cf281151d61478f0aa2e7022c8b95473841208347818e8f28e351b4a37c3571e2951b612691d31d1d51ae2a383c1238e194c191801521b10936075824d041a47fa8d9d1b31e153366000800d19b151a64c58f0aa8cf0de41b7528f9dfe383c947546599aa334c32151b58b8203ac1d994650646471c38583eb09de46d2a32c2cd2185518e1628f0aa8bf090c2e0945ea8c3083c781545f801e03ac1d9806915bd381e9908f18858b48b408681571e02063c78682c9058a381aa2ec547059e) (ReplayFast.packedGroup 6 0x4047808115006200740118029005e335466981ff0402155c7f7420787ae391a0b2c0230052037ca5d80dd07923c5208bc02f022e3c141038257292a045c782820704ae043477f819502923c44229837701f20594901808b24623c1a0b2c02f02c9081e162820682cb05942a08200840f3c340a48f1101f2043477f8207032a114c1bb920302e2529a103c1171e0a3c24a588281021a3bfc0ca81491e22114c0178203292207fa08bc1171e1105c60188206822f52bca58810d1dfe06540a48f1108a60ddc018820d022e151c78d8171040f02342db4171821a3bfc1bb81951e160524788845301f2375c9018e0f05020a0c78682c924b9045e6a78781065104060148f0902e2008ca58810101ba0524788811703f30ecc6ff411783f23c347848171022e0a0416341178112045c782810d1dfe063478494b1040e15040a48f1106ee03e49018779089e0834a5a8f1683f33c2408b8f05021a3bfc14181f88203040478d810d1dfe063404481491e2201941bb83af07a20f5c3438f131e321bf420f420782023c6c0868eff031a02240a48f1100ca0ddc78494b1057e1a1c37e820707a20f5c7898f19083f0b4c2298320840f040478d8f0902e200a40118206857f3c240b881011e36008c01483af040f1a9c06e41f982e252c42ac81491e22008c01483af076653520b8d4b102023c6c0a48f110062036c12d8f0d19b60afa080c1171e0a043477f818d0112052478883770a8e0f040808f09296215b40b88e8f05061594786410182923c4408b8f050a8e043477f80f9004600a40fc80df2976037478a83c9078a3c640808f1283f3052478883c1022e3c142a3810d1dfe0634044806506ee488434391430dfa05c478494730ada43647478015000a0ca40a0918482e3052478883c1021a3bfc0c683770112019434386fd2442450c08b8f050a8e32840fc416582923c440868eff01f2008c01480df2976037478a83c9078a3c646918f12822f0b140b28171022e081c12b82bf1e19081e0b894ce822f0524788810d004600a401783af07820efc78d8f1904b2081c06e8277022e107c9b74171805e05c412b947503fd05c616285411e1a157478d817102923c441e08559821a3bfc044818d06ee019468d42bf821a3bfc044818d01f20ddc032923522da32c20b8c1491e223c6c1e0810d1dfe0634044806506ee03e4018802f05023c24a5881ff246a1a1c06d916d0dfa46fc78982d3215a0ca43808f1882930d1474781710a820524140810d1dfe0ddc2b08f0505063c347858559016e04f416482bf1e0e3c240d7820d03e645c433280808ab315847828f09068a3a3c2ac81710a820ddca58820d19b2460a2b2c2531e123c1ca58820d22e515862b181708ab305c419e8f150aab0edc2ad8f1a87fb16fc2e08c9d1e350d9e01f94bb14560f9ca338f1282e30524140810d1dfe3c2c0b88f050506262c7864171805e080a0a4c10d1dfe0ddc07c8149075e0f4c1e683c71e323c4c78a8195011a52ec901844b06823c5a0a4c10d0292157c33583451d1e3c240b88221a96252f20a6c14d00f907de10694cb029b00140f84149821a3bfc1fe8f0d044202dc0628195031a3c647808f0906da044c08a8e8f029a3c14106814903ee521a0a4c10d1dfe03e4222845b1c1e05220fbcf0906ee00c466a8cd3066215042b281f71e361ad42e0870d06cd053612b814c8443043477f80f904410ff60868eff01f2064c110c14506da3a3c0b8c3411c1d0536014802301ba043477f802f19aa334c0ca818d1e323c040b881130ace0802088d2030502080a086c37701f200c40868f010112053411083fd1e3609647848f052962019c08885551e22536478c92091e2642b41dd915e8aab00740a680cf07fa3c6c12c8f051e120ddc85a8e8f00ce52c4110810d1e0202242aa8667246a0ee41d98f131e2a532c84e94b68aab05341fe8f1b04b609547868f0704b23c140d791df240104461fe8f1b0222043c66a8cd30ab10ff678483fd1e0a00bc087811119aa334c7858293040615849ed43fd87fa0834a3985e11d1d0ff6a588221021a3c0404483fd1e320f0c2aa8e8f0ada17861a28f108adb52c42a390f728e23c0a2aac22100ce0434780808906ee47348e3922122861554788854721b21de400a8281065211140ab455584420434780808906ee21f401f94b887fb52b4a5894af0442019c0868f0101120ddc8e6814d01b600c41fe946b1e210ff623783310a82460a110c14d01b6033c0868f010222043c1bb8031004600a405b8191031e3c647868c9906da095c78d8e8f1e123c14106822123fe3c42110ccd519a611bc2aa8330829b05347898221254905361fe8f1b077a00a4011822101ba037c2b68f0500ce04347808089021e0ddc07c85e11e22053486e86691e3105361fe8f1b077a00a4011822101ba037c2b68f05021a3c041bb80f9233e05322f0c3fd1e3615b478285470bc200a4011822101ba037c2b68f0506ee0ee41b686591d1d467e03380890cd117862b68f050bc23c441a2917d9d1e381e1068f088bc315b478283fd298a3c6a1fec2210222043c66a8cd30ab216f2110c56d1e0a019c0868f0101120ddc07c83af058a0ff41108f11298a381a110c56d1e0a0b141108f07035e0434780837701f20f4c1e683d51e323c4c78d8191096616042f043fd858a)) (q (ReplayFast.packedGroup 6 0x19943298005010205040f841158326045478640d380523c141b68e8f1e12083411f83b3296219642a0824d1e360c6c08080d327463c3208ac01119aa334c0c681951e023c6464e85c902fa190a069c0291e0a06bc04583b306da3a3c784823f041a52c4031801101a647345e48653088a15640f840d387660db47478f0900523c1411f820d0022064c77f80d303e21ad48b886652996001c0a9844519c1034e0c98560805306ec12c8f1b1e1200a478a85c1076e0944783808b04ae3c3411d80d300de52c41b68e8f0cd23c0c0d88115022e3c441108f1902960cbca3b422186da3a3c0318011032e52a437f80370e0e0b7a08bc3b729620db474781170a82474411081b100de0db47478011006e00fc01a8f0f05fe076a08bc5c10bc2099208acf09037608ec1288f0700523c5404581171e220d9c08a411786da3a3c2b1846702963c6208acf0f06da3a3c7848f0b296206ec11d82591e36094478386691e0600a478a83b701b6018c18d82cf06b604548e882931dfe0ddc8e38321088a114c7238f18822b0db474780630022335466985410aae1d5c08a91c706ee3bfa014c1bb04a23c1c12c8f1b04763c24a58836d1d1e19a478180291e160cf41a983491e223c5c78794c3022d00a61288f070116095c78682591e3608eca58836d1d1e0cf41a48f111e1e0f04167803f00fa21f4332819722c600a478c83211e26140c22293448cd300f410781ad00fa159e332821910750d9e1b68e8f041e3c0c0d88dd48443516c43e41bb80de3c24a58836d1d1e018c0dd8f1523363c4c04683671e2208841dc82d3041e04347818f0b1e36392c8bf91f10526090c2a08f0d1dfe064c8e443678376521a110c1bb1e2a01bc1108f19079220bc06e8f07021a159a110c3b9011a06ec78a8f0929620db4747810d1e36090c11091cb10fa150401e8e4b1e0506ee784836d1d1e06ec78883670a82157478d82430b821784132820f1e063c2c8bf91f105263c3477f864503263c640b58f13079e4a32132d4b106da3a3ca3c80070eae1bec36682648bc317041d9836d1d1e52c4332866f22c61c348da436783763c44784836d1d1e392c781803d041e51e433686cd290608041b38ffc8b6f08f413241bb8ac606ec2b183d51ff915b678682832919159e78d85810ff9159601f8a2a8ac30a04a318efe8ab30a041418e688aab13c465c947888cf0cdc78783411e2e0db474791b3289d073e10581ab007a51e40e786a90cd907d60fa8457807a452a20fd10b04010ff602890b4871f522477f42df806a0b5c16f8f0f239e3c4a0a6c01102a504461d988d082033c4478281011e060e3c78d824d295d040611f806929760ebc008946d1e360f441eb8f131e320234169810124421bfc8e691430cca471c190948b08920a040888f16820300440ca8eff06da0404747880b0df61bf48a1866f04a605321c7c0db281a372c74743679e360f5c78c81a900d252ec1d781b91e0e393c110ce3f032a065ca4741bb837652aa0a5c34107a633546698f0906ce0cc4222846f08ce3bfc70782210cca45e40a54377a976095c12882591e1a3c1c78d8193011653320a5c20304020a0412b814b03263c321b3d4bb00660b3416b82df1e1e3c4c1d88e5518823c1c78d85c128a10ca601e80df00fa083c78442c588fe004470790b31e150afe106823f296200448f78653010207dc7078253850248b2103c20d047e52c4031854119b2155437f41719e1e00fc10683fd14563c4c0b2c66f0e1a19948bc847f041a08fca589363066e111478794c91e3211bc77f81491e1a0ff40b294691c690596062836682933bfc0c9928e822f0f0412194b1022e3c1c04581491e0a51cc8ff41499e2e45fc8e88f0d05263bfc707844f0326511208bc2432962045c72a94731e09045e8ff94be822b054c916845908ca4e6a086cf0907960db407b8e8f021a083478282590aba3ff2086d4b10b960f2c08681171e0e199408a8f0504b2526208bc36d1d1e01f401f83491e1d0456008917122de1bdc2a08281245a3bfc1418aeb1e1904361b68e8f01ee172c1e5809304aa4fbc65a80711dfe3c441a98f171c1e113c040876d10163c4c8de8541213a5282080c011194900a61de916310161114034808d1e120044a5886ff0326115a008c03102923c4400883af19b50046103801100523c6c0b881171e32059408a81011e0a0524788810d1dfe01941bb836d1d1e3c245e482530df61bf48a1866f03ee04f4040425382923c440808f0500523c6c08b8f191e12081c1b68e8f114615040868eff06ee019408a801102ca05c45e481931e1a32742e483d70062202c1908f13059e0dc4787838f28c9081e0808f0506da45f2014cf0902923c440808f05022e3c64008802300520db41f48e8f049a3c52008c11502023c140a48f11021a3bfc1bb82c5040e3c6c2a380111e1a094c7848f0728e6433c8b78f150d6a1bf4720945d2981081e08a81011e0a043477f837701f2096c12a8f0d1e0e064c1418e0a822b0524788810d1dfe113c78b844502023c1408b8f19004600a41b682071d1e3c6c08a83e91e2a0934784411581b6391a088c14d296904060808111022e3c6478494b1021a3bfc12b8f0d0326036c38094908223045c78c810104a23c1c04583771e1252c40868eff04ae3c340c980db01f200bc38081108203) (q (ReplayFast.packedGroup 6 0x17a485743678c22217c968432987be170a16fc73f0da620fc29842c585de14ba15fc31323590a562e9842c84cb165411c425980620084095425382422772100cc29040212442498c10849b5044a094221899636ea100cc29189630a42478c1883f330f42688c5e83e34d4463141bb8376256c49e84811291077e9e181df1e9e057c75941df82ba056c75141bb83761c8449941bb891a483a0dcc91f124612344964171a19a13aa0b2c5ed0bf60a820a5d2bb0a2e1d520a4c2430ff5051677c8efb0c8a3b9a09cc50f0271045e18293e8822b164c29f410d85d60d749c741018bbe370a014c0f1015d00462ca8f9e801b17e42f5829e80170ed40cb86fe800f096c06e40058966077a000c00127be3c22000c0070052037c1b68e8f0002002c7888011000a37fca3e83b5076e003478c8f1b1e0a116c0a48f0b110a3c32002cf0906da3a3c1068f051e1200041b68e8f000a5182008c00105020044782810d076a3c640058f11018a001c77f802901be0db47478f09041a51f48a7845b1c1d00460058f11290e00360058f1106da3a3c1da83b71e323c6c2b5814a801707e40144005836200a4067820121761574a528f108003000400282c91e150016000939d00510006784802901be0db47478063000e3bfc7868193000a473432986ff0cca0004782828303ed0006000836d1d1e002c01e8f03036200a406781fe801700040038eff1e1a064c1b68e8f00c600a406f80050dfe199406791f1028a3c0a002c0011e1a001c77f8029019e0334008808b011a00347838f13000a3c0c0d988a91e1e0404005866522e204548f88f04822b0a0c0f841018052033c1b68e8f041a07fc782400b80520db474782071bfd001600080071dfe3c341b68e8f041e001478282830fad0016a4b80019e1a00147828101022a3c3c008808b1e0e06e40468f13005203344548f030016000414080071dfe064c06f836d1d1e3c2408b8e0f028a19948bc907d088a0cd478888011e3205362809344828b0db4747820f0052037c03e4117828a45349ec41159e1204040468f1301163c1c0148dff022e458c0dc8029019e3954a558114822f00a40688cd519a61c1c72a8f0b0aba155c311828b1e3617f43558379275504060038eff032600a406f80cf06da3a3c03186ff239a19948e3810d02023c247878207041e3c0c85d8e4b022b3c442a08110821b37fc0144101800e3bfc0c9836d1d1e00a406f80cd0196004466a8cd31e123c2c145829502023c0c01e820f10f904060d88dd2800b001c77f8f0d032600a406f836d1d1e0014703905e81a719ac92540058502001c77f8f0d032600a406f836d1d1e383c6ff8f09041a034c78783351e220014000800d199a532a069c03f040e21f4332800d22e207c200ac4a50569001e0a680071e2211bc78c84631e2e0db47478f0901a63c14106802901be0afc38580151e2a0ed427883e507d60cdc70f85c11e1e3c4c78d82070ab6059200ac0f70051001e78480d31e0a08fc1b68e8f041a053422280070cca458c8b8810d020207cc00a8324821b053422280070cca458c78480d31e0a08fc1b68e8f041a45c40088f1507660c8400a825303e1001e008922d06da3a3c78480d31e0a08340a684450052037c06680cb0022335466982810c4a001c78c8469065201f4781803f0376431c6e98f0e800f08fc1b68e8f041a00a41df8dff28f207dc0038ce10d69034e008945f24590206243848d175d00a60698f11044200a41e991b31e3100a611081171e2a034c788807100523c14784836d1d1e045477f8193031a06547868f011e32377c0488c991e0e3c6c2e08081021a1b02040c0d31e220db47478f0900523c141068221022a3bfc0c98f0d031a3c040488071032a3c6464c8f1b022e3c542e0823f296245040404115822a0532040c36d1d1e3c240148f05041a52c4040411581a63c44197824d1e1a088408b8f1501a63c441b68e8f1e1200a4782820d2962045477f81951e32116c78b8e0f01020cdc0b84115849a3c3408b8f15022a034c78880291e0a3c24a58836d1d1e118c2378f171e320b1427894c7057e3c4c38583e5066e387a126c22101a63c440c98197071d088608b8f15022a034c78880711e1200a4782823f06da3a3c10694b100220884783824d1e1e00fc103887d0cca023400691711e2607c41e682811bbe15b2126c0d3066e3c42110c1151e1200a4782823f06da3a3ca588063011647341b68e8f1e1200a4782820d022e3c548f782071e1e034c7888335057d081e01f947883770044916828d1e15045e06994b2822b034c788948703763c6478480291e0a08fca58836d1d1e083408a811702923c340698f1100e20edc1d88f1b1e26025464c41bb9e1200a4782823f29620db4747820d022a045c0a48f0d01a63c4403883b507860eec78a8f1b1e26096c8cd411781a63c4408b8f19076a527a08bc0d31e220cd422d8f0f293e0db4747803f018a034c7888f0900523c1410683b128f23c4c332820726c504560698f110022054c23794d31e3104361408011027a5232080c5470219034e0698f15020204360868f1a82030db47478f0900523c1411f820d296247fa069c31b1e1200a4782823f06da3a3c10694b1049a04041d98f1b0cb215040698f070126095406e806d1dfe04543c9800580c61bfc8e6887d1792) (ReplayFast.packedGroup 6 0x1ac3e681411f5a3acc1068fb68f9b00540ce87cc908b00540ce8798902f41f483d87bb102e380c2649281108a1ed240bc01500de01ac0ce90a7102e428c8808ebea14f01bc03593a4a147008c00c812b1b0d41f63de907b802a0064036806b03be008c8335069833a005240bc8170f5a120c3d548598fd621648348818a0e701bc89a8f7aa0d30054037806d004600640a08fb1226a419e0ce812a9f074d4c7c150059d5e08247564ffb82be05747a64fab84163eaa7fcd1710cca532a7e4c3b306413c7e2c98ce6908b01c40368e0321d613244224ed1869a14fa650cf1f1f910996056826490a702dc92948519a7a453407f484f8af24e1a425c07100de01b46508d96902f124424588588fbf10e49c9451b8c3618da14ec4a5095a01d200ac01500de01ac00c8025053a214c2bd87df03b63afa14eced11096146c428801500de01b43ef92c10ef61dcc3a19083109e205c14e82b71c61213e28d88512692213a7eac60d13153b4600c80250ae21f7c0ed80150f5301bc0358ebe8a37146c2ba884a8a370054038806f0a361ea47688ffb1fc2151c8024ed18af245943ef486f87fe173a3d4c019004a3fe228dc06d002a01bc3d482b7053a146c40b48438a1e4c7a3d4c5970f511f2625e850a8f534214833451b802a1f7c0f585792202440a28cc5190a3500563d487c920d2005442147c990de01d23d4c7a920f61f2415a4acd841e3b42424cf1f1f8d1f262df80d901ae01c40368577095a212c2dd8acd0c1e167442190731faa114c42447a9a0f611fc56688430f521f22424c57b10921e943ef4acd80e201b470190eb09922b3442985770af61f7c4258a2b10912b36422928110952116038806f159a4aa23d4d07b20fa21143d48852908b130423f85770a16212c1ed93f109b2211283ec44501b213b283dd07b10a11ea624587a8a0f715f415a5069888a01d2833c57d10a5419626284429e07166478185c2a0bf180c9c884351961411e1be875093db27b426c89e2a08718fc2854ffd832a114ca51949c801f5114007910c9e53021c0468f289ff315e40ed432787820c9a7e7c3b106fa0f94911809a9e6f022c043808d1e6d3f2e2538fc5897a110a7d2d07f08813e7e1678f1a9e9f4ca492841bb840206ea790c44f0896411a78fcf1f08a6112c8324f1fa0ce113c8344f1b80d20f048e442f98852011c17c47218c161c8232ccf1f0cb23c841c08fce88db08042364f19890612345374df1808237c278bc3d709d93c561db85c107d51ca628b85990e513c4e30a9154852b1c4414a439f873e35026b2c6091ac93c4602a81da9e1f06bc122821c9e1b01f4693803b00013c2e24193849e130f441b84d339ad234cc64a4f07812647f2782c44b01fd3c0e1bd8584918701ac026938c84a7094c4614f01876e492277fd0cb01fd3bae045823d23993ba617792b305893b9e224844b1f893a9e1e78e8fa54a4452734c0ad0b2a4a9a723c3d102d1390620d812a9c7f501c2fb8d7a9c6b0d5c1d64e1f87be171a70dc48d21e5383e24e812e9c1740048218209205107f60fe82a69c0f046474143fb87620fea6ffc23f01d6505410691409bdb00c401081328ce7059412b8ca089c3039c33943bb811212cc1dd84e09baf063c0c68fc693bf105c09a48c593be23126e9c59d06510a862fc82a09b9712449de4dc381c61e0a6ddc5ef0bce17d42fd948491a3183c4684da18c224b426c7c4a726fd000e0c78002940f12f4503436d897e0db26b4c3b31951353e2619366817345ac05c47b789861eda69ec0e127a5349e01c93ec90d3056c434484188922102691c49d1b1d346e2c78238871f060c1c74ce181e2506a66dc06b278d336613b939e99ab448c9054cd384ea4bb2170c2d705c21102666c1d703b606cc7454cb981de350265ac0ef234d32c602c90f881ff063407f4181820e06040ba4ca18bda4712254c4bd0952142a64ec129024e149a646c4bf0b220fcc645c307074532261ab835110b9312e177848d1b4130f6287907b250a0b12614c58f19cd146e287851b26393046296857e975f06cc9f54aeb8b1e1bdc11c4acd8b2e198a565c1fb038528ae30787a58b3a1e949394a07895210f24c5ce1b0c59256e1978621082e11ca09fc4bd1ad104ee09f813b22b5252628793469267122c9ba47d78fae04d2496c50f11c30bbc86f92850a5d236e0db85371a79235646a8c8b0b4e323246ac59b0b3a3222468c5170b4e1532442c3ff095d20fe28792731dbe463a41dc59b24ea1d4a09cc59d02711ff6261843a8faf428c285441f88f204149c042a185420a8c12b841e884b1ff43eb848f084920be3b18741268d109623f857b0aee237c46388e10a1e236487e88d50c2e072c8f5826f11021d1c21288018db209fa3fec47f140e2adc3eb857b0aee43f45658acd1532143c30b81eb11b6072c8f5826f0e7a1d1c36d86d90512056c13f47d789de23923c9c31b08f11e061d983e68ef3011417a93cf01351d560908aca8e43121c8464701890e462237bc1d703b6163c91d42839fc23fe41418fa48d570f5c9d146a984b214ac87690a68d173bac1be8ee88cb33c7c7e540b581de02d22f0d32323ca1d4a2e4c59b269915b61b792b106b515ae07e868a8ac30eec6f64559a8f20ecc753455780b201540c544679a4e202a1c7c0ef06ef014c058436d8bbe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a402f424b882a092a6d4c32f0c42105c20f8d8a8f971f2c01a4d97894e360449940d985d60362356c493119d14762cd8da084971b6c0a08e77051206ac12581f30d5a194428e84130bb9247648e8933178136060aa926d083634324adc49d12b535d67858c170922251a66cc4bd19b135c63b693d49adf09bc57c4d49893a362a69bc23f243d30ee18283ac90b730ec42d4cb188ee0cd423e482ba57a20aa443c609196107e60fc84cd249d1186230888699c7131466cc621065e127420b841f26c11076018841d270133565ba848b120d32c6305860d1651227644e8232993b03bc11a4c998b2a33ba3ddc6030f75322e72a8232984f503c6138493127518be31787750e221b4c93e827e9903042c9c94bed9aea08ca5d8c0cf01b61012412cf19104902e605c808295d712342418bec93bf053c15348a9819e02c2040c0811772120c5d848a5a6c60e9244ed2b9046922663128417109d222e69b8c80910f254c246893490cb0bf43ce485ba5ce3172199c49d082e4c14199936090b310f41a38440848f471c123484f8c0617f431d843c9097180c2dc87ae908b0fc420180dc90574da4610482594ba121c53048238c9e08da410c2331e2208d240ec14f0255206e9fd843c9033181c97947cb824e1f2a406ccd92751201608c93f28fff1b6c98947d7882e12f43eb47f985d61fde24d89de8faf3a0c24d87d68fdf055c7e047eb8b361d2206cc4c701b10c76243831c8e5b1cf4396934c8f77105c3dd47d98fb21fac1be837b1e791fae82983811e7d005600a8ef306f60e0474a47d99e82416c1bf90548fab431c92647cd815e0e92002c00520bd1f2e0028fa48f8b001478347c3800a3d3a3e0c00519611ef60028c9c8a4f001429347bb800a46da3dac00523351ece00288a8800f001400347af800a3fba3d6c0051add1eae0028efc8f5300148f947a5800a22723cec00527311e6e002925e8f33001495a474d800a377a345c0051a91066e002819a87d300141f44661800a326206ec00501b9186e0029086806b001401a45b9800a41fa18ec4cb063913ee287861526d912e614881568953175c16244a38b2a2e7a1afc2ef189617442e98fdf0a5d0a7696b8d7080df124403740d9815a4e3c0c5835d0971035e2ca80ad046d01d61b1880480e300bc9a1406fa5ae36a2036d325065101ae14793c0804b00140479453006a41fc011c3010ff900661c78183025604bc08586e0802b1a2c749400580ea0054002807100da01bc7fa84a30c3a0aa470184790992101c00c85770faa1fe42be857b0ffe1fdc939850f0e9a1e3200cc29d01b201bc06b8019002a00140119161026201d47fa82a909460094036806b0aee15ec3f588990242072c74e8f4902ba3da214ec0d900de001403a84a31c06132400a8ff5055215040f5857d0af6183c41187a51041036603780d700320054002802322c204c403a84a3233241ca06bc00500ea128c70184c9002a3fd4154879d0f3615dc2be857b0c261ed43dd87a50f6501be0128005002a01bc03680d7055203643d6879b0aee20ac254829d089e0d7c7d0429d802a001406b82a901b215dc415829d0af644da254c025000a01c40378fe306bf072c2bd87b281b301d400a80190046419c03a835f097a0a74221800501b20d2427684a886bf0a7406b8015000a0aa403a8023003204c41af913509f612142bb885889f7206c002435f8032005400280d7004604c414e82a900ea0094036819d0f963d443cc910681af0a74002857d01ae41ec03a40d7800a005431b861b01ae03642dd90fd00de1ed441588a50f750a7614e800480eb00141af84c9111601d2012c0050032009488c44b5859e0bd2002c0050fb1117682b90290a8e418a066c37b096901862439400800b03340028061206e01d20ecc2091945071e2af807a819b001406680d909d2071c27d8819104a207430384cd1f25033600281c70b720764432848f110e03346d641d9800a071c2dc909b09261df439c845d03b201d222ec45d038d076600281c70b72124c84d877d0e7236b43ba871100e201b442d81d9080e4b6a2dcc6130f7a1eac7c984cd0f5d13ee00a807100de01b403a884b0c4a365c16491a083bf04f40cb866083b3018423e41d583d646c2066c7330e2239ea013c5911915001600a91ed03be00142c78ceb004e16e466a91990f31009e2bc80cd0032130425f80b115d500160ef8579004607540ef83ff097e12f442784a109f6130467193ff0032009c18c802503b2008c09680d906e201c403687cb101a3d247b18f611ece3d947aa80011ed60e0400241d583aa077a3ccc06f00d621143cc8e9f04123a823ccc20b041e3dba0eac019004641a4095802503aa0ffc06c8579101a21143e584a71b0213b409f41df8f32077c83487c08f3313043e241df8f8600540ef91ed00de01b43cc86430bce177c16482a68f3300542dc819d0b2a033400c80b1244e08c22dcd1ed0032009469087ee83bf1f0c8f687cd1c86077c32185930b71077e72184c10f32077c3d44e4380de01ac00c802503aa3afa3e6c06f00da179c2ef82a28b73390c06c80d700e201bc2dc93cb0afd1f0e3e690690f85077e01280191a4247b4036806b004604ac0ed81df0b2633e2422c06f00d63d6c74e820d1eb9205e7b78ea104163d723e6cfb3102e2114250806f00da) (ReplayFast.packedGroup 6 0x2f3e51a8a2d146628c44998a2493c7102424092c2882b105487242af855e124c4f14bbb977630025e6d2af18612f16205840913c12f0638786db05112ef624984871205278e24589e296872ef4596861516852ef630b861918b12a0e45d8204904b20945418a75090229aa5ddc48117e52ee6623848b12ad01b6036930c97670fcc95840af898e39a2014d2a700a600a405783a301a24a4a5d5c35108752c1e305860918992c16287854c9607170c1ed875285830b041d14aff8b1a0fd457ec3051fcd2bee1779287058925a66ba896895df23bc47688f711d623d461e88f295a3143c2a58531913614c2566d26124d1292606780d10b7528f629a8dbf05de302a50ecbff091a2f9a50bcbb106b5271e27389c6938b139c4e249c7983641824e2c1f120c111f623b834108f90f661ec80dc8a4f1884293856e9387435c9c0803115d927067ca8f911f1d25c674e82091d3d247690686969237070c3e2856e91d340a40ae8fac9197285c50692f914111f9646591510fca3b22465d01d159a3f92134c269041a3e0a134cf7b02b23ec203cc23f01ce0834134925900f122ee06781a2916f00ec01c800083e34d440f848b5943a050452e41f1989213640f842c781b60b1a2e3d3350b8d101607b840491671344515482f905e0ca2450c50f1dd120563d6879b1cb51fe6966862c8ea71cfc89e875326564de23d7cdcf0a4e1eba3f0c2650f2a217400881b325421eca2aac3b50aa912a625488a08d3b120c14e40d9a1e6342408c80d88cbf024c04782368b5700848df45a98a2238a432f8e7e8a5f145c2d3934688272f7c2438bdc85834d8c1ad41df8a2214bc98185dc81af14448a3407580ea246c03a80d709222ed40ef80d7092601d45e88cd9097a1fdc5ec943705d63cac5ea41df81ae122c5df807580ea077c474407583be035c2488afd01ae124c24581df00ea2bfc58184bd286d01d606b84930916077c57f8b03160a1fdc6568cd905d62bec58380751601092e175811920c9077e16080d70922092c0ef8ab68497092c160c1df11b1092e12580d70926122c0ef82c1097a50dc55c42c1882613144e242b3916a120c45b42af9176121c45b41df855e077c45942af83be035c24889c1055e035c24581df056612f4a1b89c285670abc06b848b03be18344e182b3138d0abe06b8493138a077e47e80d709222d1c06b8493091618a4157860d098a092c20982c10c5a1dec3a1943703be28f2125c26f0c1a16a41258b4e8583363c301916915a20b0499980828b53035c2498b4c83bf50dc2b881df26922ef2209d43717710ace3fc8e28849718b43ba85111c52496c175824a81af2d4c06b8aee83bf12f425394371b0224720b1c95507be249a06bc16301ae1834315877b0e86288c9a4857116a1058e0b18b5481af035c2d480d703be058c306862b0ef61d0c1598bd714864d245e940d78c1a18ac3ba873f1cfe25c40ef81630c1a18ac3bd874301ae2f5c521934917a616a4159c9190c520acc66c8d971775035e0ef860d0c561dd439f875305d639fc0e28511227a104c06b81cb0c1a18ac3ba873f0ea60bac28885ab2242092e2038f3883bf077c0d241ef97c20f7c61041df82c6183431587750e7e07bc0ef92711231077e0b181df0c1a18ac3ba873f082644f412585a9102a1a722d4cbc51765092e0b181ef0c1a18ac3ba873f24e2092a0efc60d0c561dd439f81ef0fc2104c314877b0cba15fc67181df0b524c6452445a98c1a18ac3ba913d102a232c5dd83530b5129269388baa91970c1442e47e1a4e22f320efcbc103be2f5a0f7c60d0c561dd439f84130ef6197489e8773119629243f08a430a2239fc3a98815039a1a7451c8f0303dd291693285ce922f04a409387ac82c715e40b14913841a34da390c7f7034916a631482b30b51058e0b189c70c1a058c31587750e7e25c473f41638c1a18ac3ba873f0826058c5a7860d0c561dd439f8413227a144473f8753038a0bac06b869d8ea60bac288860d23c202ec2d5ca3b053a28e2209d34b1579058e3068163169e163c31587750e221cfc73f875305d6104c0e5827d147650e451e441399d617cc79c416382c6244c48c891703be232a125c5ab1775058e2ba816283df144436d860d04de448405d9279049628f20b1c163148a2ef45e98bcf03bf072c39041638c1a18ac3be87390a2e09bc20990e109f2077c0b184d11775058e306862b0efa1a740f7942701d2058a209ca4101762f320f7c7750e7e39fc3a98049227a357c3bd874303de145c3b981cb259207243ee8a3d082a104c18f915a9e2b166c9b9921726123b8e77185c29e170b3c2ac4bc58c1a18ac3ba8711123204848798bc4926716641944815a11a144440a865f838a0bac06b45ab8cbe2eca2d4c15712650c7e28b85a9063e152a0f7c5170b5607ba3d2c0db0f490d7e246835e9be303946f84f0781d63c52640c43519013c060448f289a9f10646a7413b80ca04ea5e4c06917911fd603187f48b6b00c42da414b8b4e052a334c23d0cd1155607485549dfb090c7804ef3898650d23d2c0d50f493ace072913a8ad7057c2b541f7847e07da0fac20b03e93a5607794049d27083445140d781ae4df49c74b6596ca120c248890296cb24042458b649cef22c424589b09c87163c6754e03804202ac02d92a69bbf44443f5877a80bf)) (q (ReplayFast.packedGroup 6 0x18a4006830b1b0e50dc79c82b5235e059433982c2801b027c260821f085618a429183d91f7e2d942c9800d05fe0c3c3cd852f8c4a164c64582b517da0a7a291c21f085618a41ec85930a46003608a852519160ad4006452387b2087c31485930a5a0d341a88349056a4004770905d039e322c814450d81ca3f3a1ecc21f15410a8615a82a0801b00349d88232843f15c410f431783f60a9a10fc09f043e0c2c18b85930cbe148218bc09f033a087c18591e1166a027c0ce852e849b17dc48b93f2843f027c291821f0af20adc2c9823904660c5c3278e55069a06741ec824d184e167484243d98c621f943bd865d179d087e04f85230b2608cc7cd8239014e18a40ce85791caa0854327842b0b66087c30384af037618ac3f2850c843f164c05086010c4a205408a82ff25ea0cdc1a4879b054e020c3e185fd043e11a41ec48158c4a17e44ef89948a5f15e42974523813e06742bc88dd0a5d14363ba8a33227a28c49878a34813f15c428688f1013d0c5e2c9831704650a862fb85f10541027e04f85790c621dd489e89870b2608e411980ed042a4ec49188525102a148a04fc09f0a1b0c2c2868601130e164c11981150bee17c42f588bb2909027e2b8809f11e315e4286898d0c0e18b43bd865d0eea44f42c98c27049a08cc10a930f11f1027e2b8842b0a1a261c2c982331caa3e6c11c862911e212bc31288150bf20a9c0a787ad013e068a47cc9ff13ee27ec6e989ce91e315e43188775227a261c2c98239046603b410a8e550a471f944c18981261e25fa286c8f10af2148c2c982330472085465c853f222214343ba913d13764fe44de4523931a148a478c30b1e7217dc08a8986902b0d3408a45238c0220544c385930466148c47893b10a4a3b42478c08319f120562bc89870b2608cc11c8571042a48c407687e518410c5e08a852527610c0e18b830310292246262801d02524a72297ce130a5d21ae13a8aca89d713ac85e83d70b9d161e3bd865d0a5f14bc559442b91e210ac03a8579033a2bdc57c8af115ea45dc98c442b885623e42bc8a350c1a18b43bd865d0b7e15c45e7452f95562abc5588933154510c61a49290885723c421588f908621314a1b8b34886323e4478842b0af2183431587730db610c42c9852313a63c7a290c4c5022a245c43544318c1a18ac3bd865d15662ac45519319155510ae215857911e226142c986010a461834218862d0ee61b6c4e993890ae21834316877b0cba1dd489e8acd0b8629041198bd3042a2f8c8488c1c885715c447889850b261804291860d0c5a1dcc36d89d3271210ac24684910af2255a218c579085623c403a826f0c1a067450e8571086230dc60f8c3506c6267a218c48d18fe318c9568c7c8857261421581150a421434306862b0ef61d0c3ba913d0b2615e421888910b0d10c6306862b0eea09bc4c2842b022a143492d85210c02164c29188f10ee61b6c4e9852f2712102c21889dd17f22f4c5fb49dd8c1a18ac3be8739261910c66308bd318bd10ae29788f1130a164c30085230c1a18ac3b986db13a64e242bc8351085615c42d98acd069a262c77d820f202910ae175862b0eea44f43888593085634242eb843117f222449fc443185d618ac3ba87111a1210c413e85710b660d241a69015201e0f7c5ff452f930a15e4306862b0eea09bc4f982eb022a1434290925b0c1a18ac3bd87430a5e102c4ee452f98e214bc63749f38c1a18ac3ba87110ef61d0c4ee8d0918e214bc2b88c6e93bb1834315877b0e8630dc29785711869274e2f88083022a0adc1a89313241a1a8a4cac5930f5a029c11c4985932a01d44c28ab0932b15e455948f991e2067403a48f18af223e44d488f111f226544ee499f83d6052a4cac8f913fe09bc4f9840b22264a0a47cc8f9134e26644cf83630ae247d44d248f991e2265430688f8932b18344ca89f11c2a23024cac075130b18a42cd82b1226523e6316877b0e86276c2b88b3a91e30c2c2b88579181626144ca89a1092630c408a850d11e223dc47d88eb13a623e2618c985181626544d0849311592656618830b130a11fc88b85710af2302c3008629132a04542fb85eb087e21e415882af083e0d1475f4995932626545e98aae98632614605897b092622aa4c2c30b0ae218043148985022a17dc2f885eb10f230c42bc8571130a164c11982151843260c4c08d6512fd2616605830b130a25ac61e86410ae218a4610843b080e44845578517132530865418c20987b15c4300830b0a7e17dc2f885eb10f218a44b58c3198420ac47054c2186b20ac475f4c0b897a302ca1b8e76981718a4158830b1b0e129c79c841b0ae204ac00f804d04064e944b7498d915a12444c64c018c4a17f423c829101052c861198377019e089a2c3cacd0b0e2c84619934714cd2ffe9318c608f331e641d64bf38c9e0d5c1d241c3838617f25f3c02b005a14aa0e1c1c30b712566327823480a3014485b495792ae25544ac8bd311e52f9680d8ecf04123b6a396c72d1cfd2f7e8638cf297bb2e545b8848116fd155e2ab931a97b3124c9d94a41984a0f7c5f24a3b8b320d8c67d4a39948628e4520835f14752f165138a2d189628925dec491120d2cee4ba89d92692266a4e9c59906c60f7c67d49d1978a274420889d2966b2ef466a4b1596762c8459a835f16292f4e9fb92cd2691) (q (ReplayFast.packedGroup 6 0xe9e0af83a702ba3d2a4f8d013209e082481f49cf939e113c7d18fab1d6127867738ca093bf3dfc76b81591f6927769e0823093a7164484449cf97ca3fca02fc12900bd269e1ac8baa933f17040f8479d8bda1e7244bc8970879265681183bf2055264e129859d2881263625590fc90d7133443549838b2614940e8853e92ff17dc90a85b892f3096485f4957993a22724a2c40506b524e626690f521e524ce1ef87ce923b414406e47cf89a213cc3e792728ba306c42e848558e6647e2008c85d00220bac1ae925490770c1442e938f07b62152086c83b021a33ea23ac4c908e9245e0e58a1491f34a14739435f8bf609d413b881b087a0d7c09548c78396231a460c2591a9d219624e835f101b04a418693f28f3b17dc2fd880c8627008c3ce83130252110a42ac35d1af91eae8f287a08f0f43c421d475b837e08ca02fc31300bd104e57584128e93507c25a46c18126023c11a4669814e22422e8cc410b9d16c66498d0b0d82343a291c59b16050e1e3a5878b0cd10d7e43287aa86131b84720811685e3005c03a41b987ee441200bc01703720c143a481b9002e0bc442e938f043e0e1a178c1b90e92005c178858d212e0c148d6818315fd0bc64608ab0850f0c141d241b98e92005c0dc84c71f7e14b43ca826523b2079c0d98035061202ba125c1e70f81087e1a6835310b906e655888c111f223742ba86070c561dd439f93fd043d03d607a9104802f0bfc0e28749050e11fc00b92130ba218b43ba82df04964f1200bc287002e23e417881b8850f0bfc0e2801711f218c43ba873f1cfe2d843a48b910a462e920f3c033248506e63148dcb0371078e5ec8bbd16d1005e3a486290a5a005c26282ff11e2397c6148115033217cc163800725be0d241a9843a802f16fc31482ff022a071415b88f90a5a181c88890850f0e1dd43b983c30e7e1b4c36d8e7f06be2c54137931325364b2c847853524f20a1c0f381e3008e03ec28985b10eb6234c00b886910c60a7442a48f9833a1d22478c1d705fd1b163628f0e8fb70c143ed413f87e60c1409f8f391f96502489283a49147165c3a947dba1163ce23a4c8a322221dec3ed859513761fac4de87db0b2a1d242cb83f525bd230688887750e7e39fc288877b0cba44f4559859b265a49c49fc81c926b6170a451d1110eea1cfc296898f1cfe264a422c5751cca22ec86688450b7a4b7a435c4d113c1218624984f88fb71f6c4cc860d00de07148478511139d1ffe15b87fe8fb7181c03781c52222423c3ba85d70a221cfc3698725134e14d494d82a105d604644ed8d491f9627c44f489f700c20dec3ed4859964208e23e1c2ef085d1eb68fc8c048ce703b46a0835a8cd349cc224918e863f185418f4461841a1182254c52910d5008e20c8022804b014c01243bb83220eea00cc053003111861d988a28297183c0a543d981ce19a217fc00d22221dd439f806f05fe11841ec85eb09521eb4291d1110ef619743ba873f0a460f7c98c8a33039614d416f82eb0232419423f8819170d12a62f591110eea1cfc51a84a90a4623c22f5d1110eea1cfc516927117210f665cd8b5d22221dec32e83d8895344443be87390eea1cfc51a81cb0a6a0b7c175811920ca2e2423f8dac89233014627848723f10bc6888877b0cba1dd439f8607054212442f591110eea1cfc15084910ee6420c3bd865d0c0e299c49c84a910c6218452081cb0176124c70f84d50652438c29a82df0a261454121826109ae0bc408d915a8bd7144498c8a6888c3067403742ff80de0bfc2c785a31a36029c23084c5185217cc9d08083056e4ec4842802f0b2e173c42c83530692434a230c46100de067488887750e7e181c29188f11789148e88887750c0e0a845e2924716d91246612927114c1118617f806f001a11842918a2e88c30bfc037858f033a44443b99083001a10ae2308b8d08562e0a0b2ccc71c12083c6ce406f82ca01bc88887750e7e17ac33987c322221dec32e849122221dd439f9271118227dc24983df103227c2248c97b263226020b2c00d136e25bc0e592cb0aea26e2037d1110eea1cfc006849100de26dc0b287ad8f5a23c60e588159cfe2d823e1c7ad039639fc4e747ada2221dcc841877b0cba181c52c8a570fce1f8c426932d221e166c7714165a2221dec32e8775227a181c3398165224e2602339c6071306491c4ff42a18e7e0a82037c9b700de26b2297c1cb2789124617f85eb0ce612442978a248923181c47f8b590922048431781cb144919ce2f582ff1a3603b42c7806f19d614bc9d08a330d620d8c4bc406f935e01bc45845eb801a26da291c5a31a3630a4918864f0a4514be2c785a31a3633ac91880ed0a47247435145219772121c249894486bf2a0452b835f14cd12a663f8c0d06be30da215cd2d257e20621eccb8d26322e6217fc2ff061f280c88887750e7e072c73f8ab082cb1cfc0e582df0a6a04640b242ff801a2ab2150c2ef09510a7e0e5823785de14d210fd2cb1cfe2ba20b2c2eb1f95045615882ca813f081412b82ca8103007c101400d8ae2027c10f800d07b20204185930b0a41020604f83d90b26003410f842b0c0218a42918081022a39b464585f90bd614940dd82b505420a7c0a793b10f5a029c11b408187b2087c215830f05fe39b43cd8523001a18a42978080801b027c260821f0856) (ReplayFast.packedGroup 6 0x3b3408490231ad21bd48f480d1019e1a2c79883810ea1042622d846f11d1032e07b902701960ecc19b90228197111406580f7204e044c087902908b6117c8118fad02120d3c766807b0abe140407f8fdd287e06649dc4109869e032c76681591ee204243ef410f8226032c23f810f1d9a09ac474815f053248bc7b8410f88fe032c2f785fb021e0ce423c410f819617bc2fd8299021e11bc9c0426b82263b340c7c44501960344067868b1e6234f43329179031e3eb407f8fdd287e0664161418f81960a64087922c8227111406585f90bde17ec07b90271b5e36c480f80ef1e6203cc7669019048209ac81483a9031e064c7ee8fad08de408c2698d3d0cca458c7e4880b059a4094990811306f2010a269c15f08e345d47b843a99d9a00e404380cb01be21f475f81b51ba909ae80f9019048203bc79880f31d9a00e40318087088a032c06f845b08be408c7d68193001e1a1c43e81590dfa3afc7b8880b036a04243d9902481970ea40798ecd09a640a40b480f7204e032c810826b11d2057c6b98f71204611bc8d7426b84d603cc6608ecc819709ac0798ecd01963302234c3b12049032e13580cb02d203cc76684d3205203dc8138daf1b6223a40af8f71235e0414238846905b61f04021426b82d203dc813837904d516066d78db10c85134e1ac80ef1e6203dc813834120463b3426980430996071480c80f7204e00e416787510cea19ec8e386ef0e1a35a408882f7240a1854582889b1b7d15862228d68808740647f0850d23ee010a269c37902d203bc79880f7204e09ae1be902507024c5c810416981ee409c815826b09e240a40b483698682408a0b4c0cf01a203dc813902b0d163cc41b4902502d2033c06880f7204e1a2c79880f31d9a00e4031901909e240a41da80df0ea219d433d91c723de1c3469383e704be1e0c2698d6909970d34810436981ee409c06780d10d163cc40798ecd076a0b4c1be90470cea19c48e386e91016132c1b4426ba05603bc79880f30ac209ac812456181e63b3407b9027076a037c2b083e50e1247a43a8456181ee409c068816986f20e040b490208a930d44810454787ca0de40b4450d9d9a3afca3f8fe0875303bc798431586de4092183c33520510ba60af8f7085cb0cdc810426b9d9a00e407b850d204d09260ba8fdc84530cf4811421f86a640a210bc45f1f59043628880ad07520f6c08641d184ca2ebc3ca41af93a6029631d81d306f2164c0529231035e074429e822927624fac68183ad24ce0d7486b83db06ae1b248e086a522b21a8c34286c3078201142a48dc2835f17d42f885e90be60c1c4e740a58cfe164c11a853d03a60de4052914506ae428404186a522b21a8435886bf223e0ba416885611c5a1a5c38185810d89029605281d30b2618ec29e83ab0be20c541d18217049242d486b91c106ba456435086a30d661b2450986970d860ecc0d783d1000e1a040c78e4e842f18ec29e859307460d740e985970b9e09ac17482170d4a456435086a30d021acc3648a13031e087a135c63b0a7a164c1d190d706ba02942f88315216a165c2f485f10ade1a8c35986c90d2e17042a38ba0849309ac10b86c2843f475412441d3815a131c39881d30a7a4e3c42e83c51d1e062c3bb803105ca087a3bbc7310a7a02ba10fc21f21a51cc626380ad0b2618048a986428e034cc4321451d8e8e09bc400401192fa2a2453f8a7100221cc4841851c80232a2453f8a7100221c0428ec51d150d1c065458a7114fe1e343bb870080232a2453f8a7109a2004452991f90912233a008ca7f14e21ee453184810f222a241fa801114f11ee653c88cf091220ea3c8c4d1015a16545438ef30a3a298c3c884810f712786308859b25ed273e300853f0c7217f2424c9cf0fc91f264f088488ce74a5c3e4850b09822eec54886730c822b1c11c895704aa1a2a563c50b252e1f242608bbb15222ef41b780b5025e01bc2be8ac6977b19cc2bc812f00de19042be835b118a03cc07690b5003a008411c817d06e22b9c7aa89c11ed62ef47b24673825e01bc06883d507a215f43398d1b158f23144e08ac6977b12cc5fd4a91a52e142c72384c119721f240978bbb00de19042df84ef0af208e42be8351066e23145738f631eba3d9c7b48f6b1d3a3d941df80e708922a444054bbb8a16130432087c9252e15e40f381d70aea51544ab81b303b6013c1ad83d502cd200e26888031b412ee6168837f0ac24d6404d48438c12210c9604bab803e4f8a5d2c19901b92d8609485b895cf4bac5734b3b882213646684b21838a0bfa18bc5fb0bda0c5a45bc8b724a52c565dd8be8822717f486381130f652c0e07792b88493022c1248f9e95d701a404683b923992ba611f820923212b2e1c08aa38cf61c3433a86ef238e0b3c088878105ee15042df8c10940b281455e4a6980ba015c11c4a61a74e11021ded07920ee40fc838904f1df20ef452cc5471d251eae3d5927286cf120426883669147164490c43f987f212fc2c688a30b9d274e30089d29493129c08b4a2f87e630ea512c50f0a9d287650a937121d128561d8837b0ee127fe8bc916308a60efca21919c93ef01c4863455794fa155a1c5c9f7209d0e261c4838a93ef3c847de84491f71273e4e789f713fe08245f2844f1d5d27fe761844f1d5927de80d820f041a459a4f9ca49034d)))) (q (q (ReplayFast.packedGroup 6 0x2dc09781858086060c6628f3080f7010c03d855f01fe45d47ee40b785d240a405b90270846061418390210996408c1998437096a3cc2265c043068a3b34a0a866f0e1a132c50a902526c60dbc2ad8379205a0edc3b844b585d20c1c8108185205202dc8138423008612d481183451d9a505433586ed092a132e278902b07a6139225ac30705d202dc18d835b030642e2183c18505d240a405b902708460c1417e8351066e3b34811830708cb0ccc0218d3d0cd61bb40848495204a13c421cd3212055061605b8043088a32b40c29023087247841a882fd1d9a0e3c798810908b30dd481244398196068a21bcd69008a0e043a44185995a409c211804301960d1419b8ecd2042478401f941506de0ddc33390250fb219540c24333889e46bc7d642e9816e409c21180cb08724084174837906660e5e4088ecc8667010c01f94150cce195425a836885d310e481080b7204e108c021834120460b3c199833f1d9a00fc1749414867f032c4084333887240841c08307871e3cc217ad41506f60b44174d12f0ccd02de1a480b7204a070481082d10846010c222930503123cc4022837f05ea1bac37891630cde202c69e9023067e3b320e0c04309ce250481540b7a65e02dc114418585a20bd2061cc1b05e2216a05bc0b71b62030c1cb8cee8293113c084d4291a79030e814804320421ff420b929922ea46bc8158fdd1f5a112c77f8840816f0de4211804306aa10e47669021007e0cec81184b50de219bc92980b581ce4062021c0b71d9a030c474902902be3dc4082804302f205d2021d019016e3b3406188e90086409c0a483ef019604243a69017047a140c81584ef2052057c7b891af088a02d479880e100c63f741dd90250b6a2eca084c043204e0524281902b07e613bc80c80b71d9a030c474902902be3dc48d78445245e02d479880e100c6407c9cb8241021105266d88daf0196010c81380b51e6202dc76680c311d240a40af8f71203207048d7922f0c4a04140d181791fba061480f934f00061e9480b84051c4632b48168de91fc23afc0a44185816e3b34061902902be3dc406588e9034605e47ee8185034e46bc9178105016a3cc401c80e10086409c15e87b5204a4284815833317724e4c81041c187fe068c0c285cc821304241b78fdd077640920c3c12f0256042c21d40b5816a060c7b880b71d9a057c81480c380860d4c81340b780860d5c81340b58086409c065864f1d9a068c284902911d2057c2698f708087010c05a864f1d9902d605a81870086032c0d18505097e40a41bb82e8816b061c18390230766010c6d78db1038213bc21b84591d9a02dc05a818708b202dc0618db11b5e010c21b8a7d20323afc9ee850c88bf129c0974459838213bc0c3830720460ecc0218daf1b6210dc76680e908b202d689280b525a63dc41bc801d00ae05641f290211f5a1c2c1678153238e111419044599b6236bc0218187086e3b34074830720460ecc0348a7d0a32190a21bc0ed215e461a0e0c0cb0346061e1839023076601a40218daf1b62060c0bd81871ee23f7421b8ecd02b2057c7d69029099614c40e09021059e117c81581870076060c3218557088a119422c85591d7e015429d8a7d03b9155e0ab879d088204845844531832240ac22fc45f09cd070676680e91b5e36c432180cb10e20e840e08519845a406475f93d1202d132e02181831ee210dc766815f205203a40bd8fdd030e0c1c81183b300d2032c6d78db10a0240ac32181910996408402b8871074202cc2869019045a47bc77590168997010c0bd8fdd03063dc421b8ecd02be40a4280902b032213bc01d830701fa022481184cb0a3240942598a1c8a3336c402181871b5e190c21b818302f60e542ab8ebe89970b3c07483b300fa21f486487f50cde08ec1bd861f0e1a1a2c81283eb07a2168481644378c9e010a183c0430c9e010c1ed8daf1b623b3418384cb1ee20e3c8928595086e134e02990d4886f23a4955912500a6060c1c784370cb5132e766815f068240a2183c0431b5e36c42658f7102be0c1a265cef1071d0b5e8e3832685873b3401c844505b20b5a021c2c320423cc406583fd1d9a00e4265902911d2057c7b891af008611142da82d785ae409443690228087032c161902107fa3b34265902902be3dc447491af245e189422281051e6200e419b902310da409464080951b5e36c423987c100860de498b424b9cbe092a265c2c3099511c608287de88d70394a24809a85870b0c7668f3108e21bbc1618ecd1e6211ac238c3810cea1d42235d0191d9a018c1c0804505d6021c8e391ef1a4e3afc10784711ee201642698519204614c48d7846b08c6434a298c34111d114667b882cf07660c8c25a8d6905ee185421184450a1e04b48d7888f02f23eb43a58fdd031a3bf458244d39ee2018c07c8105020e3eb44748fdd031a3bf41a09023059e0ecc1918d6905ee185428c8531160911c60af815920523eb41b482cf1ad20bdc222852d23b2054a161c2c31e610ea60a98fac85870d641a290291ae6408a135c3810ef105a63278f308197032c0b4418fa3ee3252089c38126ba3252065c0cb26dd043e1a190228213134c81440cb81ee409c22280cb204204240798ecd282a19948b191791ad2408c2378fad031e03fc80f8fdd283211c2084c0f3088a032c81080f7204e) (ReplayFast.packedGroup 6 0x2b6c344917910d2071a03dc125205640a48118041004a3dc40768fdd01fa010c03d85488083049481580ed1fba043c798902906ba0104813838d016e408a0e3c67d1f590496999810f1e620e541c9858081db04948139029021e3cc4076902b079e19e481080251ee2010c8968fad01f62b6c34491631062435c81140ed821e3cc40bd810f1e620d740929027008240a427884c9004a3dc40768391072640849f484290a162752020cecd01d20102092c10f228a3cc2087c1251d9a010c81490d7204634f433586ed0cce1954332916306ba043c81580251ee2004c84e92992042111421482cf1952470c24b82f90782210a092c3570025043e76680e1008340a481280251ee23b3401d8043021e409c27883b524a650c4332866f22c61c341f28379038e049402041c7a2c640941e683d1204640b4224859d064d0496814810f204e13c476683b5008600947b8803b24a619bc3868546821f00947b88ecd0076010c08792530cca458c84e902900830104810410f9b5e36c41c4404190820dbc811401380263b34021876a80270d448139021192a19d48e38043198a3b340128f710082071c8148013084e04940878c950cea1bbc8e386710702021c03482cf1ad2044417b864d0c2a07241388880824b00947b880fb01fa3eb47ee90c5271615848114013992a19d434680e5008209ac0098124838f325433a868d01ca10a456d801304d506261d9838108d506160128f7100861114231942d1f5904b60128f711fba3b340708043204233142b5821f204d02de0128f7101fa010c84e902100f721048a48ada804b01ec05b8185204200947d68105025a409c0e3818923723b341838248825b04b41144025825a408c0128107867a409a012c33f1d9a00940838fdd025a408c0c29021008636bc6d882c3282a0edc332902d22f215a422280fe804b061481082e9016e01ec0658daf1b620c54815850309fe409c0e3921d1d9a0c1c1618f31076e4bc41bb902d14fa1f1499d878700490c568ba8fdd05d240a403d84ef0086032c2258f050d32157c373866b092a108c1cb80b7008634f4124d4531e6104b60c282e9205202dc03d84ef008604b421184bd0876042c18a8fad089e4f5c38e917901fe092218ac07b025a06140c4c7f7235d04b609680cb00f60ba40c2831b07e620441ad412d819602dc1bb8f310312409c18d807b025a3eb418a8503132904b60c4902705d240a40c29021016e01ec02191b91d9a34f43329163108204b218ac0b705d240a40c2902100f613bc021844f19521be42af86ed01fe12647ee806f020e46ea0c4c2e92052061481080b700f613bc06583b3038e039416183e51d9a1c2c3a791c710623eb20c2c2e9030a409c1a58ecd016e338479883372046016c81480431a7a199433591790dda06242118133020a041c7d68fdd089e03fa0c4c2e9205201ec277804327ae12547d68445235d061619b9023016e010c06581890e1647bc0c29025062a3cc469e8396862b0e441bb4189866e408c18a833505d240a41d9805b016e01ec2778043067e3b34074818906660f94798902506f234f418c866b0dda14f40378499089210e219ac0b71bd90cce03d84ef01d2062419a83e4830b0ba481491c7030a202a18ac2e9016e032c18a82d9004640946a08f3106fa0c1c1a88ecc862b108c81180b70086032c18a83511d9a0ccc38591ef1a7a3cc41828376866703a41749029076601ec277818907ca3cc41bc8464862b10d4211902305d240a41d9807b09de010c22284950e3a1c7c8b1870b101640948f183cf264219e41bc8f3101ca0f92183c0431981062605b8ce1204e032c1bb807b09de03a40c442e980f602dc22f42c3816e01ec2778043038e505493b8770816f02dc0c18f3083370d2c766418986f20e4423483e482130d1c81440b7a43a3b3401c8189204201ec02181791fba0ba47d691af088a042481382c3016e0de41be84588213038403184ef0086140c84e902b204a04241dd84b3204608ec3d883c703350ba60648ecd0086199469e418983120384183418980f613bc0c4902905d20d541a1902720460ecc08942e980863b346628509204d06260c48fad05d20de41c0837f204e4cbc81242e9808a010c06580b70e9e3b320c4c189089640ac0bc8fdd00f60114174809b0ce203260648de485d30e042819026831301ec02282e90df219dc0c4809b20460de41bf831485d3010c2af80ff02f23f720c4c8311082409c096c503205502de69e80e1197901ee03d8043016e3cc41ab876b1d9902de03d80b7078a04b20c2c445066502de03d80b7043d04b6029839d0312160205bc0cb025a1d3c766902500f6010c19e9023016e3cc40848445089242f481540b78306014c05b90b1025b409403d80431f5a0d4c19e83572052408c766844f0212202c79886f90abe03fc0bf8fdc80f702dc0c2902100b650ec7d69027025a40a40c2902105d2408c227835100f63b3219ac37d1e610ba60c282e4828f458c8bc83210026051a0c2d21d0196409c76681850345071e065837907020ddc798412da04e02dc02180cb05d2408402d834f066a3b3481184370cae04b4858902b01f23eb422981c7233910de8138ecd01d2408c02181831e6200e469e86650cce47a404d8df506f240942388fad13fe4c5c81542e985d20c1e90e8ecc85d3)) (q (ReplayFast.packedGroup 6 0x22e40e98920860f254426691110ee6420c984890e830f061c22142f99c7e003217bc12112e9033620884d927e249cc3c5873f0e4a03343d042e9a3a22772172c4c506250b4e1a88bf28587221c5a1401da2f645ac88a801d216e1a0401893ad01b6034404193770d863a9c1b942b98a52246a159c3ab0f310aa624e8da8831301140c44271807a3fe45744249856e045205bc7110e4a02da11dcb21242508a620b8864842f085c1148b8c842f06842bd8b948343085c0d04229842e17ac5ca85770335087e0e585351d1a09fa10bc1c70afa2e542ba8579171e28b444a8b8c838f071c5ca82170af62e3210bc1c7172a2d34154898d145a15dc7918b69120e072c91488f916e9071e5a689b5038e1314516821726c250dc08c922b1719085e5c9890716ea42043b99083042e4c045c042178b362e420e3cb69120e078c0908631155626d43ba82950c5e071413282fe8343068451641c19f1218d47cb41a18c5206842b88b8e83432d345ca8af503d64b043b987ff0229066e2be8b9315ea2e3c516818d83d63b5209cc7a10e7e1d8439e90830b3a38c409c9273057217120c2c1eb02df027c00941698b3a4bfa0a6c0e11bc63c320a4ce7f12190316303862b0ee6420c26a8775227a1cfc73f80c50b924c249b983e3035a135c72741478c621dd439f8b211cfd04b6177850f0f42238439f8386824b252444d87a0823f0c2c25e8d87094e01640c3411b8bfa1e6c43c410fa5b23b7c468410da7ce2802084cae71b11041e46388de81fb324c64f8c79198d03ee2cd84c70b2a0432076c1c50e59036693693372359034e24484d11b8d032e5858b23163e24cc58d40c988aa39ca030c60b00c235841ed835d21cd03162cd9192817f07ac00940b78816036205ac6090ff21532048c8f50242268c8328b1c804b009454740579bb63b92025c04b15862b0455e8a0503ae0ad446c88071576202424985d5024218c495b9001023e046c3ba85150a260d4c9e28fff07be4392025cac3140a075c0258057056a4e0c80040578096075c5618abd140a0ad480088d9091617547038ab880972b0c253847f0c621dd455b84a11572489446c40479d763f5c1068fd880873d7c7c0820f1d45010630485870c5900962ce859b1519004e00982e5009640a40128f71008e3b3401d801300824094021842905ea041a025c3410025011e1a2801380260d5c76680251ee2012c02090252046010c40586fd0cde02d476c401380263cc48138047012203a402b409180824094025902310161bf433780131e62011c0128f7100863b6402bc67d1d99012e065804b0346015c0258445008e36bc6d881570f3a009468690291ee2010c06581a102ae43f415988c480af012c22280470082409402180cb2716195c7ee902b096622e2025c445008e010481280251ee2010c0258ecd0076015c07e938b1fba070428085092056409c0c884b301d221ca02bc445008e015c00e815280af408c81484492056012c22281c1008e00946d78db10982140c0ab815300260d6c3ce80311e62225c74a82dd07420c62025c445017e011e8118fad0096011c22790290c9e034c7984047808e3eb402090252046202c0128f7101f6010481282d30772010c06586f50df249142af836b24f6467407f9419050240ac7ee901f012219846a9836080973eb48118041204a00947b880431d9a00ec02580c91015012e76680471f5a408c2228453089e40ac8148501004a3dc401d8041204a408c16983b90086012c81380e924a6199433791630dd21c349ea836b07ce166499c902c8097140485e4047804a3dc47d680fb0082409481183b900860de402b9027018a40841bf8f3100963b3405b902b0a06011c22290bc808f011c65480c98df21bf42af866f10a64ed2025c0251ee203ec02090250772010c0258cb506aa3f74814818d089e2b6c0a38688818b3eb402b902720460314798819b008240940218347029240a2062cfad00ae409c020902520460ee40128f71008633840bd8fdd031a40641a58ecd0076039c084844f24a6051c332405786f20104812837d06f63cc48108057196a3f7406280eb203103160c680251ee203ec8118041204a031434888d322da2bac0b7823b096640ac34583d7025903160c680251ee2408c02193b5089e40a41a78ecd0076494c064866480f706b49d7404180820d4c020902706d2010c03d9021018a3b34a0a91ef01d2018c0768041024a3eb49c58fdd011205340c8810e829b0ecc04a80cb239a08ec06e83d1025b40b41219018824b010407680fd008601ec81080c51d9a50543329179233a043e0a6902a81fb00947b880f901f60ea2076c07b2042010c0768665282a031476640ed888a01ec810804122c645e46b4902308b6061481540c582d2010406280d386aa004a062c0ed012e01ec810804100863b3407080c508b640ac0c2855f01a50316766844500f6408402080251ee2010c81188b70cca458c8bc8ca9018a26549da821681db010403d80ed00260d5409640ed80f6408402080251ee2010c9c58fad01f6053481580ed01fa408c4ca80b681fb0cec02040ed80824e2c7d6814d205600947b880fb00f64084021902706d20ecc05bd19d08a61a6437e8ca880f70d34020c04100f602dc19c9020816f01040768fdd024a40ac0128f7101fa043c79890290086) (q (ReplayFast.packedGroup 6 0x4b430285e91cb2027c009806703da43441418a710e6a298a141c5ff05060c1e84a8a02850709bc0e6c50f1d7207349ca883f0f564fc493982cf07be1e2c52687e724b61cd420a412d80b618dc2f4851b1cb243f42ff857b030a04b45378a7f12f6283484a8a51019a29da096c5ed033a04d44be826f12ea25dc204812d09f625cc1b6898e80b715ec02d851b1461016e02d851b1cb243f41418b2916722ccc0e58b3f1cfe1cf484183608507016c065851b0506072c94d86d50e5e39fc63d82830396032c16f878b25361b543978e7f060e0d8683a864a860f146c72c8c548507016c31b851b1cb231cc62684d105060b1e8609060850731340c6cc730912257202dc6370bd217b428d8e5921fa06741838a07026a12f40c682eb00b615f40958361005e32646cd843109da4ccc3ae820309920b1c1b289970506072c51a85e115190d9659c888b06c90d8631b85ed060e04d40ce80cb0bd2146c87e85ff12d60bac25e86430a722694137821f15c50c1e2bd819d019618dc28d8e5906c21d1438b8373060e279c4c8840906da1f0c4e64373833a146c4ec4361833a146c4ec819d0c6e146c183819d13220db44e6942f13f50c1e28d89f8831b396487e8d8082730bbc99f87c28197032c09c86370bd2146c2ff9441031a4254557418d819604e428d818d17c60484493418d819604e428d9441033a063472c857d06c224dc4b2895502c61204268830686c3048461a8b6907be13442448307a0ba42f483040cb8afa046431b85ed0272146c5038e5903f232449b5818d019627d44e689ef13fa22fc1ef8411060d063609c8637023217b428d8e59031a30549b589e6831b396428d81390242250a09cc37306c2032c72c857d0af604e46098a5d031a305a1bbc1eb113d04e62bd857d06e6032c31b81190c0a17b472c936b140e324421f82eb13d604e4621836917dd0dce28d90fd013e0dcc1b080cb0c6e04642f6851b1cb243f400981eb12ea281c9e684e7272a418424488aa86e70d840658637023217b428d8e5921fa06749b58b69013e004c0f588cd116a12243f7416f8a3643f40b741398b3a04943f687f102710dae539881f18a10d860908146819743f40658361024222ba1b0c0cb06d643f44cd40cb86e60dac2be86370bd2146c72c90fd0bfe06741b08b1b16462da4476857b09122c740658eb9212a04321b0c19d0afa0dcc72c90fd024223bc1b088f286e70dac28d90fd163e048447b436b823218dc2f6851b21fa4dac4d286370bda046487e8c91140e10fc9b5857d0c0a39644d082eb13520da458684d10f5615ec58843698b3a0f7c435875e86c3048487e88fb0b3a0d9a17cc481084643f42ff857d06c20ccc1b492571d0e425417c4369a1de2a721b0d0ef16790cce2408d6b21de1c4442a8b1085f304bc4eb8f9883bf13bc0ef42af9d6e3be42298eee83bf079c72f91d91192120487e857703be474447a895d09a207ac81f41df8902108c22290fd0bfe15dc31981df055e25042108e8719b50abe35e85ff06f225044fb8ef9006a330402a8f4683bf10242408423088a2bbca2a881f124e1344177906c823f2cd45b281df023e11fc25e91171b35047e23f82f9023e0ccc24582ae83bf077c5a781df033a22f424589e483bf077c2908361091624321b0cbbf033a27a2157c19d1571077e2888b6508fe0abc26281de855f0abc2888b6508fe12f40efc6070c5a423c3ba87730e7e09e40ef434f85a616ac85a434b869644e476e434b9ff609a219fc347074e0cfc0ad9004868f205c4b8820f041a3d6a1a1cf571d3608347ac40158cb2057400a433f874e44e219cc417083d0cd613f85db15f50c560e58eb8860f122438d41499a6203ac0718e96828f22c40a380c5121a05242b9890e8293235c19989090292085c07d8306828f03144858147062a052410b80c5066a13442528902866b0c5423f8149042e217c9394315862a2424199c57b01890c560a48217062a133448243158666031418a890f0f560cd2199c33312020c5448782ef11fe22c446b80fb12190cce062833305d60ce447f84c30ffa17cc25188d68673052410b8905099a031418a890f07be4fc419ac57712150cce0a48217120a133406288fd21fa239c18a890f0bc2243218ac57d0189052647e819d1161051e2be890e818b0c543b99083018a243c0a38903121a278448240c58af223f448483150eea1cfc48880c5121a39fc1fc8b20818b03144884147828e24240a48579121d031610b80c51219052648883150ee6420c3bd865d0eea44f40a488ff0f3e241448683630c0e166c984884d0b0a16242e185c5032e147c1f083dd1c9d0c5688889108293051c4848911121a031410b8571191a242c1ae92dc828f22c448891110eea1cfc3b98607062a23fc1508901098a24340a4814704f2085c24d81de862b23f448888d722221dd465680ad0b2a1cfc48088c903960b7c2998d6d0627067410b430791fe051e0a3890f0e5624120a3c0c5122224142668363227e15cc48540c59b4a44f439f8607018a39fc0e288d7116216a417f88fc818b24242bc831322221dec32e83070b364c642e183db11ae031449287e111790316189830722221dec32e87732106166c98485c309e2031446b87eb0b2a051a062c9190f4e0312189c90f22221dcc841877b0cba166c98c8d2d11ae) (ReplayFast.packedGroup 6 0x16c4c3805b21fa15ec065812f039205d406089b903da47441a180ef0002052c7bd8f4b1d3e0574428414b83d6265a078ce9f03de3a82077d0fd002215ec09781c902ea07b48e8834301121a3c06082c90afa17fc1178b0301de29f4078839f0726052c1bc928b214a0cac45d8d3b0b76051c05cc34b017208340f7c0671d563bf475241ed868e1b1c101820505d219fc00f88a8818348b406081c883ab42e445d8205068d072601791d904060d1a065c57b0afa016c87e81190196362ca20818504a605bc4eb40cb8af615f402d90fd05d6032ca20818513ae264c09240cba1fa187419b834906a2016c2be857b019604642ff8423082e32b49ab92890c8218eca1e8879039232e40e6c239131d072602d87e50bfe18a40e48ec31d8e3b1440586f523d237c465c8e908393057c24b86ed0cd63b6406f90a4819704640e291d90382105c0658d8a838351040c2825306ee275a078c0f125720e6c5cf4185915e04844cd414b8c3a43f42ff90a5254502e67b98e9f1ef63de47bb8f7d02ba13c47a58a1d1a0a12cc7ab405b8afa15dc02d4091867e1f9202dc05b012202e487e857b00ae04f40a58185033a31ca0c2c57b21fa015c05c813d029630ac601895d02420f7c247893918cd052e87e80570396052c47b8b1f16260484177815b8272176c10f414ba1fa015c0a58be3033a2da461983df0396468a0a5c1cb0296048449382ef0a6a1d14382819d12aa0e0c4a7836312c5052e13781cb043e4a6c17786d50e5e302209ecb4112ca320c61a81cb0242147451e40b98c3a43f405c810b868a0b4c20e90c3254502e630e90fd0bfe15ec5cb81cb155e42542f986951386075c05680b88123016c048857b0aee313462b81cb02162fc407d8c54821731548d1819d07be3112048c05b0aee2b5203bc1cb15a5016e2be801121fa016c319857b00ee015c0488a9f159e2b9447181eb0242143c48b929b02161b42048c05b21fa02442bd8aac821709bc30b86db0e464b24144854f080e04dc3c9409182de2a5203bcad7153605bc569405b8392150487e805b0c9e0ba42be861d0af6015c1a88357068a32240ce80770216024428791eb02de1d1439f82170e2e1d842ce8329161623ac73d8b0e81230d443278091163a24d40f781eb1ef240ec0ad80c11f5d024609e81eb11ea2c445988091091e0f7c0e0413d821e0484492895307be40bc214903a821f3de40008f751a663dca085d3650216107a03bc077185e258459e8c7703d6123c818903b1e6634cc81a405b8afa004487e85ff0c6615ec0e4805700b6043c03b9095213202b44e180b880ef01dc096c1cb12762c8c30b826f03d6061203bc1cb0a1e01dc47d8b17024236fc746833480ef150403b892b12ce049203bc1eb04de185c0e5850f02420b7c94d86b90d6e1b743a586d500c601dc1088289050a25242a7872f048204f41e082c510ae2b7a087d0fd167a04b40f68c0703d632140a5836318d5016e87e80110392015c2bd8633039a05bc30b859d03aa0adc0f6805b124a06744a9894d07be4c5202dc1d5056e07b42ce810f17c2067402d8b68821f075415b81ed04de04840ce859d03d6185c14185170296043c2c184b118ba20bc5fa428398ea3014634848f07be24e20f6d0fd0bfe425484c89c30105073687e81cd163a167487e85ff03da2c4484a81d10d8507b687e88f502420674598848f07be24e459741cd8a1e47ac39e872321fa28ac8c784c906364a8a0e4c57b0afa43f40e481cd164e28ac0ce8217099a2c920e6c57b21fa15f40e4816f16ed07263078b2b10f621dc4a38c5106d609bc0f5850f0396101c0e482df0d721adc36e874b00ee084414282890a9a09040c985af15bd072608c812126d6305a0c2cdbf0e7a1d1c36d86bb0db20a241098159253505be0f5826f0c2e143c0e591eb0e7a1d1c36d87230d761b6414282890a9a289410882132536064c127859f04c2056400741358c9e284411c412d8592004202bc61d00ad033e11c804f1999032e19b938080b707ac30b83df105e0ca42ec87630ed21b7c3a087390512154409b831b08ea13da02bd355082e4dac021c337067100462be80570022016c06586370bda396487e8a35008605bc0f58b2b1f16033c097819d166e134416340cf826a2712021c57d002228d402b805b019618dc2f6851b1cb243f4096819d026a04bc02180bf165623ec2428b228087080c8e88205003e033c85a8042825b28d40c28b2b11f6122459b410da3b237a202bc57d00ae004402d851b21fa061451a405780ae004487e857b1679015e008805721fa15f457c405781960bac02d87a10e8e1b6494d81cb002215f451a401180b60434175812d0af6015c2df805b0a36396487e818512fa283c0ce801080af016c2ce810d0b7e146c72c90fd0af60d4419b8361039228840e692730f1e197404f85b30b8a004c1068056839b136459741c980b60434175812d8f421cf484181ec821b15ec02d812d1cb243f41b0810d019618dc2f690fd05050436096805b019618dc30285e91cb243f42ff83150fa63ae408681c904f225b40ce9095039a085a1b0ca1f062a2c9a141c9a3033a43445988735163907b683a8e30825b18dc2f6812d00b6032c302851b1cb243f40c281ed050636d41b48972850725dc39a897483db43f428d86370196016c2bd81850bda))))) (q (q (q (ReplayFast.packedGroup 6 0x1ce22284d113d9015602a857721fa000454140718bfe158c040405581be0d44059801500a30cdc4244047802a11142738001808e190402a857b21fa0054222800102ae193c03984bd098204bc2bb80b3068a08e44c7805080ab474c000c001008e12f4260863b0aee0054222801121fa17fc02a8203232e06f403886330bf9015687e8015025e02cc1a3857b021500060088047097a13042bb80030166005422290fd01620b2428391d1038a04bc31d85ff0c6615f42bd89f703ce476472f9455006a05542b6805502fa0d6c69d8f0128f6070400089c10172330407840b1897a13f42bd81e728aa032c1ad40478af602c402381468163067487e8015088a055c2bb80b3243a09645d5875d04062124065942a808f004416490fd002a11140ab85770bfe011c9b18083010202c4065833107de142a058c0b30042079c85b80908103081406d82e2808f067c0ce90fd002a11140ab8577000602cc023864f257202c40408848808f43f40ce80150aee000c0598047087a3f1420382eb086215f426489b90c2a03d40678b9b1ade035a067c599019e2d740928af081eb2bdc40f8b98819f1ca44d940478aee43f402382e9033a00542228157019e43f400882c90f8e005422281570aee000c0f391d328aa02941ad857d173e186c11585b304b9033e87e82e901660054424807300a2072c4eb80cf0282268a067cf4d04123d2a028d041030a51044eb81eb23b5011e0ce90fd002a11140ab81d7008e263c07a4047a1fa005422281570aee02cc7e28051086213b404880db0409000e00184bf008e128c1f98015088a004428584ed05920f3c0414047a1fa0054222800302ae011c2bd80cf0aee486c1f9819f027e263c08393631992008417d87cc820f04bc07acfeb2081033e0ce8002814b1af4349844f0d5d000e00180f4808f15ec0eb4003802a11142bb814b014a18ec2ff8047002218cc4fb857b23b237540ed805502ea43f40aa857d0006165406781c5020e05ba0bac33d114905be00a844509ce0d6c1ed816f1282216c0fc8dbf0e8a1c5c39c8e7316d2122427c416f9ea6094c9f89440819f193c2bd80ce8297041c00180470166005422290fd02de055c2bd83450216005422284e70166052c7a981cb10b505be0838003008e005422284e70af602cc00a844521fa042c0a581cb10b63aa41078f84829700542228f6b1ed22504087c48509122da2085c44513ae061489881cb0c3209bc2888e7f0e7a27442ee40a58b2a041c00180470166005422290fd0946139c052810b021e1a3c34a81cb13ad043e2ca864f06a238d2085c44503ce47640aa810b0c9e0d44953410b8d7e1af42258692820f000c263857b01ea02b494e91d904c903d60a380b3008e15ec87e8015000611140ab80f5020e075c0908b6909123e9c0a08a98820f072c3aa810681eb075c22280f51ed23d2422584e71ed5032e2bb8cc88007011c097810b04ca00540018aab0912051a001c047025e131c90e857b0166032c00184a301e9000e0858003025d042e0978de91a8a074c8ec4047898602cc00a90fd0af615dc08b86e10232101c2f984a303ae011c90e80f500062a5430c826f25361b54368872f0db61774085818d1cfe31ec2448962821709bc30c81eb1e26145c144814112bd03d60e58aac8007004487e80b30592060c0bc90070fca3fdc7968fdb2782000c7f640478af6130c37085f30946045c2bb8047042e005487e8bab040603d424488ac81eb075c3f280b281df0d8c59d40b3816625ba06fc015088a43f40ab40b3a1fa005446480b30aee15ec244819d033629fa059c57b0022037c4648015088a43f42ff82c902ae06640ce80b301de050450c40ef9ab63f1c7dd824101de3e9c8e98eb701ea1e1479240f5845e0b72077c2411ab623243fd8f250c9e060c16e822d1d6e13844ef40b3888a055c46481d701de3e9c7e38fbb107209043fd8f250c9e05ec0598eb71f3a00dc07380891bae21f41d784cf09ca3f4a077c1411401037e2ff8307019718e435e920706a203d485a4015802a28a402bc01500ae25ba060c2c50bae1f0a02bc3130c3a005446490fd0bfe015c065810b144e123c06040cb8afa28d487e80570af615dc46480df091e29945318a4b0a1e0f7c06540df8afa15ec51a90fd00ae15dc46480df07be292c50d8a53021e295206fc57b0aee232406f812101de2a1452a8ee90a222a32077c8c921fa03bc50d8a53021f143c5278e7b08164b2438740ef8242228449c8a7881bf15f42bd90fd00ae15dc5318a650a1e28d452580cb94ce28ec52f40c18d7a0c1a00ac5770029016e0ac8fa6802b43f402d80150af6279c4f2899d02de01362be89ea808f04bc0268308802b032c0608cad01de0e3c87e80110c3a030420b805b019603bc19c833725fa060431d8641195a096419583711756080c19e83450af61d7421185ff0c520b2491787e5047211f485280df021e005402381cb1589011e023814b1d5a3b147638ebd07f63b020a5c15d1f4208347d1410f892e041c38e86ed008e45e433580ff1d5a34f478e40ef882e15ec30e90fd1b160cdc1a881c92701030602d812f019615ec30e90fd018226e4077864f06a20d5c1a291d3216e03cc9518479003e080c0ea84e3069e4eac4e0814b0462043c0b381eb1eda072c588414b825e043c0f58a9681df) (ReplayFast.packedGroup 6 0x3002048c08726ae01c424f84171036011c02a8127000a18943018e5b25ca4f8473687af066e49fc2648b4f16aa288c5158b5080ab0154095408780e2011c31284170c06190431d8e5b05b615dc039c52b17be1d6a038c49f008e105c97e93550ffa362c320863b1cb62eac46d8858808f09d40238073093a01c2039c4170b2a02ac15f8059047101c620b881b0c8213145348d8b0dc62162023c073008e126c25e835e808f09d4039804704520692023c5f504ea011c0388ce7117636ec0ed823280e301cc13a8277006a1904043812b219a01c417084e92315021e03982750451011e03985f5193209dc2fc85931e3e0c0c29f8b031176011a039c0730b261b02039c07304ea021c32081db0cbd021e24e80d5082e4c142748081866e20a2039c5f51d0612f46cd82770bea189420b8603049639b2038c299051a0b2a02dc2fd1a9101461a68625029e014202ac14f0c4a383c028c3371da5011e6dd8234808b0174027835a802b1884197801f0572149c2ba8cfe8023345c68c864280132b2c64a40018aee0002001c1b11e21000600a8001088a139c00a80b30006000400490fd000a00440878045216a007c1018a1113e215ec2688046808b03cc0044011800a43f400a84450012055c3278001000602cc1a8857d06ae0d142bd804715de09bc0228051090224d4008893680a318647e88f4520d641bc0a180871256114422984f30b8e1ccc39b825f01c6496c32e85c30a863e7a022c045002225841ef8924808b058c09e40098af643f400a80b30006000400280510012011400a8001000a43f405980030afa011c02880090a1e04b48f5873d21064c9a008c1cb0c2a1114577804524de09bc0f5891f12761cf43a287230e72220451284472619002602890fd002a02cc0018001000a15f4023800912c2249449a83df09021f3a004c05121fa004400a80b300060004002857d008e002431985ff021e1af402a8b1d17c230bc0a081eb07be3f449db903a80ab43f400a80b300060004002804709a20be2028d0fd002a02cc0018001000a15f4023813d00a230ac4ae84d10665014687e80150166000c00080050afa011c09e80090396014449b892702c612041778ef50ed60e12028d0fd002a02cc0018001000a15f4023813d001211140878051163e2f8c0a083df02ae3f42028c1cb0812048436b813904de2c4a023cb690812011c6398bfd12aa072c0908138808f18540228953166239cc137814103d62f02022c615081211140e5926f0e8a1c5c7398aef04de2202004c57d0002001400180b3002a111487e8bb1040a055c0048b69081201140878aef12a6255430c915c808b011473987150e5e011c639829f17f9011e9379109166101164a98923125a2552004c003000215f4202857d000a02cc00a80090912120449d8935116624da004c3c90012004400291d91bd2005422290fd000600042be81571762081419e83db055e01140ef893b0f9e24da022c2690165002600a844521fa000c000857d02ae2ec4102833d109202ca002c57d0aee00040028045008e41940948011216e005422284e721a210640bc8003071e17cc87e8157016615b4780805110920cf419883af00aa25040044055808e01148688015088a41940948011216e001405990fd000600042f9857700a21f94244821680a301c450b8204808b011c87e8015088a055c1a880450a720cdc0528ce6808b43f4008804503c20d4431982eb000a00542228157000202cc2ff8577061a0cdc17e8203040a02943e381bd01b6046c2728c8100a2072c42d827d1ea50146820814700a214bc35b82170426122402d4051888a216c5c68489202501161a8800521fa0054222815700a202ca002c047098a0014022853d0875011600280470be614ec6734005838a011c26285ff03ae079c72f800521a241942f98b61280629f40d991d30006011c1ba8f3721a217cc6148001002a11142bb80450636032c19e8331075e00240f881f910b618542ce8ad08013011c83290fd002200542228157084602cc02a807300123bdc81e820d209900260728c95059205e413586711a76002416886ff209608fc81c40739e6a3a641068f3a80ab3bb4819820d2089011602390d10be630a4000800306b62ec41ed85771e6e011c8689065080e43f40088015088a055c05982c902f24a643d484050f9234ec1d78055077a0114793844f1e8501560f881f910b6207c8d18af6808b3ad41c580e3048248d48f48099008a00e477640058022397c0f381d723b2011c87e8015088a13140ab85ff00ba076c0db863306a20cdc052800514fa4a72023c055008e193c027857b199a0d440c3404780aa004402380010166005422290fd00e6017429e875d23b2076c0aa81b10aee15f40a382c90b66085c2448269028901ce00a8445000600044bc85770afa4334198894480ab011c00080030166005487e805500e6020422289410846110c21f86410bee4cdc29f80b11f52404c048844f068a402a058c1cb117902467b58ecb1f52404c804803b089e402c1b7833d201a0bd4808407380aa011c00080b3002a111487e8081088610fc32085f7266e14fc0398091117615dc1024073800200543278357068a073403990112016404c7978d732011020690e8bab04b2005422290fd24da000405988bb219a07fc2bb83311091)) (q (ReplayFast.packedGroup 6 0xc8c19283c103a311343af41cd8a82331c7048e61069200f410780e71ca201f4167866522c645c419183c11d1215746e280c78356031a0e4c3bf021507064978d12837f17fc7048e0d023e306a0dec1970786042a0cfccb71976327c3c48ca281c3039c0708ce4830318042ff857e8093061465b8049193d00460c0833d0022067a0dbc6010c7a06c414993c1033720840eb4011802218042ff860306a6397c8ec857f0a82066c09b82b1056a37a414081b70bbe179c16481fd07d106de09b940b036e022c7fe8d2a836f05647fe94571d09066e3008603021a17fc30080110afe15040db8d1d1a0200fc1588d1305020a4c0cd8d0a836f17fc300857f23b20d4c2f281b702a6428496341b78bfe180c2f281031ab2352c214815f023e24f20cfc60119760d4c8ec8cc7033e325c0d28c93194a24ba0d2c6010c0604320cfc6010c06113c497810d192500460088e170303017430086030c7a075c0f38d2106320e6402340118c02178c2ef85ff0c06079c6f98caf007e15fc19e83530a8238647128011002615bc10694cb1d2619941dc91631c3a470c222882507e63c22008cdf301ce18fc31e847b030238ac00883c102be34420cdc20d047e5204a65419994d60bbc52d418d91e22b9a0c2c03f007a36420c0c05902e505f66598d111c5d05ee4158bcc82b718042ff8603104a2b740e5882b18a503d601e834106a60d34280815b1c32388470b8e2708a603a41678d4301ea03e40a941799752166c5d341758c0217fc06140d58dfa03520b7c2b305fd042630085ff03ae04220b1c60311b9056e1a9834d068238647108f0b1c2d052e5738d0681c7038c131414588262c520a1c255248216f205fc0eb076a02fa09ecd15017d02d62ce850f0502444405a928102d24b2c842877b15d21d0c32e8653231e4bec1d980eb01c904ee2fd826d1f9a110209cc591277501c60388f14825b01c47cf412b80e23c6a093c071027504960388bc8801701c4005411b80e2524a087c0711df9042e038887c820f01c444640f580e207a2078c07121ed03960388e3a81bf01c496240dd80e2194206bc0710c9903560388686819f01c437f40cb80e2473205fc071244102e60389128816701c456f40b180e244aa04cc0991c49029617781cb02b5001e003874d0b1e4b7c1fa895681431f6c09f409f925e347a04cc92f1a2d02461498ff0811b2cb405f8a74811734a4649815d1a0102260e892de80e7072c51a407180e201cc316860700e101ce039808b0eea44f4044883681171dd489e8579011a022c453858b0a2e1d62044cd5f107901ce04487750e4a203c0488073112502463928d78811347740384073811202344418d57097612dc4318875099200543eb4071904e01c40398081895a0002039c7d1033a01c610b80710f7e085c03888890102219c0468073044221fa040c121091e35da039c21700e200144094071906601c400084ab105901c604680891aae1c9c3898e7b0f4501566928d130b8234ba028c2bd01b900d691e8264803716540484005800a00544ad8cd919c643342744005803600142c78e4319ce2112002c005006a0c2c2bf4047a47608e2021c3b107d5001624e8015000a4d0201ad1e10e4200d46a4804323c21d7201ac49d088a015c8f08d4900861b8c0e28119260a00541548417003632b430182590562027c8e98767003215b407b87d90a6e17f430280470db21dfc31680351745011e94d899880874c143208cad1a920e3c11c403594b602fc58c401b893a005431d93050bd2105c2fa85f10086213a00ac4170c4a011c0388087002a32b424e801b05fa00d42f8884f06ea020c02a86250eca014465882a308f20f4c3ae84e900b7067415a405180ba1894028405580ba18940818051829e42dc0584035802a180c02380870036189420b87d480374c146a491e10c76016472d86a9093a105c40e8102802b021c0238625082e180c00a801b011e2f9c8a985fc8037005402a91e105fa105c4068051024e006c03886250c0600d402d8e5522160ad431c88230449016e20b805523c21274040801b00e2011c312937b195a01548f09317082e203417e8051024e00d400a801b093a021c03886250c06016c0df85a30afd016e0588083273a1d3a00ac05523c20bf420b880d00a2049c023895b1cda00d40fd801480ab014424e841700b610ec40d805480b701446568625082e180c320863b0149014624e8087008e189420b860326c2016c6a488990c8218ec18680510cbe1eec039401b810e011c31284170c06006c04c8e5b01424d8402d864100e5028630180990c4a011c20b801b010e396c5f386a9045206fc2d180710afd026624e8cad008e189420b86390be218ec32f884f0876206c97a80550106049c05082bd123a4cf43a780b08037127465680470c4a105c081895b029e006c2f8884f26660264079874e8037127420b8103029e32b402386250c06373c66980b3003608a43d7881b0c82029200dc49d082e040c0a7895b003603548d5812a81674d846a48641061a197c01a40b181320b6457640a58eb6216204cc2252166020a048c4c31c05021e02380871cb614942c98cad1a460c2c8f0853710b1021e31d943680e301c4185808726ae127c20b881b00e2011c3128055012217c43798099060202b457692e88133105c30192f5066e) (q (ReplayFast.packedGroup 6 0x328c2e09423199e1ad4035855b0dfa08e4049ccbb27aa0444a2c407f8302000c0398a3500f61504008863d25de01fc6e085c11b9a01ac2ad82391b7233d43329163259e04446de941d1b6d01fe0c0800300e628d403d803d0a823fe4a11407b8a82000c0088c9f1afe366423085c11b26156c6d1407380e601ec64f820d1afd01ee10781d880e732ac6c2820b1b5501ae0c085410c0217fc0358003002228d40398cab1b0a36ac97781f519ea2b9c3068665131645c486d40738a8217040398c9f1afe368c230855b1b2501ce07586010bfe2b9c842866304820ed40cb80f1194600f408d406b800600446618dc11c0a3664977820d08ae508a001c6010bfe000c2bf40098c0218f40d8819a8007002400886010ac6000c0eb806b1986327c2ae8ccf0b82245c572406b8ac6000c004801100d615742ff860103ae15041a6807300f617046d18e89041e00f45738c231cce120c6fc407b8bbe17fc2f28a35041e36246ce807b08f20a4c158407b8bfe180c4b440739d0239746cc8243041e00f407c86650cda458c36693d501c639aca0e8cf680d718042b1800303ae00242a080110aba01ac03d8e5c80d7012400892ef0a8201ac7338e571b4604443b680f880d7090c2e08a35041e364c0358d90800700242a080110c0217fc31e85e50006330c2ae8ccf0b8232bc049807f069a327c1198cc700e64f0464382930206047a049ccc30b82090c65d80eb196e01ae088918d0df5000e00480110c02018c0358e5d0aba399c2e08a35041e38646c9807f000645fc0db8e4519e238cc6a683810326043a035c55d00121504008860100d601ec0498e57007e044437a86fd23d219bc64a80f919fa000c6d1409380224bbc00485410c02170451a820f0126362470b8003031233a2049c5ff05621704300828f0526024c69a8d4b0006062466b409384860ecc30080931b1a05f471780031d6633b2049c24300c6064c322810f025604b40b58e5306f20b349908e4880f74bbc2ff8e811c9a090c0968e2105620a3c1498e3903263552035c63d00fe08e4119941d00d63664735803d1ae203e2035c06b1b4639d401e80f90eda4b3a035d3c10486170451a820f1b2a36240b5806b052636340c98d3480131504008863d1c0a32ac2b1855d01d237f47088009012e339403d8233278237cc03582931bee34fc1278193025a05ac0498dfa80f700442a08cab0ac637f42ae8e111c0a025c67280e90012361482486010bfe012c57382ff1be60de404d8dfb283a380496786e50dea37448ef807a8137018c07485ff0222471c38582b10f020a3c14985a51bee34fc0c980ca812f381407480091b0a00f431f86010bfe18f404b823900962b9c17f8379075a0d34704809b198219d424582d6801318042ff807f02e6000c6fd803700123392049d41d1c0101fe02e817280230d4c00885df0bfe179403f83c707920fbc2398093023e306c0ad8d9e812703f403f83c90bbe17941e283ef078e11cc1e581bf01ce17fc3018601002236740e68e611cde3a24742803d041e07e42338acd11aa216ca138ac880ff004430085ff00fe367419e81cd0afd01fe07e80930022063419e83490092035c0aa80c70cca01fc6c294cb1afd01fe07c8dab041601fa063c63d0466458c8b8816f018e17fc301820f2846067c6db91c3108211146e484250a06047c570416f9b0a35fc6c1820d22dd031e6fe8dab1bf60b3c10580c681af004404980fd031a0cf41a4804901ae055607b874c81af095c1a4863d0466035c33281510c7e18042ff863d0d162b9c0b7804a81f3083c3cb40d784ae0d248b180f901ae37646ee91c310820b3c9ea84451bd60c8c6f083c1012a186c99c8dee81f3364c6c893d5108236546cf809507d1035e8b18063035a06f46fe8dfb059e470c06b8445089e03e469f829b02a906f610780e7047a4f7403e418d8a82060207ec5ff0c0203f42a0857e81fb0cf465d8349196e004464f8cc71956024c30085e30bbe17fc07e8ca32422096c0c68209234906368e193d515ba32fc20087b481fb004464f80930c0217fc31e80fd07e632bc035828f0466063415640fd812617fc300857f0022327c66385e502b603f40819239195d067e6fe94231b71024e1a981810a8200442ff8603067a024c6c28c9f1b2636346ce80e700c60d2412080491b220b3c0708d9f02a219948b193d523860c8c6ca84450782368c2ae8d7f041a20941f9933282a3361407385ff2996494c6bf815d1b120ac41498d3481c3065c1df80d51081024e0c08093195632cc0a8820901c2328a0a8c093069232dc0c0833d197632ac0e6854100220f6c51a81511946067ca1186b50dfa21040e891c282a332cc070c55d199e42843228cca81270cf40c08541007a03846fe8e33041e039c120807d0cca45c4a118db90aba399c1ec81bd1bba398c049825107d103861a4803d03020cf40e6854101c238bc6fd8241041e039c03e866522c645c40a88e53284636dc2ae8e57064e140c56e4151832e0722070c541059e07546fb81db041637cc6d5855d1c22054407080191a2631e44978503089238320a8c24f078204b4688819302be34fc689810502a1076e01e854100fe19948b191710646031c1e08dab0aba384203fc07d00fe03840af80191a250756167803d0a820f6c10780e7146a01f433291631082) (ReplayFast.packedGroup 6 0x90401d400b807a4bbc0318003002216fc2ff8603095e13bc0328d431a7e35546ae82b5076a0b241f58d470e0e090400540658bfe180c25780030aea18f42e7860102ae46bc0a98281005e476462080731192015417b819d056a4a5407a801280ab341c68982711a1500f60018011001e16fc2ff86031956330c6658c97198e00e41da8341197601a4257938b195e13bc64d84b907d6064465987070482033a00cc0030b7e381465585651c01004609b85df0bca11f400780030c7a173c008847b003200f42ff8b7e807b17fc09b85970bbe179c88d82b7054e045403a4019800618f42e786010022079c022847b001e165c2df85ff0c0600f473e8ccb1c1a398c6e4823f0766083423086cf0aea198c2a2801911c229aa01ec065032a114c01e404587aa2faa01ec0030b7e39746fe8cbb1b7200e41da823f0077083405c4011801e000c31e85cf0b2e18042ff8011007601cc2ae8e55279208cc01e8ae721fe114c6fe820f197500f66cf84531b2500ee31e85cf0b2e16fc31f85ff0c0615d400c803b14d62e8c30a850f11c2296c54987530e962c142a5831f08a639f4706823f0d9d00ee31e85cf0b2e15d400c86030c0e18ac3bd87430076299428790ff08a6152a01dc5750c0e18ac3ba863d0b9e165c00c863f0d3a00ec0378753130100ee31e85cf0b2e17fc01d88cb04ca4be4528403b8c7a173c2ff8673033a0d0415a944c803318042ff86031516298c583862b0eea48944644011800615d42ff800f0c02180c0088a7114ea2974303829d12ee29341328a088023000c032800f0c7a173c0398e55279208cc0b2834d0022327c6cc8d9f1b0a360c6c98d9125de06541da8eeb238e35a2008c60100ed003e001863d0b9e18fc2ef85ff0c06179423f850b002204dc23b82010aea20940ad80191b12367c6c28073032a112c5228e55051e4f247f48d99076a03ac0078d92803311fc2ef85e5002204dc23b86030c7e142c2ff80030aea180431e85cf03ae079ca3d835b008a515437b80ad08d9004600c801100734bbc0758caa803318fc23f850b000618f42e786011aaa39f400c8d25125e11142248e5d0aea0f541988c7903ce366200cc1050c064e4c31f86010bfe180c31e8de9267638846cc935f04720ad417f8ae6802311fc30180191996004464b83b509e200e4649810527264cec65b8113191d00e64978429089232dc19b8cba8033000c01d80390e1647bc329863f08fe142c2ef85ff0c0617940dd844508ee11cc49780191be60264a0b81051bd200fc07c8d888033000c31e85cf0bfe0ac404882810032069468981f71a15006600185bf00e600642aa403b8c7e11fc285863d0b9e177c2ff86030bca38346ae81bb1c4e111423982b1125e0244140814f1a5637246f482711b3d00e627883b525aa000a00cc185007600e401e834d1a0e006466e4011998e330c3018ccb208613c45b44003800600440c0854100f601fc02a8cab1ba236ac977916f22e21994300860319ea01f46c28037007647640988d1280ab01fc03d81810a82000c00886010c7a01ac0eb88210352024c97780551b8208fc9fa942080ab4bbc31e860103ae20840d4801f23b228d42a08603012e01f401d81311a160154230855b1a3d025e332866d22e21b34a108263047a369a049c07b0c7a180403581d7104206a411a807f146a06042a080030022330c65185c12842333c35a855b0dfa024a03fc07b0302000c00886010c7a01cc0eb823500fe025c6618ca3195e329c11f80eb0a8217fc158828121261ad432986fd0d96099c2e08ccf0ab6024a04bc63d0c02075c41081a9003e08d40f391d90a8217fc301806325de08346e080131b4e025c08682b51a16057c0ac8dc51a720d341a082c9247e36dc6dc8db31b920ecc0888197048d025e11e85410c0217fc30180971b6e5054332866f0432458c386821d022236e42ad832f068237346e285c1240a3c1c08f8c39190e278c62d40978c02180c19b941d28aa36e46de80ad259e04cc37e809b1a1501fe03d863d0c02000c03981d7104206a400f823503ce47640c085410022180c7028cab1ba236ac6f992ef012e37eca19834d283a51547048e01015a01fc96781330dfa344c04dc66f1db1025e2a085ff007e025c6fe81110df6450c15882812125025e12283411c1201fc2b3925280ff1804301815f021a344a03dc0110bfe01ec0d992371a4200dc02e805900fe38146558ce51bf6344c9778c9507022a8c6608dfd02be0d04704407f80fe01ec0d98d2100b2017401b92370302000c00885ff0292025c1068dc119be36dc6858c95070219ec5518cc10e1a36e40af92050ab60d047444097802201ec91b81490366348402e8037030217fc6618c8f196e32541c0867b15461c3465d92050ab6333a03fc07b246e00440d98d2100ba016401b8181000617fc51a807f0292025c6618c8f196e170464a8381199e2a8c2ad8cba812f025c0a68cf6812f15042e080971b6e395c230855b1c89025e2a082070cca199c8b191e90222325467e855b19e101fe7028cab19ca37ec0c7820680f701ac6c280031b5606ac655803d00224bbc70285ff00e628d40c085410c0633d40fa81cf0cca458c8b881f321b650947ea826f0ab629ac6fe8df902221d5c30c840905aa451a035c00300e628d40c08541002218f403d807f1986)))) (q (q (ReplayFast.packedGroup 6 0x17fc30188c5037617fc02d4013801e000c30085ff0c7a367457380118c9e08e2005c003243a18f40058239001e18042ff814a801f002400180f30c7e18042ff863d026a193c1fe82b51c6a23c2005c64f000500260048e21000617fc1a2835906a238647128e17018a35cc3278ce880130d5c001c037003e004400185df0bfe18f42f2800b0b9e0d4c23c800f195e37cc2ef801f00221794001863d0b9e0d4c23c8037088a002400c8e2b005e004a005c00b006e000c2ba86aa806f000c00f80110c02180c01c83ff09420d6c01d81d703ce4764a2a805d0dee02b499d9237003e12842228037000618f41ff85cf0b2e004400584c90bbe17fc30185e527020a0401e892f21fe231201ec009000616fc2d8403b807200240398a23001201cc46485ff0c060b2c0ce82b1025e0bdc1408055192500e600580030c7a00e484f85ce80734604005401f803e002c001863d1e2e173a01bc1c11c1100be1e08a5880330044730809f24723862004c0090006006400885df0bca007c01b8575040600bc9c0403786a6006200fc00307fe42f40054009800600641ff800b217a18f400185751caa0024119801906a60ffc00885df0bca11e41498e2502c6042200cc0110016132400185bf0c02180c31e85cf0aea11ec2cb8c41148a3954119801f006606a400c8c9f1b3236146c98e371b06362403183b3047a0a4c1478d351b1a064c77580df238e47bc1bc8319009236449f28d69059e049a00cc6010bfe0112008c00b0992000c30085ff0c7a00442ba833d0b9e165c00c847b1caa019464f401980320044a2382c9195d006600580030c7a0cf42e785750bbe179c00c82a708de0a94a6c4019802217fc08a944a80230cf400185bf0c7a173c977857506820cdc0088e511c1239e401f80191b3a059407c85650cda39bc36685b70286379a00cce09000615d42df863d0ba2244c6e240118072111400183370c02180c4978019002200dc01f80490dee34740eb91d900ee46ea008c019007211144978003066e0d042ba92ef0c7a00443008603007a19948bc804303ae47642e8803b00d646ec03b80590ded01de056836e80d7000c2df808b1a2634946ff8d0a80870064001863d0b9e165c2ba800b099218042ff80430286019611980458cc62b9a021c019007211144978003066e004431f8d071a6a057407f8d6306de05fc9af403d8c02180c929815d011634fc08680f902a1006601c8445066e0d04008803d125e4bbc300860300321c2c8f7804324a601f4045810d00e5010e0018043009100f6001863d017a173a00cc00325de16fc00c8043007600f400185bf1c0a473c70040438c7a18fc1d1892f0c0200dc01f86f7071e347201ec9131b7a473c6e04019809201cc0218019007a000c2df8d511b7a057403c4043809200ee00185bf1bf6244c6db403980060cdc1a0857525de18f42e780110c0217fc301804527924d8c0f3804900e601f4337870d00722094977804900e601f4337870d0072000c2df84ef007600f40218e4c807b4bbc039807d0cde1c3400185bf0032473c4898dc0807735440ae88c88073000c2df8e511cf2473c73740118016000c31e846f0022173c15280448023002c23780030c7a0ffc275400f85220ac2005c00b06a6002c00183ff0022177c2ff86030bca00e4239800f007600f42ba8349104a056c032806b1bee1914708406b80c6039c106806b1b7236dc6d9824101c101ae72a80091fd236446c680e11b2501967068d9f041a372472a8008807b000c2e5800a8077002c00185cb1d0a003c71e86451d11003e2f285df007211cc005800307ea0ffc007801100c600ec2e58575007a3a147048e611d120f0c073824300ca3564229819501aa32a2032c29102e900f630186010bfe05ec0a2815b05de2da401e848717b900f62ff860316f24b2c60c403b8bca177c01c84730006002c007801100760ffc2ff8603069220940ad8dfb041a36448bf8db680770d247284039867a002a007c0030016003c01c80f707fe069a01cc3f107fe03dc165863f0bbe180c2f281a31f7e01440ab8353067a11ca007c5df0bca003c01c8476801f002c001800f0006002c2ff8603110a3892008c00b0006177c2f280110076331c23b800e8077002c00185ff0c062214008803980160cec8d44011801600441a98cc68023000c2ff86030c7a003c222892f1926041499d8de904720ffc472400f8bfe180c1ff81ba801700ec657803b0016004464b800f198e118c65d80691986332c1da8039088a17fc01e8cb71ad2471c158829105260194659403d801e00ec1a68cc68077002c00780030c7a173c977803b007a17fc0358341066e38247428e251ca20ed41588091007e0a446e280771c7901ae22285df0bca11cc1a6806b1c32385c6f982cf007e1564107820d1b1211ec009406b8bfe0ac4148829300d639146fd8e531c5e36dc1d98241032e0834092406b807e01ac7318dfd1c6636e41da8077832e0904106810a80d700fc03183b31ad20b3c8e3855900d60194706820d1b9101ae6d9820d1bed01960cb80e5019609046d5403da5de11142ff8e791cfa38842318e5d077e0d341588e4d05220a4c6548e391b82471c072403b8bbe179423e400b807a4bbc03180030022003c2df85ff001638247128e791d0a356425c82b105260ed471e8dc5032e) (q (ReplayFast.packedGroup 6 0xc3c01c873f0c0e16a401e4039a2221dd401c82df039625ba01cc00b061e165401c803f097e44443bd865d0eea094c2919130807f0c3c2ca803f04a6377c898403fa2221dd416f81cb12f644443ba82df039625d488887750e22386c0044039801644443ba803907f244c416f803d839628ca01cc3f5061e16542e785750d4e068a01bc48d016d00d601a86390472193c01a8639046648c411c80a704ca1a8c112869700ce08fc90682c9196a020c3419233266647ec97083af016100d68e9822505921a04041835d0d9201a4351824123f600d4997923326661acc1d783d1043602cc2e086c2806b18ec00580ad253e1e52019c1c505fe2e740e58198803f163c27f801f0a0a19cc96f4031894a0002017c4cd001100b6888877321061dec32e8281106a166c3039307265a198c32484d70482003a015c0dd0de900a62e0926a8007000c3804027800645a2011c0032129008600182dc803f000c854401b800617f200cc121135d002e05080190956000400582ab003212ac000800b00360c1465687b7025215f426191e7037215dc85a82c1067a008446c8c6513e62d245a68b51040a122422e401b803212ac0008db50be633bc2ca8988803332b4004801b003e009c00c8022804f006c4df40238036002c01389be803f007c2ca813e803f29242618a2f00a6129c184801b9b1e000c18284c30036110c22085f3003e16441a982dd15f9007e26183050036110420d800b253a02b400f401b8036000c65684e7004600ac005830501b2130c2b88591049a35ec161862703720ac40d88a11036a08942fe843305820f6c19e802918362e8c4e38fc320b2113c04640298c5a1df439c814710c2085a00dccad0016030c2738023056200a42ca81d72006006c5734029860a00cc2618183254d008e18281830986008c1d582e506a62bf2011c5950b22008a013c2f1136d008e005801f956a006e1788aac8017002c00d83f307ee069a00dc01b00160fcc1ed8cad131a007c0118117243a00240eb84e7004e03145738c1b1d96404c0ae91af1f51009e10b814709262062011c3530015007e005801f06a638fa00fc00300160fdc1f6831100a2164400d84c3223a4eb4321401b8006002c00f801b06aa12ac15a8225212a26aa00dc305022e008400d83088043008c057401f803e165401080ad0cd200d2010c00b09860c142ca83ab07ee0fb402888c1275a326200fc00b0986165418283ab130625fc1a986e08033085c03089b08017002c2ca8afd01560c14261865b10ba23040c384a7219a46fa005c00b15fe449400184c3001616341828a608017000c010803d006e04fc18284c3195a002c18885710b2204e401382c1005e46fc06d8019003e392c5308d450866040400182a70f821acc04e8e2d133e1a8a00fc59106220c1426188a3232a0934014400b804200f401c8305001602548df80db0afe130c0eb89870446017c25487ca8017008401e8039006e04fc18284c3195a0e8c1438639005a002c00f832d277d007e20d808f0096261c05180a900a216e40a983168017000c3118305011e130c8d68cd30016007c4c3402d807215fa010cd4f224a000c20c8021006200b401c8037060a130c57f8afd02720e9431c90d705ce15fc311856f052e1ebc14582cb009500f601e83050c9e0e948df84c30832269a01ec64f01a242d44488986807326345504037806e15f42bb85b2806f000c18284c3007211042f685f30bee17ec855802702ee0a1c2bf81d7011e15740b680368073000c18284c3007216cc2b886230aa6156c0b681d7095200f421d802306b617cc3b788c2807b32b409f80390b6615c40eb8009060a108c1bc847f06b244941d284e707a246fc166803d2222306c57390091d963cbc71b8778807b1df439c803b9b5a085a01cd12515fd00de0e180a9130d00be2fd879b00a646b200fc05f0f7a212a00cd1af02a6106c220401782420a5431740138006190a005c00325c60772004c00b001212940094009801615ec004800b095a004e0008b4a8013004c579800b002e0004255847f00262e0c1378009127e303c09086d714d90026005800108fe00244a08b0902820484912869b02c10026309800b000211fc273800916d2252c0a080c88013002498881468013002c0008931028218d400440178026139c0058bb717862c042688915091205048778b470956055c7e940139706005c5b9801309a22f0a00bc00b002e15f461f857714da28ac5bc40178016004c2be8bcb147e28ac2bb8bc68027002c2be898d0aee2d9c0098367042d004e5c4859d1709002e0058b4a801f0aec2d680be80172e2c005801722221dd439f800f016a004c51a81cb1cfe31c2009cb8b00162b644d9801307ea0222009c00b001e143c11d8b8a801f003c5c5800b22221dd439f801305fe071473f8c710aea31b2009c0131716002c8888775227a1cfc30389b30b522e1a009cb8b15b2002a007c00f14162e2c00589b314f644443ba873f1cfe03ec590400f9716002c88887750e7e49c45c3400b97062aa44d9819d1716002c4d981d3001e2fe426f857117ed003e5c5800b001e318426f857118bd003e0058b8b22221dec32e931907be4bec2b88c6c801715e45c4400982ae3f0a001c0030c0218f4004804f03ae34840d989588013000c1ac800b002624bc222800f0012) (ReplayFast.packedGroup 6 0x6c5ac806d0b3a15dc5b5401b8006004c0ce8217028e0484018857b0e6a2d6c5bb80a51451004e001819d042e051c0098ab101a600c4553401780622df2009c035004500460108002801f15f4001400d8aee000a003c57b000700a4001819d0049000e001800d001603140028007042e007401c801f00250036012800d0066005a006c011004e001c00b802d001a029400d80fb001d00b6014819d042e001c0e9801f0ae200b42ce860f005e1d7a00fc21707be006a00ac4090c221772002c005004e127c00f801505561bca00ac037093e007c00a8aa0806f005401340338242031200cc019028d00862558000800f001c01b401f888a015a009c4891005001e0148003804e003c00183f501120092001c01300064b7c1ab840307e239942c782cb000e08940aa80210469000e2ba80130b1e21bc96f83f108060ac47328051034600b42bc858f007e00d401080031d1608542d3800d0e5a00cc39d401380760b242c785750b2e15e400686a7026a0894009801f108a00847458d1b042a03b201dc5750d4e0b2c2c785750076036c92091570026007c0d1801300423a2c0238226807739942c7803b006a2e94010800304aa3a2a01dc167113900360068b9c807300340bc4037801a2ea2016c00d174500a60068b56804f003455a4025801a26fa00ec00d16fd006e0068b62802f00345b84011801a28da007cba7001b003c2b8800f0af20024006800f002e006c0089111042e1dcc841802503a60c7400e40259a5a475c558401d803a021c0208aae803b2de45be84df16f5006e004800d22221df439c80170022003c4c38087023e00ea006c017004a004400786290616002c00681c5006e009c2bc80050c4e44443ba877b0da6197400d801d0341006e01a84c5027602144c1824d12fe006a013c985001d005e0078027002e26f44dd84df0ae226e200ec9ad137a4c644dd4017801e00740088027007200b48888775154a005c3bd865d0e8609f42b88028802f44443ba8017028d00b60e9800d038a00f42b891110eea085c3bd865d002e00b201ec629018900e600881e2806f15c4007402d96de2b342e183291482137c5af40298e222a9421685d70ba62acc55781690b3a170c014862e804b0094013c579001d0096008800f15422d5401285711396137c4e4402583a644443bd865d03422d1498c8b52802300444c3800f0af200442c981af22221dd4004913d137a26ec2cd8957042a42444d64011801e009400691d3001e0044314819d056a13041128d9a8023009c0084025804a003c0e98027803a067488887732106009c9848abe804f009c03a82810012137426d8abf265a201c130825f0279009e88887732106181c4268abe804b003c2bc81d3156500460078579033a2b02007c00f002226da007c011173200940078027033a00445cd802d038d009e007819d00222ab400891110efa1ce43ba8025004e321463a8009099a00dc616800b000a124201bc011091a00dc3d64027801244443b990830c0e003c00880250c52009c63b82491099009e00891110ee6420c0128d2d0b362e6a007c607004a01d4888877321061dec32e8281002200745ea884717ae4cb4983884d2612097c0cb800e804b00445a7819d004e009488887732106163c008803f0855009e0088aac804b00445a7401d804e007401c8579222228d43bd87730cba420c01e80250652010c98384f100e21f8c00587e88087299c0058a56804b009c2bc8024807b009c2bc8663004b15c40124039803a123487d877d0e7236b400440278012009c87d877d0e7236b400e4027803a0044356401d92de004400e8a43033a009a00ec027033a15e451a91110ee6420c3bd865d0fba291c303801c804f1fcc0088a7f22221dcc841877b0cba181c5408579146a0076984884d265a4c1c0cb8241020d004688887750e7e0074008803d00dd004688887750022010c20d830f098a012401382df02320114117929c804f0c3c01381c51cd9009e0218011038a0c3c024858f05e244443ba913d001200e42968629004e2d4c2888e71042a19a42bf84a90b71012602185f319ce0042022c0430022105c08f91110efa1ce43ba873f001239fc29a82eb05be04647e58027169213d45e8404385e20044187801500860114303803900122d4c13c8b490a2203ba022d1110eea1cfc29a82eb002239fc02182df100a272a021d1110eea1cfc008801d05fe071429a82eb00864fcc08c82de808744443ba873f003a0bfc01ec1c51cfe26ea01cc039007900fe01a8c28807b00745a24011803a004401f803d168900fe00891110eea1c4439f8039018209f411b4039803a0bfc00e91110eea1cfc0e28814804f007417f4011802200745ac4011a2221dec32e801116de009c5a3819d16d24c645b64027803a44443ba873f00de071473f89da802344443ba873f0022071401c801d004e08dc88887750e7e39fc5d64027807244443ba873f0022071473f8bb480230c3c00e806f0072163c314803f004e0ad40088224807f007401c86070a5a2d1c51c803d017614445d6403da2220a843ba4039803a0bfc01c91110eea071439f8dbf22221dd439f81c51cfe15d46194039838a00748888775278a0bbc39f8e7f05be0484494401d861e00e48888775098e02b42ca803d05be04640c5801d002500f68888775227a))) (q (ReplayFast.packedGroup 3 0xc82000c007001e002c00680050032005c000801d00120334008401b8b4e1674007801a800300045a2401d80022d5200dc00117b500660008b4e802f00045a840138002288a008c0011691000e5a380018006000431a801700060064000847f003a10240a3842d0e321a7c0b0800300260044097801f1f0e020400c844508a6006a00fc0030682000200ec003010200445b48019088a004c09784d1003705c47c64019800600c4009804d000600c4009800d16f200642bd831513c900660018013006225da00bc0110032004e001819d001e00440a3821700262dbc0908735002d004e001819d042e000423f80110026) (q (ReplayFast.packedGroup 2 0x3400b4001800e006400080030026072c6df873f0e7a002408e81230026143c13d80150c1e001420685dc8013004c0e582df0a1e49bc39e87450e8e1c5c36c827f0bb610bc17682f30f161d2c307801b0c8e152c00480050812359a004c273081e1772002c78b0e96006c323854b0a9a0efc03481e50056) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36560 : (runProg 6 (evenMask 217) (s36560,get4 s36560 0) p36560).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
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
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h63 h64 h76 h79 h80 h84 h88 h90 h93 h100 h109 h116 h117 h127 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u29 := (R u62 (R u30 (R u26 Z1507 26) 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have good : Claims4 f s36560 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4182 u84 84),(R Z7527 u28 28),(R u1 Z4 1)⟩,⟨(R Z966 u84 84),(R (R Z5058 u22 22) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u100 Z2074 100),Z5736,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6510 u88 88),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z166 u36 36),(R Z4631 u109 109),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1341,(R (R Z5174 u84 84) u117 117),Z1341,Z1341⟩,⟨Z2243,(R Z5853 u117 117),Z2243,Z2243⟩,⟨Z3385,Z6686,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4816 u29 29) u76 76) u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1743,(R (R Z5435 u32 32) u109 109),Z1743,Z1743⟩,⟨(R u80 Z2487 80),Z6102,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3663,Z6885,Z3663,Z3663⟩⟩,⟨⟨Z685,(R (R (R Z4917 u14 14) u84 84) u117 117),Z685,Z685⟩,⟨Z1937,(R (R (R Z5559 u29 29) u93 93) u109 109),Z1937,Z1937⟩,⟨Z2735,Z6352,Z2735,Z2735⟩,⟨Z3866,(R (R Z7118 u28 28) u88 88),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4346,(R Z7589 u28 28),(R u65 Z23 65)⟩,⟨(R Z1072 u117 117),(R Z5096 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2131 u109 109),Z5768,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z3058 121),(R Z6550 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z287,Z4699,Z287,Z287⟩,⟨Z1390,(R (R (R (R Z5222 u22 22) u29 29) u32 32) u93 93),Z1390,Z1390⟩,⟨(R u100 Z2273 100),Z5976,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3441,(R Z6737 u88 88),Z3441,Z3441⟩⟩,⟨⟨(R u26 Z456 26),(R (R Z4851 u76 76) u109 109),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R Z1787 u36 36),(R Z5469 u117 117),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2535 121),Z6144,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3729,Z6911,Z3729,Z3729⟩⟩,⟨⟨(R u80 (R (R Z805 u76 76) u79 79) 80),(R Z4959 u14 14),(R u80 (R (R Z805 u76 76) u79 79) 80),(R u80 (R (R Z805 u76 76) u79 79) 80)⟩,⟨Z1969,(R (R Z5578 u29 29) u93 93),Z1969,Z1969⟩,⟨Z2832,Z6392,Z2832,Z2832⟩,⟨(R (R (R Z3994 u29 29) u76 76) u93 93),Z7202,(R (R (R Z3994 u29 29) u76 76) u93 93),(R (R (R Z3994 u29 29) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4414 u29 29) u93 93),Z7631,(R u1 Z40 1)⟩,⟨(R u7 Z1137 7),(R (R Z5120 u32 32) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2187,(R Z5794 u109 109),Z2187,Z2187⟩,⟨(R u126 Z3207 126),Z6592,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z311 7),(R (R (R Z4747 u14 14) u76 76) u117 117),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R Z5244 u22 22) u32 32),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u126 Z2390 126),Z6008,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3521,Z6797,Z3521,Z3521⟩⟩,⟨⟨Z503,(R Z4869 u76 76),Z503,Z503⟩,⟨(R u116 (R u100 Z1852 100) 116),Z5500,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨Z2613,(R Z6192 u88 88),Z2613,Z2613⟩,⟨Z3778,(R Z6996 u28 28),Z3778,Z3778⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4981 u14 14) u32 32),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1996 7),(R Z5622 u32 32),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2888,Z6430,Z2888,Z2888⟩,⟨(R (R Z4054 u14 14) u22 22),(R Z7253 u28 28),(R (R Z4054 u14 14) u22 22),(R (R Z4054 u14 14) u22 22)⟩⟩⟩,⟨⟨⟨Z88,(R Z4573 u117 117),(R Z7763 u28 28),Z88⟩,⟨Z1201,(R Z5150 u84 84),Z1201,Z1201⟩,⟨Z2223,(R (R Z5819 u109 109) u117 117),Z2223,Z2223⟩,⟨Z3339,Z6638,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4779 u22 22) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u65 Z1700 65),(R Z5296 u22 22),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2423,Z6052,Z2423,Z2423⟩,⟨Z3579,(R Z6844 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z4891 u76 76),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1877,(R (R (R Z5538 u29 29) u93 93) u117 117),Z1877,Z1877⟩,⟨(R u116 Z2648 116),Z6232,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3827,Z7087,Z3827,Z3827⟩⟩,⟨⟨Z917,(R (R Z5021 u14 14) u109 109),Z917,Z917⟩,⟨Z2046,Z5711,Z2046,Z2046⟩,⟨(R u121 Z2950 121),Z6470,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R Z4139 u32 32) u84 84),(R Z7491 u28 28),(R (R Z4139 u32 32) u84 84),(R (R Z4139 u32 32) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4203 u22 22) u32 32),Z7543,(R u1 Z11 1)⟩,⟨Z971,(R (R Z5064 u22 22) u84 84),Z971,Z971⟩,⟨(R u57 Z2086 57),(R Z5743 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3020 57),(R Z6518 u88 88),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4643 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1365 u28 28),(R Z5180 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2249,(R Z5864 u117 117),Z2249,Z2249⟩,⟨Z3412,Z6698,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4820 u29 29) u76 76) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u100 Z1751 100),(R (R Z5439 u32 32) u117 117),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u80 Z2498 80),Z6116,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3690,(R Z6890 u88 88),Z3690,Z3690⟩⟩,⟨⟨Z696,(R (R (R Z4924 u14 14) u22 22) u32 32),Z696,Z696⟩,⟨Z1952,(R (R (R Z5563 u29 29) u93 93) u109 109),Z1952,Z1952⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6362 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3881,(R Z7132 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4380 u29 29) u93 93),(R Z7593 u28 28),(R u65 Z28 65)⟩,⟨Z1108,(R (R (R Z5106 u29 29) u84 84) u93 93),Z1108,Z1108⟩,⟨Z2151,Z5772,Z2151,Z2151⟩,⟨Z3071,(R Z6560 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z291,Z4722,Z291,Z291⟩,⟨Z1427,(R (R (R (R Z5227 u22 22) u29 29) u93 93) u109 109),Z1427,Z1427⟩,⟨Z2280,Z5984,Z2280,Z2280⟩,⟨Z3495,Z6745,Z3495,Z3495⟩⟩,⟨⟨Z484,(R (R Z4855 u76 76) u117 117),Z484,Z484⟩,⟨Z1791,Z5476,Z1791,Z1791⟩,⟨(R u121 Z2548 121),Z6154,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3738,Z6926,Z3738,Z3738⟩⟩,⟨⟨Z811,(R Z4963 u14 14),Z811,Z811⟩,⟨Z1974,(R (R Z5584 u29 29) u93 93),Z1974,Z1974⟩,⟨Z2837,Z6404,Z2837,Z2837⟩,⟨(R (R Z3998 u32 32) u76 76),Z7212,(R (R Z3998 u32 32) u76 76),(R (R Z3998 u32 32) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4446 u32 32),(R Z7717 u88 88),(R u1 Z45 1)⟩,⟨(R u7 Z1145 7),(R (R Z5124 u32 32) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2194,Z5799,Z2194,Z2194⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6606,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R (R Z4754 u29 29) u76 76) u84 84) u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u80 Z1638 80),(R Z5270 u22 22),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2401,Z6016,Z2401,Z2401⟩,⟨Z3546,Z6802,Z3546,Z3546⟩⟩,⟨⟨Z517,(R Z4874 u76 76),Z517,Z517⟩,⟨(R u116 (R u100 Z1856 100) 116),(R (R (R Z5512 u29 29) u32 32) u93 93),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨Z2633,Z6200,Z2633,Z2633⟩,⟨Z3784,Z7039,Z3784,Z3784⟩⟩,⟨⟨(R u26 Z873 26),(R (R Z4986 u14 14) u32 32),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u71 Z2012 71),(R (R (R Z5628 u32 32) u109 109) u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u116 Z2905 116),Z6438,(R u116 Z2905 116),(R u116 Z2905 116)⟩,⟨(R (R Z4070 u14 14) u32 32),Z7262,(R (R Z4070 u14 14) u32 32),(R (R Z4070 u14 14) u32 32)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4590 u109 109),Z7791,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1207 u32 32),(R Z5154 u84 84),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2228,(R (R Z5824 u109 109) u117 117),Z2228,Z2228⟩,⟨Z3353,Z6652,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4800 u32 32) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1706,(R (R Z5303 u22 22) u117 117),Z1706,Z1706⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R Z6062 u28 28),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3620,Z6857,Z3620,Z3620⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z4901 u76 76),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1893,(R (R Z5544 u29 29) u93 93),Z1893,Z1893⟩,⟨Z2656,Z6248,Z2656,Z2656⟩,⟨Z3831,Z7091,Z3831,Z3831⟩⟩,⟨⟨Z924,(R (R Z5025 u14 14) u117 117),Z924,Z924⟩,⟨Z2054,Z5715,Z2054,Z2054⟩,⟨(R u121 Z2954 121),Z6480,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4149 u84 84),(R Z7501 u88 88),(R Z4149 u84 84),(R Z4149 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4240 u22 22) u117 117),Z7558,(R u1 Z15 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5068 u22 22) u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u57 Z2095 57),Z5754,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6530 u88 88),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4658 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1373,(R (R Z5187 u84 84) u117 117),Z1373,Z1373⟩,⟨Z2258,Z5956,Z2258,Z2258⟩,⟨Z3424,Z6717,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4824 u29 29) u76 76) u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1755,Z5458,Z1755,Z1755⟩,⟨(R u57 Z2512 57),Z6124,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3708,Z6894,Z3708,Z3708⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4932 u14 14) u22 22),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1957,(R (R (R Z5568 u29 29) u93 93) u117 117),Z1957,Z1957⟩,⟨(R u126 Z2815 126),Z6370,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3885,Z7147,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4390 u29 29) u93 93) u109 109),Z7608,(R u65 Z32 65)⟩,⟨(R (R Z1123 u88 88) u94 94),(R (R (R Z5110 u29 29) u84 84) u93 93),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5777,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6572,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z295,(R (R (R (R Z4737 u14 14) u29 29) u76 76) u93 93),Z295,Z295⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R (R Z5231 u22 22) u29 29) u93 93) u117 117),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2306,(R Z5992 u28 28),Z2306,Z2306⟩,⟨Z3503,(R Z6753 u88 88),Z3503,Z3503⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4860 u76 76) u109 109),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1817,Z5488,Z1817,Z1817⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6168,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3758,(R Z6961 u28 28),Z3758,Z3758⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4970 u14 14) u29 29) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1981 7),(R Z5610 u32 32),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2848,(R Z6412 u28 28),Z2848,Z2848⟩,⟨(R (R Z4020 u76 76) u109 109),Z7223,(R (R Z4020 u76 76) u109 109),(R (R Z4020 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4458 u32 32),(R Z7735 u28 28),(R u65 Z65 65)⟩,⟨(R u71 Z1167 71),(R Z5141 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2204,Z5804,Z2204,Z2204⟩,⟨Z3319,Z6614,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4764 u76 76) u84 84) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u1 Z1666 1),(R Z5275 u22 22),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u63 Z2407 63),Z6028,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3563,Z6814,Z3563,Z3563⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R Z4880 u76 76) u109 109),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R (R (R Z5516 u29 29) u32 32) u93 93),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R Z2638 u52 52),Z6210,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3801,Z7049,Z3801,Z3801⟩⟩,⟨⟨Z897,(R Z5012 u14 14),Z897,Z897⟩,⟨(R u71 Z2019 71),(R (R Z5634 u32 32) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2939 57),(R Z6450 u88 88),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4115 u14 14),Z7283,(R Z4115 u14 14),(R Z4115 u14 14)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4603,Z7827,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5159 u84 84),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2234,(R (R Z5832 u109 109) u117 117),Z2234,Z2234⟩,⟨Z3372,Z6660,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4805 u76 76) u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1731,(R (R Z5420 u29 29) u93 93),Z1731,Z1731⟩,⟨Z2459,Z6074,Z2459,Z2459⟩,⟨Z3641,Z6866,Z3641,Z3641⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R (R (R Z4908 u14 14) u32 32) u84 84),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R Z1920 u117 117),(R (R Z5549 u29 29) u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u116 (R u100 Z2695 100) 116),Z6264,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩,⟨Z3854,(R Z7097 u28 28),Z3854,Z3854⟩⟩,⟨⟨Z938,(R (R (R Z5032 u14 14) u109 109) u117 117),Z938,Z938⟩,⟨(R u100 Z2062 100),Z5720,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u121 Z2958 121),Z6492,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4155 u84 84),(R Z7513 u88 88),(R Z4155 u84 84),(R Z4155 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4330,(R (R Z7578 u28 28) u88 88),(R u65 Z19 65)⟩,⟨(R Z1046 u22 22),(R (R (R Z5088 u29 29) u84 84) u93 93),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u121 Z2117 121),Z5759,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3034 57),(R Z6542 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z4674,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1379,(R Z5212 u22 22),Z1379,Z1379⟩,⟨(R Z2267 u36 36),Z5964,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3430,Z6728,Z3430,Z3430⟩⟩,⟨⟨Z440,(R (R Z4832 u32 32) u76 76),Z440,Z440⟩,⟨Z1763,Z5462,Z1763,Z1763⟩,⟨(R u57 Z2521 57),(R Z6132 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3715,Z6898,Z3715,Z3715⟩⟩,⟨⟨(R u80 Z798 80),(R Z4955 u14 14),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1963,(R (R (R Z5573 u29 29) u93 93) u117 117),Z1963,Z1963⟩,⟨Z2826,Z6382,Z2826,Z2826⟩,⟨(R (R Z3974 u14 14) u76 76),Z7167,(R (R Z3974 u14 14) u76 76),(R (R Z3974 u14 14) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4400 u29 29) u93 93),Z7620,(R u1 Z36 1)⟩,⟨(R (R Z1128 u88 88) u94 94),(R (R Z5116 u32 32) u84 84),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2177,Z5786,Z2177,Z2177⟩,⟨(R u126 Z3197 126),Z6582,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4743 u14 14) u76 76) u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u63 Z1571 63),(R (R Z5238 u22 22) u32 32),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6000,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3512,Z6761,Z3512,Z3512⟩⟩,⟨⟨Z496,(R (R Z4864 u76 76) u117 117),Z496,Z496⟩,⟨(R u100 Z1848 100),Z5494,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u116 Z2598 116),Z6182,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3762,(R Z6987 u88 88),Z3762,Z3762⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4974 u14 14) u29 29) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1990 7),(R Z5618 u32 32),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6422,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨(R (R Z4034 u76 76) u117 117),(R Z7241 u88 88),(R (R Z4034 u76 76) u117 117),(R (R Z4034 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4554,(R Z7751 u28 28),(R u65 Z69 65)⟩,⟨(R u71 Z1174 71),(R Z5145 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2219,Z5809,Z2219,Z2219⟩,⟨Z3326,Z6628,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4771 u22 22) u32 32) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u65 Z1692 65),(R (R (R Z5288 u22 22) u109 109) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2413 63),Z6036,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3570,(R (R Z6829 u28 28) u88 88),Z3570,Z3570⟩⟩,⟨⟨Z548,(R Z4886 u76 76),Z548,Z548⟩,⟨(R u116 (R u100 Z1864 100) 116),(R (R Z5532 u29 29) u93 93),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u116 Z2644 116),Z6218,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3808,(R Z7057 u88 88),Z3808,Z3808⟩⟩,⟨⟨(R Z913 u84 84),(R Z5016 u14 14),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2024,(R (R Z5643 u32 32) u117 117),Z2024,Z2024⟩,⟨(R u57 Z2946 57),Z6462,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R (R Z4134 u29 29) u84 84) u93 93),(R Z7309 u88 88),(R (R (R Z4134 u29 29) u84 84) u93 93),(R (R (R Z4134 u29 29) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨Z162,Z4610,Z7850,Z162⟩,⟨(R u30 (R u26 Z1293 26) 30),(R (R Z5166 u84 84) u109 109),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨Z2239,Z5841,Z2239,Z2239⟩,⟨Z3378,Z6674,Z3378,Z3378⟩⟩,⟨⟨Z387,(R (R Z4809 u76 76) u117 117),Z387,Z387⟩,⟨(R Z1736 u36 36),(R (R Z5428 u29 29) u93 93),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6084,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3647,Z6878,Z3647,Z3647⟩⟩,⟨⟨(R u80 Z679 80),(R (R (R Z4913 u14 14) u84 84) u109 109),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1924,(R (R Z5554 u29 29) u93 93),Z1924,Z1924⟩,⟨(R u116 (R u100 Z2704 100) 116),Z6280,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩,⟨Z3861,Z7102,Z3861,Z3861⟩⟩,⟨⟨Z943,(R Z5042 u14 14),Z943,Z943⟩,⟨Z2070,(R (R Z5728 u109 109) u117 117),Z2070,Z2070⟩,⟨(R u121 Z2962 121),(R Z6500 u88 88),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4170 u84 84),(R Z7522 u28 28),(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4197 u22 22) u29 29) u93 93),(R Z7528 u28 28),(R u1 Z5 1)⟩,⟨(R Z967 u84 84),(R (R (R (R Z5059 u22 22) u29 29) u84 84) u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u100 Z2075 100),Z5738,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6512 u88 88),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4635 u109 109) u117 117),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1358,(R Z5176 u84 84),Z1358,Z1358⟩,⟨Z2245,Z5854,Z2245,Z2245⟩,⟨Z3386,Z6688,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4817 u29 29) u76 76) u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1746,(R Z5436 u32 32),Z1746,Z1746⟩,⟨(R u80 Z2489 80),Z6104,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3668,Z6887,Z3668,Z3668⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z4918 u14 14) u84 84),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R (R Z5560 u29 29) u93 93) u109 109),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2738,Z6354,Z2738,Z2738⟩,⟨Z3868,(R Z7124 u88 88),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4358,(R Z7590 u28 28),(R u65 Z25 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R (R Z5102 u29 29) u32 32) u84 84) u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2136,Z5769,Z2136,Z2136⟩,⟨(R u121 Z3059 121),(R Z6552 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z288,Z4702,Z288,Z288⟩,⟨Z1391,(R (R (R Z5224 u22 22) u29 29) u93 93),Z1391,Z1391⟩,⟨Z2274,Z5978,Z2274,Z2274⟩,⟨Z3443,(R Z6738 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u26 Z460 26),(R Z4852 u76 76),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R Z1788 u36 36),Z5470,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2541 121),Z6148,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3732,Z6912,Z3732,Z3732⟩⟩,⟨⟨(R u80 (R (R Z806 u76 76) u79 79) 80),(R Z4960 u14 14),(R u80 (R (R Z806 u76 76) u79 79) 80),(R u80 (R (R Z806 u76 76) u79 79) 80)⟩,⟨Z1971,(R (R Z5579 u29 29) u93 93),Z1971,Z1971⟩,⟨(R u63 Z2833 63),Z6398,(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨(R (R (R Z3995 u29 29) u76 76) u93 93),(R Z7204 u88 88),(R (R (R Z3995 u29 29) u76 76) u93 93),(R (R (R Z3995 u29 29) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4434 u32 32),(R (R Z7693 u28 28) u88 88),(R u1 Z41 1)⟩,⟨(R u7 Z1139 7),(R (R Z5121 u32 32) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2188,Z5796,Z2188,Z2188⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6600,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4748 u14 14) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R Z5245 u22 22) u32 32),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R u126 Z2391 126),Z6010,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3522,Z6799,Z3522,Z3522⟩⟩,⟨⟨Z512,(R Z4871 u76 76),Z512,Z512⟩,⟨(R u100 Z1853 100),Z5501,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2625,(R Z6194 u28 28),Z2625,Z2625⟩,⟨Z3780,Z7019,Z3780,Z3780⟩⟩,⟨⟨Z859,(R (R Z4982 u14 14) u32 32),Z859,Z859⟩,⟨(R u7 Z1997 7),(R (R Z5625 u32 32) u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6432,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨(R Z4062 u14 14),(R Z7254 u28 28),(R Z4062 u14 14),(R Z4062 u14 14)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4575 u117 117),(R Z7765 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5151 u84 84),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2224,(R Z5820 u109 109),Z2224,Z2224⟩,⟨Z3341,Z6642,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4781 u22 22) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u65 Z1701 65),(R Z5298 u22 22),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2432,Z6056,Z2432,Z2432⟩,⟨Z3608,(R Z6845 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R Z4894 u76 76) u117 117),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1879,(R (R Z5540 u29 29) u93 93),Z1879,Z1879⟩,⟨(R u116 Z2649 116),Z6238,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3828,Z7088,Z3828,Z3828⟩⟩,⟨⟨Z919,(R Z5022 u14 14),Z919,Z919⟩,⟨Z2050,Z5712,Z2050,Z2050⟩,⟨(R u121 Z2951 121),Z6472,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4145 u84 84),Z7494,(R Z4145 u84 84),(R Z4145 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4218 u22 22),Z7549,(R u1 Z12 1)⟩,⟨Z973,(R (R (R Z5065 u22 22) u84 84) u109 109),Z973,Z973⟩,⟨(R u57 Z2089 57),Z5744,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3021 57),(R Z6520 u88 88),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4650,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1369,(R Z5181 u84 84),Z1369,Z1369⟩,⟨Z2252,Z5866,Z2252,Z2252⟩,⟨Z3413,Z6700,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4821 u29 29) u76 76) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u100 Z1752 100),Z5454,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2501 u128 128),Z6118,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3691,(R Z6891 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4926 u14 14) u22 22),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1953,(R (R (R Z5564 u29 29) u93 93) u109 109),Z1953,Z1953⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6364 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3882,(R Z7133 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4382 u29 29) u93 93),(R Z7594 u28 28),(R u65 Z29 65)⟩,⟨Z1109,(R (R (R (R Z5107 u29 29) u84 84) u93 93) u109 109),Z1109,Z1109⟩,⟨(R (R Z2157 u46 46) u58 58),Z5774,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6566 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z292,(R (R (R Z4733 u14 14) u76 76) u84 84),Z292,Z292⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z5228 u22 22) u29 29) u93 93),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u100 Z2282 100),(R Z5986 u88 88),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3498,Z6747,Z3498,Z3498⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4856 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u100 Z1796 100),Z5478,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2556 u117 117),Z6158,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3739,(R Z6949 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R (R Z4966 u14 14) u29 29) u32 32) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1975,(R Z5602 u32 32),Z1975,Z1975⟩,⟨Z2838,(R Z6406 u88 88),Z2838,Z2838⟩,⟨(R Z4010 u76 76),(R Z7216 u88 88),(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4450 u32 32),(R Z7720 u88 88),(R u65 Z62 65)⟩,⟨(R u7 Z1146 7),(R Z5138 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2196,Z5800,Z2196,Z2196⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6608,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4755 u32 32) u76 76) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),(R Z5271 u22 22),(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,⟨Z2402,Z6018,Z2402,Z2402⟩,⟨Z3547,Z6803,Z3547,Z3547⟩⟩,⟨⟨Z518,(R (R Z4876 u76 76) u109 109),Z518,Z518⟩,⟨(R u100 Z1857 100),(R (R (R (R Z5513 u29 29) u32 32) u93 93) u109 109),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R Z2634 u52 52),Z6202,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3786,Z7040,Z3786,Z3786⟩⟩,⟨⟨(R u26 Z879 26),(R (R (R Z4987 u14 14) u32 32) u117 117),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u71 Z2013 71),(R (R Z5629 u32 32) u109 109),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u116 Z2910 116),Z6440,(R u116 Z2910 116),(R u116 Z2910 116)⟩,⟨(R Z4082 u14 14),Z7266,(R Z4082 u14 14),(R Z4082 u14 14)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4594,Z7808,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z5155 u84 84),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2230,(R Z5825 u109 109),Z2230,Z2230⟩,⟨Z3355,Z6654,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z344 7),(R Z4802 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1712,(R Z5304 u22 22),Z1712,Z1712⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z6064 u28 28),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3632,Z6858,Z3632,Z3632⟩⟩,⟨⟨(R Z621 u14 14),(R (R (R Z4904 u14 14) u22 22) u84 84),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1894,(R (R Z5546 u29 29) u93 93),Z1894,Z1894⟩,⟨Z2658,(R Z6252 u88 88),Z2658,Z2658⟩,⟨Z3833,Z7092,Z3833,Z3833⟩⟩,⟨⟨Z926,(R Z5026 u14 14),Z926,Z926⟩,⟨(R Z2055 u36 36),(R Z5717 u109 109),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2955 121),Z6482,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4150 u84 84),Z7503,(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4247 u22 22),Z7561,(R u1 Z16 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R (R Z5069 u22 22) u84 84) u117 117),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u57 Z2097 57),Z5755,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6532 u88 88),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4659 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1375,(R (R Z5188 u84 84) u117 117),Z1375,Z1375⟩,⟨Z2261,Z5958,Z2261,Z2261⟩,⟨Z3425,Z6723,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4829 u32 32) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1756,Z5459,Z1756,Z1756⟩,⟨(R u57 Z2515 57),(R Z6126 u88 88),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3710,Z6895,Z3710,Z3710⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4933 u14 14) u22 22) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1959,(R (R Z5569 u29 29) u93 93),Z1959,Z1959⟩,⟨(R u126 Z2816 126),Z6374,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z3903 u84 84),Z7155,(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4391 u29 29) u93 93) u109 109),Z7609,(R u65 Z33 65)⟩,⟨(R (R Z1124 u88 88) u94 94),(R (R (R (R Z5111 u29 29) u84 84) u93 93) u117 117),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2166,(R Z5779 u117 117),Z2166,Z2166⟩,⟨(R u116 Z3106 116),Z6574,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z296,(R (R (R Z4738 u14 14) u32 32) u76 76),Z296,Z296⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5232 u22 22) u29 29) u93 93),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2310,Z5994,Z2310,Z2310⟩,⟨Z3505,(R Z6754 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R Z491 u90 90),(R Z4861 u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u100 Z1845 100),Z5489,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6172,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3759,Z6967,Z3759,Z3759⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z4971 u14 14) u29 29) u93 93) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1984 7),(R Z5611 u32 32),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6414,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨(R Z4026 u76 76),Z7224,(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4462 u32 32),(R Z7742 u28 28),(R u65 Z66 65)⟩,⟨(R u71 Z1169 71),(R Z5142 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2207,Z5805,Z2207,Z2207⟩,⟨Z3320,Z6618,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4765 u76 76) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u1 Z1672 1),(R Z5279 u22 22),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2408,Z6030,Z2408,Z2408⟩,⟨Z3564,Z6815,Z3564,Z3564⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4883 u76 76),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R (R (R (R Z5517 u29 29) u32 32) u93 93) u117 117),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u116 Z2640 116),Z6212,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3803,Z7050,Z3803,Z3803⟩⟩,⟨⟨Z909,(R (R Z5013 u14 14) u109 109),Z909,Z909⟩,⟨(R u71 Z2021 71),(R Z5638 u32 32),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2940 57),(R Z6452 u88 88),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4129 u84 84),Z7287,(R Z4129 u84 84),(R Z4129 u84 84)⟩⟩⟩,⟨⟨⟨Z141,(R Z4606 u117 117),Z7829,Z141⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5162 u84 84),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2236,Z5838,Z2236,Z2236⟩,⟨Z3373,Z6664,Z3373,Z3373⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4806 u76 76),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1732,(R (R (R Z5423 u29 29) u93 93) u109 109),Z1732,Z1732⟩,⟨(R (R Z2475 u46 46) u64 64),Z6076,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3642,Z6869,Z3642,Z3642⟩⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),(R (R Z4910 u14 14) u84 84),(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R (R Z5551 u29 29) u93 93) u109 109),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u116 Z2697 116),Z6268,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3858,Z7099,Z3858,Z3858⟩⟩,⟨⟨Z940,(R (R Z5033 u14 14) u109 109),Z940,Z940⟩,⟨(R u100 Z2067 100),Z5723,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u121 Z2959 121),(R (R Z6494 u28 28) u88 88),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4161 u84 84),(R Z7515 u88 88),(R Z4161 u84 84),(R Z4161 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4334,(R Z7581 u88 88),(R u65 Z20 65)⟩,⟨(R (R Z1047 u22 22) u29 29),(R Z5091 u84 84),(R (R Z1047 u22 22) u29 29),(R (R Z1047 u22 22) u29 29)⟩,⟨(R u121 Z2119 121),(R Z5761 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3046 121),(R Z6544 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z269 u14 14),Z4675,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1384,(R Z5213 u22 22),Z1384,Z1384⟩,⟨Z2269,Z5966,Z2269,Z2269⟩,⟨Z3433,Z6732,Z3433,Z3433⟩⟩,⟨⟨(R u26 Z443 26),(R (R (R Z4834 u32 32) u76 76) u117 117),(R u26 Z443 26),(R u26 Z443 26)⟩,⟨Z1765,Z5464,Z1765,Z1765⟩,⟨(R u57 Z2522 57),Z6136,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3716,Z6900,Z3716,Z3716⟩⟩,⟨⟨(R u80 Z799 80),(R Z4956 u14 14),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1965,(R (R Z5574 u29 29) u93 93),Z1965,Z1965⟩,⟨(R u63 Z2827 63),Z6384,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨(R (R Z3978 u76 76) u84 84),Z7179,(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4406 u29 29) u93 93) u117 117),Z7623,(R u1 Z37 1)⟩,⟨Z1129,(R (R Z5117 u32 32) u84 84),Z1129,Z1129⟩,⟨Z2183,(R Z5790 u109 109),Z2183,Z2183⟩,⟨(R u126 Z3198 126),Z6584,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4744 u14 14) u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1574 u29 29) u32 32),(R (R Z5240 u22 22) u32 32),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨(R Z2321 u61 61),Z6002,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3515,Z6765,Z3515,Z3515⟩⟩,⟨⟨Z497,(R Z4865 u76 76),Z497,Z497⟩,⟨(R u100 Z1849 100),(R Z5495 u117 117),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u116 Z2599 116),Z6184,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3763,(R Z6989 u88 88),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R (R Z4975 u14 14) u29 29) u93 93) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1992 7),(R Z5619 u32 32),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2876 u127 127),Z6424,(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨(R Z4038 u76 76),(R Z7244 u88 88),(R Z4038 u76 76),(R Z4038 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4558 u109 109),(R Z7754 u28 28),(R u65 Z70 65)⟩,⟨(R u71 Z1175 71),(R Z5146 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2220,Z5814,Z2220,Z2220⟩,⟨Z3328,Z6632,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4774 u22 22) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u65 Z1694 65),(R (R Z5289 u22 22) u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u63 Z2415 63),Z6040,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3572,(R Z6832 u88 88),Z3572,Z3572⟩⟩,⟨⟨Z550,(R Z4887 u76 76),Z550,Z550⟩,⟨(R u100 Z1866 100),(R (R Z5533 u29 29) u93 93),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u116 Z2645 116),Z6220,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3821,Z7082,Z3821,Z3821⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5017 u14 14) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2030,(R (R Z5647 u32 32) u117 117),Z2030,Z2030⟩,⟨(R u57 Z2947 57),Z6464,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R (R Z4136 u29 29) u84 84) u93 93),Z7316,(R (R (R Z4136 u29 29) u84 84) u93 93),(R (R (R Z4136 u29 29) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4611,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u30 (R u26 Z1294 26) 30),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u30 (R u26 Z1294 26) 30),(R u30 (R u26 Z1294 26) 30)⟩,⟨Z2240,(R Z5843 u117 117),Z2240,Z2240⟩,⟨Z3380,Z6676,Z3380,Z3380⟩⟩,⟨⟨(R u1 Z389 1),(R Z4810 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u100 Z1739 100),(R Z5432 u32 32),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2481,Z6092,Z2481,Z2481⟩,⟨Z3649,Z6880,Z3649,Z3649⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4914 u14 14) u84 84),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1925,(R (R (R Z5555 u29 29) u93 93) u117 117),Z1925,Z1925⟩,⟨(R u116 (R u100 Z2706 100) 116),Z6284,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩,⟨Z3862,Z7103,Z3862,Z3862⟩⟩,⟨⟨Z958,(R (R Z5047 u14 14) u117 117),Z958,Z958⟩,⟨Z2071,(R Z5730 u109 109),Z2071,Z2071⟩,⟨(R u121 Z2963 121),(R Z6502 u88 88),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4171 u84 84),(R Z7524 u28 28),(R Z4171 u84 84),(R Z4171 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4200 u22 22) u29 29) u93 93),(R Z7530 u28 28),(R u1 Z6 1)⟩,⟨(R Z968 u84 84),(R (R (R Z5060 u22 22) u32 32) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2080,(R Z5739 u117 117),Z2080,Z2080⟩,⟨Z3018,(R Z6514 u88 88),Z3018,Z3018⟩⟩,⟨⟨Z194,(R Z4640 u109 109),Z194,Z194⟩,⟨(R Z1363 u28 28),(R Z5178 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2246,(R Z5857 u117 117),Z2246,Z2246⟩,⟨Z3388,Z6690,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z4818 u29 29) u76 76) u93 93) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u100 Z1749 100),(R Z5437 u32 32),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u80 Z2493 80),Z6108,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3677,Z6888,Z3677,Z3677⟩⟩,⟨⟨(R u80 Z691 80),(R (R Z4922 u14 14) u22 22),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R (R Z5561 u29 29) u93 93) u109 109),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6358 u88 88),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3875,(R Z7125 u88 88),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4362,(R Z7591 u28 28),(R u65 Z26 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z5104 u29 29) u84 84) u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2140,(R Z5770 u117 117),Z2140,Z2140⟩,⟨(R u121 Z3060 121),(R Z6554 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z289,Z4703,Z289,Z289⟩,⟨Z1392,(R (R (R Z5225 u22 22) u29 29) u93 93),Z1392,Z1392⟩,⟨(R u100 Z2276 100),Z5980,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3446,Z6743,Z3446,Z3446⟩⟩,⟨⟨(R Z462 u14 14),(R Z4853 u76 76),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1789 u36 36),(R Z5473 u109 109),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u121 Z2542 121),Z6150,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3735,Z6913,Z3735,Z3735⟩⟩,⟨⟨(R u80 (R (R Z807 u76 76) u79 79) 80),(R Z4961 u14 14),(R u80 (R (R Z807 u76 76) u79 79) 80),(R u80 (R (R Z807 u76 76) u79 79) 80)⟩,⟨Z1972,(R (R (R Z5581 u29 29) u93 93) u117 117),Z1972,Z1972⟩,⟨(R u63 Z2834 63),Z6400,(R u63 Z2834 63),(R u63 Z2834 63)⟩,⟨(R (R (R Z3996 u29 29) u76 76) u93 93),(R Z7205 u28 28),(R (R (R Z3996 u29 29) u76 76) u93 93),(R (R (R Z3996 u29 29) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4438 u32 32) u109 109),(R Z7709 u88 88),(R u1 Z42 1)⟩,⟨(R u7 Z1141 7),(R (R Z5122 u32 32) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2189,Z5797,Z2189,Z2189⟩,⟨(R u63 Z3231 63),Z6602,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4749 u14 14) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5262 u22 22),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u126 Z2393 126),Z6012,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3524,Z6800,Z3524,Z3524⟩⟩,⟨⟨Z514,(R (R Z4872 u76 76) u117 117),Z514,Z514⟩,⟨(R u116 (R u100 Z1854 100) 116),(R (R (R Z5510 u29 29) u32 32) u93 93),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨Z2629,(R Z6196 u28 28),Z2629,Z2629⟩,⟨Z3782,Z7027,Z3782,Z3782⟩⟩,⟨⟨Z864,(R (R Z4984 u14 14) u32 32),Z864,Z864⟩,⟨(R u71 Z2007 71),(R (R Z5626 u32 32) u109 109),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6434,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨(R (R (R Z4066 u14 14) u29 29) u93 93),Z7258,(R (R (R Z4066 u14 14) u29 29) u93 93),(R (R (R Z4066 u14 14) u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4582,Z7778,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1205 u22 22),(R Z5152 u84 84),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2225,(R Z5821 u109 109),Z2225,Z2225⟩,⟨Z3351,Z6644,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4782 u22 22) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u65 Z1703 65),(R Z5300 u22 22),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z6058 u88 88),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3611,(R Z6847 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z599,(R Z4895 u76 76),Z599,Z599⟩,⟨Z1885,(R (R Z5542 u29 29) u93 93),Z1885,Z1885⟩,⟨Z2651,Z6240,Z2651,Z2651⟩,⟨Z3829,Z7089,Z3829,Z3829⟩⟩,⟨⟨Z921,(R Z5023 u14 14),Z921,Z921⟩,⟨(R Z2052 u36 36),(R Z5713 u117 117),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2952 121),Z6476,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4146 u84 84),Z7497,(R Z4146 u84 84),(R Z4146 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4230 u22 22),Z7554,(R u1 Z13 1)⟩,⟨Z976,(R (R Z5066 u22 22) u84 84),Z976,Z976⟩,⟨(R u57 Z2091 57),(R Z5747 u117 117),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3022 57),(R Z6522 u88 88),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4654,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1370,(R (R Z5183 u84 84) u117 117),Z1370,Z1370⟩,⟨Z2254,(R Z5869 u117 117),Z2254,Z2254⟩,⟨Z3415,Z6708,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z4822 u29 29) u76 76) u93 93) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u100 Z1753 100),Z5455,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2507,Z6120,Z2507,Z2507⟩,⟨Z3696,Z6892,Z3696,Z3696⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4927 u14 14) u22 22),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1954,(R (R Z5566 u29 29) u93 93),Z1954,Z1954⟩,⟨(R u126 Z2812 126),Z6366,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3883,(R Z7134 u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4383 u29 29) u93 93),(R Z7596 u28 28),(R u65 Z30 65)⟩,⟨Z1112,(R (R (R Z5108 u29 29) u84 84) u93 93),Z1112,Z1112⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5775 u117 117),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6568 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z293,(R (R (R Z4734 u14 14) u22 22) u76 76),Z293,Z293⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5229 u22 22) u29 29) u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u100 Z2285 100),(R Z5988 u88 88),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3500,Z6750,Z3500,Z3500⟩⟩,⟨⟨(R Z488 u76 76),(R Z4857 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u100 Z1797 100),Z5479,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2560,Z6160,Z2560,Z2560⟩,⟨Z3754,Z6955,Z3754,Z3754⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4968 u14 14) u29 29) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1976,(R (R Z5604 u32 32) u117 117),Z1976,Z1976⟩,⟨(R u63 Z2839 63),(R Z6408 u88 88),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨(R Z4014 u76 76),(R Z7217 u28 28),(R Z4014 u76 76),(R Z4014 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4451 u32 32),(R Z7724 u88 88),(R u65 Z63 65)⟩,⟨(R u7 Z1148 7),(R Z5139 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2197,Z5802,Z2197,Z2197⟩,⟨Z3317,Z6610,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4758 u76 76) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1659,(R Z5272 u22 22),Z1659,Z1659⟩,⟨(R u63 Z2404 63),Z6020,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3550,(R Z6808 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z519,(R (R Z4877 u76 76) u109 109),Z519,Z519⟩,⟨(R u116 (R u100 Z1858 100) 116),(R (R (R Z5514 u29 29) u32 32) u93 93),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R Z2635 u52 52),Z6206,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3787,(R Z7042 u88 88),Z3787,Z3787⟩⟩,⟨⟨(R u26 Z884 26),(R Z5007 u14 14),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u71 Z2016 71),(R Z5632 u32 32),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u116 Z2916 116),Z6446,(R u116 Z2916 116),(R u116 Z2916 116)⟩,⟨(R Z4086 u14 14),Z7267,(R Z4086 u14 14),(R Z4086 u14 14)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4598,Z7812,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1235,(R (R Z5157 u84 84) u109 109),Z1235,Z1235⟩,⟨Z2232,(R (R Z5828 u109 109) u117 117),Z2232,Z2232⟩,⟨Z3357,Z6656,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z361 71),(R Z4803 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1720,(R (R Z5307 u22 22) u117 117),Z1720,Z1720⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z6066,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3633,Z6860,Z3633,Z3633⟩⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R (R Z4906 u14 14) u84 84),(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨Z1897,(R (R (R Z5547 u29 29) u93 93) u117 117),Z1897,Z1897⟩,⟨Z2659,(R Z6256 u28 28),Z2659,Z2659⟩,⟨Z3835,Z7094,Z3835,Z3835⟩⟩,⟨⟨Z932,(R (R Z5029 u14 14) u109 109),Z932,Z932⟩,⟨(R u100 Z2057 100),Z5718,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u121 Z2956 121),Z6484,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4153 u84 84),Z7508,(R Z4153 u84 84),(R Z4153 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4316 u29 29) u93 93),Z7563,(R u1 Z17 1)⟩,⟨Z1023,(R (R Z5070 u22 22) u84 84),Z1023,Z1023⟩,⟨(R u57 Z2099 57),Z5756,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3032 57),(R Z6536 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4662,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1376,(R (R (R Z5208 u22 22) u29 29) u93 93),Z1376,Z1376⟩,⟨(R Z2264 u36 36),Z5960,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3427,Z6725,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4830 u32 32) u76 76) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1757,(R Z5460 u117 117),Z1757,Z1757⟩,⟨(R u57 Z2516 57),(R Z6128 u88 88),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3712,Z6896,Z3712,Z3712⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4934 u14 14) u22 22),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1960,(R (R Z5570 u29 29) u93 93),Z1960,Z1960⟩,⟨(R u126 Z2818 126),Z6378,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R (R Z3918 u29 29) u93 93),Z7158,(R (R Z3918 u29 29) u93 93),(R (R Z3918 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4397 u29 29) u93 93),Z7614,(R u65 Z34 65)⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R (R Z5112 u29 29) u84 84) u93 93),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2171,Z5780,Z2171,Z2171⟩,⟨(R u116 Z3117 116),Z6576,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z297,(R (R Z4741 u14 14) u76 76),Z297,Z297⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5233 u22 22) u29 29) u93 93),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5996,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3506,Z6757,Z3506,Z3506⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4862 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u100 Z1846 100),(R Z5490 u117 117),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6178,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3760,Z6968,Z3760,Z3760⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4972 u14 14) u29 29) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1986 7),(R (R Z5613 u32 32) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6416,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨(R Z4030 u76 76),Z7234,(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4539 u117 117),(R Z7743 u28 28),(R u65 Z67 65)⟩,⟨(R u71 Z1171 71),(R Z5143 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2212,(R Z5807 u117 117),Z2212,Z2212⟩,⟨Z3321,Z6620,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4769 u22 22) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u1 Z1675 1),(R Z5280 u22 22),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u63 Z2409 63),Z6032,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3568,Z6817,Z3568,Z3568⟩⟩,⟨⟨(R Z543 u76 76),(R Z4884 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u100 Z1862 100),(R (R (R Z5518 u29 29) u32 32) u93 93),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u116 Z2642 116),Z6214,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3805,Z7054,Z3805,Z3805⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5014 u14 14),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2022 71),(R (R Z5639 u32 32) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2941 57),(R Z6456 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4130 u84 84),Z7289,(R Z4130 u84 84),(R Z4130 u84 84)⟩⟩⟩,⟨⟨⟨Z155,(R Z4607 u117 117),Z7831,Z155⟩,⟨(R u121 Z1276 121),(R Z5163 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2237,(R Z5839 u117 117),Z2237,Z2237⟩,⟨Z3375,Z6670,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z367 71),(R Z4807 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1734 u36 36),(R (R Z5424 u29 29) u93 93),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6080,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3644,Z6874,Z3644,Z3644⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z4911 u14 14) u84 84),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z5552 u29 29) u93 93),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u116 (R u100 Z2698 100) 116),Z6272,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩,⟨Z3859,Z7100,Z3859,Z3859⟩⟩,⟨⟨Z941,(R Z5037 u14 14),Z941,Z941⟩,⟨(R u100 Z2068 100),(R Z5726 u109 109),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u121 Z2960 121),(R (R Z6496 u28 28) u88 88),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4162 u84 84),(R Z7517 u88 88),(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4338 u109 109),(R Z7584 u88 88),(R u65 Z21 65)⟩,⟨(R Z1049 u29 29),(R Z5092 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u121 Z2123 121),(R Z5763 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3047 121),(R Z6546 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z270 u22 22),Z4686,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1388,(R Z5216 u22 22),Z1388,Z1388⟩,⟨(R u100 Z2270 100),Z5968,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3437,Z6734,Z3437,Z3437⟩⟩,⟨⟨(R u26 Z450 26),(R (R Z4835 u32 32) u76 76),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1779,Z5467,Z1779,Z1779⟩,⟨(R u57 Z2524 57),Z6138,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3725,Z6903,Z3725,Z3725⟩⟩,⟨⟨(R u80 Z800 80),(R Z4957 u14 14),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1966,(R (R Z5575 u29 29) u93 93),Z1966,Z1966⟩,⟨(R u63 Z2830 63),Z6386,(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨(R Z3990 u76 76),Z7184,(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4407 u29 29) u93 93) u117 117),Z7624,(R u1 Z38 1)⟩,⟨(R u7 Z1132 7),(R (R Z5118 u32 32) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2185,(R Z5791 u109 109),Z2185,Z2185⟩,⟨(R u126 Z3204 126),Z6586,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4745 u14 14) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1584,(R (R Z5241 u22 22) u32 32),Z1584,Z1584⟩,⟨(R u126 Z2386 126),Z6004,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3517,Z6793,Z3517,Z3517⟩⟩,⟨⟨Z499,(R Z4866 u76 76),Z499,Z499⟩,⟨(R u116 (R u100 Z1850 100) 116),Z5496,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u116 Z2602 116),Z6188,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3775,(R Z6993 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4976 u14 14) u29 29) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1993 7),(R Z5620 u32 32),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6426,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z4042 u76 76),(R Z7245 u88 88),(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4570,(R Z7759 u28 28),(R u65 Z71 65)⟩,⟨(R Z1177 u88 88),(R Z5148 u84 84),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2221,(R Z5817 u109 109),Z2221,Z2221⟩,⟨Z3335,Z6634,Z3335,Z3335⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4777 u22 22) u76 76),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u65 Z1695 65),(R Z5292 u22 22),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 Z2417 63),Z6046,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3574,(R Z6835 u88 88),Z3574,Z3574⟩⟩,⟨⟨Z555,(R Z4889 u76 76),Z555,Z555⟩,⟨Z1871,(R (R Z5536 u29 29) u93 93),Z1871,Z1871⟩,⟨(R u116 Z2646 116),Z6222,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3823,(R Z7084 u88 88),Z3823,Z3823⟩⟩,⟨⟨(R Z915 u90 90),(R Z5018 u14 14),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2033,Z5708,Z2033,Z2033⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6466,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R (R Z4137 u32 32) u84 84),(R Z7322 u28 28),(R (R Z4137 u32 32) u84 84),(R (R Z4137 u32 32) u84 84)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4614,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R (R Z5169 u84 84) u109 109),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨Z2241,Z5844,Z2241,Z2241⟩,⟨Z3382,Z6678,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z4813 u29 29) u32 32) u76 76) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u100 Z1740 100),(R Z5433 u32 32),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2482,Z6098,Z2482,Z2482⟩,⟨Z3651,Z6882,Z3651,Z3651⟩⟩,⟨⟨(R u80 Z682 80),(R (R Z4915 u14 14) u84 84),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1928,(R (R Z5556 u29 29) u93 93),Z1928,Z1928⟩,⟨(R u116 (R u100 Z2709 100) 116),Z6292,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩,⟨Z3863,Z7104,Z3863,Z3863⟩⟩,⟨⟨Z961,(R Z5048 u14 14),Z961,Z961⟩,⟨Z2072,Z5733,Z2072,Z2072⟩,⟨(R u121 Z2964 121),(R Z6506 u88 88),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R (R Z4176 u84 84) u117 117),(R Z7525 u28 28),(R (R Z4176 u84 84) u117 117),(R (R Z4176 u84 84) u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4201 u22 22) u32 32),Z7535,(R u1 Z7 1)⟩,⟨Z969,(R (R Z5063 u22 22) u84 84),Z969,Z969⟩,⟨Z2083,Z5740,Z2083,Z2083⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6516 u88 88),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4642 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1364 u28 28),(R (R Z5179 u84 84) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2248,Z5860,Z2248,Z2248⟩,⟨Z3390,Z6692,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4819 u29 29) u76 76) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u100 Z1750 100),(R Z5438 u32 32),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u80 Z2495 80),Z6114,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3689,Z6889,Z3689,Z3689⟩⟩,⟨⟨(R u80 Z693 80),(R (R (R (R Z4923 u14 14) u22 22) u29 29) u93 93),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1951,(R (R (R (R Z5562 u29 29) u93 93) u109 109) u117 117),Z1951,Z1951⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6360 u88 88),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3880,(R Z7130 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4371 u29 29) u32 32) u93 93),(R Z7592 u28 28),(R u65 Z27 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R (R Z5105 u29 29) u84 84) u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2145,Z5771,Z2145,Z2145⟩,⟨(R Z3069 u127 127),(R Z6558 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z290,(R Z4711 u117 117),Z290,Z290⟩,⟨Z1393,(R (R (R Z5226 u22 22) u29 29) u93 93),Z1393,Z1393⟩,⟨(R u100 Z2279 100),Z5982,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3447,Z6744,Z3447,Z3447⟩⟩,⟨⟨Z473,(R Z4854 u76 76),Z473,Z473⟩,⟨(R Z1790 u36 36),Z5475,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u121 Z2547 121),Z6152,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3737,Z6914,Z3737,Z3737⟩⟩,⟨⟨(R u80 (R (R Z809 u76 76) u79 79) 80),(R (R Z4962 u14 14) u117 117),(R u80 (R (R Z809 u76 76) u79 79) 80),(R u80 (R (R Z809 u76 76) u79 79) 80)⟩,⟨Z1973,(R (R (R Z5582 u29 29) u93 93) u117 117),Z1973,Z1973⟩,⟨(R u63 Z2836 63),Z6402,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨(R (R Z3997 u32 32) u76 76),Z7211,(R (R Z3997 u32 32) u76 76),(R (R Z3997 u32 32) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4445 u32 32),(R Z7715 u88 88),(R u1 Z44 1)⟩,⟨(R u7 Z1143 7),(R (R (R Z5123 u32 32) u84 84) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2191,(R Z5798 u117 117),Z2191,Z2191⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6604,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4751 u22 22) u76 76) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5266 u22 22),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u126 Z2394 126),Z6014,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3545,Z6801,Z3545,Z3545⟩⟩,⟨⟨Z515,(R Z4873 u76 76),Z515,Z515⟩,⟨(R u100 Z1855 100),(R (R (R Z5511 u29 29) u32 32) u93 93),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2632,Z6198,Z2632,Z2632⟩,⟨Z3783,Z7031,Z3783,Z3783⟩⟩,⟨⟨Z868,(R (R Z4985 u14 14) u32 32),Z868,Z868⟩,⟨(R u71 Z2010 71),(R (R Z5627 u32 32) u109 109),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6436,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨(R (R (R Z4068 u14 14) u29 29) u93 93),Z7261,(R (R (R Z4068 u14 14) u29 29) u93 93),(R (R (R Z4068 u14 14) u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4583,Z7779,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1206 u22 22) u32 32),(R (R Z5153 u84 84) u117 117),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨Z2226,(R Z5823 u109 109),Z2226,Z2226⟩,⟨Z3352,Z6650,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4799 u29 29) u76 76) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u65 Z1704 65),(R Z5301 u22 22),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R Z6060 u88 88),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3613,Z6852,Z3613,Z3613⟩⟩,⟨⟨Z612,(R (R Z4898 u76 76) u117 117),Z612,Z612⟩,⟨Z1888,(R (R (R Z5543 u29 29) u93 93) u109 109),Z1888,Z1888⟩,⟨Z2655,Z6244,Z2655,Z2655⟩,⟨Z3830,Z7090,Z3830,Z3830⟩⟩,⟨⟨Z922,(R Z5024 u14 14),Z922,Z922⟩,⟨(R Z2053 u36 36),Z5714,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2953 121),Z6478,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4147 u84 84),Z7498,(R Z4147 u84 84),(R Z4147 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4239 u22 22) u117 117),Z7557,(R u1 Z14 1)⟩,⟨Z982,(R (R Z5067 u22 22) u84 84),Z982,Z982⟩,⟨(R u57 Z2093 57),(R Z5753 u109 109),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6524 u88 88),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4655,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1372,(R Z5184 u84 84),Z1372,Z1372⟩,⟨Z2255,Z5954,Z2255,Z2255⟩,⟨Z3422,Z6713,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4823 u29 29) u76 76) u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u100 Z1754 100),(R Z5456 u109 109),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u57 Z2509 57),Z6122,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3707,Z6893,Z3707,Z3707⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4931 u14 14) u22 22),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1955,(R (R Z5567 u29 29) u93 93),Z1955,Z1955⟩,⟨(R u126 Z2813 126),Z6368,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3884,Z7146,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4386 u29 29) u93 93),Z7607,(R u65 Z31 65)⟩,⟨Z1121,(R (R (R Z5109 u29 29) u84 84) u93 93),Z1121,Z1121⟩,⟨(R (R Z2161 u46 46) u58 58),Z5776,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6570,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z294,(R (R Z4736 u14 14) u76 76),Z294,Z294⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5230 u22 22) u29 29) u93 93),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2291 u76 76),(R Z5990 u28 28),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3501,Z6751,Z3501,Z3501⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4859 u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u100 Z1799 100),(R Z5482 u109 109),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6166,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3756,Z6956,Z3756,Z3756⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4969 u14 14) u29 29) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1977,(R Z5608 u32 32),Z1977,Z1977⟩,⟨(R u63 Z2842 63),(R Z6410 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨(R (R Z4018 u76 76) u109 109),Z7222,(R (R Z4018 u76 76) u109 109),(R (R Z4018 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4454 u32 32) u117 117),(R Z7727 u88 88),(R u65 Z64 65)⟩,⟨(R u7 Z1149 7),(R (R Z5140 u84 84) u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2198,(R Z5803 u117 117),Z2198,Z2198⟩,⟨Z3318,Z6612,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4762 u76 76) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u1 Z1663 1),(R Z5274 u22 22),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2406,Z6026,Z2406,Z2406⟩,⟨Z3551,Z6811,Z3551,Z3551⟩⟩,⟨⟨Z535,(R (R Z4878 u76 76) u109 109),Z535,Z535⟩,⟨(R u100 Z1859 100),(R (R (R Z5515 u29 29) u32 32) u93 93),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2637 u52 52),Z6208,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3789,(R Z7043 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z5008 u14 14) u117 117),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u71 Z2018 71),(R Z5633 u32 32),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2928 u88 88) u128 128),Z6448,(R (R Z2928 u88 88) u128 128),(R (R Z2928 u88 88) u128 128)⟩,⟨(R Z4103 u14 14),Z7278,(R Z4103 u14 14),(R Z4103 u14 14)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4602,Z7823,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5158 u84 84),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2233,(R Z5829 u109 109),Z2233,Z2233⟩,⟨Z3359,Z6658,Z3359,Z3359⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4804 u76 76),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1729,(R (R (R Z5418 u29 29) u32 32) u93 93),Z1729,Z1729⟩,⟨Z2454,Z6068,Z2454,Z2454⟩,⟨Z3635,Z6865,Z3635,Z3635⟩⟩,⟨⟨(R Z625 u29 29),(R (R (R (R Z4907 u14 14) u29 29) u84 84) u93 93),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1919 u109 109),(R (R Z5548 u29 29) u93 93),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2665,Z6260,Z2665,Z2665⟩,⟨Z3837,(R Z7096 u88 88),Z3837,Z3837⟩⟩,⟨⟨Z935,(R (R Z5031 u14 14) u109 109),Z935,Z935⟩,⟨(R u100 Z2061 100),Z5719,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u121 Z2957 121),Z6490,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4154 u84 84),(R (R Z7512 u28 28) u88 88),(R Z4154 u84 84),(R Z4154 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4318 u32 32),(R Z7568 u28 28),(R u1 Z18 1)⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R Z5071 u22 22) u84 84),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R u121 Z2112 121),Z5758,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3033 57),(R Z6538 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z247,Z4666,Z247,Z247⟩,⟨Z1378,(R Z5211 u22 22),Z1378,Z1378⟩,⟨(R Z2266 u36 36),Z5962,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3428,Z6726,Z3428,Z3428⟩⟩,⟨⟨Z436,(R (R Z4831 u32 32) u76 76),Z436,Z436⟩,⟨Z1758,Z5461,Z1758,Z1758⟩,⟨(R u57 Z2518 57),(R Z6130 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3713,Z6897,Z3713,Z3713⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4952 u14 14) u29 29) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1962,(R (R Z5572 u29 29) u93 93),Z1962,Z1962⟩,⟨Z2825,Z6380,Z2825,Z2825⟩,⟨Z3967,Z7163,Z3967,Z3967⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4399 u29 29) u93 93),Z7615,Z35⟩,⟨(R Z1127 u94 94),(R (R (R Z5113 u29 29) u84 84) u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2175,(R Z5783 u117 117),Z2175,Z2175⟩,⟨(R Z3120 u128 128),Z6580,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4742 u14 14) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1553,(R (R Z5237 u22 22) u32 32),Z1553,Z1553⟩,⟨(R (R Z2319 u46 46) u61 61),Z5998,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3509,Z6760,Z3509,Z3509⟩⟩,⟨⟨Z493,(R Z4863 u76 76),Z493,Z493⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5491,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u116 Z2590 116),Z6180,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3761,Z6976,Z3761,Z3761⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4973 u14 14) u29 29) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1987 7),(R (R Z5617 u32 32) u109 109),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2874 u117 117),Z6418,(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨(R Z4031 u76 76),(R (R Z7238 u28 28) u88 88),(R Z4031 u76 76),(R Z4031 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4543,(R Z7750 u28 28),(R u65 Z68 65)⟩,⟨(R u71 Z1172 71),(R (R Z5144 u84 84) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2217,Z5808,Z2217,Z2217⟩,⟨Z3322,Z6626,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R (R Z4770 u22 22) u29 29) u76 76) u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u65 Z1689 65),(R Z5282 u22 22),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u63 Z2411 63),Z6034,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3569,Z6825,Z3569,Z3569⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R (R Z4885 u76 76) u117 117),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R (R (R Z5519 u29 29) u32 32) u93 93),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u116 Z2643 116),Z6216,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3806,Z7055,Z3806,Z3806⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5015 u14 14),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2023 71),(R Z5640 u32 32),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2945 57),Z6460,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4131 u84 84),Z7307,(R Z4131 u84 84),(R Z4131 u84 84)⟩⟩⟩,⟨⟨⟨Z158,Z4609,Z7837,Z158⟩,⟨(R u121 Z1277 121),(R (R Z5165 u84 84) u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2238,Z5840,Z2238,Z2238⟩,⟨Z3376,Z6672,Z3376,Z3376⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4808 u76 76),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1735 u36 36),(R (R (R Z5427 u29 29) u93 93) u117 117),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6082,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3645,Z6875,Z3645,Z3645⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R (R Z4912 u14 14) u84 84),(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5553 u29 29) u93 93),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u116 (R u100 Z2700 100) 116),Z6276,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩,⟨Z3860,Z7101,Z3860,Z3860⟩⟩,⟨⟨Z942,(R (R Z5038 u14 14) u117 117),Z942,Z942⟩,⟨(R u100 Z2069 100),(R Z5727 u109 109),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u121 Z2961 121),(R Z6498 u88 88),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4166 u84 84),(R Z7518 u88 88),(R Z4166 u84 84),(R Z4166 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4342,(R Z7588 u28 28),(R u65 Z22 65)⟩,⟨Z1050,(R Z5093 u84 84),Z1050,Z1050⟩,⟨(R u121 Z2125 121),(R Z5765 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3048 121),(R Z6548 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z285,(R Z4695 u117 117),Z285,Z285⟩,⟨Z1389,(R Z5219 u22 22),Z1389,Z1389⟩,⟨Z2271,Z5974,Z2271,Z2271⟩,⟨Z3439,Z6735,Z3439,Z3439⟩⟩,⟨⟨(R u26 Z454 26),(R Z4849 u76 76),(R u26 Z454 26),(R u26 Z454 26)⟩,⟨Z1782,Z5468,Z1782,Z1782⟩,⟨(R u57 Z2525 57),Z6142,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3727,Z6909,Z3727,Z3727⟩⟩,⟨⟨(R u80 Z804 80),(R (R Z4958 u14 14) u109 109),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1968,(R (R (R Z5577 u29 29) u93 93) u117 117),Z1968,Z1968⟩,⟨Z2831,Z6390,Z2831,Z2831⟩,⟨(R (R (R Z3993 u29 29) u76 76) u93 93),Z7185,(R (R (R Z3993 u29 29) u76 76) u93 93),(R (R (R Z3993 u29 29) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4408 u29 29) u93 93) u117 117),Z7627,(R u1 Z39 1)⟩,⟨(R u7 Z1135 7),(R (R (R Z5119 u32 32) u84 84) u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2186,(R Z5793 u109 109),Z2186,Z2186⟩,⟨(R u126 Z3205 126),Z6588,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4746 u14 14) u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1600 u79 79) u93 93),(R (R (R Z5243 u22 22) u32 32) u117 117),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R u126 Z2388 126),Z6006,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3519,(R Z6796 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z500,(R (R Z4868 u76 76) u109 109),Z500,Z500⟩,⟨(R u100 Z1851 100),(R Z5499 u117 117),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2611,(R Z6190 u88 88),Z2611,Z2611⟩,⟨Z3776,(R Z6995 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4977 u14 14) u29 29) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1995 7),(R (R Z5621 u32 32) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2878,Z6428,Z2878,Z2878⟩,⟨(R Z4043 u76 76),(R Z7251 u28 28),(R Z4043 u76 76),(R Z4043 u76 76)⟩⟩⟩,⟨⟨⟨Z87,Z4571,(R Z7760 u28 28),Z87⟩,⟨Z1189,(R (R Z5149 u84 84) u109 109),Z1189,Z1189⟩,⟨Z2222,(R Z5818 u109 109),Z2222,Z2222⟩,⟨Z3337,Z6636,Z3337,Z3337⟩⟩,⟨⟨Z334,(R (R Z4778 u22 22) u76 76),Z334,Z334⟩,⟨(R u65 Z1698 65),(R Z5295 u22 22),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u63 Z2418 63),Z6050,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3575,(R Z6841 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z561,(R (R Z4890 u76 76) u117 117),Z561,Z561⟩,⟨Z1874,(R (R Z5537 u29 29) u93 93),Z1874,Z1874⟩,⟨(R u116 Z2647 116),Z6224,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3826,(R Z7085 u28 28),Z3826,Z3826⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5019 u14 14),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2044,Z5710,Z2044,Z2044⟩,⟨(R u121 Z2949 121),Z6468,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z4138 u32 32) u84 84),Z7367,(R (R Z4138 u32 32) u84 84),(R (R Z4138 u32 32) u84 84)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4615,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5172 u84 84),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2242,(R Z5847 u117 117),Z2242,Z2242⟩,⟨Z3384,Z6680,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4815 u29 29) u76 76) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u100 Z1741 100),(R Z5434 u32 32),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u80 Z2484 80),Z6100,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3661,Z6884,Z3661,Z3661⟩⟩,⟨⟨Z683,(R (R Z4916 u14 14) u84 84),Z683,Z683⟩,⟨Z1931,(R (R Z5557 u29 29) u93 93),Z1931,Z1931⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6350,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,⟨Z3864,Z7114,Z3864,Z3864⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z5051 u14 14) u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u100 Z2073 100),Z5735,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6508 u88 88),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4178 u84 84),(R Z7526 u28 28),(R Z4178 u84 84),(R Z4178 u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36560 ok36560)
