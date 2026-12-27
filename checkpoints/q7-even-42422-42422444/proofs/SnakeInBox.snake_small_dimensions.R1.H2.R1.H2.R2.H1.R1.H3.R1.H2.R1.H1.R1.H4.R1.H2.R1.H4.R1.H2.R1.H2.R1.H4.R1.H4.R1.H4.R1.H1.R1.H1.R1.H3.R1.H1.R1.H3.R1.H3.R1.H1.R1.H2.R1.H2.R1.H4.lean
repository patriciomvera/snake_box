import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s24906 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954857687056285740) (lf 57349) (lf 57349)) (node (lf 123705863938201) (lf 7010501415318493364236) (lf 123705863938201) (lf 123705863938201)) (lf 117111747289221) (lf 17181868268)) (node (node (lf 352267) (lf 105561170247744) (lf 352267) (lf 352267)) (node (lf 32438747504683) (lf 855785094605422618) (lf 32438747504683) (lf 32438747504683)) (lf 6375989319) (lf 3244337)) (node (node (lf 14026940553) (lf 1103496267982045206) (lf 14026940553) (lf 14026940553)) (node (lf 106114751766673) (lf 7674755353052736733222) (lf 106114751766673) (lf 106114751766673)) (lf 66526963769369) (lf 981870490002604060)) (node (node (lf 50031738707987) (lf 1103490773108179006) (lf 50031738707987) (lf 50031738707987)) (lf 104466155454618) (lf 16040960171) (lf 9060679782))) (node (node (node (lf 1138823) (lf 98964100399156) (lf 1138823) (lf 1138823)) (node (lf 2885984291) (lf 1071957875780075532) (lf 2885984291) (lf 2885984291)) (lf 1712325) (lf 3211529)) (node (node (lf 112710479126669) (lf 116555749556308) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941055082509) (lf 891813892027105312) (lf 26941055082509) (lf 26941055082509)) (lf 62128917192783) (lf 3342663)) (node (node (lf 10537345171) (lf 1103496268653133856) (lf 10537345171) (lf 10537345171)) (node (lf 12550824099) (lf 891809489148756016) (lf 12550824099) (lf 12550824099)) (lf 120410617757850) (lf 954862086109429812)) (node (node (lf 8043618172539877081226) (lf 6493929528659879837704) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 106115691372703) (lf 62129856897103) (lf 6863008534118911098904))) (node (node (node (lf 4630814725) (lf 954863183272247350) (lf 4630814725) (lf 4630814725)) (node (lf 11611185315) (lf 6272631657866327261206) (lf 11611185315) (lf 11611185315)) (lf 14698537163) (lf 3326223)) (node (node (lf 1187979) (lf 1103464381204840456) (lf 1187979) (lf 1187979)) (node (lf 1433647) (lf 6272640672762163413028) (lf 1433647) (lf 1433647)) (lf 1745107) (lf 3277151)) (node (node (lf 954862087519273106) (lf 1103478676869480486) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 135802505339063) (lf 999913478834339920) (lf 135802505339063) (lf 135802505339063)) (lf 53332690018385) (lf 100064618741814)) (node (node (lf 2080595991) (lf 7010501413119470108680) (lf 2080595991) (lf 2080595991)) (lf 141300197744825) (lf 811091) (lf 954846691940007960))) (node (node (node (lf 1368199) (lf 864793391090106426) (lf 1368199) (lf 1368199)) (node (lf 1368229) (lf 7453367393773962166294) (lf 1368229) (lf 1368229)) (lf 114912724033677) (lf 3326241)) (node (node (lf 1140957193) (lf 1103464381473275916) (lf 1140957193) (lf 1140957193)) (node (lf 12819226791) (lf 6494019617145101828134) (lf 12819226791) (lf 12819226791)) (lf 134154714497220) (lf 864774695634010119)) (node (node (lf 48930482233367) (lf 134702523875376) (lf 48930482233367) (lf 48930482233367)) (lf 12953526453) (lf 140752589553824) (lf 981901276328181844)) (node (node (lf 1318945) (lf 7453376393276635529224) (lf 1318945) (lf 1318945)) (lf 14161584323) (lf 2007221) (lf 954848889755303964)))) (node (node (node (node (lf 548869) (lf 1008900882584829996) (lf 548869) (lf 548869)) (node (lf 106113677861009) (lf 7453232280287582666764) (lf 106113677861009) (lf 106113677861009)) (lf 12027736546106338197510) (lf 7919616062)) (node (node (lf 1400971) (lf 981896877006602316) (lf 1400971) (lf 1400971)) (node (lf 10994520702001000833034) (lf 7453340374375221149722) (lf 10994520702001000833034) (lf 10994520702001000833034)) (lf 14027448519) (lf 3211583)) (node (node (lf 7674638256168252833928) (lf 134702523695130) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3691421747) (lf 7453277332776530870314) (lf 3691421747) (lf 3691421747)) (lf 52232909905947) (lf 819749699509993516)) (node (node (lf 85232590957989897410068490) (lf 134703328460868) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 1564735) (lf 16040681643) (lf 9329115248))) (node (node (node (lf 1335435) (lf 837769592960401462) (lf 1335435) (lf 1335435)) (node (lf 12013838499) (lf 7674755338759085572108) (lf 12013838499) (lf 12013838499)) (lf 114362498449544) (lf 3326217)) (node (node (lf 112711552966797) (lf 119854821310554) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292645) (lf 7453340377673756033056) (lf 97318390292645) (lf 97318390292645)) (lf 12396716473473078771728) (lf 3178833)) (node (node (lf 14295670931) (lf 1103473179177041956) (lf 14295670931) (lf 14295670931)) (node (lf 434226) (lf 909831590682116158) (lf 434226) (lf 434226)) (lf 6510338139) (lf 98965107179572)) (node (node (lf 1946370060) (lf 7453160220494521352200) (lf 1946370060) (lf 1946370060)) (lf 864796144299327662) (lf 7449927727) (lf 819738701910687768))) (node (node (node (lf 1155205) (lf 1008906378800791606) (lf 1155205) (lf 1155205)) (node (lf 11611185285) (lf 747680007421476886) (lf 11611185285) (lf 11611185285)) (lf 44535388921925) (lf 3293463)) (node (node (lf 1695889) (lf 1103473177297993736) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 7010528450110397169700) (lf 7449485359) (lf 7449485359)) (lf 1794259) (lf 3285391)) (node (node (lf 1237015) (lf 1103490771497566246) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 7453376422963449479230) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 53332622901328) (lf 864793392365174842)) (node (node (lf 6375596055) (lf 747672310840082440) (lf 6375596055) (lf 6375596055)) (lf 141300197630113) (lf 2023669) (lf 1008889886260592664))) (node (node (node (lf 9739988966106397196292) (lf 1008908579166224442) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416589989) (lf 8781559988681230073878) (lf 12416589989) (lf 12416589989)) (lf 936861435992506508) (lf 3211559)) (node (node (lf 2214731785) (lf 1103478675124649996) (lf 2214731785) (lf 2214731785)) (node (lf 62126769446959) (lf 7453277330577507614758) (lf 62126769446959) (lf 62126769446959)) (lf 16577716423) (lf 1008889888743620632)) (node (node (lf 10268893321) (lf 1103492971191943216) (lf 10268893321) (lf 10268893321)) (lf 864792845495992472) (lf 1859779) (lf 116557561659476)) (node (node (lf 53328528777241) (lf 8191264170624869285896) (lf 53328528777241) (lf 53328528777241)) (lf 15235375299) (lf 8121147447) (lf 1008892086491807772)))) (node (node (node (node (lf 548883) (lf 819754096281436212) (lf 548883) (lf 548883)) (node (lf 7084274890716363292816) (lf 7453277316283856453644) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1630403) (lf 3162371)) (node (node (lf 42334217674757) (lf 112158239916108) (lf 42334217674757) (lf 42334217674757)) (node (lf 12550774955) (lf 7453223284083444187168) (lf 12550774955) (lf 12550774955)) (lf 14966972619) (lf 3178821)) (node (node (lf 1237139) (lf 1103473178908606496) (lf 1237139) (lf 1237139)) (node (lf 3959873587) (lf 8191264189316566958122) (lf 3959873587) (lf 3959873587)) (lf 51683154018330) (lf 1008900883859898412)) (node (node (lf 120407060603027) (lf 134706147213400) (lf 120407060603027) (lf 120407060603027)) (lf 4362592311) (lf 130857723052202) (lf 702645112806801432))) (node (node (node (lf 1597603) (lf 8265006136212335362102) (lf 1597603) (lf 1597603)) (node (lf 15235113123) (lf 828747003898052630) (lf 15235113123) (lf 15235113123)) (lf 99739700883462732043010058) (lf 3260685)) (node (node (lf 7527046286980976582794) (lf 123152819322976) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318390243469) (lf 7453367399271520305184) (lf 97318390243469) (lf 97318390243469)) (lf 15101206733) (lf 3293521)) (node (node (lf 12147957893) (lf 1103486373316771876) (lf 12147957893) (lf 12147957893)) (node (lf 12416622757) (lf 999906881764573252) (lf 12416622757) (lf 12416622757)) (lf 15101321435) (lf 837769595577647158)) (node (node (lf 10537361549) (lf 7453178234893030866952) (lf 10537361549) (lf 10537361549)) (lf 860289795624386718) (lf 7584202832) (lf 837753101628162072))) (node (node (node (lf 1613957) (lf 100063075139638) (lf 1613957) (lf 1613957)) (node (lf 10847144907794593103878) (lf 792716003695263766) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 43985633099844) (lf 3244315)) (node (node (lf 1302663) (lf 1103486371437723656) (lf 1302663) (lf 1302663)) (node (lf 7449468967) (lf 855785095276511268) (lf 7449468967) (lf 7449468967)) (lf 14698569875) (lf 9329115143)) (node (node (lf 10256632915856606773254) (lf 1103503965637296166) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651826838) (lf 8191264200311683235902) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 141302345490641) (lf 954868683447631936)) (node (node (lf 12819112095) (lf 792708307113869320) (lf 12819112095) (lf 12819112095)) (lf 1153027620231053472) (lf 2023651) (lf 83570937610264))) (node (node (node (lf 1122437) (lf 918839883945574464) (lf 1122437) (lf 1122437)) (node (lf 1515685) (lf 6493992588950267789338) (lf 1515685) (lf 1515685)) (lf 1695823) (lf 3326247)) (node (node (lf 5436088337) (lf 1103490769752735756) (lf 5436088337) (lf 5436088337)) (node (lf 11216124826914795126800) (lf 909828290939273254) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 122059885166742) (lf 83570936971271)) (node (node (lf 101715094462601) (lf 134703329247300) (lf 101715094462601) (lf 101715094462601)) (lf 34088820293674) (lf 6778798116) (lf 123154631262304)) (node (node (lf 87046200935750735069642768) (lf 7453160222693544607756) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 55531042021443) (lf 2023607) (lf 810742498980167724)))) (node (node (node (node (lf 1138821) (lf 954862085102796852) (lf 1138821) (lf 1138821)) (node (lf 8265006124671624741008) (lf 909828289194442764) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 13356277897) (lf 3252619)) (node (node (lf 81000834017446539126980612) (lf 1008922871609426004) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 747685504979615776) (lf 1417261) (lf 1417261)) (lf 16040845519) (lf 3211591)) (node (node (lf 10403111059) (lf 1103486373048336416) (lf 10403111059) (lf 10403111059)) (node (lf 12148170899) (lf 999900284157935664) (lf 12148170899) (lf 12148170899)) (lf 122610245001371) (lf 94567329103916)) (node (node (lf 6862900449933387776138) (lf 7453115184498247565320) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 106115691405495) (lf 1941677) (lf 8264916047727113371672))) (node (node (node (lf 2483101701) (lf 918834386387435574) (lf 2483101701) (lf 2483101701)) (node (lf 10773132750418740527108) (lf 7305631311597431685142) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 13893214411) (lf 3211535)) (node (node (lf 385055) (lf 8053899364) (lf 385055) (lf 385055)) (node (lf 1062946280693907620) (lf 909815091565248544) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1008921229322190992) (lf 3277145)) (node (node (lf 14295670941) (lf 1103496268921569316) (lf 14295670941) (lf 14295670941)) (node (lf 65425170161703) (lf 111063023157322) (lf 65425170161703) (lf 65425170161703)) (lf 14967070927) (lf 954863185889493046)) (node (node (lf 2214846491) (lf 7453205256490795139080) (lf 2214846491) (lf 2214846491)) (lf 4362584096) (lf 7583957040) (lf 8265060162915189489688))) (node (node (node (lf 319495) (lf 7822284280641524072506) (lf 319495) (lf 319495)) (node (lf 12282290339) (lf 101165136805910) (lf 12282290339) (lf 12282290339)) (lf 114912724082829) (lf 3178785)) (node (node (lf 1695903) (lf 1103496267042521096) (lf 1695903) (lf 1695903)) (node (lf 16040468655) (lf 7453340379872779288612) (lf 16040468655) (lf 16040468655)) (lf 5906276434) (lf 810731505138958360)) (node (node (lf 12282224791) (lf 1103489672254357546) (lf 12282224791) (lf 12282224791)) (node (lf 101717107974297) (lf 1071961172301512766) (lf 101717107974297) (lf 101717107974297)) (lf 140752589668560) (lf 105562176798784)) (node (node (lf 14966579355) (lf 101164197281800) (lf 14966579355) (lf 14966579355)) (lf 5033730115) (lf 1859763) (lf 819740902141902876))) (node (node (node (lf 1253513) (lf 1008911876358930496) (lf 1253513) (lf 1253513)) (node (lf 1450121) (lf 828753601236353050) (lf 1450121) (lf 1450121)) (lf 7449747535) (lf 3260715)) (node (node (lf 11879456909) (lf 1103473178237517846) (lf 11879456909) (lf 11879456909)) (node (lf 106114751783085) (lf 1071957877524906022) (lf 106114751783085) (lf 106114751783085)) (lf 1108007568218308758) (lf 819740903416971292)) (node (node (lf 828750302635278472) (lf 16443179096) (lf 828750302635278472) (lf 828750302635278472)) (lf 105015911276699) (lf 531485236082262086) (lf 123154631426144)) (node (node (lf 123705863954589) (lf 7453178237092054122508) (lf 123705863954589) (lf 123705863954589)) (lf 13758931139) (lf 991320) (lf 918828890037256236))))) (node (node (node (node (node (lf 90117) (lf 981879284820557868) (lf 90117) (lf 90117)) (node (lf 106113677893777) (lf 7453223273088327909388) (lf 106113677893777) (lf 106113677893777)) (lf 954875284410613892) (lf 7449862207)) (node (node (lf 614411) (lf 954875278034370636) (lf 614411) (lf 614411)) (node (lf 32438613270563) (lf 909828290133966874) (lf 32438613270563) (lf 32438613270563)) (lf 7449731143) (lf 3260721)) (node (node (lf 11879587985) (lf 1103503964563554326) (lf 11879587985) (lf 11879587985)) (node (lf 12953460881) (lf 909818390100131878) (lf 12953460881) (lf 12953460881)) (lf 1549291054346960920) (lf 85769960259595)) (node (node (lf 85231410240267290920763402) (lf 1103492972131467326) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 104466155389082) (lf 15906660555) (lf 9329115238))) (node (node (node (lf 1204359) (lf 98964100481076) (lf 1204359) (lf 1204359)) (node (lf 3422855203) (lf 7231979437793722482700) (lf 3422855203) (lf 3422855203)) (lf 14027366537) (lf 3227913)) (node (node (lf 95118293049477) (lf 116556286427220) (lf 95118293049477) (lf 95118293049477)) (node (lf 26391299309604) (lf 909828290536620064) (lf 26391299309604) (lf 26391299309604)) (lf 62128917192781) (lf 3162443)) (node (node (lf 12147957907) (lf 134700912541728) (lf 12147957907) (lf 12147957907)) (node (lf 12550824083) (lf 909823887658270768) (lf 12550824083) (lf 12550824083)) (lf 999919527894007962) (lf 1008905281906409524)) (node (node (lf 1286173) (lf 828744803935240200) (lf 1286173) (lf 1286173)) (lf 105015911309487) (lf 7584211023) (lf 7084369463003828371480))) (node (node (node (lf 9463472261) (lf 954863183406465078) (lf 9463472261) (lf 9463472261)) (node (lf 12148056227) (lf 7453223278585886048278) (lf 12148056227) (lf 12148056227)) (lf 14698504387) (lf 3162391)) (node (node (lf 1187975) (lf 1103466580228128776) (lf 1187975) (lf 1187975)) (node (lf 3288719403) (lf 828753601907441700) (lf 3288719403) (lf 3288719403)) (lf 14698586323) (lf 3318163)) (node (node (lf 954862087250788484) (lf 134702523793446) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 105015642841239) (lf 122058139484248) (lf 105015642841239) (lf 105015642841239)) (lf 53332690018337) (lf 100064618807350)) (node (node (lf 4228112411) (lf 7453223270889304653832) (lf 4228112411) (lf 4228112411)) (lf 106115691323553) (lf 811059) (lf 8265123213309972791320))) (node (node (node (lf 1630343) (lf 918836586618650682) (lf 1630343) (lf 1630343)) (node (lf 11879637129) (lf 7453376400973216923670) (lf 11879637129) (lf 11879637129)) (lf 130306155323533) (lf 3195173)) (node (node (lf 2214731789) (lf 1103469879031496716) (lf 2214731789) (lf 2214731789)) (node (lf 16040583343) (lf 828755801064947750) (lf 16040583343) (lf 16040583343)) (lf 14967005383) (lf 954846692946640920)) (node (node (lf 48929945346057) (lf 1103486374122078256) (lf 48929945346057) (lf 48929945346057)) (lf 106115288703129) (lf 1859683) (lf 1008922874092453972)) (node (node (lf 35736342749213) (lf 891787498916200456) (lf 35736342749213) (lf 35736342749213)) (lf 15235326147) (lf 2023543) (lf 954848890426392604)))) (node (node (node (node (lf 155659) (lf 94566053871660) (lf 155659) (lf 155659)) (node (lf 123705863905425) (lf 7010528436916257636364) (lf 123705863905425) (lf 123705863905425)) (lf 1468229558381068294) (lf 7382745150)) (node (node (lf 1663115) (lf 1008918473562914892) (lf 1663115) (lf 1663115)) (node (lf 10994520702000933650442) (lf 7674755346455666966554) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 14966989007) (lf 3244351)) (node (node (lf 1204243) (lf 1103486372645683226) (lf 1204243) (lf 1204243)) (node (lf 3959857203) (lf 909828291207708714) (lf 3959857203) (lf 3959857203)) (lf 52232909840411) (lf 918828891312324652)) (node (node (lf 102815008792731) (lf 134703462678598) (lf 102815008792731) (lf 102815008792731)) (lf 35738356244535) (lf 15235375275) (lf 7822122132363240767512))) (node (node (node (lf 1597579) (lf 837769593094619190) (lf 1597579) (lf 1597579)) (node (lf 15235063971) (lf 909804096448970764) (lf 15235063971) (lf 15235063971)) (lf 1663051) (lf 3178765)) (node (node (lf 6346382602072256233604) (lf 119854821326938) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390292621) (lf 7674701306558673305632) (lf 97318390292621) (lf 97318390292621)) (lf 14027448525) (lf 3211601)) (node (node (lf 10537345157) (lf 1103475378200330276) (lf 10537345157) (lf 10537345157)) (node (lf 3557179428) (lf 104465953390654) (lf 3557179428) (lf 3557179428)) (lf 6510338127) (lf 98964099989515)) (node (node (lf 2147721228) (lf 5903651732698609958920) (lf 2147721228) (lf 2147721228)) (lf 864796144299327646) (lf 13503521126143398363182) (lf 819738702581776408))) (node (node (node (lf 11074117765) (lf 1008906378935009334) (lf 11074117765) (lf 11074117765)) (node (lf 12148056197) (lf 6494019608349008805910) (lf 12148056197) (lf 12148056197)) (lf 44535388921869) (lf 3326231)) (node (node (lf 1302667) (lf 1103475376321282056) (lf 1302667) (lf 1302667)) (node (lf 3154468903) (lf 7453250307880231714852) (lf 3154468903) (lf 3154468903)) (lf 1728707) (lf 3252619)) (node (node (lf 84022336846697872777953286) (lf 1103492970520854566) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651925158) (lf 891817185730150462) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 53332622901280) (lf 102263641915450)) (node (node (lf 6375858207) (lf 6494019600652427411464) (lf 6375858207) (lf 6375858207)) (lf 869299194036617376) (lf 2007267) (lf 1008889886931681304))) (node (node (node (lf 1188959098322862084) (lf 102262635266106) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11879620745) (lf 7453205266386399789082) (lf 11879620745) (lf 11879620745)) (lf 1062963875027697804) (lf 3227943)) (node (node (lf 3288473609) (lf 134702523580428) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446957) (lf 855785095410728998) (lf 62126769446957) (lf 62126769446957)) (lf 14966907031) (lf 83571944243224)) (node (node (lf 12416393367) (lf 1103496269726875696) (lf 12416393367) (lf 12416393367)) (lf 1531963) (lf 1859747) (lf 1008926172627337306)) (node (node (lf 53330676293661) (lf 8781559980984648679432) (lf 53330676293661) (lf 53330676293661)) (lf 8338874188302428700867) (lf 974951) (lf 85769960849436)))) (node (node (node (node (lf 548899) (lf 837768494790950964) (lf 548899) (lf 548899)) (node (lf 8264866511433774596240) (lf 7674638245168773726220) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1695943) (lf 3187075)) (node (node (lf 42334217805837) (lf 112158239932492) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550791339) (lf 828753601639006240) (lf 12550791339) (lf 12550791339)) (lf 16040714443) (lf 3195205)) (node (node (lf 1269907) (lf 1103475377931894816) (lf 1269907) (lf 1269907)) (node (lf 12282405043) (lf 855785096081817648) (lf 12282405043) (lf 12282405043)) (lf 50033282596890) (lf 94566053412871)) (node (node (lf 120409073885339) (lf 6051162634893771505672) (lf 120409073885339) (lf 120409073885339)) (lf 4228341815) (lf 129757540335786) (lf 7084324427007554584600))) (node (node (node (lf 7158066364012550996100) (lf 864791190724673590) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8338730055520019054755) (lf 7453178242589612261398) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12175202411205714526218) (lf 3293453)) (node (node (lf 7527046286980775231620) (lf 123153356193888) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130304007577741) (lf 7453376406470775062560) (lf 130304007577741) (lf 130304007577741)) (lf 14027432081) (lf 3342673)) (node (node (lf 14295670937) (lf 1103489671851704356) (lf 14295670937) (lf 14295670937)) (node (lf 1098979476296319140) (lf 1071964475802632260) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 123710025195727) (lf 864791193341919286)) (node (node (lf 10805813389) (lf 6125039683181291503624) (lf 10805813389) (lf 10805813389)) (lf 1581121) (lf 7584202800) (lf 864774698050256920))) (node (node (node (lf 13221798021) (lf 100063612010550) (lf 13221798021) (lf 13221798021)) (node (lf 10847144912193109417990) (lf 855785094336987158) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 43985633099788) (lf 3277083)) (node (node (lf 1433735) (lf 1103489669972656136) (lf 1433735) (lf 1433735)) (node (lf 7449600047) (lf 909828290805055524) (lf 7449600047) (lf 7449600047)) (lf 1744981) (lf 702645114081869848)) (node (node (lf 10671562903) (lf 1103512761730449446) (lf 10671562903) (lf 10671562903)) (node (lf 9076653868811560468630) (lf 936853182003937342) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 123710025113761) (lf 981890281211904064)) (node (node (lf 14966595743) (lf 855785093397463048) (lf 14966595743) (lf 14966595743)) (lf 1153027619828400288) (lf 2023635) (lf 83570937692184))) (node (node (node (lf 10268844169) (lf 918839885153534016) (lf 10268844169) (lf 10268844169)) (node (lf 1351817) (lf 828752501724708890) (lf 1351817) (lf 1351817)) (lf 5436465227) (lf 3162411)) (node (node (lf 5436219409) (lf 1103496267310956556) (lf 5436219409) (lf 5436219409)) (node (lf 11216124835161333678096) (lf 936849888703545382) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 135254830104726) (lf 83571944390680)) (node (node (lf 10805780617) (lf 134703463465030) (lf 10805780617) (lf 10805780617)) (lf 34088820293658) (lf 55531914428452) (lf 123154631278688)) (node (node (lf 87046201075363972919820304) (lf 6051225687487578062860) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 55531042086981) (lf 8121139288) (lf 819749698234925100)))) (node (node (node (node (lf 1204357) (lf 981883682867068980) (lf 1204357) (lf 1204357)) (node (lf 8265006124671490523280) (lf 936849886958714892) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1712327) (lf 3318163)) (node (node (lf 81000834017453136398098442) (lf 1008922872280514644) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26941055131685) (lf 7453250305681208459296) (lf 26941055131685) (lf 26941055131685)) (lf 1712209) (lf 3227975)) (node (node (lf 12013723795) (lf 1103489671583268896) (lf 12013723795) (lf 12013723795)) (node (lf 12550856883) (lf 1071957878195994672) (lf 12550856883) (lf 12550856883)) (lf 122060489244874) (lf 819754097556504628)) (node (node (lf 8043492070650799079562) (lf 630578720528236552) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 106115691405487) (lf 15906480301) (lf 774702706307989528))) (node (node (node (lf 4630585349) (lf 918834387595395126) (lf 4630585349) (lf 4630585349)) (node (lf 10773348927599370608674) (lf 7453205264187376533526) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 13758980291) (lf 3244303)) (node (node (lf 647199) (lf 8053981284) (lf 647199) (lf 647199)) (node (lf 1062946280693907596) (lf 8191264183819008819232) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1728595) (lf 3342681)) (node (node (lf 14295670917) (lf 134701180977188) (lf 14295670917) (lf 14295670917)) (node (lf 531458844581576742) (lf 999910180299456586) (lf 531458844581576742) (lf 531458844581576742)) (lf 14967070879) (lf 981884783653765174)) (node (node (lf 2214846487) (lf 8781370829800298774536) (lf 2214846487) (lf 2214846487)) (lf 4362469408) (lf 974947) (lf 918817894920978456))) (node (node (node (lf 581639) (lf 8265006138411358617658) (lf 581639) (lf 581639)) (node (lf 12282355879) (lf 1071957876451164182) (lf 12282355879) (lf 12282355879)) (lf 130305886871749) (lf 3211553)) (node (node (lf 1695919) (lf 134699301928968) (lf 1695919) (lf 1695919)) (node (lf 11745452199) (lf 7453376408669798318116) (lf 11745452199) (lf 11745452199)) (lf 5704925252) (lf 819738704125280280)) (node (node (lf 6715326495144419672198) (lf 1103490771766001706) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953526455) (lf 936857580050448454) (lf 12953526455) (lf 12953526455)) (lf 123709957996704) (lf 105562176880704)) (node (node (lf 12819095703) (lf 1071957875511640072) (lf 12819095703) (lf 12819095703)) (lf 5033746499) (lf 1728691) (lf 837755300651417628))) (node (node (node (lf 1138699) (lf 1008911877701107776) (lf 1138699) (lf 1138699)) (node (lf 1515657) (lf 7453232287984164061210) (lf 1515657) (lf 1515657)) (lf 5302214727) (lf 3309867)) (node (node (lf 14026940557) (lf 1103478675795738646) (lf 14026940557) (lf 14026940557)) (node (lf 12953460911) (lf 7453340380972290916390) (lf 12953460911) (lf 12953460911)) (lf 66526963769429) (lf 837755301926486044)) (node (node (lf 1269787) (lf 134705074077790) (lf 1269787) (lf 1269787)) (lf 105015911211163) (lf 531485236082262054) (lf 9060679780)) (node (node (lf 106113677910169) (lf 828750301761896460) (lf 106113677910169) (lf 106113677910169)) (lf 14295802051) (lf 2105589) (lf 8265096202707324796972))))) (node (node (node (node (node (lf 155653) (lf 1008900881376870444) (lf 155653) (lf 155653)) (node (lf 123705863938193) (lf 6272640659568023879692) (lf 123705863938193) (lf 123705863938193)) (lf 1630279) (lf 7919747166)) (node (node (lf 1155211) (lf 954875278705459276) (lf 1155211) (lf 1155211)) (node (lf 90067113590792198824411146) (lf 936849887898239002) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 7449862223) (lf 3309873)) (node (node (lf 14027071633) (lf 1103512760656707606) (lf 14027071633) (lf 14027071633)) (node (lf 864788446912544912) (lf 8191264187117543702566) (lf 864788446912544912) (lf 864788446912544912)) (lf 1549304248956297240) (lf 85771236081692)) (node (node (lf 85232590831888008332066826) (lf 134702925807678) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 102816283967642) (lf 16040878283) (lf 9060679792))) (node (node (node (lf 1597575) (lf 7822257256844736544822) (lf 1597575) (lf 1597575)) (node (lf 2886000675) (lf 7453340366678639755276) (lf 2886000675) (lf 2886000675)) (lf 1613961) (lf 3260681)) (node (node (lf 112710479093893) (lf 116556286443604) (lf 112710479093893) (lf 112710479093893)) (node (lf 26391299309580) (lf 101165807894560) (lf 26391299309580) (lf 26391299309580)) (lf 12396644407632502292496) (lf 3195211)) (node (node (lf 12147990675) (lf 1103503965234642976) (lf 12147990675) (lf 12147990675)) (node (lf 1482805) (lf 8191264192615101841456) (lf 1482805) (lf 1482805)) (lf 1826911) (lf 98965107032116)) (node (node (lf 18143888236557) (lf 7010438362724686807048) (lf 18143888236557) (lf 18143888236557)) (lf 105015911309471) (lf 7584210991) (lf 7822239225953552613400))) (node (node (node (lf 1122437) (lf 954863184614424630) (lf 1122437) (lf 1122437)) (node (lf 99517413499043) (lf 828753600967917590) (lf 99517413499043) (lf 99517413499043)) (lf 8043708269824413548682) (lf 3227927)) (node (node (lf 1302673) (lf 1103469878763061256) (lf 1302673) (lf 1302673)) (node (lf 3288719399) (lf 7453232293481722200100) (lf 3288719399) (lf 3288719399)) (lf 14295916739) (lf 3342687)) (node (node (lf 954862087519223940) (lf 1103486373450989606) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 105015642742935) (lf 130854232637528) (lf 105015642742935) (lf 105015642742935)) (lf 53332689952801) (lf 100063611633675)) (node (node (lf 6375596059) (lf 828753600028393480) (lf 6375596059) (lf 6375596059)) (lf 141300197744801) (lf 679987) (lf 981868289704280088))) (node (node (node (lf 1122313) (lf 954865383637680186) (lf 1122313) (lf 1122313)) (node (lf 1450151) (lf 7674755344256643710998) (lf 1450151) (lf 1450151)) (lf 130305886822541) (lf 3227941)) (node (node (lf 3288473613) (lf 1103472078054785036) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 7453250308979743342630) (lf 1450033) (lf 1450033)) (lf 14967005335) (lf 954846693215076376)) (node (node (lf 48930482233353) (lf 1103489672657010736) (lf 48930482233353) (lf 48930482233353)) (lf 12416622745) (lf 6913040483) (lf 116557293224020)) (node (node (lf 53330676293663) (lf 7674755336560062316552) (lf 53330676293663) (lf 53330676293663)) (lf 13624729795) (lf 991351) (lf 954848890963263516)))) (node (node (node (node (lf 548875) (lf 94566053888044) (lf 548875) (lf 548875)) (node (lf 123708011454617) (lf 7453250294686092181516) (lf 123708011454617) (lf 123708011454617)) (lf 1468229558850871302) (lf 17248821441)) (node (node (lf 1155085) (lf 1008918474234003532) (lf 1155085) (lf 1155085)) (node (lf 102816082665643) (lf 909811793030365210) (lf 102816082665643) (lf 102816082665643)) (lf 16040730831) (lf 3277119)) (node (node (lf 1812127763) (lf 1103492969715548186) (lf 1812127763) (lf 1812127763)) (node (lf 3557187619) (lf 7453340383171314171946) (lf 3557187619) (lf 3557187619)) (lf 51683154083914) (lf 954857688331354156)) (node (node (lf 120407194837147) (lf 134703731114058) (lf 120407194837147) (lf 120407194837147)) (lf 4362592315) (lf 130857723248842) (lf 8264843990133075312664))) (node (node (node (lf 1335443) (lf 837769594302578742) (lf 1335443) (lf 1335443)) (node (lf 11476983971) (lf 8191264172823892541452) (lf 11476983971) (lf 11476983971)) (lf 50033081294923) (lf 3195149)) (node (node (lf 7526974222789667537028) (lf 119854821408858) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 95119232770189) (lf 855771896036704288) (lf 95119232770189) (lf 95119232770189)) (lf 123709085573325) (lf 3244369)) (node (node (lf 12147990681) (lf 1103478676735262756) (lf 12147990681) (lf 12147990681)) (node (lf 434212) (lf 909834889216999492) (lf 434212) (lf 434212)) (lf 6376087631) (lf 98965375615028)) (node (node (lf 10805813403) (lf 828747002958528520) (lf 10805813403) (lf 10805813403)) (lf 864796144299262110) (lf 16040706222) (lf 819738703118647320))) (node (node (node (lf 13221601413) (lf 1008906380142968886) (lf 13221601413) (lf 13221601413)) (node (lf 810742502000967812) (lf 7453250300183650320406) (lf 810742502000967812) (lf 810742502000967812)) (lf 42336231399437) (lf 3162395)) (node (node (lf 1433739) (lf 1103478674856214536) (lf 1433739) (lf 1433739)) (node (lf 4228243499) (lf 7010555471708161441828) (lf 4228243499) (lf 4228243499)) (lf 1728659) (lf 3187075)) (node (node (lf 10256524826167014998022) (lf 1103496269055787046) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 9076653869361651925142) (lf 7674755366246876266558) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 53332622835744) (lf 102262634921995)) (node (node (lf 10805829787) (lf 7453250292487068925960) (lf 10805829787) (lf 10805829787)) (lf 1153027620231119024) (lf 2007251) (lf 1008889887468552216))) (node (node (node (lf 1188963496369373188) (lf 102262635282490) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1450149) (lf 8191075029336124031002) (lf 1450149) (lf 1450149)) (lf 1062962225558880396) (lf 3260711)) (node (node (lf 5435957257) (lf 1103486371706159116) (lf 5435957257) (lf 5435957257)) (node (lf 62126769446929) (lf 882806693175001126) (lf 62126769446929) (lf 62126769446929)) (lf 16577716375) (lf 83572212678680)) (node (node (lf 88520954929289) (lf 134701986283568) (lf 88520954929289) (lf 88520954929289)) (lf 34638576050203) (lf 55531981545509) (lf 119854821228555)) (node (node (lf 53330676293657) (lf 936823495189987336) (lf 53330676293657) (lf 53330676293657)) (lf 1613893) (lf 974903) (lf 85769960865820)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864790092555223092) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8265006124671624773784) (lf 855785093665898508) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 14027382981) (lf 3195139)) (node (node (lf 80999653353768227677749252) (lf 112158240014412) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550758563) (lf 7453232291282698944544) (lf 12550758563) (lf 12550758563)) (lf 14966972615) (lf 3342661)) (node (node (lf 1466515) (lf 1103478676466827296) (lf 1466515) (lf 1466515)) (node (lf 12550840499) (lf 909828291610361904) (lf 12550840499) (lf 12550840499)) (lf 122610245066955) (lf 94567060668460)) (node (node (lf 102815008776339) (lf 6272523563778688778248) (lf 102815008776339) (lf 102815008776339)) (lf 4228309039) (lf 130857051963562) (lf 7527046284777389129752))) (node (node (node (lf 1089541) (lf 864791190858891318) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 6125039690877872898070) (lf 1351717) (lf 1351717)) (lf 12175256455500821782538) (lf 3326221)) (node (node (lf 253969) (lf 123153356210272) (lf 253969) (lf 253969)) (node (lf 130303739076749) (lf 891800693055733792) (lf 130303739076749) (lf 130303739076749)) (lf 123709085556881) (lf 3178841)) (node (node (lf 12147990661) (lf 1103490771363348516) (lf 12147990661) (lf 12147990661)) (node (lf 1499191) (lf 909835988728627270) (lf 1499191) (lf 1499191)) (lf 15101321423) (lf 918834388870463542)) (node (node (lf 87971467575436) (lf 828750301493461000) (lf 87971467575436) (lf 87971467575436)) (lf 35738356162593) (lf 62129789599792) (lf 864774699392434200))) (node (node (node (lf 73735) (lf 100063612026934) (lf 73735) (lf 73735)) (node (lf 88859811120685952352403462) (lf 891813891356016662) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 43985633050636) (lf 3293467)) (node (node (lf 1695879) (lf 1103490769484300296) (lf 1695879) (lf 1695879)) (node (lf 11879702699) (lf 999900283352629284) (lf 11879702699) (lf 11879702699)) (lf 48933972369477) (lf 774702708119928856)) (node (node (lf 12282175639) (lf 1103478677137915946) (lf 12282175639) (lf 12282175639)) (node (lf 106115288719541) (lf 8191291221909447508030) (lf 106115288719541) (lf 106115288719541)) (lf 141302345490593) (lf 1008911876090232839)) (node (node (lf 10671579287) (lf 891813890416492552) (lf 10671579287) (lf 10671579287)) (lf 1597507) (lf 2023603) (lf 810733702887145500))) (node (node (node (lf 10268844169) (lf 954868682172563520) (lf 10268844169) (lf 10268844169)) (node (lf 12416589961) (lf 7010501423015074758682) (lf 12416589961) (lf 12416589961)) (lf 5436465223) (lf 3195179)) (node (node (lf 9731940489) (lf 1103469879702585366) (lf 9731940489) (lf 9731940489)) (node (lf 11216124835161333661712) (lf 101166210547750) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 135254024700054) (lf 774704907143184412)) (node (node (lf 12416458905) (lf 134703731900490) (lf 12416458905) (lf 12416458905)) (lf 32438948806682) (lf 6778552356) (lf 123154362990688)) (node (node (lf 87046201075363972919787536) (lf 6493947545257412608012) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 11953868503918561476612) (lf 991350) (lf 837764096744439852)))) (node (node (node (node (lf 1335429) (lf 1008905280631341108) (lf 1335429) (lf 1335429)) (node (lf 1335331) (lf 101164465717260) (lf 1335331) (lf 1335331)) (lf 14027382921) (lf 3326211)) (node (node (lf 95117487743109) (lf 1008922872817385556) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941055131661) (lf 7453277327278972731424) (lf 26941055131661) (lf 26941055131661)) (lf 53331750412365) (lf 3260743)) (node (node (lf 12013756563) (lf 1103490771094913056) (lf 12013756563) (lf 12013756563)) (node (lf 12282388643) (lf 7453340386469849055280) (lf 12282388643) (lf 12282388643)) (lf 122060489244826) (lf 837768496066019380)) (node (node (lf 8043618172539944263818) (lf 5682272789415183171592) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 106115691405471) (lf 1957999) (lf 774702706844860440))) (node (node (node (lf 2483134469) (lf 8043735279319965663286) (lf 2483134469) (lf 2483134469)) (node (lf 10773348923200854310916) (lf 8191075027137100775446) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 14698520779) (lf 3260687)) (node (node (lf 647215) (lf 8053981286) (lf 647215) (lf 647215)) (node (lf 1062944631225090188) (lf 8781559994178788212768) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 6107603027) (lf 3162463)) (node (node (lf 810733705035399300) (lf 1103503965503078436) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 531458844581576726) (lf 1071967774337515594) (lf 531458844581576726) (lf 531458844581576726)) (lf 1008928926708908190) (lf 1008906381418037302)) (node (node (lf 4228128799) (lf 6272631650169745866760) (lf 4228128799) (lf 4228128799)) (lf 106115691389105) (lf 974931) (lf 954846690732048408))) (node (node (node (lf 1122439) (lf 864793389747929146) (lf 1122439) (lf 1122439)) (node (lf 819750800901554310) (lf 7305766419586253045782) (lf 819750800901554310) (lf 819750800901554310)) (lf 112713566560397) (lf 3244321)) (node (node (lf 7600842271574581133446) (lf 1103503963624030216) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819226795) (lf 7674755351953225105444) (lf 12819226795) (lf 12819226795)) (lf 5906276420) (lf 819738704393715736)) (node (node (lf 1253401) (lf 1103492970789290026) (lf 1253401) (lf 1253401)) (node (lf 106115288719513) (lf 936859779073704010) (lf 106115288719513) (lf 106115288719513)) (lf 140752589668512) (lf 112158239719435)) (node (node (lf 14966579351) (lf 7453340364479616499720) (lf 14966579351) (lf 14966579351)) (lf 13356277955) (lf 1108019663920054450) (lf 864776897073512476))) (node (node (node (lf 106507) (lf 105561170149440) (lf 106507) (lf 106507)) (node (lf 828759099600830600) (lf 7453250302382673575962) (lf 828759099600830600) (lf 828759099600830600)) (lf 6375989323) (lf 3178801)) (node (node (lf 10805715081) (lf 134702523662358) (lf 10805715081) (lf 10805715081)) (node (lf 12953460909) (lf 855775194571587622) (lf 12953460909) (lf 12953460909)) (lf 53332287332377) (lf 864776899690758172)) (node (node (lf 50031738724379) (lf 134706147819630) (lf 50031738724379) (lf 50031738724379)) (lf 102816351084699) (lf 16040960227) (lf 8053882891)) (node (node (lf 123708011454623) (lf 7453205258689818394636) (lf 123708011454623) (lf 123708011454623)) (lf 117111747289283) (lf 2105581) (lf 954857685848326188))))) (node (node (node (node (node (lf 286725) (lf 1008900882047959084) (lf 286725) (lf 286725)) (node (lf 123708011454621) (lf 828753600296828940) (lf 123708011454621) (lf 123708011454621)) (lf 1468216364241534982) (lf 7919747134)) (node (node (lf 1269899) (lf 954875279242330188) (lf 1269899) (lf 1269899)) (node (lf 10994466657705893576714) (lf 101165405241370) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 14027448523) (lf 3326257)) (node (node (lf 14027202705) (lf 1103473178505953306) (lf 14027202705) (lf 14027202705)) (node (lf 1466419) (lf 7010555475006696325162) (lf 1466419) (lf 1466419)) (lf 1794139) (lf 810742500255236140)) (node (node (lf 85232590957989897477251082) (lf 1103512763341062206) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 855786745484361882) (lf 16040878251) (lf 8053981195))) (node (node (node (lf 1204363) (lf 8264979114614571089974) (lf 1204363) (lf 1204363)) (node (lf 11476967587) (lf 7453376395475658784780) (lf 11476967587) (lf 11476967587)) (lf 1712265) (lf 3293449)) (node (node (lf 112711552835717) (lf 116556286525524) (lf 112711552835717) (lf 112711552835717)) (node (lf 24741830492172) (lf 1071957877122252832) (lf 24741830492172) (lf 24741830492172)) (lf 12396716465226540220432) (lf 3244363)) (node (node (lf 14295474323) (lf 1103512761327796256) (lf 14295474323) (lf 14295474323)) (node (lf 3557179428) (lf 891817192172601406) (lf 3557179428) (lf 3557179428)) (lf 53332690034767) (lf 98964099989511)) (node (node (lf 2147721242) (lf 7305586267904576503816) (lf 2147721242) (lf 2147721242)) (lf 7084410014100092207262) (lf 7449927759) (lf 8264961083723387158552))) (node (node (node (lf 13221568645) (lf 981884782378696758) (lf 13221568645) (lf 13221568645)) (node (lf 12148121765) (lf 7453232285785140805654) (lf 12148121765) (lf 12148121765)) (lf 1679437) (lf 3277079)) (node (node (lf 1433745) (lf 1103472077786349576) (lf 1433745) (lf 1433745)) (node (lf 4228259887) (lf 828755800930730020) (lf 4228259887) (lf 4228259887)) (lf 14295916691) (lf 3162479)) (node (node (lf 954862087519273092) (lf 1103489671985922086) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 135802505322647) (lf 7453367415764194721854) (lf 135802505322647) (lf 135802505322647)) (lf 53332287299617) (lf 100064887242806)) (node (node (lf 4228112407) (lf 7453232278088559411208) (lf 4228112407) (lf 4228112407)) (lf 106115288670369) (lf 64877763379250) (lf 1008889886126374936))) (node (node (node (lf 9739988966106397196292) (lf 981886981401952314) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1515687) (lf 8191264178321450680342) (lf 1515687) (lf 1515687)) (lf 1062963875027697860) (lf 3162407)) (node (node (lf 5435957261) (lf 1103473177566429196) (lf 5435957261) (lf 5435957261)) (node (lf 35737416622125) (lf 828759099599880230) (lf 35737416622125) (lf 35737416622125)) (lf 14161600663) (lf 981868290979348504)) (node (node (lf 10805780631) (lf 1103490772168654896) (lf 10805780631) (lf 10805780631)) (lf 12953526425) (lf 6778806339) (lf 116556286296075)) (node (node (lf 35736342732825) (lf 909801897425715208) (lf 35736342732825) (lf 35736342732825)) (lf 14161633475) (lf 8121147495) (lf 1008892085149630492)))) (node (node (node (node (lf 286739) (lf 94566053969964) (lf 286739) (lf 286739)) (node (lf 123708011454609) (lf 7010555458514021908492) (lf 123708011454609) (lf 123708011454609)) (lf 13893165251) (lf 17248813248)) (node (node (lf 42334217707533) (lf 1008918474770874444) (lf 42334217707533) (lf 42334217707533)) (node (lf 11611234467) (lf 8191264180520473935898) (lf 11611234467) (lf 11611234467)) (lf 13893198023) (lf 3350935)) (node (node (lf 5570256915) (lf 1103472079396962336) (lf 5570256915) (lf 5570256915)) (node (lf 3557187603) (lf 909820589123387434) (lf 3557187603) (lf 3557187603)) (lf 51683154083866) (lf 981879286095626284)) (node (node (lf 102814874558611) (lf 134705073340504) (lf 102814874558611) (lf 102814874558611)) (lf 35738356211759) (lf 130857723248810) (lf 702645111464624152))) (node (node (node (lf 1597587) (lf 7822284278442500816950) (lf 1597587) (lf 1597587)) (node (lf 12013887651) (lf 8781559983183671934988) (lf 12013887651) (lf 12013887651)) (lf 50032947060803) (lf 3244301)) (node (node (lf 7527046280383705464964) (lf 123152148234336) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739125901) (lf 8191210140623480274976) (lf 130303739125901) (lf 130303739125901)) (lf 15101206735) (lf 3260753)) (node (node (lf 14295474329) (lf 134702523777060) (lf 14295474329) (lf 14295474329)) (node (lf 12148170917) (lf 936856486981271620) (lf 12148170917) (lf 12148170917)) (lf 12913153249393756454942) (lf 837769595309211702)) (node (node (lf 88521223397517) (lf 7010456377123196321800) (lf 88521223397517) (lf 88521223397517)) (lf 864796144030826654) (lf 62129856716849) (lf 7084387477402337886232))) (node (node (node (lf 1351813) (lf 100062404050998) (lf 1351813) (lf 1351813)) (node (lf 10846928735012479320070) (lf 7453277321781414592534) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 44535388872717) (lf 3195163)) (node (node (lf 1695883) (lf 134702523547656) (lf 1695883) (lf 1695883)) (node (lf 4228243495) (lf 7453277329477995986980) (lf 4228243495) (lf 4228243495)) (lf 14698569923) (lf 3219847)) (node (node (lf 10256632915856673923078) (lf 134701315194918) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 9076626847213796245654) (lf 909831584239665214) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 53332220182560) (lf 102263910498362)) (node (node (lf 10805829783) (lf 7453277314084833198088) (lf 10805829783) (lf 10805829783)) (lf 1153027620231119008) (lf 2007219) (lf 83570937593880))) (node (node (node (lf 1188963496839159814) (lf 102262635364410) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 12416491657) (lf 6272631660065350516762) (lf 12416491657) (lf 12416491657)) (lf 1062963875027648652) (lf 3309863)) (node (node (lf 3288604689) (lf 1103489670241091596) (lf 3288604689) (lf 3288604689)) (node (lf 11215908654132681342992) (lf 891813892429758502) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 135254830104774) (lf 83572212760600)) (node (node (lf 101715631349911) (lf 134702926594110) (lf 101715631349911) (lf 101715631349911)) (lf 32439015923739) (lf 6778798148) (lf 119856096542810)) (node (node (lf 87045020344130017658339344) (lf 6272568601973985820684) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 55530505150531) (lf 7986798647) (lf 85769960947740)))) (node (node (node (node (lf 1106053) (lf 918833288083767348) (lf 1106053) (lf 1106053)) (node (lf 8265006124671624773776) (lf 882806691430170636) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1630405) (lf 3227907)) (node (node (lf 81000833945388945089052676) (lf 1008922871475208276) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 6862972516324592599178) (lf 7674593220167616217120) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 16040714439) (lf 3162439)) (node (node (lf 1728659) (lf 134702523744288) (lf 1728659) (lf 1728659)) (node (lf 12148170915) (lf 101166881636400) (lf 12148170915) (lf 12148170915)) (lf 122610245066907) (lf 94566053412875)) (node (node (lf 120409073901723) (lf 6493884492663606050824) (lf 120409073901723) (lf 120409073901723)) (lf 96111964126363120197550110) (lf 1941709) (lf 7822194189957278826520))) (node (node (node (lf 872488965) (lf 864791192066850870) (lf 872488965) (lf 872488965)) (node (lf 55528894341157) (lf 828750302432985110) (lf 55528894341157) (lf 55528894341157)) (lf 12175256455500754599946) (lf 3162383)) (node (node (lf 385041) (lf 123153356292192) (lf 385041) (lf 385041)) (node (lf 792728653582860428) (lf 7674755349754201849888) (lf 792728653582860428) (lf 792728653582860428)) (lf 15101206673) (lf 3227993)) (node (node (lf 14295474309) (lf 1103492970386636836) (lf 14295474309) (lf 14295474309)) (node (lf 34638307581975) (lf 936859785516154954) (lf 34638307581975) (lf 34638307581975)) (lf 15101321375) (lf 954863185621057590)) (node (node (lf 1302559) (lf 7305631303900850290696) (lf 1302559) (lf 1302559)) (lf 4362584112) (lf 62129789599792) (lf 7822338305145354944536))) (node (node (node (lf 188423) (lf 100063612108854) (lf 188423) (lf 188423)) (node (lf 11745419427) (lf 909828289865531414) (lf 11745419427) (lf 11745419427)) (lf 114912724082885) (lf 3326235)) (node (node (lf 1433759) (lf 1103492968507588616) (lf 1433759) (lf 1433759)) (node (lf 12819243183) (lf 1071957877390688292) (lf 12819243183) (lf 12819243183)) (lf 48384216547396) (lf 810731504870522904)) (node (node (lf 12282159251) (lf 134702523826218) (lf 12282159251) (lf 12282159251)) (node (lf 12416639157) (lf 999903577189843006) (lf 12416639157) (lf 12416639157)) (lf 141302345375905) (lf 1008911878976176192)) (node (node (lf 12819095707) (lf 909828288926007304) (lf 12819095707) (lf 12819095707)) (lf 4765294659) (lf 1859795) (lf 7822239228152575868956))) (node (node (node (lf 1187977) (lf 981890279936835648) (lf 1187977) (lf 1187977)) (node (lf 1515697) (lf 7453223280784909303834) (lf 1515697) (lf 1515697)) (lf 6376005711) (lf 3244331)) (node (node (lf 10805715085) (lf 1103472078725873686) (lf 10805715085) (lf 10805715085)) (node (lf 11879702701) (lf 999900283486847014) (lf 11879702701) (lf 11879702701)) (lf 135254830006422) (lf 810733704162213916)) (node (node (lf 101715631349897) (lf 134704134553680) (lf 101715631349897) (lf 101715631349897)) (lf 105015911276715) (lf 61029808136231) (lf 123153356161035)) (node (node (lf 106113677910173) (lf 828747003226963980) (lf 106113677910173) (lf 106113677910173)) (lf 11953940561512599404548) (lf 8121139288) (lf 864785694508711980)))) (node (node (node (node (lf 1597573) (lf 98964100382772) (lf 1597573) (lf 1597573)) (node (lf 2617548835) (lf 999900281742016524) (lf 2617548835) (lf 2617548835)) (lf 1630345) (lf 3178761)) (node (node (lf 95118293082253) (lf 116555078467668) (lf 95118293082253) (lf 95118293082253)) (node (lf 24741897609229) (lf 855785095008075808) (lf 24741897609229) (lf 24741897609229)) (lf 62127843434573) (lf 3293511)) (node (node (lf 14161240211) (lf 1103492970118201376) (lf 14161240211) (lf 14161240211)) (node (lf 12282388627) (lf 855780692129726512) (lf 12282388627) (lf 12282388627)) (lf 122060489179290) (lf 864790093830291508)) (node (node (lf 8043618171440365453450) (lf 5903633718300100444168) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 106115691372719) (lf 7584211047) (lf 810731503863889944))) (node (node (node (lf 4630618117) (lf 8265096208204882935862) (lf 4630618117) (lf 4630618117)) (node (lf 10773348927599370608644) (lf 8781370837496880168982) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 13893198019) (lf 3293455)) (node (node (lf 81605370723245044590002182) (lf 1103458883646619656) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062946280693858444) (lf 1071944679627096096) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 5704933395) (lf 3244383)) (node (node (lf 954848893111255172) (lf 1103512761596231716) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 105015777091735) (lf 114361558040656) (lf 105015777091735) (lf 105015777091735)) (lf 1843297) (lf 100064618659894)) (node (node (lf 6375612447) (lf 6493992579054663139336) (lf 6375612447) (lf 6375612447)) (lf 106115691389089) (lf 974899) (lf 954846691403137048))) (node (node (node (lf 1237127) (lf 864793389882146874) (lf 1237127) (lf 1237127)) (node (lf 11879637157) (lf 7453340372176197894166) (lf 11879637157) (lf 11879637157)) (lf 130306155323589) (lf 3277089)) (node (node (lf 1187857) (lf 1103512759717183496) (lf 1187857) (lf 1187857)) (node (lf 16040452267) (lf 8191264186018032074788) (lf 16040452267) (lf 16040452267)) (lf 14295916741) (lf 837753102903230488)) (node (node (lf 18143619768329) (lf 134701583630378) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416639129) (lf 8781650089261079969866) (lf 12416639129) (lf 12416639129)) (lf 1153045214564843680) (lf 112159515148364)) (node (node (lf 14966841503) (lf 855758701897170952) (lf 14966841503) (lf 14966841503)) (lf 13624713411) (lf 2007253) (lf 918820093944234012))) (node (node (node (lf 221195) (lf 105561170165824) (lf 221195) (lf 221195)) (node (lf 1400875) (lf 7453277323980437848090) (lf 1400875) (lf 1400875)) (lf 7449731147) (lf 3211569)) (node (node (lf 11879456905) (lf 1103486372377247766) (lf 11879456905) (lf 11879456905)) (node (lf 11879686289) (lf 7453376409769309945894) (lf 11879686289) (lf 11879686289)) (lf 66526426865689) (lf 954848892238331932)) (node (node (lf 50031738740763) (lf 1103489673596534846) (lf 50031738740763) (lf 50031738740763)) (lf 104466155454634) (lf 16040960203) (lf 9329115236)) (node (node (lf 106113677893785) (lf 828752500785184780) (lf 106113677893785) (lf 106113677893785)) (lf 14295867589) (lf 2007277) (lf 954857686519414828))))))
set_option maxRecDepth 524288 in
private def p24906 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x298e14c8c3c94c303ac05f8cb309022994531841514c231ee01d806a831303ac03f8189030e042c00281a300ce0574024813d064a0cc4521829b047130561678059198e26c453f8a7d1466020411281c718da2f4c535866b0d9619dc61e8299050d186663d8619182a2ba457289c714f6291c50482c701020db40e1810d053a0a2433b86cb0c8a0154667c14d197b058c5814c15866e32f4519461998f6305463d807f0386331c5748ae5138e291c50482c706da0154086829d0c320a22663c1c300fe01641678cc71612293c1b68225021a333614586198c3219da663c2cf00b201fc663836d044a0a2c33b86cb0cd62f4a663c2cf0386331c5264c7b95f62c745448b0d13ba289402c82c500fe08940758037053a31ec1434c1594f629fc4fc8a7d00b20b3c03e829d1829332e0c48cc9989e0a2a663c9cd01d62f6c662c163161d330e29e8cc18992148265fc5990575313e6278652997b01fc02c82cf066e293c4d48a4d13e203ac1b68225006e0a2c63dc6770d96188c035468b859e01640e18c7b17a619ac365868a99772bc419b8a568c9b1b343264cb980fa0394150803d012932de0178402996b073c06e4c2d985a0a2a128c05904a132ce0798477017d18f631e80be9963068c0c14caf839e13ca632c05918c932b60838cab89160372654c21f049d329e17d80dc994b16bc2534ca38d2e187a650c1a30421327e30f806e993b126427c4c9b800e019a64cc2cb17a5325e34c86a58d9e1a92648c08905aa037234dc103042518ee05f86370c761b34365861f0d3632442034c9580de324e61281f4991b070c03f8c8c992300240354c8f866e2f6a646c10d066e306a645c28b001e060a644c0370131321e6118676990b1aa425346418c8202fa641c6770d96191463f4c81817e18dc366861f00d531fe02a815f029931de06280cb18ed316e2a28c5a98fb308c3564bd58c6e02fa337cbd504a1192633786c30c920542637c05518dd31ee1b6839697bf2f7c33b4c7998461a0263bc461015931d60af8c7381d231c602a806e98df00e40334c6d82be03a41628bda98d70ed41794c698a8a12a25edc055180a1b0c337824f001e001c5ed4c0580aa189c3248c0498cf01540af814e8d1b1b243464be3817e2f8c0fa4c65821a0704040836d066e060c0a58c6397f619425f2c015017e2f9430a4c618d8619ea62fc11118651a8634786a098bb18e405f4b85817e2e142524c5b817e12a45c2cb850c6d316661281ee98af308c317414b821a052a142c36d05093156040828498a70e341db4c5197f61972627c6c90cf13136359868f0c69312e04a8c498cf61b0c3194c47810a03e41588c188c7f18fc05f4ba586160ca2339c673174a0bba60ac225182a2f4a622c20707a1310e61e83d298830c4461fc39306e530f607b8bf698770ec40e883d29873123406e4c37893214f261ac0f50c352f3606280cb179930ce02f81db067e056a618c177077e03f41084c2f86160c9a616c0bf17ca19d2615c6cd0ce530a60af8066984f1b2c3354c258cba308e3658622984314fc0f94c1f82be07ba60dc0571835307606c83b0983702fc31d86198c3219140a84bff8cea2ffc178462d8d9e18b260cc04b0155305e0408059044a301c60ac287182719a4608c6cf0ce9303e10383d297f30164603466781ca0a84178461b810a010c05546138cce19bc309861b0c3e1a7c5fc4c0d8c7602fa5fccbf900d5302e365869a981319bc361869e980f08941284c0580ce00140a54c03812a0bbc600c62d17ff1b3c33f4bfd8116121c06e4bfb8d961912342c61b0d092fe6004840897ef02140d98bcc97eb1b343214bf380ae00e4074815f179f019c05f8bcf0c3d2fc6364865297b32f643334bef8382052a5f6c2e1069d2fae366866697d31b3c32746978d9a1a5a5f3c185017e193c5f2c6cf0c712f8e5e78658833b021c0ce4be1817e18ec5efc6190c8a05325eec11102b5191e32386c90cd92f6e0a580670c862f66366861e97af186c3374bd58cde02fc30d863e8343021c0d04bd3844a093a0d0c11903412f4617780bf0cfa2f3e3668636979b01240554bcb818a2f2606383b0978f17ac3034bc5810e06821d5c4950ab10ea61d580d707512f0e2ef83ff09c12f060aa834e977f02842374bbd8bce17ca5ddc5e50c112ee617283b6976f17ac3044bb5845600ca5d9c4bd0a1d2ec62f68608975f081c2b04bad85ba0a5a19dc5ed07220cea5d5c32f022a04f227bc3e509ed2ea62f0836106652e9e0b3811102792e96366867c97470314064853c9743032406c8212973f0024002800108ea101c0a68b9d8d3a2e6e364864697330c541994b9783a614f25cac0cf01aa00ca115c229045617725c9c0fd039e05b41084b91893203725c7c5d10bae13ca35ec6cd0d792e360b3821b822204fa10ac21b018a08525c5c0d7042d2e260818304970f129434b8b858d9a1aa25c1c2d90b5913de045848f088913c627b85d309e12e062ab86008aa315443004b7f8422084c5bec60d0c012dee20a84f088af022c1ef845696f3074c2a98b77891614f222bc457090e11122fbc5e90a0217da116c22d052d2dd62e68b738b3618025b8c05108dd2dbe25784b701b92db62f285f496d7047c0cd4b698bd217da5b3c4c5098e00ca5b2c5bf064d2d8e188838b06e12d8611682db04b9) (q (ReplayFast.packedGroup 6 0x18e432d8655017e044458a8b05153a06940c3816b02b607743458b24961f05940f84b0580be073c0b7815a86730b1c66d833914f627e453e8a6b00fa0a741128cc68673070c5828059067227345068a9b01d600dc1da81a5151e019e62c80668673016403f82c706da089419c8111051619dc3658623162203ac6458c07190600140338b0f1831301e07580590346301c60c803700d530664fe81651455301e02c8c6f00ce00d401b813d0662280a588c2c7137232a44cc4b0f853a32f2582c07f058e2b944e38a9514120db407581a5006e0a7460d44e782e206242738a7f139e2ba4584807f03860db402a82cf044a0a2c33a867b0d9e1b0c31c865b0caa2c543358a9d01d202fc0b5811101d201fc02f815b03ba193c59281a3030e1a2e29381f102ca2c8a335c05f039e05bc0ad801b02163352273c1710312139c53e8ae5139a070c02c866b15361a2c581c16b16152ade2a38c94956315a4019468b8222017c0ad868b151f0594587468b83ba2c441da80eb0d1607d42a18b0e8d1703ac60c865c8cd73334295c16f1615139e0b8818919ba139c29583390c6f05ac5414339844a01640ae8081058e070c1b6828b0cee19d436586cf0cd618e432d867f02d62ce455189d701d20ed40fa8c6b0d16301c05f854306721684302452b82d62bc2273c05f0a56016411284e7136229ac088815b1506077454780c5022201241da81bd01d6020416380850c9e068c55886cf0cea0a1c14c829b015e29dc1988143156e02fc31b86cd0cb22a3255bc4c1121a11dc545846109c12ac632d8a8d83de0594546464f818a0124042813d179a02b41988c2089cf089402c8081058e017c0e1836d051619dc33a867b0d961b3c36186230cd618e433f86550222056c0ee84e701d602fc603864f076a2aec6598481156e2acc20a8c7b1561193e06c80d703860b1c17785a705322f342d681a316be14b40c344e783ba044402481c3058e235c4dc89e901de32cc05f89e5090214b44f0818709ce068c09f8c7709c114ae04082c700be271c53d8a9501d6070c1b683b50222056c06281dd160a14ac367864f0cea0a2c329800f196114ae02a86390cb602fc29581f502ca2c0a66ec18919b7059c6664cd984e229da66bc4631701335607b80851906068c05680ab042608442cd860d0c02172c2c94ccf82de2bc2666c1cf17bb017c5ee4c2981ee021405680ab0c93084c324821082e305c46144ccb80be073c0b6815a985309ec58a4171831230a40b8861a999309bc5654c218b360ae230dc27b161505c61638081044a308430d817113f229ac14e8cc7850e19d4367867f194105c611282c702e228645518ca981ca0a740d28cbc991732a414e8a1882e308940b8829d053609bc501417182e20b1c040836d051619d4367867f0cee1b2c3328ca113fa039465e8045191532f6040836d051619ec36186331906001404a4ca1858e3282645c1a313fa044409e832506622a4401e82388c37322c112808100b20b1c0e1836d051619d433d86cf0d8618e432d86550c36320c0c3810b04f60b1c02f8aa302d203bc1da81f302b602fc0ee85271675186e07a81a30c360a6413d8ca98cea1b3c33f82c71546328607783b505dd327e14386750cf61b3c361867f0c660bbc04a83b31941326e14e829b1405322e13d8a82990702040e1836d1992060a614cae514f6308454a83b501de0db41638c2915e1312e040865f0cb61b2436786790c9e322a614c08104de2b14110829b0ce60a2a610c05f039e05b45ee4c1b98960a22324c60d16e506260c4864917a52fde56c826f16512f4e13d8b288c93192453f8ae91612293c03f81c306da043402c82cf044a0cdc6664b01959609bc5854aff858e2b9453d8a47141202040e1836d00ae0434072829d051219d433d86cf0d8618e433f8655017e060c0d181a5152a03f40b982ef076608440e98b0519661204580841d15fd1926163861917a629f452681c3066e2c2c08680590c9201641378ca915952f4e1638bf714660cdc112808100b22f4c33586cb0cee0a1c14d8c1594ee09bc5414bf7844a0204163836d051619dc365866b00b20b1c5e9827b1975052e0e18059066e052a5efc10d0ca3015c5ef461984f62bc20c4c61903122bec58e8a89161a277452f865102c62d3a328c10d0382089403f82c500b2194460a8aa88ca303dc5fb82990ca1190e08681c10c3e1b343218c7e80df03ac0374c198d96188c0374c1582be03ac02c814d0c861b3464f4c0580620932328cbdf050d191603f8cca831318640c48ae915ca271c53d8a4701020db40e1810d14c232ec32881830c8a2a546418081058e0a2c1108a6984e22b12322c1a300aa0b1c07b86530cee1b2c3228cce8ca70204042828b0512088414c8c1915891946075805506da020416386510ca61b2c36486230cf20a2c1448007053230f46148a9494c332f40e180eb00aa0db4163814b0c861b3430f805501023014361867b19360a2a2d1c52d1835062630c808500b20b3c60a8cbb066e28cc52789a9149a01fc0e180eb06da089414586770cea19ec36586cf0d86188c33286390cb619fc32a80bf08e206242838a6114ce331c51d83b518d60bbc2d18299053629a452185ad0096031c06b80ab0a7a068c6104cc781ee074c66383b319a706cc668c1750421331e07582cf05de) (ReplayFast.packedGroup 6 0x2fec613824f066a336c4d48c1b838204340a64c19871230641378a19053a08940408b1c98330e2411283b9010229a419c829d1405305e30c806f152a089404081d101ee30f40d9829906720ecc108817302ea275a54aca9513712ffe1618bff050d2a5613d8aa2948f1aa42524a098b2e1802323c6c30c8e1a2a4e3c2e301b918665048a9500de18644e38af10c46291c0af8c1581de190e3218c70981303ec23080ae980f012409e8c05805a0932601c28717e719dc6118c7097df057c08680690c3e2fd43664bd587820ea25e9c22100722eb61438c8700d12eae293850c96c300f41108acb812a312414346518ca20a1a534c0810536088419c4a0980de2b2c578838914122d845344b6b990e01aa5b0c0e5053a07840408221163b0ee419c4b0d87c60f842ee4b0980960ad423280ae960707143624b0180960ad42cb80ae95972b2c5784aff8b5e11e42534ae985c60eba565c06f03a2252c547c1750c6d19b6619811b070a0ea2329c069072f187c05fcbf5029901be05f839700de29fc5848b1d044a0b341a8c36d02a30cd4329406f80de0e5c05f815106a22c345858a0d15360ed453e81a50cda2b2c0e18335151e273401b86cb00ce29340ae8111009e0cc40da813c951f283454d83b514fa0694664866d858a186e072803d05422d820a8c0bf072e0d4453e806f141a054419a861b139a2c2c01b80e50cda2a365eb862700d519b6162833515fd186e58080e5058a00f410f82a1049e19a45f5862d0cfa025417781a307662e4a0a8cb0d0692293419a82c503860434546824f0cda2e6c0a84351872e0894162806f017e0cd41a889f9053a0a1c295c677184e1b0a1a8c225058a0d44145828706da0a74512406f872e02fc19a806f15d1139e0af868a80df186c1cb80bf066a01bc53e8b0d139a070c2738a9b0d9629345818a8f0a552bfe1278a8d843e298e1388aca8c9f068c055452b866a1b2c5268b0d076a0b14327824f000e087c29580668c9f0cd43658a4d161a0ed4075866d17ae197c31381ef18de14ae0d18aff1595139e07582c509ce14ac16280eb09ce25740e78637809206cc61444e7961a070c4ae8335069229345ed815d009206cc614864f063e17c41a9406f872e186c05f833514c618dc4ee8aa90d862f5c31384e700dd1a261458c110d1118de11282c5066a1b0c334866d1822197c145828706da0a6c4d88a6b14ee03ac1da86cb037a28cc31b8aff03462a3257fc111009619cc09e833115f717c41a54a63866a089416286c30cd2304453182868c370e5c05f83350c362ba658e8a7f16120b341b682250ca70a2c1a8c677184e093a1a4c3490baa0d4230dc6530c352b1660484088ca70e5c16280bf066a0894361866918220a2c143829b17a60db460a4397817e0cd453d8afb15ca2ba41b682cd072e282414e80e5051219dc33c8c230d1a2a241d983b5152a2bc432989c714c300dc035465394120394572829d14f62bfc1378b93158a068c1108b98872f29ec57d81c315ca0b341b68ae9017e0cd40428619138e2984523805f0ca62a541da83970d123044024811105160a2410e8221053200cc5628b6b06622bc2329ca7b14c2291c6678a7b14c2291c0e781c306da06cc07b82cd0422194c1d986790d1a0e5a037c05500dd168e0e585a2956f015455b433985860ce25ccc2cd19792dae00f8c0496c301f4601466f80b219ba309c05b0c252d260dd8bf2968f0b34641428581020a12592c0ed09492c4623b8c68960b0b1c63546cf859e3232366c1bb18fd1b2e0dd8c6c8d9301f464446c78596305a035c05500d501b602a806c80d30154034418380fe060a127c059049d026603e8098850f0204143418580fe0612205c05b0815102602d8408812b01f404a4433810610ca203c05b080d103602d840c830f01fc0c3425580b20952129c05904a5054602b8150829b015c0a6414f80ae053a218c083086110d60418434812f01f404b409b80fa026a145c081051510de04184368513020414446178d96185a35bc6cb0d6d199636586648d8b1b345ea46118d9a1842360c6cd0d8d1a8e36686a28d1f1a3c36246bb8d1e1aea359c68f0d651a5634786948d731b2436046938d921ae232fc6c90cbd185636786148cc71b3c349461d8d9e198a00ac61d0029185e30b80148c2b185400a46118c220052033c0e900aa019a544c36d03860b341cb46c380b23262345c10d00ae2fba33dc1d1186119d60448bac8ce7013c5d5444581161112059c085016502be04280ae84bb018412e429781120a5a116c0890459056e02f815a815b021405640ab810a02aa058c085016113862ef84e0866717841994639810e2daa0cdc087033506660438198833f021c0cf462382d6317a0c4c5e1173105c60308b60817f06240b88afb163a2a2458682c500fe089466d8aa901de02fc512829d034a0a1c33d86c30c66025401b803d17ee277205fcb1d19b62aa454481b9161a01fc5e989dd017e05ac59443398ce60a1a05fc11101de016402f815b03ba2d4405f8299179a068c19c84e782ca2d3a19cc0ef00de188c365865d03e2150c5a740bf844a0b1402c82870cee19d436586cf0c4618e405f8cb309022d345a4841518f62d1a0b8c18900be05c4273833914fe273c5748b09142201fc0e18055059e0db411280e1051619d433d86cf0d86))) (q (ReplayFast.packedGroup 6 0xa1c19c8bff0d8e19dc60883b3184e317436185a1066a31623c9c04901de2f5414c80ab03462ce4327c5470c8731c461281f084f703ec59b864f167107be0428177037203bc30c82c504de01bc07a81ef02ba09ec02e808100b2295c0ed811102b60cd43618bd70c7e11c406e82e3167a11e42418b37083a2cd213dc161167107be0bb861904de07bc137861902ee09ec14c804301ea02bc16286430372043403780ef0102016459c8add16762f840ef897501ea0174042847101ba0b8c59e8479166e118c63d464382ee186413781a3186a0a6413d81ef81ea07bc0b48a5684f706e4162822517be0a1a137c06f0c8609bc13d4653853e2d8213dca7f142209ec4e780e1006e188c52781c10ca6058c59146cb806e0384565426f8c8601bc30c82c504de03bc3658a7d13f2089414e82870cee308c3118a3304f626c401b815f00d11b2e4ae8793141a1b2c0af8a628d9700dc0d281b901de019c034861f0c9a188c526810d0d962d8c0c14793858a08943c980370cf51e4e31189f102be1e4c1388a0292bb257413d89cc94c3113c04b495d92ba29840b0827b13cd25764ae8a6184f6188c4d4495d844a0b1413d810d037203bc4cc829d034a0a1c603836b0d1519ee07781a5053a2b2a137c619058a190c037895d14fa27e45358225053a03941438677184609bc53089b084df09bc33d8a7703462d824aec64300de05dc506827b139a25746628a6292bb09ec4e680e512ba298e3118a4c92bb00dc034866d8c3e2fd460d461994f61864572464380de09ec3218a7f139e19b454e8a6312b9194e086865294c7057c531495d81d206e44ae8a638c46293a4b4c54703e125760868653007209c4567466d92d22a3a321c27b00de190c4ae8a7d139a03ac3118a4d038204345478a9b14c6057c1cbc39718dd0dc6185837082df0efc0b7866c952b0ad4300468b8cee2c745fd83350d1524361e086008c9f2adc1d98c768c8709ec037890d0c8626c43118a3302be1e4c66c4643921a2a54037864f01de0894311864302be300c1388a4298070b0c14d8039189d190e138879301de190c5214bd58586300a580c009080d24360378177121a2a3c5354add8a8607c4628814c952b186453d46738d8a32120f7c1b9044a0164213804300ba19cc14c829b0156068c56e8a9503dd2b7605580af010a2b74580846695bb0fe41ff8adb180a050a56dc125048600ca54acadd08ea107c56d467381de0b0c04082871822317459b8475083e2cd2327c1770c3201bc32780c7018a03d4339815d152a0d9c1d746738092188c4d4810d03720894161867318c62a52339c3b106d60e1460383150646068c09e464f80de18640bb804901de06e41128059058609ec339815d13ce193c5ea89e498f715446614bd5952a188c4d4810d11ae012411282c318f60a6405580af0346118c603860106d62f5263dc22505861942327c0850102271c2a3863f0d8a318432c828703e20a64327467380de05dc311827b135219cc631c16113cd30a617185ac8ce701bc30c81770c4609ec4d4810d11ae012404280ef0372089402c82c3152a318c4e389e50ce6068c603836b163a0a1c14c80af08c630a2339c06f0c3209ec54a88d7009219ca631c8d701de0b0c040863f18c20a1c145829b06d6270c5ea8b010c01271e238847708ea11e44f489e113d6077c03189c683df03bc16180810c7e1b1463086590d520a1c0f7829905360bac0578add088e129a619c527175b05346318184963b06e433c865f157307bc1d983a8952b0cd419f8647135105de30c8225010201bc1c4817701d62a546198a9502ee18640378ab9018e03ac11282c3175a2c7450c829d006e313e5b58286963b03ac11280810712188c58e8c4e975b03ac11282c318f62eb263fc069006e286263dc1d101d60b0c1df8c7798d231b630f8c7098d308945f58c2b1843093c145833506d60e9a55cca9502ee03ac30c8225058601bc55c815d02ea2eb650c829d006e2eb255cc1d1044a2ae46108a190c46313e4f88a2b82c628aa610c22503a22ae43c98a0304e2286255cc0eb0586020414e8037193d2a5654a8aa3152a01bc0bb8c4f0c4628ec0b18ab88ce702ac05686731841313e54a8177189e2a8a62fc39718e1313e3c982711521301e0c18c4f051519ce1988c070ce60ad41c28c2997aa180254ac17701d61864112808100de074407b8a9502ba30f40d9829904220ecc19c4c198456093260bc06b17b21b0a57fcc2300d52a560758225058630f414c8c028f3703ac57f479381d60b0c14d8bd28c6f17841b441778c3201bc0bb863701ca266413d8a188c6f0894040838918322c744cc4177952a05dc0ae806f03a21e4c3cd88d70c6d1e6e0798c288f2701bc0bb83890f261e6c60b89c28cdb0cfc3364c1784e2275a3cdc3b914d11e4e037861904e6074413d879305362b4a3c9c0f702ba08940408339076606cc108417780de305c0728c5f13fa26640bb826f143105de07282b7193628641df81770f260bb43cd4c5f982e2a540378c5f18d131ae0568cd7042d2a3e0e88a8e98d3235c0e88a8f13ad317e03781d101e6037c02181b302e602b433d821309622cda62ccae9167930a613d8427166d305e30c8225010201bc1c48c17185230ce4fe8b1d853a2c72618c1db17b930a611282c31832266414e82870cee) (q (ReplayFast.packedGroup 6 0xdac1d84527893a09dc1b781b705ae0b2c1e18526893b0dbc52680f9010a07140dc80bb036e0b5c165849d1576017c4e18177092a2af455985770c262fe21b7c9b10c8e0dba24fc4770d890dbe1b7838905ca286455183b7093d191e4d8836f05ae0b2c1e181d10a4f31a430f8c7e86df08941658bf305160dac16b83bd0a4e191c134822505962fcc14389dd010201644e3861f0c4a1b14634865f03be2a441b78a4313722b7a4eec039053e27c45f789fc938f31bc03480371405191e29383bd05ae0b2c0e88c69074e09a430f833518de191c52149b1949a0b2c4d8861f044a30ac143829905160dac312865f17d61b0c19a8277154603e402480ab03462ae24e1c05f03b603724dcc1f1021a30ca4d8cc6f04ee09b456949a98aa608620b6c16d0dbe01ba4ccc287053e29dc1348a828dbf09dc541468d806e113c345c0690ca3315c04b44718d6612a21b7ca03034a2a4217cc1dd02b509d6361833519b505b60378a11021e05b417c8b2905f205241b78274872f165c2c9436f85960894637861f17d630ac3618bf9051617bc1b7833c85f30b2c112836d17e60a2a0b6c2cb044a0be452f836d149e0a2c0d18677184631bc0348a43006e05b217cc2cb145e2f6c19b8b29021a0e5c13ac26915b105b662389f0821f2844037810f02da09d406280ff01f2040c4cc89b9034a0be40dc82d7059608940868c0706d60eb41de89d684eb09e413a82f99352188c4eb427593ae0b2c17c899904ea26e40d2865304d2270a13ac3bd03a209d40d18cd085f30ef408681c105ae0b2c11282f9137211c4603836b0d160a1c319c299060911c608681c10596089451682990ca10be60e082d703a209d40d182f903a2021446b82d708e2271c06e89e5002e31aa293c1db05ae0ef419f83a6893b06e40e08a3a85f30b2c112808100b2303431f8c2718c2308213ac1d107860b5c165822503820434603836b074e0cd4323410f94220b2c112808100b201bc08780ff01f2040c08389b113ba26e44cc8a7b13ca0db40d28c4b180e0a2c51981f1000a30443158c5d093a025a087c06f021e05b64d882751505043e50882cb044a020402c806f02da0be453d85270c6627744dc836d168e312c145810f03e219e46088bf118ba2eac0c346338596194c135827515a5149e1658225034606944dc8aa9008a0db4145867717f619940a58a3b022205a4135813d15220c9401e829f04710be616582250d1a149c4ee836d18ca0a2c4d4867705f2336a293c2cb0ca62fdc165822506da2d1c145810b0cee309c293863319951a36165822503461b7c4ee836d051619dc33c8bfb0d1a052c53189a9039e27860b382108dbf29f4165822506da0a2c33b8679184e1a342938a631725149e13a8cbb0d8505b650882cb044a020402c806f0dbe05b453d8a2713ba26644dc836d18ca0214625828b135207c433c8c1100be2fc462e818708e2149c4f481dd09d603744f082d9090627aa513c27900dd05b636f8a1105960894037816d13ba26641b68c65051626a433c81cf02ce1a340d98a63042105b636f8a11059608940b68a2506da2d1c632828b021627c433b8ccb05f3309c319416d85f206cc0b642f9942206cc17c46df80de284416582250102016451386df14f609e44ee899906da0214145867718222fec62e814b08e226a402f80dd03ba27a424285ad13d529f613a8b288dbf289c0d18a1105960894040805902da27744cc836d03860214145867718222fec62e814b08e226a402f8cb482db2844165822501020164037805d14fa28941b681c3051619dc6088bfb18ba052c23889f1039e05b406e83830dbd29f61658225186a0a64143867717f60bf45c982751652052c52b4a2f8386070452f4a278346284403782d905f2289c4cc8a891459289e53d82d905960894040805914fe29f45128a2f06da0a2c6088c5d090610745134a7f85b20b2c112805914fa29fc5144a7d83462a3a53dc1c303722aa2516c1a30d9f012405542f980de0b6406b82cb044a020402c82f9042e29ec2a986cf13ba27ac4f4836d0386121461646cf80de0b6406b82170aa62e4c5478a25145e28b44f884850d9d29ee03782d9010229ec53f8a8f13ba29f44f54a8f85ee30d253dc06f145229ec544c2b30b210be617c83c7143230d44eb4a7f810228945178a7d86da070c23c8c2c94f7279461a8a2894d7038401b806894c70ecc1e38a89066a336c65d4a4f9466187c0348005000e2d1a519c36d059a19346158a33001e0a2a526c1d107860b5c4e74a3386da070c0c14a1195e2283613b806e939f0eb41d789cd86360e124aec39d01b91e4e16b81df19591b2e09f8147022a0cca363c4c1178519ee2a384a484df0f5c203406f84de01bc58a4633866a1b0a30cc62d0cb501be137806f1615127e01b81a500cd09ee24c8c2882ef0b8c5c8406f84de2a0c30c8225058a01bc14e828718c218cc072808100b209bc0bb81b9034a19ec31f86cb013600fc4eb8b2d08462cdc24f8bfe80df09bc0378a8283df31c463e84a480df09bc50c81770c3209bc03781ef13ae09ec2d0c165167109ee0dc8c1501de0b1452b81db0b42031c13d45a183b60124077822501020b1402c8793166e168405580af03461184596803b00ce01a41d9861f0d8a31a41718b3d0906106c59a45a1844a020416280590532) (ReplayFast.packedGroup 6 0xcf63a9833d168e1bec3a3870506220dcc0be876f0116021c26485230a4a2ec23a9c6fb067a0e4c3a347518df21cce2f485f48e3f022c38781510e211c0612382bc8def0c440be8c3e867b032c06683b116522d1c66d80270196056c0b586fb079e0cf409986fd0e021dac37b470186222c2c194871e8dfb2e9438d433d8196009c5c8870119b6056c0b58b470df60cf437c87390e6605f425e81a70a1e07ac292855d0e790cf60a483110bd21d4437e838b06791d465858751097a2d343ab84d88e03336c01380cb02b605ac5a3873b0e022c2c3a94b23819e0334045808916452e4e294850e9723022c0438cc096c300dc0348c570d912d7e0ff81b48ed70c4419447618ec213ec3b54b5d8bc218025a8c73909f61cf23abc75109f61d5a5a6c55d0e9314941c98bba8df71d2437d8b4799b62cf6042808703692cd627d8b688e931d24594c0cf019a022c04485fd164716b42c84749819603341d88748962b126c2dc47498e922c5458eccdb079d1d263a78b1d0e3a1cc418480270196056c0a485e906ce1d2419e4b1d804e032c1b2815a8e931d241c88730962b1d2439880cb019a0e9c66d8b0b810a2c2c1c88a15034a2a7a585c08707222a02572c04d015d2b7e11782310bb9184602c821f0c212b66041847d0d892b3e10f8238957b012455e4acb82c6053a55ec0f9055602ba55dc1d706f6066255cc10303a20372559c10303a60372154c2d505522ac61138296953b017c54e4aa985d60eda2dac2eb0b6914b629684069547141435d8628953b018c2784a9b85363152548c0370896025a547c50b08612a2614e8a889517013c0a14a89812a312462a4a7f98ae025253ec08905ba037253dc5970b1d29de1bc83a894cf0b5c1d74a65823a2f12531c6150c41297e110829f18a9295e161822105360a1a527c5af05e529360eb837b05ba0e9a521c39906360dfa51dc2d7076128b651683d2945f12645c14a11841a2842516c7930ac128ae2b285709453091c1994147822606620a0c14700360502513c2dd075d289626184e0942703ec25c4a118ac215741e98793079d283611b82a6940703ec05749fd86120c9a4fcc315070927c62f8834c93d713ec2f949e98c1a15624f2c5f102aa0d324f0c2910709277610383ce93af10f428d49c7860e0ca2288c5290a21270e16e83ac937313642de85f29363064c36fc4c90a391a2610281f901b919e6148858e8cd70a441bf437586160dd2229c08300fa114a329c2fd0799114e25184528a2712f42894647810a03dc06e4645809a02b231cc62d0d3118ce07680e101d6284a30cc4090b4f328c03545a383a6041465545a197ea18aa296cca300d1145e02180ac893b14e4264851a877b075408c819886df145c31c4351812a18640f84275823a0c540cc416f876a06f40334151899214c428d411f822607340d68198821f039c01f844f013102de0cc819d023e146a037c06f016e043a0a5c61f00d502de05b806f1422052c1de80e901da0384323815102de057413a8a188517073c1e1821884eb0f2461e81b300920acc15882150d96177c5c0416f84ea05bc4fc4275859608940b78a2b13e2188c66d8351144905be1658225187a06cc14c82b3050e0dbc335415194522cdc0a88a6502c62d720a8ca8b059605bc0a88b4c84d302a40da4187807201aa0a5c14b00de02dc0c383bc84ab15ac558418784ee1684551414b80de1b7c0378a1104ea052c16b89c2829701bc05b8a11077a09d41348277029606dc0e781d316520b2c112808106da32ec59d85a314ad052e081822502ba084410c81a30366154c24e8a5719b60cd4594814b14320b643198b9882970b2c112805906da070c0a5828b0cee19e46138bf104aa061c29685a716bd12760868163138d09d6165822507861a22134c06f016e2844526810302ba275c1348275036e073c0e9849d165109d60ae821103462ca411280590386052c5a3810d166e191452b847709d62cea134c2cb044a01640408275036e073c0e9849d169a2d4423b863f18c20a1c14c8c3d144a09a414f8ad8893b0b2c112805906da052c1458677184e26c44dc427582060b2c10881a303661274165822506da2d1c145810d0cee309c13a89f10ca609a452149d785960894344c3c70d122ca21e4c3c7187a06cc02482b305621b2c2ef83c88b4704342d149c7968e2d3a4e1c1d1139d1276134849c9373299423b8a6693630cdc361464596522cdc59a84750295168e2d186448d130db43448a62893b28943298ad882970204166836d185902de03780b7021f09dc58540b780de1b7c08783bd01c201bc05b8277143102de08783bd01d202dc06f8a1100de052c32382d70786074461e849d18d20ac4569861f007201b20a5c10f077a03b40748a11016e01bc3238225187a06cc14c82b3050e19dc5fd8c270d860cd466d814b0cd6266665d8b288cd70f1c0ba82150c6e2e020a5cb4d02962992323c27715450f261e4860082a308941b681510cd514ae26084e08a4f06cc4f0449d83a2334a1dec06f04f209dc4eb436f866a14aa087c10f141a2c2a0b6c3130665043e508806f021e05b41b783bd13f200dc165822500d2187c6158998877b0dbc54180f9077a09a453b82d7059618cc5e9436f86de06e40db82d70596089424e852713fa00dc034861f17d630ac361828b066a)))) (q (q (ReplayFast.packedGroup 6 0x2ade0768ab68673020419c4a318bd628c238ec0ed0e39060e03e8182949f03cc5274b0f81d22c3a0bbc08502ed2b062cc8ac08517040c1454a4b807a292a537c05914dd17de2ef85f6959f00e45674a6181ce298255cc2d715711a36073868c850b0b341424b1181e22c42582c0ef160910c62398430935b07644d64be583b22a125f0c1df15d11b2607086c886df07641b7422d85b608b25efc04b0499184e2bb861297b7064c28f4bd5832614742ed838497a701fc0408374975712645ccc2df01b92e4618d834a96bf10545bd8b518502336a006c00d080d2d362ed834e968f0c541c0440b87ae102a59ac0fb0161186614d8ca08c2718643094b2983be14f2583c04f02892bfe45283f3112505de02e80f502ed2b8610f82cf049d145e07a851695a701140888169027d051e0ec8146959b17942f9443187b211242184ac9870a0ec2293c1cf01ee149a4d6c49113592b1e2cb8569087616321f4c01f07be0fa4189870e95830a4415c4aa1809a02aa54cc44f007e039c23a83d704de1a6460586630d5a0fd427e84a49513302c2034a878bce17d2388c5770e212a1628c819a950712f426b46658542087c162861b15060ecc3178665184e2b3c1278325066a0da2541c2a1012929ce17583ba94e3154c54e49f7838e27da0f1c1e305dd29be04082250c29292e150809894931904347852e9483087c1274a318b3e15e2511c59f07222f1a27cc5db0baa13e2507c5251539282e11b832c940b0b2c5fc471b83261c6a391c5f10e4516fe2df83288eeb2db43ba49ff8bae174427a49f7859e323a4fac7290be227ce217874293df00dc5e749d98bca18124e4c43d0b1926b628c853c8cdf087c33749a387b610c23bcc7150e5208dc3bd476b846e15d230cc013000e18623b1c61f0d2e101a31cc639012d1d8663c82f08e770354068806300be1cec29e475180c2017c02e89c91492057c54c474980c6017c3a3c4c109e91cf62f5859f0c091cee26484f48e7327640b089a28e6b0e443ac473187222ec2391c31b06a51c7e0af8aa08e3b189434e8407001201a2337c2c50cdd184e30982508e370c6c1c0471185a20942387c4e102851c3620480bd04a11c2e2528aff0d591c2622e865587be11120c1c2c901ca3032007c36d053a19540c18005001e1c2232ac65517e231843188285000e0252384c2c3151118fe02b81c90c7d0fa626583e90bb91c1628c84f68df316142ee46d18ab22a745b745f78982148e2f885dc897717c4279445583a229f2216c1b5009202ba188c43d08d90ade2b2856e8507024c22a42818be213ba0c0c01b196d05fe1c883b881230b942d9408f8052021404482fd048e0ada014c0290e9e1ccc398402980521d4c2fb8523078e1c6438286d9010a021c3af8093011e1be43b7408f8efe1d7c06680cb010a00ac00c87570ed2100c1d883f30726288a014c523078e0c4425d875f0eae1dbc38c86d10116021403d8019011200a4043877f0e121c1409c872d049a08dc53989ff15a62b1c0bf81810122023c140828308591c263af8085010e024c37cc17d13ed12ee04580850b2e0ffc23642a3846e0a8a188c5230bee0c443b486f90976022c04485970b26158c2e385ef0f0512ee0458087097612f4290876e8df3033c06084b9078e148c3bc87890ebe1da4015801909461dfc20183f3165d1b562b285c68bef1d1c291c08b0daa148c2fb87330df21cf438481510e751c260be86d90e111bfe10683d28dbb01e40bc46d9811602142cb89ee8da70fcc2b745f78bee1bf43a987630dd213fc5b4873c8bef1d4c09c8ba50e45148e04280870a461b7437f85f716be148c3a845f78db217dc36946d9827217dc5d286d88dff1b7437f853f0dfa2cd456046ff8dba2cd437f46fd810a021c5af46dd8a7e021404386f90dfa2d4439c870b16be1b72385c085010e1c2c0f081b48e17152c292808b010e147c537873a8dfb04e437e45238daa26e429187390eae1cec0be84c117861c2639a80930351148e29f870916d2148c37b87608a47022c04384c90e92148a384c7570a7e0cf406780cd0196022c044853d171e1c1e2d685948deb167430346d58e121b5438687070dea17a438689eb188205f438f47078bd21d4c4f587108dab1c241e3833d0e0e1d5c387808b010a021c36a871b0dea05f44fb8a83146213042708a8702c626b45e184230e16112c542471b8ea617dc38847078e0e04bc37a47078eae1bdc38743c794e20f1c38e871b0e120d843b5870693df12c4235471b85fa021404482b7046a0d842fa85e9185e1c6a1e3c3c70e3b1c743984753810a021c564471d86c21c74217c30906510f1e19e83610ea61bf41b08b3d078e0efc2178085011227cc4fa826714160a844f783371409282e525833715c127d60428089160e0a8450549f386c22cf41e383bf085e02244f98267148127ce14c801900520932217c299010a0064014842f06da283c1268acc885f0a6400c802913ea09344f9442d885a10bc5f24a0f853e0a6c50749f5810a021c14f829b13e92b36500829d15992b2610381b4937313ec4dc4ac18dca1ce42fb876294832b24520833715812c2e25e84d88eaf022c043875694e31d3c3a3831106c20ca43964a6f897a13f426c49f3810a022404389f314de0a745384757898614823a9c02700321bee1b383610279) (q (ReplayFast.packedGroup 6 0x31e41774dbd858e2f8a6ddc65f03e936e62928bba88130f6c23d84089b6f07640cc4bd181020b0c14d8bd0964f2bbc19b8b2696ef1a5431a4aad83ba2dda4b4c0f112d12aae5558aac915f01140a1489f915e227c27d88b89b6b10f42904db382aa05e23b0c0eb0ec201aa6d8c053049936be09180329b57124422247998bb6175427947979b561e6427d87969b5b200440484fd0f3936ae28084ff0ff50dc613f83709b530bf45604da78886146a6d2cb6d0fd1133626684f49b470d740ff83ca86ab0d540b64da181e611dc5e84d9f80a6353a509c459142536761c085cf1411366e2d1848909dd36660e68198994b03cc6524d978362066a640c05519011a1e07982f1094e1acc3434d95890209ba6c9c47504dd364623d83db080d1a2e226868a84630a5c118858c9b1f150c0df8b0e9b1b04645f24d8b878a18026c4caf5066e2caa6c3c0eb00d5361614c80949b070e3439747118906087c38849f5984a01a2392c9f50be21c94543842f0e7d1c96543872498d70d9c0bc49d580c2017c2ec85d1069d18464e2857713a9052e01c86110295298e531806a949f19e41488cd08cf3166433c471d88ea1c72525c2c9149d05de0ef817687d3039452543118b2e0c421f3c3e707d119960708664958b03ec6354a118c1a2842388c577158a1c426c0c03b00d114b60af871d17361b3400880050a59336666c83ba9873041461c4d7f85b22aca6bec085011611b26bdc157069d310669e8c409af30d042ee4021810e022406580cd139e00826bbc121006535d607a80ae9ae70cf40bc400f81ca003a3d0c38d0f4135c60ef83ac9adf054c0bc4d6d80a2050a6b5c31f17892d56019818f16a935a626583ea9acf0c6c5e04cf38be233ca6b2c5310dbd358e14d83b69ac3021c044838493f7286c2a289fa9abf2f140da4d4f8116353a6aec53d135a356e0ef83809ab30e341b94d579a7a148a6aac12d043106460c8895c8a4713242914d539986147a16ac2d505b2163a589c2d5052d2b465898a1505422b42530c03f14c135460ea811902b5353e1ef80328017053400586c49a9b0f9c2224d318c122ec4698473b8e762a726a5c5d113fe04b427781dd024a056a6a4c159069d351e1c683b89a8b0c4c57d4d3b8626148a0c6c18d0a3934be6978d3a9a8721d41c68864988317c46204d41824a00ca69fc317063200ca69ec31d1a7934ae03080d31a5530260268c089a7b0c7c019464f82ca193a69dc861072620da5e0c5f1178134e60aa83489a6f0a0469ac5f10bb60d2a699c4fb104934c62f58854962f2cac58b83b51549216642c8393105d34be1c8838d1059045608a8c409a5b0e345e34d2b80be03441d6834892bb134428e439b87362572694c59916f90c0604f83010575009600b802500ba018c20184289a2b009c68a4d2789ea0be42774d2587da14aa691c1930a4134860fc81ad144d347e66d84f49a3b031c06283ae9a37203411b88209a3308042b04d1788921c2a2afcd050665118e231855e9a2b00640a14d138a6226c2688c80f046e208a5d7c60d175d343e130834e8ae708d42b94d0d8d4a1aaa685c391155112b625a84ad01b9342621788529a0f064c4d8853b144d3416121824b0065340e11a8ba899df17c46774d01989a129267fc6a30c5533f62f985bb0ae133ee2928608980b013c6024cf98b7a143a2dfc5bf0c110c9e19385c30ae131de2558c7699ef0fcc541449589e613d424a853c99eb01240a14cf3899617725c9c17b1725289e1c28a27070133c62fe83d299df0d7c5e04ced86ba27925c8c399172133ae2f485e710852dee66d8b7a8043021c0108b5496af33a41bf4b5587020e0c0448ce8967b021c0448382955f0304065821916792aae5558b550a8e2aba555c5430a822aaa556caad16a615145ab4ce986420c8c0194ce786fe161c2ee4b3196762cc42268a1e972317c45c84ce58b3e16c2671c59f0b65338625185b899bf167c66ec2eb0b653366150832c99af14a439e4cd58a521822669c42f1099326e18d8c9b02260e12200c0a5080211ba668c5d906fd333e18d85f6999b0c6c1d1837e99970e441db4cc9875e0dfa1c3c31b070d331e0f0855a89af0fcc26b484989f62122662c0f70155326e18d83851936066a65ec3f317e532ee5b687e497730e245dc4cb781ae084265ac20d0ab932ce11b89fc996305ec28e4cad86360e641c042a781260a9a655c04b015932a617282b8994708d41934c9f811a0afa5f9cbf309b531462e68c5099370c6c1d2837e993317942f588b8992b0dfc0eb819a835301fc03e81a896a32d4427847c783d6079c3e34c8f824e00ca3d9c7b30fb9323606c83ae99170d6c1a44c89822604f2643c2dd190b075c1d64c83805e007c0a14c7f8bca31ee27f85f298ef12cc06e4c6983c20ee2632c4cb0065318e2f683910c0d31661a68c5583aa04640cd4c3f8bb630fa628c5c909dd313e0f581aa989712f426d4c41899a177261fc5d509dd19ce0798672972712f45c94c33871a21aa616c2fd057d2f1e2cf8bc69843073406e4c15846a0cb2603c41b09e11ece0f487b29807044c0a24bff83d622025fcc1cd042d263e4c785410a8e24925fbc4d917e71714194498f924615144c74bef89f613f43cf470b81da1c2a007c2c7001d0d46071835095b7092c56d4add837e2b72327c0ed0c9d) (ReplayFast.packedGroup 6 0xb626e6c0371b99284e2438a12804300ac0104e5183663942729c1ad1ca5075626083ee834307540d04de981f637a21f3c5f107cd35762488d5c9a632eec6984ab782ca2ada010c019004134ee2f08d3a973316342c9849717312ed60278bb493f3038c4fc4e058ac217f42334b4d853a372a56ec1d714f92a9e0b08adc8ba7174c5a64a2d8c1a28b44ee4a5b87f613824f7c4c10aba1382334c2e102e20dfa30acaa714b6057c4ed423980fa015407089ee8027087c02c82a1007a01f433480130c3a185470282388a772bec0ad418d8a760632188c43d1bae134409f805100920c4273ec5930b1a39ee16f85ac96f718345ae455d8ab22dec2ae4e798206086273bc4f50222349a73acc0b04dd08ce14a82329ce72a4c522815f138939c613e82e185c20972737c5650da527961cc831b13c927661048e668ffb1ff427d89d9101939b626a85c69cd70fb415b49d98b3e27642d84e698992275a4ecc5410e791ff640087fd0b3e33942a089d896ef00fc1fa8b77012d1bd62b185bb0dea163a21ac473089610d2733c30307a514b623a852c9ccb06ec0f8401d803a00b409f4cb7818e32da731c3311515398607b80b0874f076c17083a69cbf121c2224c259b1e30947134a8f88fa2a3a72eca3708ea1d8a72dc0490369169e2d38d909cb3030406582169caf0fcc26d4c65822e3192131c263191534e61af825b073e34e272ac1130335394e08981cd0335394607b8e4f809202b2726c893144620ea4e4c5971391392e2cc829105793926027835486b30c4c1ac89e49c8f091c61c4e458b360afa721c20b0ab535ae017801f02791f26407880909461fe23dec7c90f791eee2fe83cc8f730c6c6b547b78f6e1ee427d87ba93bb18344ee4e4198aa27c230dc2c90c3538fe0e58da0936b187c6e647398e7226d25d6c10d17590f062cc82910b250d061a083c1075d38f621e83969c7717f4233846d01f602aa39dc7250e75365e23b81cb0d891ebe0898d968f431e841c883930f5d0b6616c8304893f03c424f4e398b5a124c2c94e37810a02945aa4ae588ba2b9271ac03b146d18ee02a863a951b00e45464e338b320afa718c1bf15b138be19b824e9c5b302c6c84c5b837e316a169c47905a63032715c4a5088e13dc714c5070a5d389e074816500d1389619b8ae09c4703b46404e2188e610ce1ec843284c7098c1e546738b5e19ca62dc47718b5002e35686a917f6002a699c1bd058e1b12619c081059a30325ecc24f17b231c251bc0ed00d5225e241840c85630ac4604478b8f161e3427d879090bb0ccc027813e906b13fc2808896906730cc43e4829905220cc1c9885c90530e441c68828905720d41c8838d105526d655289b502c628da42dcd2f10b60e3441383911a65216e42c84fb106320c41c9885a9c3f24e4499844f11c9307e0748c1e9b5b23341da88d08f2f1e5c6d64e1d9a7a27c20acc1590975386e57f88b89c3311d42a384a896c303845b04e17809205126f5c04d0bbe37aa70ac6a50865384e02881449bd70f7c6f54e1181da12a463e8068989b31342534e0f870a075c1bf47a18f421e8a564c5d90b0e2b22706c2351581209e1c68391104d382e29e89cb01b9354e08e8198939b07b46a34701810a022438043c7819a032c1d883c69397033c065808b010e354a4dfc085011217f415e408f937a023a4cbc1eb0775265604480871399264e4ca89bf13260a6c4cb49bf853a0a7c4df43c7878e272a704c2fd00511c1e06780cd0116022438349f9834a07c2320c6a10c81272e0428089167a00a417e86530bfa0aea1e3c089010e0d6c1c183c6937b022404389f8932b26544de82a1139536de2908db70a350aae15582d7070a075c06e4e0785222b0415e80f90159381618783289c0717ec2b04e01892630a23e6c7cd09461eea6fecdfd103137fe29289d69bfb0fcc40b4639834618e26fdc0ed01d625aa6fcc2b7104137de5b68818913308dc5154205913232bc1028df09beb081c2ae4df38522290a6f8c5fb0da203726f7c21f04a30b141284ded84e2233a348c6970d212e1e5c38d909bd711742014de988c2191231cc0e71b22112c31c4de784ba09f26c0c0ed1b01379631285058d262db42824de3883613ba6f0c44b0e15377e29b855c9b730e246dc4ddd85c6163a657c5c90b9a074c65746d18a6a1b4244ccddd0bf615742b0853716dd1ef644c85010f791f2627d84ff0f911f2e27d84ff0f951f8e27d87e29bbb17242e6805f00c613d26edc1cd0d35339e1be836f19cd37660898be499530e2c5b183b704fe32a26ebc521028e146a6eac0fd0425310662080329aff12646bf4bdb887a2f6a6adc1d91ab5374e2648d4c947b07040dc81c51479267e0e081b9133d37462a281f29aeb015407582c30c79280e26085678be2055427a4043808635d2025c04b14050fbe02884e080270a8400980090cd218b430e83e9047a159c1f7856e9b9f0124501495d8226257261cc35702d9217e04482df187120d642f83931069184e24186129b9b03840354641837a03c43204a518a5233e430249d18efe1c6411b872c8d07197c34147398e7205940af8a58934326840b2815f14a126864d0816113a1372e01b80949b9304340c24dc795be0a5a6e2c4910a3219526e1c1d706f602da6e0c4910ca9019e0dd815f00cd36fe283819a98f3))) (q (ReplayFast.packedGroup 6 0x265a05bc0b70a3d0dce65883728b0316043004729852233441e047218b160e12388c71106f636d238ac49919851c462cb843d04f6164237dc9d717b6175c21e8e3d1b86147a375c01714da369c01946e384aa177236bc323062a04f22e9c75704ab005c12a455f8246152600b855e850b0b941b383ca833b09fc15240d58b321802061c1cd035a0842031c3fd09c1017e72881b3027a050408b8bc280bb0dec0ce4025807a0a7c110809518920a12011c017026a350200bc05d04da005c01280d50046030c0a140258e9204e402e826d01aa00942a4806300be008c00b8ba9027e17543a34549802e008c06a813c875b0f5c1fa436387ae1c4206ac02506ce174c02e826d0dae030e012806300be3a0c5d4406186c6183410683ce80bb0eb402e80610e76009430682071bea36e41e8406180ba0eb4390802501aa030c030835b04e21e143c087430dd61de436d84b91bea149439e43ad80ba008c00b813d00ba1bec1d6873a80bb1c84012836100ba183453883d280bb1c8406a80c300ba1b1c25c405d8e421c543ba849b00ba283c2a4405d8eea009402f805d0a0213ec54e86e30a4a31ac0f0854c8e4b165c5bd472389463392390cb6d00c60174214877b1cd61e02030c06100ba09f411a877b14561e0238ac77b0f0200941b0806100ba09f411a8a2a8df7009401180170df51bce3068c0e8daf009475581ff1d090eb6012805f00ba08340bc40d397d6187c6c340d188ea101a056c507088900960128781004a1d64030805f153a14945dd83890e6a0e3439f87230e95009654386d7004a1bcc13b8785015a1c8438a40ad8eb22a1c3c2802504e209dc36b86f301aa034c068805f00ba02b44d083b50b322b0415c87250b5a0eb42cf8b588e4b034402f805d02ca05844e189a4815b2a1c012827104ee1c940568729036638ca394c6d70de6035406980630e521d4455a85770b5a2afa394c6d70de60354069806300c2017c3948a35147215dc2d68a3e8e530354069806300c201740b189b7136615dc2d689ba815b030c00b80ad1c651c9636b8023002e1b6c363813e8e431d6402f805d05d62684539438b8716358c5b146d7804a0d7c36b46eb93fa1ca236dc0a91c891b5e36b875900c6017c27885250e611b5e507873f0e7a1d022e9c1330e91009601285d30de62a1c37545d38db61cbc36b80d10186018c030805f1d56085c09687210e4a13d42e9842f0e6d1cbe06880c300be01740bc812f042d1b6e39786db00c6017c3a385e30be91cbe36b876502661ca43ad89f28daf00943ac805f00ba1b5c379872f18d205e2397c06100be0e241a483910e851b5e012875900c2017c4dc86d70eea134c36dc75b0e5e017402f817900c61b6c27887590a4a0e242988e53168e1cc46c146db83c20ee43ac46d79352009436d8b6903c23aac02f806113aa174c69d86d68db71b6c5b4c4fb00c6017c27885250a951b6e27d802503c23aac5b486da9a5706fc0f849b9953a14945dd838907220d2436d472f80be017439749a9864a018c030805f13521c9427a85d313e526a602f832509a601744dc877513521cbe6b38178804b009402f805d1d521ce406980d100c2017c3978335075e34ac52ccd8914b134ae06980d10e5e0cd41d7805d0eb20184756816313a60cdc4e2472f81a2030c0ae821100be06b40f0875900c634ac6a3872f144e3a0e2ed8e829a5727546678d2a9d5305744d4c023002e050a012c05f00ba1ce406880c302ba086475485e1153a26a42aa86010b2e0092756c05f0722294a754c15d01a2030c754813904213aae02f805d02f13aa602f805d0e71359e1008e8494bb2c9c52e475b80c2359c69547598eb62a74292873d0eb13a9e14a83849d4b0a444f083830bb20c6c0ef8ae90cf1371e2ee837d1b8d3a8e33a858e93b30d9c4ec4ea18b1a164c16f8dc69d3f112c3644c21810e308274ec5fb07a5353645485291165145628a84911a991ee63dc8e3186fe2f12679c5451c612d6e06589bd07592c865ad85af164131066798c4094db13442678032947b05240dd8a3d039229b274dc36307953a660dd8968895311e42d784a89357040c1e1830484170f0424986788213082c08442cb844a0b2c143499d933e26ac0dd899c98bf058c62f4cbf852232fa5d5c08917552c0e03f8b0297cf01fc5f34e3188e603c47188a469aa7075c1bc8d52979f03ac02a82c909062f3a74bc80f178e203274ac569088616522c1c5d70b061482339c4790ce53a4e1d48ce9144d35e669e8d789d2318341e64b9d973a306a3ffc081058630323fdc7fb0ffa1ffa64bc9a3192e3642550c46b1542119a039c07304f93a3e2f58cd49d1b05541af89f098030fa460086669d17105c2954e899a7a00cc2b585f69d0f124c22241598a6e0562742c0170046051270ece1d0cb92fb627b8d4d09e911f60668d3d17d9092603f850b08fa2922120c241049200ca341c0ef05de1a0c0fa4e1d97f6306a5f6c5f117da38725ffc8b709fa229a166c2cf059a2b8a3a4c7250e911fbe45b8bff0fdd3a0e2ea84f493f306e44fc4e8180763092717c2cf1c5d319e0dd8c669c3303c470c4c1f8376307a6bac0811ae926a60e989a8994b11e4652400f8386003a4d1c47b134539fe2248e20996b183465a4df58c1a37d2721c4b71c850e9e2cd8b5c868b0d141d342d9820e) (q (ReplayFast.packedGroup 6 0x23c1aa832f0486091c1258a1105c2158c09f8113070a2d1c13f8389022608d45588e9713ce2b745e388b58fa2229427e88b495bb2ffc3e949e795ba1fb46da89e695bb25746da88ac956317e454387bc893b110424e49e7978e22aa456c8bd115a3a3c45b47ed978e1fb24aec895117622f473788a68fdb224c15387ec913f0fcc453456386aa023c1218d0285c30d541258243011e33ac1b08d03048e0cbc10d89e706220d54139824b0486023c675836115ba340c09f8247065e086c2fe818105c227fc2148b8b156232c2170c355048e090c0478ceb06c22b74681824b027e0cbc10d89e712ba149417085e1080a13a43e58563179a0f146688b6d1842227c51888ba99a30d846108a590bf2214a5e6c36107960e246824b8f8f7e1f4a4f3cadd13ce04fc2fe8bcd0a7a13c45c784170836343c6688c291d45343e01784451cf92f3606b8bcd156216b46878d33082e27fc6584d3388de32c420d89fe9a1f00bc22285909a0b308464ccc990c11340e6078b6699d709b41aa4b0b831633aa455c8ab16162292675c39d168d0d561b0833306aa023c67580710ef533ae1b0833306aa023c18b8ceb04fa340c1704ceb86c20d54199808f19d6340e09a877a99d70d8419982fb06aa023c6758ba119b61d443cc4ceb85fa0d8417d818906660c5c14b85d90baa176c1aa8ceb079e30c41d881df09e533ae2fe8cb09793175420d8bc899d31fac454886b0dee214a673c43b072d33461e587bb187a11ba663c21b1a1d27b61a5825f0795054e0a981fb18d5279e5d0884907950b861708cc704b9278e01d8e5c9337266c4f689e713c6112c64b4cc98caa39f21d8c35503120ec2623ce53168d30ee55885930bfa30ec3dd4029937a00a2621cc471885331e63483ca9987022c21d854882c72bd40b18a44985b16646164a1b9c4632040708a1a8c6718cc6384cb19c72163a653c2df052d324660e8b831c7215a45ca4c1d8b1e1644045825497c70ccc18b8c1c81c7038c5f14c8f9586281c14f8ae298ef39245ab8cac98d3031c06b8212964f03a40fa49a7964e269a60ece7107992b761e98add0799083e306820e969b087c00982509093036c60e483d820a12e210dc333009e086a417c6891cb51f5e73685f282fb20bc3eb8825107a05f46ac4841909221022e0c525198d15be2b784db8b82136a15ec089010a0af2552c0ed00d121e606080cd06091f1e2ea8bc88ef717545e484110ef51ece552878f8f1e1f1c3d98878936f036c4db468b81c21a2a2afc3150abd12a607984a8913703845a6467b81e219ea3f3c0f10fcd14b6074852c82b3056444d4b9989be2e6202ec1d700b926ae16b89aa98cb0dec6734a6380aa298a1f3c02f07cd199601b866495930b8c564485d86262172005c057001519ce16486728557021415549b7819e26da345c03f0d152cf62eb8d4a8b4f00ec2d3426386b6098a4dcc0ef1a65127e0df849e8c27166470342d185a2184a33dc4750cf51f9e0df8dd08fbb2cf44dc478f8fba1e3c0f687e698b3383c6644c53961a31260288402988b310427049cd90b20e4441389cd10492d6e0668b5a9843158c2ec8d030ae115261b2877b1841131e1b085db098e13142a44c4187f62d9a403c4fb100d30864d9802d0a911e9e0ef8a3a8abf0d942af47a58f4e13ec28087a48fc31f8427d8da4966f0bf459b4a53822205e24e9ca5302c6274a607c3fb0a552ff616287609787062c14980dc909717a42f3884e907f05c415c4197832e20fc28f85db1ab520fe0cb85208b7b054c6ad84f089af17cc2de85e90bce33ac41c84d7109d1e9e3d384ff107d210e42584fb10851d0e3a18bc29793176c18c8d2697870ccc09a877a976b077c0ed84f096f72dec15c4bab862e2d9a44dc53713dd1f2e08a813e8f7f1f2c44d85010f7d2e6608b8d6c9717031c06d84b882b313040ac4b7b99560aea5afc4c116be14aa0c6c4c903190e961d183a501b92d9e09d8b6695731cfc55c80dc833f044c0cf4b6f86360e6462c8cac96d31de46bd813c96cf04a40194b638eca0d525acc2eb18a5083e1078e6696af044c09f428389460a0a5aac36714592cde1b386fe965f079c0bf4b2d862a341a56ec1d11792084a56dc5250b7d2afe3068c448dff183437f4a2d840e1d4c5168df48ca70d9c3294a19818e2e2a50bcabf1432112c2248a1694332cb42278a18957f286c59b844d165d26ee18189ba9573083c2b040b181f202c200bc01717552ad600b8c2094db005c5364ab3802e310254ec0171d1129f600b8bb48483005c1204a71802e35e223ec01708f928fe00b8e929473005c5cc4a35802e2b72516c0171459284600b8c64941f005c71b49f3802e2ff24ebc0171b3d0aae00b82aa93ab005c6f849c3802e382a102c017040926ee00b8ca690bf005c42f49b9802e2d5a4dbc0171b3526ce00b8dae9353005c6bf49a1802e2d524cbc0171aed1e4e00b8d4e8f0b005c6ab439b802e0e6a3c0c017191d1dee00b8d3e895b005c2564779802e34f23bac01718ed1d9600b8d048eb7005c6744455802e11523acc01719211d4600b8ab28e97005c53e4749802e2ae23a3c0171421191e00b86468d13005c34445a3802e168a3a1c01715b51d0600b879281bb005c06e473f802e2dba019c01700651cee00b8b668e6f0c541b28a288e6b095433c472f85d6) (ReplayFast.packedGroup 6 0xa400e87a116da1f4c5e387d0803b0eac00e824b00520ea410d832f04e60d364e98b2a865f34bc543882a803b00a400e87a107560ccc365807106aa1e642928d30803b0eac00e43118962165c237401d8d9601c400e802906aa1ce465b8b891bcd086e10d833d0ef50656188824b048e08d41d5802904e60cbc18a8361040e04fc0ca811707020e141c4827f07620d345c78bc708c50d3610a834d19fa1eca1d8c2150e710d364f38e96865f08d4197834d076228ac231c7bd0fa10ec62b885f90aca1f421a6c7a107610cbe10a832f04361ce2188c3ab0d960ccc00e831100e200a41a684350bca118c2f9434d8d9601240c483a906660c6410a873905f22f2471982e5069a2cac5558463076e21ea231c7330f490d36697834d09fe27321d8c3a9042a0ec21a6c5f91a5d0c460388049031200a41d485d50bb608541a68bdd0e721e845958797092a0c443c587b70126285221ac7d10f5a1ed451187d2878f0d3429e8ba301b6023a1d5c3ab0486092c21a89bd078d10d639d8c44878f0eac12184c10a56311420b833d13fe1c1a1d8c78f153d0eae01483330252176c2ea831707620eac2708c450182032c4df82110ac2105469343b186660c5c2ed802909c2311406080cd084a023a1d5c189066604ec2ea85db0ef6032c19e875709290d8618a8b57144d0d663d58bc70f510d5600e802904362f74197834d818a035c047434984e61ce2170cb1714b21e8a154c0d7018a0c12153c19b144d081e6a88c31070106362ba8828811f0c146f340618f8e0cca014c02906c2023c37f806105f601e4106817903b609b41d8408f805204c42f0808f137a0c542af80310ad22acc04789bd0052157c01881311422063422182e1040e0dec2904207805e00c429c418d811e00a418a89bd0abe10442de85e10ad204c41b08031142217740c68189046a00bc09687370266066c1c2838104fe0b741548389040e0e242f18349178e1f8415387fd10090a9e153888b13d6220a1a4c349069a0a9c40387fa869b1f8c6d24349911a13ec442418d86c2023c0c489bd0052157c2b4812d0e6e04c403c815d0822063428384431ad20fe4059826d0842266c319861f0d46287459f843516710b8618a836103120dfc1c0829304da3a6c104849d156906360478029062a26f42af84110b7a00bc1b08189025a1cdc098819b070a0e0416e818d05530fe46618468831b023c18a8029025a26f42af802f082216f40cd838107120e1413f8361031208d439b818d040f3a5c3f688ac831b00a409984d6811f00a41b0808f024630e41218313025a391c09880790bc217c46d983591a7205540fd8d990cea1da42eb84c70b061252047c207048e00a4098808f0a9200bc0188361082228440c685fd04da1eec1e98675109214e45cb8b50831b091c0148131011e15242b4803100f20d84154818d19860f7c1708428855300bc01882fb05523242103c02900f20d8410382fd0b3220fc13e4207975200a4098808f0a9201e41b08207069a17542ed841109de13d43d38b1c840f2ea42ea85db005204c42a4856900f217842fe8ea119860f941ef8443087e081a170cb8b04bf0a5c65842078baa176c5f684ef155a10a2014c361005228b4014872505c2081c1978361041e18341a4885d0436009c0c0825f07420e7c06e873f075614021a4c029040e0d8430682431a0609b41e683d307120d243c48bc70f050d265dd852516be156212fc3cd04be0d22170c20706c200a4170826d0de50b8601482070486023c681824b027e00bc170872508050b861b080290c1a0b841e682070bc20f4c1aa85530a4a092c121808f1a0604fc1978389022e14042748d050bb90d561b082070486023c681832f0436301c4f4802885c309b4103c0290c1a0d842f08ba9187206242ed85d50bb20c5c1e38c45040e1f2c03882e1069b30e41b08be285c300a41b0818918720f1c17d8ba90baa176c61c8361041e39dc20980dd179214dc0fe855a840f083c37982fd0c1a2774379820716fa28ec0eb81df036a118c216402980520d541b0834d05c20e6438d856304be351229cce9504f61baa280c27308510b861aa85390486092c014834d024a0e7c123867502720cbc11a85e10ed2095426385970b2a0b842808add116a1c8c3af45018a0213ec37247698e0e2aca2cac2551396131c2cb8acd0ed21d7c3b78cf70efd14e601485f106aa0cbc1b082610695131e2b48c1d172a16b21a6c029098e31dc1a644c7805204a41a689bd16c6131c52d434d80520d5419783610be2331c0148355048614e41a683a10b290d361b08355065e17c4121834d039e165668180c1042514e6123824b025217c4197824306c227b41cf867504da0f4c2fe8d03019e16b460e42e18ee628ac3b842318ad216520c6c569156100a61aa82470052090c1708023049628440c682310886348a118c2e1031a0d54123802919d60cbc12180230ad217841258a110bba178c0928b0b02b610441b08563071233ec278418d86aa091c014824305c2008c208812519d60d84118818d02b62cf42788539088639f466085fd023e0f4a118c3550496091c014824314220b84011841119d60d8459e8b470f760f2c0fb8b51172e30dc06d84910462163a5a3cc3110922ca42784ab18b1a164c16f8c3a88d338ec3ba8c4308d1158e62383ca85c3))))) (q (q (q (ReplayFast.packedGroup 6 0x4b45b6806f005e05fe0bf88bd1cde22520bfc17f1c9a0fcc26d86d282ff21fc7378872825b12c40968b57144e0e041c280c501b2356c22a855a825b0144024831081b706545b6806f01b604b456e8797116a167c66e87b509fa21ea096c95d09ba386c1f9859f0ff2337443940db8f1e214c0bf887c81af024c152408f81ae183a037c7e5108a21d459787c0805f202c017887d0722214a017c8bb155221f2015c56b04aa023c0448c1c803b00ac0c4801d005e00a418a812d040e34845b68349086900ae014801d027204b41d4802b0e86021c042833d0e0e06d42eb85d11a3e01bc06d841f0699036e3778bc70dd901be69785e5033d00ae014801d01b604e409283330496090c0968a29005e178401584cb0ad217742f1818d0822035c0cf822d0a020f7c00e802f01b628a4199812d024a08b41258029075209b4139826100de16342fe855d0ac20be40d981ad069a0d6411c899880df04cc05781d109e20d3429b801706b22f140378239950229746c8869d0d422e6c3148c1b0c662692116c04b03a213c429b85531abd07466a88cdb0369067e697831918f61e820c6c5310dd5048e2cf87d081b70074096801d0bb21c1c3a1801f0ef5035e1fc8597087612c4233406181b63232017c02f031226f418a801d027204b43a1856900c22b1c139826104da00a410385e10822132c59685dd0bc6035c118829309e2356c5d18219075e1ce41708463171e17d43e68ce481af0c545968411040e35742784061805e0c5401485e10c1e01842c0837e80c330a41718c8c805f0074014819f005e0184563402f882200ba038c23b000e08fa017c0610ad207442c68599046208b40188b13003a0a5c063801f015e00a401780d7031a133c1f5813907da2e2c212827d046a048c2ba83b100e1048e1ea812d024506365e2818c83a30074096801d03a20f7c00f802b0a021dec19941d1887e110c0178a13097203140828d5e80c300740148061033f1d0c0968aae80c3104401480610bc206563078a08831b35540da4133818e03242d6408f84aa161c2be80cd098d018600e812d00c101c62ba81d080c3023c00e8061084a09cc19985db0bb20c5c1f5870700450186014801d0272023c2ce807107da0604028840307c210841ea806104da0984091885b1a4e04c62f18606824708d41d4818d16962d3c5a989df163e2bf416280ed010611ec6c8863b1cba1a7c0db800717ae2f7452c824e80e310a42468070811f0074096801d01161d0c24985ad01ae110c5ee8c3709e101c65c585ac803b007403887370246023c4de855f02660f742f081311c762822099c123011e01c44de801d0abe00c40988a1107f215a41f54123811e00740988cc2811f00740478071137a157c017831500520654153844302a102ce01789ff09e235a46ad8be5144d023e03889bd003a157c014808f0ad2108420d8123033d023e014801d00e21cdc4de855f031209cc0cf850704da00c418a8669026604c4059823507aa00bc0ae85e1082206542808a2707da0f7c58685e3011e0d542ce8239065e0a0c74a8a4d0dd613b44cc847f086e1a9c6058c23080e18cc4d3435584720cbc14185750c0e0e4443e42838fe620ec42682830fb10cbe2ba88ba84731ccc4218a2b1081023e2fc899b12ba18cc30f8697011e2c842418406811f257426e808f0b61067e0178315054e065620885bc811f227445384a3110d01c600e813100e2091c514808f074e26fc2a4859b0329023e00e808f00f201c451483170bb217542ed81310bc216643808549033e05f411c83df1992163424c84ee847310a42a884ee82fb0f940be419587f217642ed8cc307d605f62078e7c811f01c42cc80290c1e2d72038c01d00e2023c0988cc30db206542a482430ad20d52047c029011e20a40be81d190d622ec43e8d2d117105f6399884f178e2142047c01d026204cc014808f046a090c0be819f010e022401380cd065e1c1a0cfc3730a9105f62ba8571145616ec2e18aff0be605f41b0408f805201c400e8131016604cc1998307062e07440cf83ab078e023c2b7817d89aa0fcc0be86d515fe1ccc41c417d8bca2bfc2f7883a811f01e41d5853f075205740be8d310bda181c29284851c86023c160823908d20adc39988a48473280453a89c1038a08e2234c56d0082171c28186b50d261af4312806d135e0714284852e878f135c4558bc712b90eae697882b063217942b287d7056d0c6642c838d072220920e8c5db063207421b0c73302f9065619981310bb617542ec8194865f160c26341238886133c1f5407180e20074197824b0486330c2cb83550bae17442b489b30246375c04480cb067a307461b84f280e30cbc038801d00f2092c121823500522db41d5836119d215d45158afe87631ccc4204361805e00ac1b043ab936639646b94373805e0d862218a6d1b6d0d562cb8397194e1632197c01d0666176c098812303a201e419983170bb217542ed813100521c1c1e385490437104427741d19b6e022c2218548832b178466185971d4101c6099801d80520eac0ca801d062a06241258b5706c20e046ad81d1062a081c603855a803b00a400e8a290bb60c1c03887a116da1ec43d687910dee17b430487c50a4a0dca038c1950756007412386cb00e228a401483a916da34bc18c834d19b60be45e4855a803b) (q (ReplayFast.packedGroup 6 0x1bc1ccc235003a0cb44104303803a0e6441041e783ce33640d542a39d4a2f52107c20f054609fc43f826310da0e241c8885506360dfc45c832504c621b41488302854722f413f887f07fa22e41db82e515522034151827f10fe2aa42cc880c8547098c43682a305222b0437a857287fb09fc43f88bd155220341e3c3b705ca0e8660a86da873322e4181cd1b06590a8e1f6852b15fd09fe00e882104fe10bc42a427f816221b4131c01d174a2082107c01d104106be26083fd0975055628c8daa82a30f642268a8f19fe025a096cb6d10ad01ce4dd807281af09bc2068b330aee2bb205bc60d016e0e7c1d080d7025a1b4406e412d86b6083a06bc0d7003a006401387530279035e00e80b1166e035c5b6874f13a230bc39640d786b61d1a05bc35b016e00744ee812d028102de1ad8155041a098c0bc40b187320d6c0d780b113ba17c40a88b6e816302c41cc835b0a120f2a058ccad035a2db41cc835b01620f2c65681cd063602dc0998ced042502de6f9831b1ac20d6c1cc80b107961eec05b8e61003a06bc52182930b1a143429285a30606285c1f683c709fe1cf445c40b7835e0d6c18d8d6114860a4c6f980b70b1a14342d1846b01ee09fa05bc437026609fa058c1af06b637cc656839901ae2db415180b1016e31541328c8a81632cec0588a1f06062cc4225842116810c0e449873d11290a8e18d8d6106b632b41cc8d5b1c8212744dd427f8b2e2a8206bc31b195a0e6406b8ced1bb502de0d7835b0a1a02da06bc52506060b940d7835b0636290c149827f1be60e641e785fd0bf614342c6859d086e2a840588b6d01ae203c3e485b681af007406b89fb0a46024c3ea82a30fd5148e29485231111035e3f480d7111d14362eb85d10a362dba0d7c5350a7232b418d850d0c1a26b452185890b160d6c6f983990a92368c1e581af0bee15643cb8ad10aba180c56a8b190542287a2aecad716360a845104559968a2d0c3018b2a8a930d6c284453986b609845c8453586360d6c1cc89f10a1a17ec521858b063632b42918c548a1b0d6c1cc83cd0a1309945c845018406037227fc82311761dac40744db83be1d2a26bcb650be913563c2815a898f1774115811d13ad13161628a4086af04441a6cb0d14f9092e2fe846e844f089c00e824c802f005c1a640b78b2e02dc125419793c217641e040178b2e10f41ab8bdb032e17342eb8551002d0ad62468d0d0861012e02582b50aa1125607287fe891b11cc2248b2489030de4532447d807601a46c080e9152d11a66b58b6888c7044439c4437891a16b221acaef09022bda207c5f1081d10462478a3887470b5464842a7863619ac4f083a3054e09062b4818f04aa09040518e4a881f0c7c6bd44018872119a1f5c2fd015d04b600e812c82fb165c0be843b07d504b6516812c87fb055c54e43d3863619aa1e3c3c7056e20321e3c76b1bf10c46258859708ce0c44215808d0a1a17040d543ad8d220eb21d8c2cf1c7d0cce2cb84010666165c1fe843b08cd0e5e0528b70802f165c235858d072e028400b4125824a16321d5c43b00650e2e65f826d1c950d361ab85d706990d96095812106c90dce2cb8439091a119a1b2cac714f60a5401943598bb235842b58569134201441ac4361884e119a1acc56b0ad217642cb837f141e162c2364357887a348a1a6c43d13922f6c0c981970e290c06180839a84e70d9c1394333869a2682155cd5102b60c8c1c0406185222b047258333010a029c3ad87dd00c20aaa1aac307046a05621a7c29118b10d3614a87dc869318345ba84e0867b1a8c52342e1887a0f0439485d705c108ce190823282b319ac5dc8ac0825b18342f8852b02b207541fd813d005a009c088812d08fa14d455c42338ad608ca199c56919cd018e2628062865f007460c4249838a092218cc03713690c5e0788c5a80bf012402f42e18e221bea155c0f905550a9e2cc829119610426320840680eb12dc03a810885070c6c746427383fe0f4a12bc42514a6384a05bc43d13920f0473e849901b202da127c2c7076a1a0a125c43d139239f4099848d1541091e3ba846e848b1b0c60982ca848713ac214408f811e17e211fc73f0ac108ee2eb858c84730ccc1228b66845b22cc3f581eb10f9081e2588e5e83a312b4235419f85ca327a09dc2e30275048e09187d2832b1ff4404418d913e22520bfc8a309fa22ca096c03314220444279406f8c2601247254029807228da00ec12d003a01bc0bf824b04860c4c01485e10be21da41a7834b0ad2055c5ad876482ff0984096413b990a35c428e407380e6037209ac42509c104b661c801c824b126473e40db909617d2059c3d713c5023e2fa85e70bd2210a037c357003900be4138830804713246ff401d803a00a4011824716da00bc6978599178e220442b8ca910dd00be2cc887f10aa32a44364023803a00a45b68d2f005e008c5e3880f1102215c437838b1455007606d806f02720072011c87f117a2154685880c803b00a406d8b6d025a00a400e80db00de2db40178315137a17841988135024a09540598023011e05fa096c801114e21146858874811f023c5044129882213c206dc3150052091c1488ac105ee3162059c233052a095c62c406f862a26f400e8365005209c4133820700de04a409d825504662d9c6208411016501be18a85e101b6) (ReplayFast.packedGroup 6 0x70c5db4287830a2714060894302ba058c02882870222095209dc447000603ec579844b15e2113c57683df02aa29e46e085150182032406381f315261d445738185138a16242bf8ae305860a7409d828918560c62143c0c50182014408884d48277250c1b5836d15d6362c09d41f3830a271401b8af5000603ec57985471c4e059431086250c5218b432f86b313f229e40f98aed067a111c2258286867b03ec57980df018a025c2528473073107ce0c289c515ea00dc71386290d66188431680fb15e6151c00180c514c212341cc418595ea000c07d8af301be031407a80fd140e2a4c2a381f315da113c0c281a3034a29e40d08e5515e2141c239833d0861061607a8a0701f62bcc0f98aed089e06145778af501fa2a4c2a3800301be298431886350cbe1acc25280bb12d205842758a4483e7061420c8aee830b03d4503807d01fa2a4c07f8ae715ea000c07d8af301be03044a1849d15da011c25d844708962bc41ef85151b8205542838a79034a06e40f981850216043437184ed148907ce23a805b0a8e195c5f8864d0d6618f432c8e1905d207ca25dc0fb15e611d407e8a9315ea000c33d86ad0d56302c352862d1602089e07a8a0701fa2a4c06f80c5012e089c0d181a50a0e12ce72a8a78893b03f454980f5140e03ec579844f0cf612563568c0b1b2510365738ac30052315c1f443fd94f20a1e6e28af0844f037c062809713460e62001c0fb15e62bdc00181338a822bd2004c29905420a745618ae300a6089a001caf700062bbc0048a0702662a4c07e800d06062bc2006c0fd138a00dc00680fb15e611dc385810315ce03f44e2807d00b603ec579847701be032406280c11286111c22785890b0a2bb457183df0caa0b0c1438677182231846118c5d0c7e29ac01481c5148a05740298a7902321352143c29d0586016c1438a57043a2b0c4eb847f092a07140e48a7902322912099c07d00b603ec579847701be06fc099849f181a1aa404c84a5138a113c1a3c42515d904ce00680fb15e611dc09989c501fe2b9c1618ae3068e1ab460585891b222bc21a3c0fb15e6037c252844b045716245784133837e03ec579847701be032404c86ad0d7e1294223844b089e2bc45768e290ca9026601b8c230819003657c800d15ce03fc0818a9300b603ec57980990b4a2c4435685a91816225a04cc9c5006e2a4c03e80fb15e6127c30f840c801b01f402d80fb15e611dc06f80c9018a250c16485af09520c5c35686ab0d522a4c611862d0d8a365c58180fd005207245758a79138a0c0c522803714d62bc408c809902ba111c227815b15da0d1c6e9822b13ad00260018aef15ee002457880f5138a03ec5798af702660034576413388ee00ec68b400d95e20f6c07b8a93037e03e4573805b01f62bcc23b80df001a2b8c54487fe801b013457880f501f62bcc006802900bb0ab41134029938a00a4561400d87b603ec57984770ec5002607b8a93037e03e4573805b01f62bcc23b80df001218a461186b30ffe12a4099400981ee2a4c0df80f915ce016c07d8af308ee037c00684a915f2162457187ff0012302c02e400981ee2a4c07a89c50012103202ec0fb15e611dc203400d81ee2a4c02d80fb15e611dc35686a918161274006849e80072bdc001805d15e20ff4503849d81f212721fecaf70006017457883fd138a03fc24ecae705920b0c099c13315f10ff624e8ae702060ff224ec1070d5a11fe6118dcc87fb017457880b901f62bcc23b80df07fa187c31486bd0d6638aa235c1a514f10ff62358a9280bb03ec579847707fa1ab43558c230d4a18b402e8ae701f2040c07f8a0715262714235c037081b389c57a405d81f62bcc16382c315d62b8c2068a0700ba2bb46e684378832271202ec43114c2141c28581a300ba29e2206c0f5138a03ec57984171c6a2bb21fec0fb15e6037c25284490775000e57b8077140e03d407c80f715ce041c4e28a9301f62bcc06f810100aa1ab43548c23093e000c034410781f62bcc254810680ef03ec5798af708ee01dc54980fd138a00dc385844f0777105c5764303938a00dc07d8af308ee378203bcaf7037e01f407d8af308ee037c03b86c514921aa428384a5088e112c181407780aa01dc4e2439983422bc2181c4f715e10b8620b8aee83c713ac57741a18346069453c81131509060e14e81338b122b8a07dc0fb020f04cc57c410182ca2bd207dcaf5020e2b9c1648101138a015407d8a07006e01f40828a9301be389c30f818315ee12140df86c48307041c08080fb140e041454989c5006e389c611805515ce068453c81b90306120c20d8aee83431884316861f03c62bb40838ae7059204044e2805501f6281c01b807d020a2a4c06f82e113721b1457581bb148a046404c844d15e214646c681a10346226c1bd8ae28133026404b829d03462aec57142e1890611fc5778af109661c120f1c10715ce0b2408089c500aa03ec503803700fa041454980df12861054577848315ea389c30f86210c4e1a5c362862d0d0a06fc0dc81bb15ee29e452282e1158632e415081e285c3046406084ed09ca101c1ea8a7c85472f74739427f83260a4415142638b962722107c77915f5067e0f583bb033e313a030c3fd060609fc131886d041e0e64030420f84c621b418183fd041e0a441708c9a87fb0c0c107826310da))) (q (ReplayFast.packedGroup 6 0x3ec57985450006037c06287e703e20ed40ae8aeb06860a8a000c00915ee01dc54980fb15e6151423b80df00fa026425286ab0d521abc316865f01ee1f9c04b8001007a00dc24f8ac3138a09ac57382e7013503de03b8a93001a03140d181a50965026607d8af3089e2bb400680fb15e60324223844b0caa2bc203bc00d00122bdc7298a79038a000c03b8229018a031c0648647140e01f407e89c5006e040c57380fb15e6002457b84771b9a286c31082c705920b0c3168aeb15f22b8c1bb82970b120a6474f8af080ef031406380c90c8e281c03e80fd138a00dc0818ae701f62bcc0048af708ee2b0c6e68a1b0542188416482c30c5a2be45718e9f0455003600480030bb6141c28e800d034603ec579800915ee11dc00180c5023a354c0cc8aeb06fa0c6c0e58ae300ee281c07a80f901ee27145738a931aea15141da865f164e05741514077800600340d18d5315d60474062819906fa2b8c0048af7039603ec579847701be01dc573810301fe2a4c4e28055013230ca03bc003001a068c08e80c503320df457180811aa62bac166800915ee072c07d8af301be01dc4e280fd1526151408783b503ea057402286d680ef03ec579800915ee11dc01b8e22801b03ec579800915ee04cc0838a9301fa0424503800915ee058405c807706062bbc0068af082c303ec579800915ee11dc0848a07020e2a4c07e89c50a5e11fc35f410781f62bcc0048af708ee000c06f80c50a8a06fc0f18aeb020e2914297868f0cc207c40b08af483e7113c6808a6083c7002457b80fb15e60424503810f0fce0ed457380ff138a363c57a410f80122bdc0df80fb15e6151403e847701be196433086b3094a180c2258af915e2162416680770d8a016c577410981f62bcc0048af708ee000c06f80c501f203dc5738a930a8a06fc059810715d60ed43f386590d7a14ba083c11b037e0d0c0ad852f02ba1a3c33081f0816703ec579800915ee03dc549854501ea037c5228e731cca19746118074808f04240b14009800603ec579804715da02cc08389c51b02187c31286290d2e2fd4351865f0d66364c57784eb15ea29140048c1b15d629e40e3811d021e2a4c0e1ce530a0e14642188af0821f151c587848d03462f9457841078166011c576800301f62bcc06f80c501fe03d407e810715ce281c5498aef00fa113c2758af5148a151c02b81bb0ce62be4022810f0c5e18c45fd86b70cbe306c2818e6514f2134c0d182751805043e00185d501f62bcc4a18a61021e068c0d2829d14f22b8c6328146816702cc07e8a93020e2bbc275818595ea05845224107808e2bb407a8a07007e03ec579844f1b261a64352862d044d02ce0238aed01f62bcc4e2810701662bba083c4eb02c5011e07d8af3008e038e23a82e080eb31cc4e2404795ea01d40018047138a038c0b2816315260d0c66d4047800617542ed80c1008e041c27a83dd0eb61de45e54107800617542ed8343023613ac0b48d2681c701d400180fb15e627140718a930a8e041c5228343023613ac57780510e3a197c349850309a606140dc8a7906f22f2a0c2c969034604ee00e8144820f038c549800917361894639400981c62a4c0dd800301f62bcc06f8c670d9a306c19a800514f229dc1d9800881c7000c06480c5018e191c5038a6b0c3e2fd40718a45183629e46a9837904063212071c0030686046c17c82091a3901d600185d90baa176c07d8af30192031c060894315d6041c5038075152603f43a889c515ce0b1c07181c3038e29e452284eb15de0424535861f0d2e03446c883d515e205542638447081904260ae8d510636047a071c9c5006e01f406f8c8080eb2bac0f0813b138a03fc02383cb15ea04ec4e280ff15ce0ed416381bd020e281c03e800301f62bcc06280c10a8e01d40ae8161148a13ac5ee8aef0ef2016c1ea810880eb01f4071875500ea1b8209dc1bd020e281c03e800301f62bcc06f8055006e2bd42a381650012389c30f862517ea1b1432f82cd071e27e45878acb14f2068c522837d0779041e07d8af301ea03e407b89c515ce2a4c1da81bd156e2bd2004c54702ca324c713400381f62bcc06f800315ea06144e28009140e03e407b8ae71526151c0b281e3020e04ec7138aeb0c4a0ed40de8dba83c7250c23c847508e62be45778af109c613a437c413b8012281c57a8185138a03dc549816501f62bcc2a380f915ce000c0838e110b5e09ec57c4107820e2bb40048a0701ee2a4c0c289c5000603ec57980c11286001401c8ac302762bbc2968a4509da13941ab413b8012281c07b8a93030a271457a800301be13ac52281bb18bd041e57a8185138a002450380f71526059407d8af30a8e03e4573847d0c521acc0834009830a271457a800301f62bcc0048aed0276058c54c81e282770024576813b0182032400180c703e62a4c3a88ae7030a271407d8af314d62d8430f8629053a1a8c3598ae30f362be42c48e7f15e1002609d80c10192000c06381f315261d445738185138a0a1c0048b60851311cc5784287827603040648003018e07cc5498751030a271407d8af31286058c08884ed09ca2c3453e840c827703040648003018e07cc549875115ce06144e2807d00aa149407d8af301be111c225844f15e22bb41ef8dc102aa29e409d8af908f20b242d7828714d6187c36086c50b56) (q (ReplayFast.packedGroup 6 0xf2061c1a3016902e65ce8d92816b0004223844f1c9e281a059c003034606cc3468a068137150c5518e2680bb0074709404d80061c742968b9b1526306c7298a78808f2bd40238af309a6000c4a186c71d162bbc02e812f026e049c295842507f6271438e8b9b0d26140c2a3854115262bdc72881d3035a281c53c800f18362bc4522808b009a174c26a405d808e3a2c57786c715ea2bcc26980030002393c503805d15da0fec21289c50e3a003c5cd869315e2140c2a3854115262bdc0e98155042629e40b38c1b148901766c9803f089e0eb2026c4451b56036454e8bdd09e1011e210852a805f10744e240259ca2281a00ccc1b14f1003e1ed847b0ec629aa001c02f152601344e2816319b604440e7800315e6000400784af008e006404381ad074a066200cc02515ce00bc549804d138a058c0e7800315e6003c2578001008e1d2c57182c30aa62bdc29f8cdb0032281c070805502ba250c53c8d6504922bc41f38206808f000c579802f1526003c2a98af7096214fc0128ae7009a27140b18cdb0222073c00c8a0701c201540ae8aeb0a7634d469b82c7008d003e000815d005e2a4c0018af30032281c02689c502c6073c0128ae719b617c408882130432068c0d683b314f201745758d351a8a003c4db8ae3107a217c3638af91516186c561405d805e2a4c02689c5000205740b181cf042606b453c81a30432336c2f88019140e00dc070800315e6250c1cf83431b1627cc6608af116f22bdc5af815115da117c6294025805e2a4c02689c502c6073c0018af302ba00040128553096212bc5af875900ba1d2400e8d1480bb000c579802f1526154c57b853f009a27140b18cdb0222073c00c8a0701c201540ae8aeb0a7634d469b82cd008f011c28e84f714f209245784025805e2a4c02689c502c6336c2f88111039e006450380e100062bcc0ae800104260a2c0d181ad15d634d46a28a79136e1d6441e8ae30d8e00945458ac2809b000c2138af280530b7c5714019805e2a4c0d9800315e600bc549815d0002006410984b11ca1000e059805d15de11d4001802f1526057400080c30a7e03dc108809b016a01340ae8001016600bc54980c301ee084404d80b5017218341d989430006037c14c8b7f152a0acc5738c79005103de05980030033057400c85170d8e00f200cc02f1526073c00c409b818614fc059805d15de11d4001802f15260574000894303fa037c4e280ed013601367308cc5088e01342528aed1cea1ab204dc943000205740178a93000602cc06181fd01be2714076860d07660174577847500b62a545bf8ac3055e0acc04d40df8a2e192461a40c380ba2bbc0178a93000205740598213039a29e403f81b717420854634805b000639441e4844715ce19cc2d68af88167000c01781b31525026e5738bd115c5017620f8003005e2a4c61e8049036639444e2805d02ba000400c81cf0a4e2e341a4821280bb000c0178a930002250c0ae8e51036611945bf81cf02c500660b189c480070064001805d15d902662258b8680bb058c21289c4803300bc54981cf02ba2f74207802f1526073c00c800315da281c0ae800112860144212806900ba022c57880990346084409e83c3062614ea04cc9c501ce2a443178c0b082e36445774069938a00dc02883e107c60f7c1ee8d3b15e22bbc31c8ba680bb014420785f1039e00cc10782d7078600740618b9915be273a00cc00315da109400c40538f7e2b72013c0e7189a025a00cc00315da007450380e7005e2a4c0ae8943138a09f401b8a3700a61884316816319b62e9c5cc85f1034636141974003940e113c01f80690132000c02e808b15e20f641fa801d09a6009c00c815d0285017617289c500aa113c01f80e700fa00bc549815d00ba38d438586210c52308c29f862d0d66298436484a703460a6434d89ab036e2bac16985b2800701a44e28a070d2a000a04cc069138a2b9c503847f089e18bc35386ad0d92329414e8af915c616247108af080ef364c5774069940e107c57a8a9915dd017623c847715f226a457b402f830a04044e2815d005e04642128068805f04044e2815d02220074457802f09ca04d2017c15d020227140008045003a0444457813d00ba078457b807708460ffc5cc8af30ab6151414084ef186217545758381005e0f2c1f581b480ef04440ae8101138a01a600e852b115d017620c852a807b00740a0400d88961292004c01d0285000e3148dcc8003030406280030baa01dc0008a0701ea00f40d1800902ba0a8c189804908d100260008a0701ea271402a80f915ce002457b8077152606fc07d8af30a8a003423b800301be03140348ae300ba0a64639824f0c3e18943148aeb0cbe1acc24081f5162229e41748b0280d301540df84770ffe308c639405d8002281c07a89c500aa03e4573800915ee01dc54981bf01f62bcc2a28477000617642ea85db01be031c4a1822f052e371c1bb8a7915d601fc1da8dbc807b000450380f915ce03d44e2800915ee01dc54981bf01f62bcc23b80df007a197432f8c231aea2b8c04c8c6f00d22b0c01a805c8133000c0008a0701ea271407c8ae701f62bcc0048af708ee01dc54981bf007a197c6ba8ae3045e02cc08d80c5018e0574151831b0626012414b809f027900f60008a07016603e457380f500122bdc03b8a93037e) (ReplayFast.packedGroup 6 0x2bd404380e1034614fc001800114d61884312862d0cbe07c46c781bd15ee2bac2458a350e822b8c44d8ae6809b003c046817b0369003e01789c5006e002457680510346001400181ad14f201345228cdb1aca003c579806900f2111c2258af1011637040d78c48801f080407080550a7e000c2a9845715ee2bc400782490a162bbc16086e709121a22026c10d0382000c05f89c50006187c535402f80120d1a005c1bb1cca004432c40098012039c07080c315e5002657a83ed03460024522800b008e00bc4e2404794f200fc002853f000601e4346868b14d6111c5798af10c4a121c32f89f91526154c66d85f11ba63594012c4f709dd002e0048a4507da068c002853f0006250c0d68a9300162bbc1eb8025089e11345798af1005e27147408a6b15ee187c31285510d2e197c0f8857f0176035a017c52b01f1009601f800300f22ddc4e284d301f1002e0d68a930012291401f81a3000a14fc001800b088e025c318865f03e206fc012400b835a2a4c01f81a3000a14fc001800b012e18ac31886a30cbe07c405d81bf15ee1c142198af08017113c2268af3005e2bc2004c005145a00fc0d1800300161a74318800914c2025c5778af3088e113457884f70a0e00bc53c81c1175900be0d18705035a2bdc5498e81005d002e0d180050a7e000c5cd865f1836399453c81ad152500261eb803f0a7e000c6c98d95080e36445798af70176120c578855315f22a4c1a8829905b2060c5734005800600140058aed0012011c0d1804d088e1164503803f00f2030e21389c480f329ac0708650809b00140048487000212e2023c009000a000402384591c9d011e023804d138a017603c803c809b002c576800508362bbc503800314d6187c34b8d9515ee188431680650012121c0238001009a2b0c25c844716c20fa414c8c8f15ce1d6415481d303ba00746358140809b00140018009090e011c000804f003a051425c802d088e093414c8b608013002457a402589d62bda006c111003a385a004c047001a03e44e28af1000a000c20d8aef00122bc4002841b15de11ec0058aed0002011c00680f9138a00ec02a8083010a00940d181b303622a4c53c80e91c4e3a040dc861f15ee1b1424581dd05820372012c049008e0034088813a801b2bc40058aed000a000c0008a450836109c57a8aef138a00ec006800f1b22281c34e86a11c9e2e6c31484471836389c64b8a791526141c0e687ae80332714001806c801b002c576803b0006068c3458a07036606c45498a790cda389a005c421000900260078a06800b011c5798af500162bb4028800d0a8e2a4c002811102ce0022002ca4515e62bd400685471526001457b800b15da000c02e8aef084a2714026871d0a0e2e6c60d8a790a322bc464b800f088e0092006c00515ee002c5768af3008e000c4a1800d01862914071801881870144088816719b6050c37485f1062605b4272834c803300340028af700162bb40288af3008e00044a1805d15de00640e381c115d629e408981ad1ca6047c5fc8be51806141c0c48d8b15e22c2464b844b140d017600583ba80332bcc0018b9f0022187c00c8aa5138900660058346801b011c549800d01f203dc52240118d2e2fd42038011029900365798a9301e2001457b800b15da014400189c50032030c503805d14d602cc0bc862903ba1acc0d08af108e60032061c0f100060004727844708ba2bc423981ee803327145798a93000a2bdc0058aed034602cc00c8a06816703c4001803714d61884312862d0cbe025c54889f9088e0ff200cc1a3138a2bd457981b114f206e4327400595ea2bcc02380190346001452280f9138a030c0598a92818700040238005148a03e4088801915ea2bcc2a0852500162bb40288003128606cc0d6816719b6073c5038a790dbe050c189806915f608643e184031b16142c22d8af0816706fc32740058032068c579847715ea150400181c901be27140598bf50186053454980051849037e0a485250016037c576401995e611dc57a85410a4a002c5768051008e00645498b8d148a030c05989c501bf106427840b3800602ca061c1c900062fd435e8c1b0a5e29e42838e52816703b46364019808e006401e81e10db90176023800316ae11ac3c6401980162bb4023811100b9002e57a8af3008e000c00c8af70a8211dc0598a930016291407c89c51b023a0431481a30d6602d4592400b837e03c423b85410006030c2978507001629e40868c1b154e192c0d186b3016a1292005c0030226037c05a819b094a075c356800b15d62fec1ca814e81bf068c0d881f3140d030e07880030d721a3c3578661094a030c73240b395e6006457b847715ea150400180010166291406f81c914f206b472981cd0a0e084c29781730d7e27146118d8081bf2bcc0598a450006306c05c8b9b15de18946c0841f138902ce023800102ce073c07c82130166271200cc3ed15e6011c00180df1526074c07d8a45003205cc6ea81a3036606b45038a7914c2168460d4019808e0fb406f8a9301f629145798003138a360430f8bf50d46070c00c40df87da011c06f8a4501f7090c07cc111008a05a400440df81be271407bc07903762bd45798047000600740a088af0346044c4b48e1d14f1037e0a48af315ea151c07881e1008e000c0328d8102f2189432f8e650346)))) (q (q (ReplayFast.packedGroup 6 0x5c03d807f010203c407b801d0e5634a42e580e7041603ee2cc8291060103de38b80170efa007405b872b19661d12078c017157e0bf438b8017157e0b9403e80810549005e3bb80170eda01fc0418510802f06a4381877701d2005c3ae84530f0d03a600e872b17a61d32073c3750e9902962cb846708de029407340b5816a014206eccd300a1036e3ef887303d6223a05dcb6d01b614ac1f680ba81b7007406e80db1a12207a071c0310b3215ac14780e281bb130400e80dd063a0c7c0ea80e901161e4c01983e514061c3a074c0dd0bb20c7418f81d50b32164c0448c0f0065039e04583aa81c7163c743859281bb17dc06e859903aa00aa06ec4c101ba138206fc419099903760ab85f1082e133206bcce500a5034e1b783ef1911030e1cd8380817f0fe40be40bb856e018205cc01d00e902d65d2804c81670b0c1108a9a815700741b4409b96da1ec204cc3b7185e0b9411a83710571021e294860a80bb0e4466583b905da017203cc0e7152101de1ae89e480eb2db441140699afa091a032c83502fd001601f800480c700e406984c480bb0c24631873113fa0cec24281bf0cdd015e1a783a880a32db440e404d96da21a2025cd111175011e3f88bf3100101161ce83d0805f12d45df40298092044c0d8813c804b2db43cf401b9ba6009200cc0eb14ae00e45b5400f81460aea006c61113b5002e58289b90cf9002600d832313c202aa002c475089e009a001c08308e611245c24001801e000c2958001148a04440078aed15ea002456989c500220034549400395ea001429f80031bc900060078aed000600040898a790016271401d866d0031002e000800f022e138402540018292003c004800b14f200a4000804513890006549800f15da2bd400480050a7e000c0008065002205e4312865f13f2281c04280490d9e393c09f813d00c62eac11c4029801629e457a8009000a14fc0018c1b0c962e6c35d86250a06134c00689c502e600f2006c00f15da00240028003000236045358af3140e155c3678e4f074e385a005c057001e2bb4004804715ee07240268e53023e28940178173138a0034579847700150036004811f001e394c512802f02e62714002820d06d6141c0e6800d15de14fc00180011286122455a82c100522b145c08a0700fa29ac070861f15b2292457884850afe2be2014c2c1000a14fc0018049009e281c561807d14d6038430f8a491856121452f802915f101360238af715ea003c576800900062a4c02289c500762db404d4045808a14ac09d40478292003c00481d917ca0dbc0a38e5515e21384283802f008e05e4022813a808f003c57680050a7e154c0b98af3056a2712017c141027e013c0c440118076389a006c00d001e14aa006c0090022281c017800d148900be0a4802f000200240088a070d9e166c202800f15da0014001894309e214c429b87af0aa229e405c8af28023101400480050a7e000c0088af3008e291427885310a6e154c72a8a93009a29e2023c02f001e0234023859708d900be0288af108f600ba028c0010012393c503801115e61014002853f0006011c522802f086a154c549804d1bb229e2026ce1d13f1011e0088af3001e2bb4004800500062b4c4e28a6b0c3e1a5c6ca8af70aa607746c68a930342011a017caf5001e2bb4002853f000609bc282869c8023003c5768009000a14fc23a80b501ce1254252400f801e1084579400f882e2bbc0048003000211d4017800f0d5a1aa46118e2d15e201345038a6b138a03e401e8173148a2a4c0dd8010809b1174727400f95ea001429f8003009a27140078a071bca29aa026c417005e012e004805c805f2bbc23a8009000a14fc000802f07be018c5788645140e039c04c402f89be134c5778af508ea126c002853f0006140c35a86b70d2e1ab46c88af1009614c4017404b96a2156a017c4911b561c242238a0701ce1292007c0091bd22bcc0008e4f000a14fc076800e80170024002853f000602d46c08c7d164900260028009140e0134001800b15da00bc57981b3152606c453c81b90a7e068c07881f10cba308c6c089c50cc21acc60586590ab6014403b804b09ee12942248af080a3000c0058aed005e2bcc0048a0703662a4c0d88a790372001429f81a301e207c432e8c231b02271432d8be90a0e28946e480f91489012e23c847315f2012c578404d8006002c576802f15e6002450381b3152606c453c81b9000a14fc0d180f103e219746118d81138a19843598659088e156c70284a508f22be4025c1770b122bac5198ae2805f002c5768009140e06cc54981b114f206e400281a30a7e000c21389c5007603a44fa81f08017002450381b3152606c453c81b9034600140058415005e108c4e2402f8a7e000c07481f10cba197c611802f18de2b0a017cc0908c2250c15882ad00962b9c57184351ae9002e0048a0703662a4c0d88a790372068c002853f00062bcc07881f10cba308c03a8af3005e2bbc23a8009140e06cc54981b114f206e4002853f0006068c07881f10cba1adc57a800b148a03e42698502805f10dc0048a0703662a4c0d88a790372001429f800303462bcc0788642801f111c22e82890949002600281a30a7e0024576802f138a003c549804d15e603840018a6b0166189457b865f1a5501360268a79001e2a4c01789c5000a) (q (ReplayFast.packedGroup 6 0x126c2fd85df0b9a03a45c584b901ae159c4ec83ae81ef004407885cb0bfe12dc62881df0e96163a078c5c90b9a03be13d84ee80bb106c02e85c90b9a038624584ee80bb106c2108073002230a446f805d01b7099c46740898036259c6f7894880db05d402f405b803617840358e2700da016c48a815d00bd01f610f870c802300442e485cd1bc5017646988d5118e0d8c464405b803603ac07088e88023172c2ff80110112022c2c9401180e61084034849b083601f4008813301b612c402d80eb00d6188431286270c5a197c34280f101d6111c00d85fb07a20fa4077805d1236247447184590b4e247a077c97f130223b422c85a7130501760b280eb0bbe17840de83b5194205bc0fa805d034613ec11680a3846e205202dc4b1088e106c03988d3118a234446a88c701de0b1c0de80a300b60f5c45f845911ae11ec70a810081b701cc034841b002204cc00d80db11a6231446888d5118e36b402d83d7119e099c464821f02061a0461380f715c238940858335118205ac17c4103858e328407282991b9e22fa06dc41b093603ac03586270d0a036c078c9351262243c0de8b0502ca04742d840db81d601ac30f8beb003617ec1e880db1232245c133891100c6389419a810311e9036e075806b0c4e1a14312865f0c3e2fd420d85cf02ca036c4bf898107ae25bc133894500c60b441628107066a261c085863702d623fc0788c1b08f6242c4c1851903b2162471840db82ca03ac2ef82c7037a0ed40b781f500ba03940d1853f09f6043c11680db0ada1b4a099c93b11b626144c5892301d60b1c0de806b021a189c241847b0d0a26444c686190b12257a087c97f11de05bc65081a305322cd2008c01b0bf60f440398965119a25b448a8963125a004430f8beb12c2099c4a08ae11c4a0cd447d810382d618da03ec073084201a400d85fb0b46154c5c584470206233409988e901c2373462b807c8207106c039842100d2040c0878934820701cc2108069027603ac03586210c5a168c2a98b8b088e106c2fd83e9027a040c478413d80e61084034810e8277106c039842100d2043c46a406980d2234c02088c6821f168c2a98b8b088e01cc2fd810f118e03ac03586210c5a01f44728133826630f203ec5530b46006c36480970136068c16d807d02ea09f2087c5a30aa62e2c22382c10842149403985fb0146043c081c1030267154c2d180a900fa194c50c41038aa60784292849b16da0184081854d1165040e2f08102821f111c039801b0bfe178415f88ef117e0f5c075806b0c42198c1fb8b6d00c2040e39e8d108147177c00d85ff011a0a841f48c01057e18bc6118dcd11b61e5c0ca88cf06be023a039c27100e610844b8407380e6233c13080010836006c4b080eb12fa0b444b940738036098420d85c90b9e177c2f08961119e00044b980eb00760f5c6c3861f0c421a5c6ca897b04f60d2c4b780730b12255c60b8a6f066e042c47e81dd02b605745838cdb034605bc48b4073919e006c4b080eb0b4e25d2034c03b007224ca032c11b0c3d015e5b680248037173c13b826504f201945b680a300e6006c09d8bc1119e009473c891702ca25e200dc0650146173c034801b00ae0aa41d740698b9217345c18a2f082613ba00dcb6d00ca09dc00d8d2f12dd006e2ff85cb0b1a09dc1328065014601a4039826d026617242e785cd1a0e0e043358d5d031e062c18284f30a7603241b2801a8147172c2ff82d480d3173c132827700ca2db403980ed19de09e417280a300d2040c10b406981da028c2ef85e10bfe294c12b8e1700d2178448b80dd01b633843f740ed8bbe17840a0407384da01940998073027e04f2039c5fb195e377a032cb6d05fa0bec13c826504ee09b417285cf00ca33bc0398d611c1101ce172826d04ee099413c82fb05fa01940a985cb0b9217fc2e68073082613bc248812480cb01842ef85e1004a24bc00088cf13a2087c0a0820501da207c451806517ed03b62f08d110bbe27440a08205007203b411b88010f2e2fda076c5df0bc220640128141040a01442dc82b709fa03b41f884d9097e043a09fc2ff05ee275209ec5fb171208fa09dc5c90b9e352209ac8c911aa15dc46f41338bfe0af443c40a3995e35ba04fc09f01460f4c18d83a513c2082c0c78254802f288c00b40e581ca0a84177412784ce25e2091c3211d4d047e4358237102501765b68874802f005c02e400b802e002a08ec017179d046e00b849e8233005c6cb4117802e0c5a087c01714c5043600b8c808213005c6d04107802e052a00ac0170029040600b8c5c81ff005c36240fd802e303207bc0170c2d03c600b8b4881d3098c50440e78b3e0182071c03717f9026e04d829f0542255204dc92b053a24b204cc5fb07a218da040ce6306623012022c39d031601140da8d9d157a0e0a012c7cf002e1f4c00e802501021bc40308123178e15942f58ce50af61cf444c83b10b65024e1c680988103024c040809a8127007401280610f9e282c515879d046a271c0ac408386520d541964081803a2e94012407f902e1f5404987f080fb31a42d1401796da005a03dc59708720dcc2c6401780f6005c03e8716802f03a400b827f0eda01fc041851301761d9a03ec01d0e5601f40408a0d0ef900ae05180a904fe063c1488ac101c600ac1d14017802e01ee0d48702802f) (ReplayFast.packedGroup 6 0x37bc45088bb116217bc4f5403b8112004400c8003000a00dc162801b1bf6057463886270d0a0bcc30f8055007601cc08c83b880e70d7c096801b1bf60b140ae8c710c4e1a1439882f2804f006c6fd82c502ba31c43138685004e0bc201dc01b0022000c6fd80890032001401b82c502ba31c4313868500aa045c582801b0022000c6fd80890032001401b82c502ba31c4313868505e22eec0134007858a31c4313868505e6001c3988bd8806f006c6fd894d122201cc04b803b006e01b44a388e702ba37ac638894f129618a42a3847308e1025e035861f0c4e18a45fa86850d662c14588894512a2025c1af8be112a60b2423c84a91496079408640978c6e0cd419f8c6711f101ce488801b0bf60ecc1b383d100da01ac31386290d0a1acc5258b1112a609ec4a8406d8bbe178401a803b006e00e44a388e71252050c0a08029010209a40c040598bbe17840a08cdb0366238471788ec80a7177c2f0809711cd001600281e1003600440018dfb0112014c02c806900d61d8431382c70d0a0ee417a40698bc200dc01c806d11c901665b6802680a709c4002403f806e29fc6e640278bc201d450588ba800b178403a801b0022000c6fd8089003209f400082c5000a057463886270d0a0bc4009c29916da22ec034821d19662f62002c5df0bc2013c0a18141180a06cc14c80e311d5000e002800302ea233a001c8cf118a004c0028003002217ec1b3856116da1fba009c0050006004446c85fb1a32233c0ba88db118a151c005cb6d116d0016001801311a6022400c88c9058a016400888d901e6177c2f08c830282068c01388dd000a237c23c803f088e112422788d7117e36ac0aa8cf50366141c461810b0222267c5f340058022236400c88c900b20224162801311a6000c2ef85e10282009c46e88cf0b92173c00288db00a613ac5d7827b06a618da002c01111b20064464805901120b1400988d30006177c2f08141004e23740d188d508ea001413d88bf11a206cc00588c4807f233c001808900322324162801111b203cc2ef8687094e0a6435686b10102309c34288c705e613141d983350c6d009e0d18477022e23140d988bf089e00fc013400381460044009807311ae022446c88d300322324162805901e6233c0ba816b11b6231446085470376000a051c01111b2004c469807311ae11242ff8467011216bc46f801911920b1402c801b0bf6233c13880a3118a33cc46e827b07a236b44388a8710e5028e463801111b2004c46988d708920f642ff8467011203cc00d85df0bc2050472881a3057e22fc5bb82a10ff231fc3ca40738112004446c85af11be16244658ded118e0a6c00d801904fa2324112849301e601cc19c8175118a30a46d6407380e6022400888d90b5e237c2c488cb1bda231c14d801b003209f44648637066a0912039cded118e022400888d90b5e237c2c488cb01e60ecc534405d803617ec70083cc802737b4008808900322324162805911b203cc00d827d082e235423a805d002637ac46b85df0bc236446058d6d005201b407e81111339004e46d801b0032231c4648089002217242fd85df0bfe173415f88bf0542004c3cb84c50ac20cd468f405d8032006c20b805d026a232446a801111b211d446d827d118e022416280f30bbe17fc0398deb0b120f7c4c982bf117e232c051867f0d56199c3fe80b30949028e60882ca80e7004446c84750112006446482c500b203cc46b83db01a2302c0ba816b00e603f202ec019082e235446488c7043e02241288b4d0ce222fc350805c812f06cc0a040898022006c4b588cd1bf60224312865f012e028c0d1896100ae006c0b5817512da23ec74c89148147004400d896b119a00644a08dfb012e177c2f08141003625ac6fd896102d605d44b688fb122a27dc0dd83b7156d025e04486210c5a057400d85df0bc2320c0a081a3014623a401b8a61012e2594059c4471891028e0ae85df0bc2050400d8cf50366044448a815f11f5022600d85df0bc238d44b281871b9a31c449688e902ba25840408c83028202a46244073918206ec462404b8032004400d88d9129a25ac49c8dfb151a37ba00cc0110032099c4bb401984ce098400d801101b637ec025817112c224bc00c895680972db449781870c521acc30f86970072006c4b0825904b6172c2ff80611962012c03985af12fa39ec2c4849712ea36444b940738bbe229c03988ba8097172c2ff85e10532097c058807d05d6012a03ec5e1014621f2039c761017a39bc25340699176177c2ff85e11b622f7c4b8846f031901766f5840911ad016e49f893104f624f2008c5c90b9a004424480e080230044039805b1276108420d898900ba049c4a7405d931617242e6836301de264202dc05d002201cc06b841b084201a4059808901d6016c00d869717d601f44948a0512550226078861f0d2e2fac074801b00fb02244b3894112ca0f5c03e40899bde02242058946816701cc008805d01ae106c21080690166099c07580f10c3e1a5c4b9840b12e103c600d8e271b0e2452075c10508a902ce059805b8c3e361c02d40b388421a5c07480b312b2102c4ad40e9926a102c49940b38d2e30ac00d80b312ce102c4b240b38b92173407582c301660a6c035836b0c4e1a1417783b3068a13d206bc41b01ee004407885c90b9a13bc5da80111652))) (q (q (ReplayFast.packedGroup 6 0x18405482690026155c033824a80c7017c02e88bb10160bac1d983b7002e0e24429831b070201a4031407190fa10bc058885280db048472d803280bb22cc02e8c9907120ecc419839110a60c6c1c0818f0efe17c403684c1026e0162036c389076620cc1c8885306360e040bd871b000e22cc02e8bb3114501ae2948cf919a901a6008887d0c1e0074554881f0326062c0c7877f07120e4442987b905260a542568333014a228c033c3ed17e501960318d13000e02ec451859b015221f40c5818f02f61dfc00e881f085e0f1c42983890a261ee4215828d03a1018603088bb10fa0194429801700b5019643e85fd06360e041c48aa90006202a030cd13000e00ec43e806500c20e241c883810636214a032c03b00c722ec43e88911a26001c3bf817b031e062c03188a3097a143c289842b00ca202c55482eb07120e4430188530b6a1ee4225819c80cb09041e040638efe04e40ea881f04aa10bc667885280c322ec01d887d1552202c2838ea5032e278427b8c3e80bf2e94435405d8a7e14944d88d4c80b7007440f40038006035202cc0030dc50156001890c80a7000c559404b800629c201fc003022900ee0018b7c8073000c30040378006177201ac0030c1e1802014c0031a5100961c4828280370c6c1d2837f17860e0200cc4ab080100460018a08800f2db40038011174a219c4548a0b0106200a008c01116da21da009c00316e500465b6801d103600445d288668023004c6f980108027200c00e881b115208dc51580608023001c5b6842f108d001e00e8b6d103500162b5802d052a0c840918e3d1929000e00185df01f2000c2e485cd083e13d2001c007002605d4001801b002237ec009815d18e2189c342800706ce0d7c00280890032380c0148025006a16bc2ef85e1006e0bbc16282c712a6251404780dd04f6263a01bcb6d00f900d600c800700260d7c1b380111c0600a4012801b006a000c6fd815d18e2189c3428089129a012c162806305de17bc2fa807c8053006c00c8035002600440018dfb02ba31c4310861d0c3e001402a808905d600dc014894d00c610bc56740298112001400880131c06001c1af8003003637ec0ae8c7100aa187c5b682e90bc200a406e84a103ca03fa014c01b003200d40088013011200140018dfb02ba31c4310861d00aa187c01b803900762db403089110052018a01dc2eb00e208f41118328806f0ba44878939076a16bc08d805a806b09c400340258bc2009440a89fd106d00a60088013000a02242f785af0006006c6fd815d18e2187c34b8565056e364c2bc40258bbe023a009c00704e2004c0038005003600440018dfb011200642ef85e1006a2444036892900d6050430f862103462fd43168cb911ce33d40148111120e23e4273815f0e66009201ac5df0bc2050416280350b5e006c6fd85c90b9e17ec2ef85ff0bc200dc487893f00760f4404c893106a606f41da8111156e33d40a18d6d072e387c0138bbd10e500ee48780550c4609ec47b893d00ca31d201bc1a3058a015400d85e1030e018c332861f0c4a189c19a865f0d0a02ac04c83b30c460bbc14d8037183e249c47189130b1209ec48f892515b200a451e403791ea241408d827b120500d600d85df0bc225344908939028200e403181a3066a02ac04c83b30c46019c4804013800e000c04480190022177c2f08013129a050401a81a3036624e433288f2806b006c6fd85df0bc2050404081a303660a6401f88f28027022400285af000e006c00880031bf60064138806900d6187c3138beb0d0a004c4a9893f058a087c031833501560ecc1df80e500b1004e00d8dfb00d6188431685df0bc2004c49480531972068c0a04013803637ec03586210c5a187c5f5801b0bbe17840a081a30026199404a809b00f2162449b40138bbe17840a081b311ca087c031833501560efc02c4007800a006c00880031bf6022400c85df0bc209f400980350c4218b400380ed03462a2c0d98c0511d60a646e54007806a189c3428011003202240018005003609f40098001058a37ec02a85df0bc2001c1778299180a2a2a01ac011003202240018005003609f40098dfb0bbe17846e6806b18e223ac01a814300be118a009c01b1bf601542fd85e10b9a0574638861f0c4e1a1400983b3079a3a7413981fb12ee00042d782c512fa0bbc13d805d053225ec28d8c0508ee066c58189088027189c3428235003637ec00985e100020b141778027006e2a1c40a403789ae282c43e402796da0182009c61f17d608d402a82e9000e0784000801300c21ccc1294013950e17242e785e1077228ac1c4881f069627f4429400785d20bac31386850c3e25dc48b85af023632844be897b04f625ba002c01b0022000c6fd8055011200642f08075000a009c13e89770002245c1628117006e0574003801317f900de00d8e9d12ee01cc48b4027800a178403a801b0022000c6fd8089003200dc162802707660d6c179812d0d02308c0c389fc804f022400880190006001401b80270c6e0cd4031803b012e01ce0398b6d1101025e138890e80e70b1402a8117076a2eec2fd802503da158445b403b84e224e2013c089002200640018005006e0b1400d8dfb02ba0d7c638861f0c4e1a14178812d0076248458280731776009a039c5e100ea2fac292855b13fa178403a85df046e) (ReplayFast.packedGroup 6 0x62017c0010026282c00c80aa803f00cc14a8c1d0b26124c056401980ea005e66f8026800f007405540018006007c01c818f005e000404b8007003a018c0448017017a10bc034803b0132019c00c4017811e00740318089002e004c03480310077075454e4031813212f472b401f800600bc0478097003a018c018801f0ad2022400b80690636014a01cc003003a018c04b8329060e0e0401ac38901ad002e72b8012800f000c00e80630112001c2cb80bd0016004c65e8098805f02cc000c003012a00e401d8529005e00d404c800102f62eca01dc003006a00e42cb80bd002602641f98097012a1ff454140398006001c00980350132165c05e83f301ba03cc04f81030856114201ac0030112002c04b80270006335c04a402f8c1e004400180dd0006025c010cce5004d006e00d80010069006e01c860f001a02c4041817b000e017c00385290162006c04d85ed01ca181200dcb93000d003600e80071bee014401c860f17260002003c0f3000d0006656800300b6048c5918039001a032400d80211cb610b412e802f070201545088001017e265a000cc3100021744087812509e1000602b8c311422009c06c803b006e2b24209800101be0d8201dc255006601641f0807a805f176c2ea85d9021e049427740218072006c06c8cad078a07fc1c082ab0bb617542ec810f193a163200dc0d9019232b40018439091e124421683c503fe0e0415584f8801b000c02d8007164600bc0da8e5b0036284c01080a101ea02b41f283df0851000630a8001001a15dc38f8a548043048c57280af01860c8c052401b80062c8c02d802f1cb606d4003801b020a03141ce80af06b239f200dc05b164600bc72d81231422396c591801b022239f42e884f28037095473e4007800e022c06080cb019a033c010801b0076270a003c039007e00ec02e81230056001c2ed80ef07020e1401982dd105d001e035802b0246000c00381030aaa04040da8e5b008602bc4d080331a3a0444090804b0e72015a035c5d70bb21c84081405d81f2042201fc03900b600fc07f801b0206126411d405b85260e141c185d91bb900fe015812300ba06d472d89a10eb600cc1c2805b01de044409084db03be040c02b80f50b1600fc1a0873880bb183c017c1f70a0100ae07880fd0205003e04788990155002e079802f0206048c09b80fd0f01000e00180290016062c0c7802b00ba03b42cc802114ce2ba4007402b8cd6000c18a80a7060e002c0148ca30b3200ac725400b80160a441c1400b8006002c035831b13c101ae0018029010a08040358087144e1754191815b09e502160da80850006396c0358087005200845138a3f0baa086a035c06b000603640fc81db04d204a40568196810f176c4f0406b8212000c005c0291d49000e00580f30522065c0018383011603fc07d860e801701ac08c829113c20e0c2ec83890cf2002c2ce8086823301ac14889e10706039418a831b0712029c043808280d7045403580ed0105017e2948bb300bd01ae0bd806b149e1674528406b82f60e240354115803a029a007c00f0e69006e079801a810710bc041410f81b20324067841081672d5401ec60d016600f405b89ee807b00f40598df481a70cb47068118816700a400e810f06b614940598389023e046c059c127003a004c08681150c1a2afc1e881e100fe04cc0bd80d3034e32ec65e80b28267271c1c04127821e0d6c00e81270232028c1c980a8824f0074292810f06b616fc08fcbb1014504760858604821f04542928e910712047400e86090bda043a08ec1151d22046e1c48ada80ff01fc030411980e60ca208ac2fd05ca00740138115002622646718096822f0adc009411599c601d2087c0b7014501fe03f81aa821b165c01d410b81ca01d2083c0a700c6041c03a810b03c20bac58a855a8217029c53980628213027c0034107814e018c030805103d629cc03a41058a0e14f2003c51d000d040e2908006820310f400340ff8882001a07ec443000d03e6299800681ef14c400340f38326001a078c4cf000d03be2688006813f13240034085810a027a022c1f7008903b64ca82a6817f15a405f40a7814e01d206bcbc7004d029e009829901ae009c2f585650b3e33942bd8bc70e7a16cc16781cb014e0422012c5250a520092011c023000e14a4075c73d004d008e01380230e7903a625180ba814f0e241c68c6301520f4c051409381260192039c30b061201ca037c42f00d10026655806e800b001404580a70066044c00440e79416004e5b6801281cb2db407340e396da047a03fcb6d00fd011e5b6804681c32db46fe40dd96da1f2206dcb6d1a85035e5b6872681ab2db438940d196da218205ecb6d0ff102ee5b6881681672db43ef40ab96da2052054cb6d1025028e5b6881081372db4422409996da200204bcb6d101d02565b68808811f2db43fb408996da1c62041cb6d109902065b6886280fb2db43fa407996da21ba039cb6d105901c65b6886480d32db43f9406596da1f6a031cb6d0fe101865b687d480bf2db4453405d86f6321a02dc191000d00be2618006804b39a4003401b8a3e001a00cc597132a00bc00c801a8027004c4358ba500b5004e00e881f00e2016c00987eb00ba202c0f387cf00be22ec00b8aa9004a214a02ec08300bd004e02f83b300ba018c05d80651146)) (q (ReplayFast.packedGroup 5 0x3c005c325174a038c03e4001800e000400285990126001c0028011002a0ca45d285c50016020200ac007002216641948bf3002e17141f683110962005200bc005064a067c05a40118022001c00280e7013100460188007800e007400081070a4a03aa000c01d0022000400f801700220004053803b003201c200bc0110002005c01140118532003c01b800701a200446174037801a00e401b801705d60edc1c680db0102006600c8bf2806f00e40068b59006d005e01c8017003a00f401f80ab16b2018a01fcba5002d00f600e801700772e940534017807200ec006807d001a005c068403b8072004c013859f145608d404886da807302e40068ba500f100de00e80a880672e9400780d080632e9403840258162001200cc3f3002500266d48005800a0c6c4f080191c96044c0278008803300640024009852233342cc8b230011006618d89e1052233342cc8b2302260124004c2551961001600182910b322c8c00c85d90646164c004838307160014062809d1b7e03f43ad4009852200642ec85990b2634741c58005800a002200cc2910b320d3c3358e0f018e299c1718b7b197e1644002c43b0009003e006800e802b0404233400f801e006404b400f801e0cb400a8011001d0056015800f01320354192804706520cb402085c3061a0c3c00983f1002a009c350873d1b2a28c200cc0e7001d004611b8012801f0074007807500620184008805103d2015c03b80a30bda03ac0f4805703c201d42a2810b0c0e16dc1c48284802300ac018801101ee32d401e40118c1a37dc62580110031003e018800f0c1a004403f400f8062014401980370a9e0094007403780ea15040104033805637dc2a58bef023a01dc2f680a2806300ac05581070a4a37dc03080630e62028c03a872f05d62aa45398051071203dc5d9817b034a06741c3402f864e004a016c2fd01a500ae26084e1004e0fb408b402381762e94040401f80c62e9403e401b80ea018c00d8b590155006e03a810d0046014200cc0e10025003e00c8050801b000c006801d001d00660748074801b006400686c7003500360068d250056006400e8051017601d42518020801b00740068019003e00b401784dd1bed00b600e801f0057004c3b58000803f00040098a0b01c100360958019025e000400f80e70019007e00f84cb000600642b4812f00361bf40ff83670bfa33c402289d9079e26ec216838906f60de421f8231006e1674098401f803204bc00d86fd03fe00ac1b38997005a15ac00f8cf104da0994119401b8b2e006a015c0f30056048c036402f80a22fbc6fb401981660074017400f8002009c009800f1132) (ReplayFast.packedGroup 3 0x2b003a0004001800f0152004c00d80e1056e009a001c1150003039c5d2800900fa000417e8007009a00140018065065a08d4616808d035607840f4805706ce00d41e540098002003c058802c800f00040148007016e0002003c06f064a2e94007807301c60caa001c00700062e940008029000a002c00480208017001c00082fd0741002602684a30101001e017800d00150016002800f004a04b40048235003a27f403a400580f200745d280748003000405c800700022e940028078800f000405c8ba5001e01e2000c001002200cc0034011800e00045d2800501a10006000832d000d000600382350002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24906 : (runProg 6 (evenMask 217) (s24906,get4 s24906 0) p24906).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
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
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h74 h84 h94 h100 h107 h108 h110 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s24906 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5275 u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z797,Z6950,Z797,Z797⟩,Z1756,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5650 u120 120) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1025,(R Z7353 u28 28),Z1025,Z1025⟩,(R u7 Z1995 7),Z3547⟩,⟨⟨(R u71 Z367 71),Z6214,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1222,Z7618,Z1222,Z1222⟩,Z2261,Z4092⟩,⟨⟨Z618,Z6574,Z618,Z618⟩,(R (R Z1496 u94 94) u125 125),(R u117 Z2749 117),(R (R Z4702 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z5410 u115 115) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z817 1),(R Z7000 u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u116 (R u100 Z1856 100) 116),Z3352⟩,⟨⟨Z288,(R (R Z5776 u114 114) u120 120),Z288,Z288⟩,⟨Z1088,(R Z7446 u28 28),Z1088,Z1088⟩,Z2038,Z3651⟩,⟨⟨(R u74 Z467 74),Z6330,(R u74 Z467 74),(R u74 Z467 74)⟩,⟨(R u121 Z1279 121),(R Z7714 u108 108),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2346 u110 110) u125 125),Z4274⟩,⟨⟨Z651,Z6753,Z651,Z651⟩,Z1585,Z2831,Z4799⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5467 u114 114),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z891 84),Z7203,(R u84 Z891 84),(R u84 Z891 84)⟩,(R u117 Z1911 117),Z3390⟩,⟨⟨(R u71 Z318 71),Z5962,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1129,Z7489,Z1129,Z1129⟩,(R u121 (R u107 Z2112 107) 121),Z3754⟩,⟨⟨(R u74 Z489 74),Z6406,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1374,(R Z7760 u28 28),Z1374,Z1374⟩,Z2459,(R Z4358 u120 120)⟩,⟨⟨(R u7 Z716 7),Z6797,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1639,(R u57 Z2945 57),(R Z4866 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5519 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z7266,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,Z1963,Z3475⟩,⟨⟨(R u7 Z335 7),Z6034,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),Z7567,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2183 u108 108) u110 110),Z3997⟩,⟨⟨Z553,(R Z6494 u28 28),Z553,Z553⟩,(R u84 Z1431 84),(R (R Z2506 u108 108) u110 110),Z4560⟩,⟨⟨Z758,Z6863,Z758,Z758⟩,(R u65 Z1694 65),(R u126 (R u121 Z2998 121) 126),(R Z5016 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z5296 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z801,Z6965,Z801,Z801⟩,(R Z1788 u36 36),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5730 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1047 u53 53),Z7364,(R Z1047 u53 53),(R Z1047 u53 53)⟩,(R u71 Z2010 71),Z3608⟩,⟨⟨Z386,(R Z6254 u28 28),Z386,Z386⟩,⟨(R u57 Z1239 57),Z7637,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2308,Z4196⟩,⟨⟨Z625,(R Z6614 u108 108),Z625,Z625⟩,Z1553,(R u117 Z2761 117),(R (R Z4724 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5425 u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z845 65),Z7022,(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R u100 Z1866 100) u108 108),Z3359⟩,⟨⟨Z293,(R (R Z5826 u114 114) u124 124),Z293,Z293⟩,⟨Z1103,Z7455,Z1103,Z1103⟩,(R Z2055 u36 36),Z3689⟩,⟨⟨(R u74 Z476 74),Z6350,(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R Z7735 u28 28),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,(R u63 Z2404 63),(R Z4306 u124 124)⟩,⟨⟨(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),Z6758,(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142)⟩,(R Z1601 u127 127),(R u63 Z2843 63),(R Z4808 u115 115)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z5488 u114 114),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u84 Z902 84),(R Z7223 u108 108),(R u84 Z902 84),(R u84 Z902 84)⟩,Z1925,Z3428⟩,⟨⟨(R u71 Z322 71),Z5978,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),Z7503,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u121 (R u107 Z2121 107) 121),Z3823⟩,⟨⟨Z493,Z6422,Z493,Z493⟩,⟨Z1388,Z7776,Z1388,Z1388⟩,(R (R (R Z2475 u46 46) u64 64) u176 176),Z4372⟩,⟨⟨(R u7 Z723 7),(R Z6814 u108 108),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1652,(R u121 Z2949 121),(R Z4884 u115 115)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z5570 u124 124),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z1007 84),Z7282,(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R Z1972 u110 110),Z3500⟩,⟨⟨(R u7 Z339 7),Z6058,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1191,Z7582,Z1191,Z1191⟩,(R u107 Z2232 107),Z4024⟩,⟨⟨(R u74 Z574 74),Z6510,(R u74 Z574 74),(R u74 Z574 74)⟩,(R Z1443 u124 124),(R u121 (R u117 Z2550 117) 121),(R Z4584 u124 124)⟩,⟨⟨Z771,Z6871,Z771,Z771⟩,(R u65 Z1704 65),(R u57 Z3022 57),(R Z5040 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5325 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z805,Z6986,Z805,Z805⟩,(R u107 (R u100 Z1793 100) 107),Z3317⟩,⟨⟨Z266,(R (R Z5741 u114 114) u124 124),Z266,Z266⟩,⟨(R u117 Z1058 117),Z7405,(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u71 Z2018 71),Z3632⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z6298,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u57 Z1248 57),Z7675,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z4228⟩,⟨⟨Z632,(R Z6698 u108 108),Z632,Z632⟩,(R u63 Z1560 63),(R (R u117 Z2769 117) u125 125),(R Z4749 u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5436,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z856 65),(R Z7178 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1893,Z3376⟩,⟨⟨Z297,(R (R Z5840 u114 114) u120 120),Z297,Z297⟩,⟨Z1114,Z7462,Z1114,Z1114⟩,(R u100 Z2067 100),Z3694⟩,⟨⟨(R u74 Z480 74),Z6366,(R u74 Z480 74),(R u74 Z480 74)⟩,⟨(R u74 Z1328 74),(R Z7745 u28 28),(R u74 Z1328 74),(R u74 Z1328 74)⟩,(R u107 Z2428 107),Z4316⟩,⟨⟨(R u74 Z683 74),Z6773,(R u74 Z683 74),(R u74 Z683 74)⟩,(R Z1605 u127 127),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R Z4824 u124 124)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z5496 u114 114) u120 120),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z940 u20 20),(R Z7244 u108 108),(R Z940 u20 20),(R Z940 u20 20)⟩,(R (R (R Z1945 u46 46) u54 54) u166 166),Z3445⟩,⟨⟨(R u71 Z327 71),Z5994,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),(R Z7522 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 Z2128 121),(R Z3966 u124 124)⟩,⟨⟨(R Z519 u43 43),Z6438,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1392,Z7784,Z1392,Z1392⟩,Z2488,Z4432⟩,⟨⟨(R u71 Z739 71),(R Z6835 u108 108),(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z1656 u94 94),(R u121 Z2955 121),(R (R Z4896 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z5603 u115 115),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z7309,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,Z1977,Z3506⟩,⟨⟨(R u7 Z343 7),Z6074,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1205 u20 20),(R Z7591 u28 28),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R (R u107 Z2237 107) u108 108),(R Z4041 u124 124)⟩,⟨⟨Z580,(R Z6538 u28 28),Z580,Z580⟩,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z4652 u114 114)⟩,⟨⟨Z780,Z6911,Z780,Z780⟩,Z1720,(R u121 (R u107 Z3060 107) 121),(R Z5206 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5380 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z809,(R Z6995 u28 28),Z809,Z809⟩,(R u100 Z1848 100),Z3322⟩,⟨⟨Z270,(R Z5769 u115 115),Z270,Z270⟩,⟨Z1076,(R Z7419 u108 108),Z1076,Z1076⟩,(R u71 Z2023 71),Z3644⟩,⟨⟨(R u65 Z424 65),Z6314,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1271 121),(R Z7694 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2336,(R Z4248 u124 124)⟩,⟨⟨Z646,Z6725,Z646,Z646⟩,Z1580,(R u126 (R u117 Z2807 117) 126),Z4777⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5459 u115 115),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z885 u20 20),Z7195,(R Z885 u20 20),(R Z885 u20 20)⟩,(R u117 Z1900 117),Z3384⟩,⟨⟨(R u7 Z314 7),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1124 u94 94),(R Z7475 u108 108),(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R Z2080 u120 120),Z3729⟩,⟨⟨(R u74 Z485 74),Z6382,(R u74 Z485 74),(R u74 Z485 74)⟩,⟨Z1359,(R (R Z7755 u28 28) u108 108),Z1359,Z1359⟩,(R u107 Z2438 107),Z4332⟩,⟨⟨(R u7 Z707 7),Z6787,(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z4852⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5511,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z945 84),(R (R Z7253 u28 28) u108 108),(R u84 Z945 84),(R u84 Z945 84)⟩,Z1954,Z3469⟩,⟨⟨(R u71 Z331 71),Z6010,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),Z7533,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),Z3988⟩,⟨⟨(R u107 Z538 107),Z6462,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1423,(R Z7793 u108 108),Z1423,Z1423⟩,(R (R Z2501 u108 108) u110 110),(R Z4450 u115 115)⟩,⟨⟨(R u71 Z746 71),(R (R Z6844 u28 28) u108 108),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u1 Z1666 1),(R u121 Z2962 121),(R Z4964 u124 124)⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R Z5632 u114 114),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z7322 u28 28),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,(R u7 Z1987 7),Z3522⟩,⟨⟨(R u71 Z363 71),Z6182,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1210,(R Z7596 u28 28),Z1210,Z1210⟩,(R u107 Z2241 107),Z4064⟩,⟨⟨(R Z597 u108 108),(R (R Z6554 u28 28) u108 108),(R Z597 u108 108),(R Z597 u108 108)⟩,Z1485,(R (R Z2634 u52 52) u179 179),(R Z4668 u124 124)⟩,⟨⟨Z788,Z6926,Z788,Z788⟩,(R u100 Z1739 100),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z5266 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5290 u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z798,Z6953,Z798,Z798⟩,(R Z1763 u114 114),(R u63 Z3231 63)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5712 u115 115),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1028,(R Z7356 u28 28),Z1028,Z1028⟩,(R u7 Z1996 7),Z3548⟩,⟨⟨(R u71 Z368 71),Z6222,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1225 84),(R Z7619 u108 108),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R (R Z2264 u36 36) u43 43),(R Z4115 u124 124)⟩,⟨⟨Z620,Z6578,Z620,Z620⟩,(R (R Z1497 u94 94) u125 125),(R u117 Z2751 117),(R (R Z4704 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z5415 u120 120) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z819 1),Z7001,(R u1 Z819 1),(R u1 Z819 1)⟩,(R u100 Z1857 100),Z3353⟩,⟨⟨Z290,(R (R Z5777 u114 114) u124 124),Z290,Z290⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z7447 u28 28),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,Z2044,Z3661⟩,⟨⟨(R u74 Z469 74),(R Z6334 u108 108),(R u74 Z469 74),(R u74 Z469 74)⟩,⟨(R u121 Z1280 121),(R Z7719 u108 108),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2347 u125 125),Z4288⟩,⟨⟨Z652,(R Z6754 u28 28),Z652,Z652⟩,Z1590,(R u63 Z2833 63),Z4800⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5468 u115 115),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z892 84),Z7209,(R u84 Z892 84),(R u84 Z892 84)⟩,(R u117 Z1914 117),Z3422⟩,⟨⟨(R u71 Z319 71),Z5966,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1132 7),(R Z7491 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u121 Z2115 121),Z3756⟩,⟨⟨(R u74 Z490 74),(R Z6410 u28 28),(R u74 Z490 74),(R u74 Z490 74)⟩,⟨Z1379,(R (R Z7763 u28 28) u108 108),Z1379,Z1379⟩,Z2461,(R Z4362 u124 124)⟩,⟨⟨(R u7 Z719 7),Z6800,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1640,(R u57 Z2946 57),Z4876⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5540 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1002 84),Z7272,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1966,Z3489⟩,⟨⟨(R u7 Z336 7),Z6042,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1175 71),(R Z7568 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u107 Z2226 107),Z4010⟩,⟨⟨Z555,Z6498,Z555,Z555⟩,Z1432,Z2507,Z4564⟩,⟨⟨Z761,(R Z6865 u108 108),Z761,Z761⟩,(R u65 Z1695 65),Z3018,(R Z5018 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5301 u114 114) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z802,Z6973,Z802,Z802⟩,(R (R Z1789 u36 36) u43 43),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5733 u115 115),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1049 u53 53),Z7383,(R Z1049 u53 53),(R Z1049 u53 53)⟩,(R u71 Z2012 71),Z3609⟩,⟨⟨Z387,Z6258,Z387,Z387⟩,⟨(R u57 Z1242 57),(R Z7646 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2310,Z4212⟩,⟨⟨Z628,(R Z6638 u108 108),Z628,Z628⟩,Z1554,(R u117 Z2764 117),Z4741⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5426 u115 115),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z847 65),(R Z7023 u108 108),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1871,Z3372⟩,⟨⟨Z294,(R (R Z5830 u115 115) u124 124),Z294,Z294⟩,⟨Z1105,Z7456,Z1105,Z1105⟩,(R u100 Z2057 100),Z3690⟩,⟨⟨(R u74 Z477 74),Z6354,(R u74 Z477 74),(R u74 Z477 74)⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R Z7737 u28 28) u108 108),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩,(R u63 Z2409 63),(R Z4307 u124 124)⟩,⟨⟨(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),Z6764,(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142)⟩,(R Z1602 u127 127),(R Z2848 u53 53),(R Z4810 u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5489 u115 115),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z904 84),Z7227,(R u84 Z904 84),(R u84 Z904 84)⟩,Z1928,Z3430⟩,⟨⟨(R u71 Z324 71),Z5982,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1141 7),Z7506,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u121 (R u107 Z2123 107) 121),Z3854⟩,⟨⟨Z514,Z6426,Z514,Z514⟩,⟨Z1389,(R Z7778 u108 108),Z1389,Z1389⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z4402 u115 115)⟩,⟨⟨(R u7 Z725 7),Z6818,(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1653 u94 94),(R u121 Z2951 121),(R Z4886 u120 120)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z5575 u114 114) u124 124),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1008 84),Z7301,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R Z1974 u110 110),Z3501⟩,⟨⟨(R u7 Z340 7),(R Z6062 u28 28),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1197,(R Z7588 u28 28),Z1197,Z1197⟩,(R u107 Z2233 107),(R Z4030 u115 115)⟩,⟨⟨(R u74 Z575 74),Z6514,(R u74 Z575 74),(R u74 Z575 74)⟩,Z1447,(R u121 (R u117 Z2551 117) 121),Z4624⟩,⟨⟨Z774,Z6873,Z774,Z774⟩,Z1706,(R u63 (R u57 Z3029 57) 63),(R (R Z5045 u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5338 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z806,Z6987,Z806,Z806⟩,(R u107 (R u100 Z1796 100) 107),Z3318⟩,⟨⟨Z267,(R (R Z5745 u115 115) u124 124),Z267,Z267⟩,⟨(R u117 Z1064 117),(R Z7413 u28 28),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u71 Z2019 71),Z3633⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z6302,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u121 Z1265 121),(R Z7688 u28 28),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z4245 u124 124)⟩,⟨⟨Z635,Z6717,Z635,Z635⟩,(R u63 Z1566 63),(R (R u117 Z2770 117) u125 125),Z4771⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5437 u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z859,Z7182,Z859,Z859⟩,(R Z1894 u53 53),Z3378⟩,⟨⟨Z298,(R (R Z5841 u114 114) u124 124),Z298,Z298⟩,⟨Z1118,Z7468,Z1118,Z1118⟩,(R u100 Z2069 100),Z3696⟩,⟨⟨(R u74 Z482 74),Z6370,(R u74 Z482 74),(R u74 Z482 74)⟩,⟨(R Z1336 u94 94),(R Z7747 u28 28),(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2429,Z4320⟩,⟨⟨(R u74 Z689 74),Z6780,(R u74 Z689 74),(R u74 Z689 74)⟩,Z1606,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z4832 u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5497 u114 114) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z942 u20 20),(R Z7248 u28 28),(R Z942 u20 20),(R Z942 u20 20)⟩,(R (R (R Z1948 u46 46) u54 54) u166 166),Z3446⟩,⟨⟨(R u71 Z328 71),Z5998,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1149 7),(R Z7525 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2136,Z3976⟩,⟨⟨(R u107 Z526 107),Z6446,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1393,(R Z7787 u108 108),Z1393,Z1393⟩,Z2489,Z4440⟩,⟨⟨(R u71 Z740 71),(R Z6839 u28 28),(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1658 u94 94),(R u121 Z2956 121),(R (R Z4901 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z5606 u124 124),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z7310 u28 28),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,(R u7 Z1981 7),Z3517⟩,⟨⟨(R u7 Z344 7),Z6082,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1207 u20 20),(R Z7592 u28 28),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R (R u107 Z2238 107) u108 108),(R Z4042 u124 124)⟩,⟨⟨(R u74 Z583 74),(R Z6542 u28 28),(R u74 Z583 74),(R u74 Z583 74)⟩,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z4656 u115 115)⟩,⟨⟨Z782,Z6918,Z782,Z782⟩,Z1729,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R Z5220 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5395 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z810,(R Z6996 u28 28),Z810,Z810⟩,(R u116 (R u100 Z1850 100) 116),Z3326⟩,⟨⟨Z271,(R Z5771 u120 120),Z271,Z271⟩,⟨Z1077,Z7428,Z1077,Z1077⟩,Z2030,Z3645⟩,⟨⟨(R u65 Z427 65),Z6318,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1274 121),(R Z7696 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R Z2342 u110 110) u125 125),Z4256⟩,⟨⟨Z647,(R Z6727 u108 108),Z647,Z647⟩,Z1581,(R u126 Z2818 126),(R Z4781 u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5462 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z886 u20 20),Z7196,(R Z886 u20 20),(R Z886 u20 20)⟩,(R u117 Z1903 117),Z3385⟩,⟨⟨(R u7 Z315 7),(R (R (R Z5860 u114 114) u120 120) u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1126 u94 94),Z7476,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2083,Z3732⟩,⟨⟨(R u74 Z486 74),(R Z6386 u108 108),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z7756 u28 28),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,(R u107 Z2440 107),Z4340⟩,⟨⟨(R u7 Z710 7),Z6792,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u57 Z2939 57),(R Z4857 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5514,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z948 84),(R Z7256 u28 28),(R u84 Z948 84),(R u84 Z948 84)⟩,Z1956,Z3470⟩,⟨⟨(R u71 Z332 71),(R Z6014 u108 108),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),Z7546,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),Z3990⟩,⟨⟨Z540,Z6466,Z540,Z540⟩,⟨(R u84 Z1425 84),(R Z7823 u108 108),(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R (R Z2502 u108 108) u110 110),(R Z4458 u120 120)⟩,⟨⟨(R u71 Z748 71),(R Z6847 u28 28),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u1 Z1672 1),(R u121 Z2963 121),(R Z4977 u124 124)⟩⟩,⟨⟨⟨Z194,(R Z5636 u124 124),Z194,Z194⟩,⟨(R u116 (R u84 Z1016 84) 116),Z7326,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,(R u7 Z1990 7),Z3524⟩,⟨⟨(R u71 Z364 71),Z6190,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1213 84),Z7599,(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2254,Z4068⟩,⟨⟨Z599,(R Z6558 u28 28),Z599,Z599⟩,Z1487,(R (R Z2635 u52 52) u179 179),(R (R Z4686 u114 114) u124 124)⟩,⟨⟨Z790,(R Z6936 u28 28),Z790,Z790⟩,(R u100 Z1740 100),(R u126 Z3200 126),Z5270⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5293 u115 115),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z799,Z6959,Z799,Z799⟩,Z1765,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5714 u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1044,(R Z7357 u28 28),Z1044,Z1044⟩,(R u7 Z1997 7),Z3550⟩,⟨⟨(R u71 Z369 71),Z6230,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1232 u120 120),Z7620,(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R (R Z2267 u36 36) u43 43),(R Z4116 u124 124)⟩,⟨⟨Z621,(R Z6586 u108 108),Z621,Z621⟩,(R (R Z1498 u94 94) u125 125),(R u117 Z2757 117),(R (R Z4722 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5421,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z823 1),Z7003,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u116 (R u100 Z1860 100) 116),Z3355⟩,⟨⟨Z291,(R (R Z5781 u115 115) u124 124),Z291,Z291⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z7449 u28 28) u108 108),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R Z2052 u36 36),Z3663⟩,⟨⟨(R u74 Z472 74),Z6338,(R u74 Z472 74),(R u74 Z472 74)⟩,⟨Z1288,Z7720,Z1288,Z1288⟩,Z2401,(R Z4294 u115 115)⟩,⟨⟨Z654,Z6755,Z654,Z654⟩,Z1591,(R u63 Z2834 63),Z4803⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z5471 u124 124),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z895,(R Z7217 u28 28),Z895,Z895⟩,Z1919,Z3425⟩,⟨⟨(R u71 Z320 71),Z5970,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1135 7),Z7495,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u121 Z2117 121),Z3757⟩,⟨⟨(R u74 Z491 74),Z6414,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1384,(R (R Z7765 u28 28) u108 108),Z1384,Z1384⟩,Z2463,(R Z4363 u124 124)⟩,⟨⟨(R u7 Z720 7),(R Z6808 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1642,(R u57 Z2947 57),(R Z4881 u124 124)⟩⟩,⟨⟨⟨Z141,(R Z5549 u124 124),Z141,Z141⟩,⟨(R u116 (R u84 Z1003 84) 116),Z7278,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,Z1969,Z3491⟩,⟨⟨(R u7 Z337 7),Z6046,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1182,Z7572,Z1182,Z1182⟩,(R u107 Z2228 107),Z4012⟩,⟨⟨Z564,Z6502,Z564,Z564⟩,(R u84 Z1434 84),(R u57 Z2509 57),(R Z4582 u124 124)⟩,⟨⟨Z768,Z6869,Z768,Z768⟩,(R u65 Z1698 65),(R u63 (R u57 Z3019 57) 63),(R Z5019 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5305 u115 115) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z803,Z6976,Z803,Z803⟩,(R (R Z1790 u36 36) u43 43),(R u126 Z3306 126)⟩,⟨⟨Z247,(R Z5735 u120 120),Z247,Z247⟩,⟨Z1051,(R Z7384 u108 108),Z1051,Z1051⟩,(R u71 Z2013 71),Z3610⟩,⟨⟨(R u1 Z398 1),Z6270,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1244 57),Z7654,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z4216⟩,⟨⟨Z629,(R Z6658 u108 108),Z629,Z629⟩,(R u63 Z1557 63),(R (R u117 Z2766 117) u125 125),Z4744⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5429 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z849 65),Z7024,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1873,Z3373⟩,⟨⟨Z295,(R (R Z5835 u120 120) u124 124),Z295,Z295⟩,⟨Z1108,(R Z7457 u108 108),Z1108,Z1108⟩,Z2058,Z3691⟩,⟨⟨(R u74 Z478 74),Z6358,(R u74 Z478 74),(R u74 Z478 74)⟩,⟨(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R Z7742 u28 28),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,(R u63 Z2415 63),(R Z4308 u124 124)⟩,⟨⟨(R u74 Z679 74),(R Z6769 u28 28),(R u74 Z679 74),(R u74 Z679 74)⟩,(R Z1603 u127 127),(R (R (R Z2876 u115 115) u120 120) u127 127),(R Z4811 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5492 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z915 u114 114),Z7232,(R Z915 u114 114),(R Z915 u114 114)⟩,Z1931,Z3441⟩,⟨⟨(R u71 Z325 71),Z5986,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1143 7),Z7513,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u121 (R u107 Z2125 107) 121),Z3866⟩,⟨⟨(R Z515 u43 43),Z6430,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1390,Z7782,Z1390,Z1390⟩,(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z4415 u124 124)⟩,⟨⟨(R u71 Z733 71),Z6823,(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1654 u94 94),(R u121 Z2952 121),(R Z4887 u124 124)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z5579 u115 115) u124 124),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z7304,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,(R Z1975 u110 110),Z3503⟩,⟨⟨(R u7 Z341 7),Z6066,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1202,(R Z7589 u28 28),Z1202,Z1202⟩,(R u107 Z2234 107),(R Z4032 u115 115)⟩,⟨⟨Z577,(R Z6518 u108 108),Z577,Z577⟩,Z1461,Z2570,(R Z4643 u124 124)⟩,⟨⟨Z777,(R Z6874 u108 108),Z777,Z777⟩,Z1712,(R u63 (R u57 Z3031 57) 63),(R (R Z5049 u115 115) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5350 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z807,(R Z6992 u28 28),Z807,Z807⟩,(R u100 Z1845 100),Z3319⟩,⟨⟨Z268,(R (R Z5750 u120 120) u124 124),Z268,Z268⟩,⟨(R u117 Z1067 117),Z7417,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u71 Z2021 71),Z3641⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z6306,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u121 Z1268 121),(R Z7691 u28 28),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2332,(R Z4246 u124 124)⟩,⟨⟨Z637,Z6719,Z637,Z637⟩,(R u63 Z1571 63),(R (R u117 Z2771 117) u125 125),Z4773⟩⟩,⟨⟨⟨Z35,(R Z5438 u115 115),Z35,Z35⟩,⟨Z864,Z7189,Z864,Z864⟩,(R Z1895 u53 53),Z3380⟩,⟨⟨(R u7 Z304 7),(R (R Z5845 u115 115) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1121,(R Z7470 u108 108),Z1121,Z1121⟩,Z2071,Z3725⟩,⟨⟨(R u74 Z483 74),Z6374,(R u74 Z483 74),(R u74 Z483 74)⟩,⟨Z1341,(R Z7748 u28 28),Z1341,Z1341⟩,(R u107 Z2432 107),Z4328⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z6783 u28 28),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,Z1614,(R (R (R Z2901 u52 52) u54 54) u184 184),(R Z4836 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5501 u115 115) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z943,(R Z7250 u28 28),Z943,Z943⟩,(R (R (R Z1950 u46 46) u54 54) u166 166),Z3447⟩,⟨⟨(R u71 Z329 71),Z6002,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1158 71),(R Z7528 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2138,Z3984⟩,⟨⟨(R u107 Z529 107),Z6450,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1421,Z7788,Z1421,Z1421⟩,Z2490,Z4441⟩,⟨⟨(R u71 Z742 71),(R Z6841 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1659,(R u121 Z2957 121),(R Z4950 u124 124)⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z5615 u124 124),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u84 Z1013 84),Z7311,(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u7 Z1984 7),Z3519⟩,⟨⟨(R u71 Z361 71),Z6174,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1208 u20 20),(R (R Z7593 u28 28) u108 108),(R Z1208 u20 20),(R Z1208 u20 20)⟩,(R (R u107 Z2239 107) u108 108),Z4056⟩,⟨⟨(R u74 Z584 74),(R Z6546 u28 28),(R u74 Z584 74),(R u74 Z584 74)⟩,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z4666 u124 124)⟩,⟨⟨Z783,Z6921,Z783,Z783⟩,(R Z1734 u36 36),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z5233 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5401 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z811,(R (R Z6997 u28 28) u108 108),Z811,Z811⟩,(R u100 Z1851 100),Z3327⟩,⟨⟨Z285,(R Z5772 u124 124),Z285,Z285⟩,⟨Z1079,Z7438,Z1079,Z1079⟩,Z2032,Z3647⟩,⟨⟨(R u65 Z430 65),Z6322,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1276 121),Z7699,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2344 u110 110) u125 125),Z4260⟩,⟨⟨Z649,Z6748,Z649,Z649⟩,Z1582,Z2825,(R Z4782 u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5465,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z887 u20 20),Z7199,(R Z887 u20 20),(R Z887 u20 20)⟩,(R u117 Z1905 117),Z3386⟩,⟨⟨(R u7 Z316 7),(R (R (R Z5866 u115 115) u120 120) u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1127 u94 94),Z7478,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u57 Z2089 57),Z3750⟩,⟨⟨(R u74 Z487 74),Z6390,(R u74 Z487 74),(R u74 Z487 74)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z7758 u28 28),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,(R Z2451 u127 127),Z4344⟩,⟨⟨(R u7 Z713 7),Z6794,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1637,(R u57 Z2940 57),(R Z4863 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5515 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z969 u115 115),Z7258,(R Z969 u115 115),(R Z969 u115 115)⟩,Z1957,Z3471⟩,⟨⟨(R u71 Z333 71),Z6018,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1169 71),Z7552,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),Z3992⟩,⟨⟨Z546,Z6470,Z546,Z546⟩,⟨Z1426,(R Z7833 u108 108),Z1426,Z1426⟩,(R (R Z2503 u108 108) u110 110),(R Z4547 u124 124)⟩,⟨⟨(R u71 Z749 71),Z6850,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u65 Z1689 65),(R (R u121 Z2964 121) u125 125),(R Z4985 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5641 u114 114) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1017 84),Z7337,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u7 Z1992 7),Z3545⟩,⟨⟨(R u71 Z365 71),(R Z6194 u28 28),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1219 84),(R Z7601 u108 108),(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2255,Z4072⟩,⟨⟨Z609,(R Z6566 u28 28),Z609,Z609⟩,Z1490,(R u117 Z2746 117),(R (R Z4687 u114 114) u124 124)⟩,⟨⟨Z794,Z6940,Z794,Z794⟩,Z1743,(R u126 Z3201 126),(R Z5272 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5295 u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z800,(R Z6961 u28 28),Z800,Z800⟩,(R (R Z1787 u36 36) u43 43),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5715 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1046 u53 53),(R (R Z7358 u28 28) u108 108),(R Z1046 u53 53),(R Z1046 u53 53)⟩,(R u71 Z2007 71),Z3551⟩,⟨⟨(R u71 Z370 71),Z6242,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1235,Z7634,Z1235,Z1235⟩,Z2295,Z4192⟩,⟨⟨Z623,Z6598,Z623,Z623⟩,(R Z1499 u125 125),(R u117 Z2758 117),(R (R Z4723 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5424,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z843 65),Z7016,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u116 (R u100 Z1863 100) 116),Z3357⟩,⟨⟨Z292,(R (R Z5786 u120 120) u124 124),Z292,Z292⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z7452 u28 28),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R Z2053 u36 36),Z3665⟩,⟨⟨(R u74 Z473 74),Z6346,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z7734 u28 28),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,Z2403,(R Z4305 u124 124)⟩,⟨⟨(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),Z6757,(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142)⟩,Z1600,(R u63 Z2842 63),Z4806⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5486 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z901 84),Z7221,(R u84 Z901 84),(R u84 Z901 84)⟩,Z1924,Z3427⟩,⟨⟨(R u71 Z321 71),Z5974,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1137 7),(R Z7502 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u121 Z2119 121),Z3818⟩,⟨⟨(R u74 Z492 74),Z6418,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1386,Z7770,Z1386,Z1386⟩,Z2472,(R Z4364 u124 124)⟩,⟨⟨(R u7 Z722 7),Z6812,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1649,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z4883 u114 114)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5564 u124 124),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z7280,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,(R Z1971 u110 110),Z3498⟩,⟨⟨(R u7 Z338 7),Z6050,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1184,(R Z7578 u28 28),Z1184,Z1184⟩,(R u107 Z2230 107),Z4020⟩,⟨⟨(R u74 Z573 74),Z6506,(R u74 Z573 74),(R u74 Z573 74)⟩,(R u84 Z1437 84),(R u57 Z2515 57),(R Z4583 u124 124)⟩,⟨⟨Z770,(R Z6870 u108 108),Z770,Z770⟩,(R u65 Z1703 65),(R u57 Z3020 57),(R Z5036 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5310 u120 120) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z804,Z6983,Z804,Z804⟩,(R u100 Z1792 100),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨⟨Z263,(R Z5736 u124 124),Z263,Z263⟩,⟨(R u117 Z1056 117),Z7385,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u71 Z2016 71),Z3613⟩,⟨⟨(R u1 Z405 1),Z6294,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 Z1245 57),(R Z7674 u108 108),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z4224⟩,⟨⟨Z631,(R Z6690 u108 108),Z631,Z631⟩,Z1558,(R (R u117 Z2767 117) u125 125),(R Z4745 u114 114)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5433,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),Z7026,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1876,Z3375⟩,⟨⟨Z296,(R (R Z5838 u114 114) u115 115),Z296,Z296⟩,⟨Z1112,Z7458,Z1112,Z1112⟩,(R u100 Z2061 100),Z3692⟩,⟨⟨(R u74 Z479 74),(R Z6362 u28 28),(R u74 Z479 74),(R u74 Z479 74)⟩,⟨(R u74 Z1322 74),(R Z7743 u28 28),(R u74 Z1322 74),(R u74 Z1322 74)⟩,(R Z2423 u43 43),Z4314⟩,⟨⟨Z680,Z6770,Z680,Z680⟩,(R Z1604 u127 127),Z2888,Z4813⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z5494 u114 114) u115 115),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z938 u20 20),Z7242,(R Z938 u20 20),(R Z938 u20 20)⟩,Z1937,Z3443⟩,⟨⟨(R u71 Z326 71),(R Z5990 u28 28),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1146 7),Z7516,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 Z2126 121),Z3868⟩,⟨⟨(R Z518 u43 43),(R Z6434 u108 108),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1391,(R Z7783 u108 108),Z1391,Z1391⟩,(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z4416 u124 124)⟩,⟨⟨(R u71 Z736 71),Z6833,(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1655 u94 94),(R u121 Z2953 121),(R (R Z4892 u114 114) u124 124)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z5584 u120 120) u124 124),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z1010 84),Z7308,(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R Z1976 u110 110),Z3505⟩,⟨⟨(R u7 Z342 7),Z6070,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1203 u20 20),(R Z7590 u28 28),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R (R u107 Z2236 107) u108 108),(R Z4040 u120 120)⟩,⟨⟨Z578,(R Z6534 u28 28),Z578,Z578⟩,Z1464,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z4644 u124 124)⟩,⟨⟨Z779,Z6905,Z779,Z779⟩,Z1718,(R u57 Z3033 57),(R (R Z5054 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5371 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z808,(R Z6993 u28 28),Z808,Z808⟩,(R u116 (R u100 Z1847 100) 116),Z3321⟩,⟨⟨Z269,(R Z5768 u114 114),Z269,Z269⟩,⟨Z1070,Z7418,Z1070,Z1070⟩,(R u71 Z2022 71),Z3642⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z6310 u28 28),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u121 Z1270 121),(R (R Z7693 u28 28) u108 108),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2334,(R Z4247 u124 124)⟩,⟨⟨Z641,Z6720,Z641,Z641⟩,Z1574,(R u126 (R u117 Z2806 117) 126),Z4774⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5441 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z882,(R Z7192 u28 28),Z882,Z882⟩,(R Z1897 u53 53),Z3382⟩,⟨⟨(R u7 Z305 7),(R (R Z5850 u120 120) u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1123 u94 94),Z7474,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u100 Z2074 100),Z3727⟩,⟨⟨(R u74 Z484 74),Z6378,(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1358,(R Z7754 u28 28),Z1358,Z1358⟩,(R u107 Z2434 107),Z4330⟩,⟨⟨Z705,Z6786,Z705,Z705⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2902 u54 54) u64 64) u184 184),Z4849⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5506 u120 120) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z944 84),(R Z7251 u28 28),(R u84 Z944 84),(R u84 Z944 84)⟩,Z1951,Z3449⟩,⟨⟨(R u71 Z330 71),Z6006,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),(R Z7530 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3986⟩,⟨⟨(R u107 Z535 107),(R Z6454 u28 28),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u84 Z1422 84),(R Z7791 u108 108),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2500,Z4444⟩,⟨⟨(R u71 Z745 71),(R Z6842 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u1 Z1663 1),(R u121 Z2961 121),Z4956⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R Z5630 u124 124),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z7314,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,(R u7 Z1986 7),Z3521⟩,⟨⟨(R u71 Z362 71),Z6178,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1209 84),(R Z7594 u28 28),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R (R u107 Z2240 107) u108 108),Z4060⟩,⟨⟨Z589,(R Z6550 u28 28),Z589,Z589⟩,Z1484,Z2632,(R Z4667 u124 124)⟩,⟨⟨Z787,(R Z6922 u28 28),Z787,Z787⟩,(R Z1735 u36 36),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z5245 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5406 u114 114) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z814 1),(R Z6998 u28 28),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u116 (R u100 Z1854 100) 116),Z3351⟩,⟨⟨Z287,(R (R Z5774 u114 114) u115 115),Z287,Z287⟩,⟨Z1082,(R Z7444 u28 28),Z1082,Z1082⟩,Z2033,Z3649⟩,⟨⟨(R u65 Z431 65),Z6326,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),(R Z7701 u108 108),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2345 u110 110) u125 125),Z4264⟩,⟨⟨Z650,Z6749,Z650,Z650⟩,Z1584,(R u63 Z2830 63),(R Z4797 u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5466,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z890 u20 20),Z7201,(R Z890 u20 20),(R Z890 u20 20)⟩,(R u117 Z1909 117),Z3388⟩,⟨⟨(R u7 Z317 7),Z5954,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1128 u94 94),(R Z7485 u108 108),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u57 Z2093 57),Z3753⟩,⟨⟨(R u74 Z488 74),Z6398,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1373,(R (R Z7759 u28 28) u108 108),Z1373,Z1373⟩,Z2454,(R Z4350 u115 115)⟩,⟨⟨(R u7 Z714 7),Z6795,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1638,(R u57 Z2941 57),(R Z4865 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5516 u115 115),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z997 84),Z7259,(R u84 Z997 84),(R u84 Z997 84)⟩,Z1962,Z3472⟩,⟨⟨Z334,Z6026,Z334,Z334⟩,⟨(R u71 Z1171 71),Z7554,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u74 Z2171 74),Z3996⟩,⟨⟨Z551,(R Z6478 u108 108),Z551,Z551⟩,⟨(R u84 Z1428 84),Z7841,(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R Z2504 u110 110),(R Z4548 u124 124)⟩,⟨⟨(R u71 Z751 71),(R Z6852 u108 108),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u65 Z1692 65),(R u126 (R u121 Z2997 121) 126),(R Z5010 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5645 u115 115) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,Z7347,Z1023,Z1023⟩,(R u7 Z1993 7),Z3546⟩,⟨⟨(R u71 Z366 71),Z6198,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1220 84),Z7612,(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2258,Z4084⟩,⟨⟨Z615,Z6570,Z615,Z615⟩,(R (R Z1495 u94 94) u125 125),(R u117 Z2748 117),(R (R Z4688 u114 114) u124 124)⟩,⟨⟨Z796,(R Z6949 u28 28),Z796,Z796⟩,(R u100 Z1749 100),(R u126 Z3204 126),(R Z5274 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24906 ok24906)
