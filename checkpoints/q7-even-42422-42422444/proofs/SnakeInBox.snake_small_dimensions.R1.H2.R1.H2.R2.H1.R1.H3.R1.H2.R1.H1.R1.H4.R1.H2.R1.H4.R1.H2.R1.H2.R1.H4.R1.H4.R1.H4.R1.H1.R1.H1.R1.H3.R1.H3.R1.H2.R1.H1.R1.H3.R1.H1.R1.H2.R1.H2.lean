import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s30784 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 963869285364187188) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 8265042159511796252716) (lf 1368103) (lf 1368103)) (node (lf 48933703852101) (lf 1080973869248512072) (lf 48933703852101) (lf 48933703852101)) (node (lf 2056439) (lf 7305586267904576503816) (lf 2056439) (lf 2056439))) (node (node (lf 1400971) (lf 1035937874518523976) (lf 1400971) (lf 1400971)) (node (lf 11879702699) (lf 9150485879449511854132) (lf 11879702699) (lf 11879702699)) (node (lf 132506252353743) (lf 1035945569153761366) (lf 132506252353743) (lf 132506252353743)) (node (lf 3547567) (lf 101164465717260) (lf 3547567) (lf 3547567))) (node (node (lf 3556941843) (lf 8486276978811053899804) (lf 3556941843) (lf 3556941843)) (node (lf 846776247694688404) (lf 8265105215404137693238) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 794701) (lf 1130496974890811412) (lf 794701) (lf 794701)) (node (lf 3440955) (lf 828753601236353050) (lf 3440955) (lf 3440955))) (node (node (lf 2214846487) (lf 8412679153700431380508) (lf 2214846487) (lf 2214846487)) (node (lf 175926223028256) (lf 1026943867054456890) (lf 175926223028256) (lf 175926223028256)) (node (lf 13208400238163494748198) (lf 1130511270018580522) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3424633) (lf 891817192172601406) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1597575) (lf 1026920779659116598) (lf 1597575) (lf 1597575)) (node (lf 12416508041) (lf 1035922479141044268) (lf 12416508041) (lf 12416508041)) (node (lf 50033081294923) (lf 8486511190180933402696) (lf 50033081294923) (lf 50033081294923)) (node (lf 974951) (lf 738665111585325064) (lf 974951) (lf 974951))) (node (node (lf 1187975) (lf 7114162183) (lf 1187975) (lf 1187975)) (node (lf 1369129474381414416) (lf 1035926877187555380) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1728659) (lf 131948912394330) (lf 1728659) (lf 1728659)) (node (lf 3293455) (lf 7453250299084138692628) (lf 3293455) (lf 3293455))) (node (node (lf 819742003734659206) (lf 7379517370382741323804) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 7010591510958326464662) (lf 8486529194683838267446) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008928926440472734) (lf 137998776336406) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3162439) (lf 114361557975072) (lf 3162439) (lf 3162439))) (node (node (lf 4362346527) (lf 1026906484061798428) (lf 4362346527) (lf 4362346527)) (node (lf 5033730115) (lf 900825484630753344) (lf 5033730115) (lf 5033730115)) (node (lf 2040039) (lf 138001998348358) (lf 2040039) (lf 2040039)) (node (lf 123154362793995) (lf 111063023157322) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 4630814725) (lf 126452897726522) (lf 4630814725) (lf 4630814725)) (node (lf 10994520700901422022666) (lf 7896026217641687826484) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 5436448837) (lf 125351037190220) (lf 5436448837) (lf 5436448837)) (node (lf 25233924184) (lf 855758701897170952) (lf 25233924184) (lf 25233924184))) (node (node (lf 2214731789) (lf 1117010364392734806) (lf 2214731789) (lf 2214731789)) (node (lf 16174686353) (lf 1026920777309962294) (lf 16174686353) (lf 16174686353)) (node (lf 103367511405016791359471638) (lf 1117024657037197418) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3195173) (lf 828753600967917590) (lf 3195173) (lf 3195173))) (node (node (lf 1261056275651919880) (lf 1026906483658801180) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1116998273120780468) (lf 1035933474257109050) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 140752589668560) (lf 137999849668640) (lf 140752589668560) (lf 140752589668560)) (node (lf 3490139) (lf 792723700276658212) (lf 3490139) (lf 3490139))) (node (node (lf 15235063971) (lf 8486313016404165951532) (lf 15235063971) (lf 15235063971)) (node (lf 55530236715013) (lf 8265105220901695832128) (lf 55530236715013) (lf 55530236715013)) (node (lf 199018785882154) (lf 1130517868967493702) (lf 199018785882154) (lf 199018785882154)) (node (lf 85767946993675) (lf 891820484265033796) (lf 85767946993675) (lf 85767946993675)))) (node (node (node (lf 1122439) (lf 105560230330379) (lf 1122439) (lf 1122439)) (node (lf 97318390292645) (lf 7379562419573154644020) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972615) (lf 136347495776332) (lf 14966972615) (lf 14966972615)) (node (lf 17249018049) (lf 6493929530858903093260) (lf 17249018049) (lf 17249018049))) (node (node (lf 1812111379) (lf 1080989262411497483) (lf 1812111379) (lf 1812111379)) (node (lf 819754100241744018) (lf 900819987072614454) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 8120901719) (lf 1130525561388253192) (lf 8120901719) (lf 8120901719)) (node (lf 3178801) (lf 7305793441184017317910) (lf 3178801) (lf 3178801))) (node (node (lf 18143888236557) (lf 7896107269240841109532) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362592311) (lf 125351037075514) (lf 4362592311) (lf 4362592311)) (node (lf 1035953273856082082) (lf 1130514568150859812) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391851) (lf 130854233096230) (lf 3391851) (lf 3391851))) (node (node (lf 12148056227) (lf 963864884029112364) (lf 12148056227) (lf 12148056227)) (node (lf 118211393167559) (lf 9150593972437638709312) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175194321) (lf 6493884492663606050824) (lf 16175194321) (lf 16175194321)) (lf 94563100622859)))) (node (node (node (node (lf 286739) (lf 1026919677798285323) (lf 286739) (lf 286739)) (node (lf 1324114369164140550) (lf 94564040409132) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 12101460473106039095364) (lf 8412679177889687191624) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 2056419) (lf 1071939183813246984) (lf 2056419) (lf 2056419))) (node (node (lf 80999653353768227677749252) (lf 1117002667811340360) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11745452199) (lf 1026919677798481972) (lf 11745452199) (lf 11745452199)) (node (lf 1080987069898670280) (lf 1026943867054456922) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 3227913) (lf 675621310113693716) (lf 3227913) (lf 3227913))) (node (node (lf 10537312403) (lf 810733698726395932) (lf 10537312403) (lf 10537312403)) (node (lf 11437512784544503578662) (lf 8855401025763917086774) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1826911) (lf 138004682407956) (lf 1826911) (lf 1826911)) (node (lf 3244351) (lf 936849887898239002) (lf 3244351) (lf 3244351))) (node (node (lf 4228112411) (lf 1008892084881145884) (lf 4228112411) (lf 4228112411)) (node (lf 106115691389105) (lf 1117015860944044090) (lf 106115691389105) (lf 106115691389105)) (node (lf 16577847527) (lf 138000118513706) (lf 16577847527) (lf 16577847527)) (node (lf 3539321) (lf 999903583229689918) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1335443) (lf 1116992772206690358) (lf 1335443) (lf 1335443)) (node (lf 11879620745) (lf 9150593961442522431532) (lf 11879620745) (lf 11879620745)) (node (lf 58829979607107) (lf 1026930673317609544) (lf 58829979607107) (lf 58829979607107)) (node (lf 7986798647) (lf 828755799051681800) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302667) (lf 131948912148491) (lf 1302667) (lf 1302667)) (node (lf 11879702701) (lf 8412724202890844700724) (lf 11879702701) (lf 11879702701)) (node (lf 1720516) (lf 9150612004428334268512) (lf 1720516) (lf 1720516)) (node (lf 3326231) (lf 891794095985967124) (lf 3326231) (lf 3326231))) (node (node (lf 7896026205551422750854) (lf 8264961085922410414108) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651826838) (lf 1035927976967716918) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609909481630) (lf 1130493676758532122) (lf 122609909481630) (lf 122609909481630)) (node (lf 3457353) (lf 104459510726688) (lf 3457353) (lf 3457353))) (node (node (lf 53330676293661) (lf 8855473069064303984668) (lf 53330676293661) (lf 53330676293661)) (node (lf 13624713411) (lf 900825485704495168) (lf 13624713411) (lf 13624713411)) (node (lf 1974501) (lf 138003608961118) (lf 1974501) (lf 1974501)) (node (lf 774704907143184412) (lf 130855843856464) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 13221568645) (lf 131948912001035) (lf 13221568645) (lf 13221568645)) (node (lf 783720904639398026) (lf 819754095341912116) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436465223) (lf 136347495645260) (lf 5436465223) (lf 5436465223)) (node (lf 2105595) (lf 8191246156226359771144) (lf 2105595) (lf 2105595))) (node (node (lf 3288473609) (lf 126450683035659) (lf 3288473609) (lf 3288473609)) (node (lf 3691421747) (lf 1116992771199549494) (lf 3691421747) (lf 3691421747)) (node (lf 135804116066455) (lf 1130488177992351752) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227943) (lf 765694405930991638) (lf 3227943) (lf 3227943))) (node (node (lf 50031738724379) (lf 1116978477548388380) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414164371814563866) (lf 109956263641146) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 17181712592) (lf 138001460477984) (lf 17181712592) (lf 17181712592)) (node (lf 3490145) (lf 101166076330020) (lf 3490145) (lf 3490145))) (node (node (lf 15235113123) (lf 7379517379178834346028) (lf 15235113123) (lf 15235113123)) (node (lf 15369576645) (lf 8855401031261475225664) (lf 15369576645) (lf 15369576645)) (node (lf 15906676909) (lf 138002265997386) (lf 15906676909) (lf 15906676909)) (node (lf 1008892084880637963) (lf 999907975236354118) (lf 1008892084880637963) (lf 1008892084880637963)))) (node (node (node (lf 1122313) (lf 109960491532360) (lf 1122313) (lf 1122313)) (node (lf 95119232770189) (lf 8412580087702768582708) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 1035945568885227606) (lf 1712209) (lf 1712209)) (node (lf 3162371) (lf 765688905285763084) (lf 3162371) (lf 3162371))) (node (node (lf 3422773267) (lf 1117019160485757030) (lf 3422773267) (lf 3422773267)) (node (lf 169328347856916) (lf 900819988146356278) (lf 169328347856916) (lf 169328347856916)) (node (lf 8120901705) (lf 137998104789004) (lf 8120901705) (lf 8120901705)) (node (lf 3309873) (lf 891795195497594902) (lf 3309873) (lf 3309873))) (node (node (lf 2214830093) (lf 8486403079600620503068) (lf 2214830093) (lf 2214830093)) (node (lf 11732417495893935570974) (lf 136347495530554) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1603336999258325028) (lf 1130496976098770982) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375473) (lf 1071971071664193574) (lf 3375473) (lf 3375473))) (node (node (lf 125906229436579) (lf 1116987273641410604) (lf 125906229436579) (lf 125906229436579)) (node (lf 7896134315035445444742) (lf 1035933474525855808) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175177905) (lf 666607513789169672) (lf 16175177905) (lf 16175177905)) (lf 94564040146955)))) (node (node (node (node (lf 1106053) (lf 864791188308672523) (lf 1106053) (lf 1106053)) (node (lf 15503646887) (lf 963864884297777196) (lf 15503646887) (lf 15503646887)) (node (lf 114912455614601) (lf 9150548940839411433544) (lf 114912455614601) (lf 114912455614601)) (node (lf 1859763) (lf 882780298318970888) (lf 1859763) (lf 1859763))) (node (node (lf 95118293049477) (lf 9328869452) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452263) (lf 1116991671688069172) (lf 16040452263) (lf 16040452263)) (node (lf 8855446076609906933904) (lf 1117015860944044122) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3178765) (lf 6272586620770541846548) (lf 3178765) (lf 3178765))) (node (node (lf 12147925125) (lf 7896017197248293535772) (lf 12147925125) (lf 12147925125)) (node (lf 105015777091751) (lf 100062672404534) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510338127) (lf 1130494776001740822) (lf 6510338127) (lf 6510338127)) (node (lf 3408193) (lf 90165859352608) (lf 3408193) (lf 3408193))) (node (node (lf 6375858207) (lf 1080949679992815644) (lf 6375858207) (lf 6375858207)) (node (lf 869299194305118384) (lf 126450951569466) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 131407143297191) (lf 1130507971886301232) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359103) (lf 107764488273988) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1089541) (lf 109960491499578) (lf 1089541) (lf 1089541)) (node (lf 1351817) (lf 1035922479409578028) (lf 1351817) (lf 1351817)) (node (lf 13826089098) (lf 9150666034429723279432) (lf 13826089098) (lf 13826089098)) (node (lf 16577781975) (lf 891813890416492552) (lf 16577781975) (lf 16577781975))) (node (node (lf 1433735) (lf 136348770959436) (lf 1433735) (lf 1433735)) (node (lf 12953460909) (lf 8855473082258443518004) (lf 12953460909) (lf 12953460909)) (node (lf 1761367) (lf 1035953265735155812) (lf 1761367) (lf 1761367)) (node (lf 3244315) (lf 101165136347158) (lf 3244315) (lf 3244315))) (node (node (lf 2214780937) (lf 8855256896282189807644) (lf 2214780937) (lf 2214780937)) (node (lf 136901614297269) (lf 1116992771199942710) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510338081) (lf 138001058578458) (lf 6510338081) (lf 6510338081)) (node (lf 3178833) (lf 108857557303328) (lf 3178833) (lf 3178833))) (node (node (lf 1335331) (lf 9150666010240467468316) (lf 1335331) (lf 1335331)) (node (lf 14161600707) (lf 105559156686912) (lf 14161600707) (lf 14161600707)) (node (lf 16712081609) (lf 1130514569895690302) (lf 16712081609) (lf 16712081609)) (node (lf 864776894657298439) (lf 7305793463174249873470) (lf 864776894657298439) (lf 864776894657298439)))) (node (node (node (lf 11074183301) (lf 105558217064459) (lf 11074183301) (lf 11074183301)) (node (lf 95668988559498) (lf 900818886352912436) (lf 95668988559498) (lf 95668988559498)) (node (lf 6375989319) (lf 1080987063388209228) (lf 6375989319) (lf 6375989319)) (node (lf 2105533) (lf 999873890375893000) (lf 2105533) (lf 2105533))) (node (node (lf 5436219409) (lf 136347495645195) (lf 5436219409) (lf 5436219409)) (node (lf 3959873587) (lf 864791190053584950) (lf 3959873587) (lf 3959873587)) (node (lf 1108003719927611542) (lf 1130496974085505032) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3195179) (lf 891813891356016662) (lf 3195179) (lf 3195179))) (node (node (lf 85232590957989897410068490) (lf 864776896402423836) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953559197) (lf 1026930672914726970) (lf 12953559197) (lf 12953559197)) (node (lf 6778806339) (lf 16845045792) (lf 6778806339) (lf 6778806339)) (node (lf 3424613) (lf 828755801064947750) (lf 3424613) (lf 3424613))) (node (node (lf 55528894275619) (lf 8264961094718503436332) (lf 55528894275619) (lf 55528894275619)) (node (lf 1630279) (lf 1035933474257322048) (lf 1630279) (lf 1630279)) (node (lf 1080995317645164718) (lf 1130525566220091472) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 1080949681804935196) (lf 130855843070032) (lf 1080949681804935196) (lf 1080949681804935196)))) (node (node (node (lf 900799099506311300) (lf 963880280748900424) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130304007577765) (lf 9150449850652492824628) (lf 130304007577765) (lf 130304007577765)) (node (lf 62127843418185) (lf 8412724221582542372950) (lf 62127843418185) (lf 62127843418185)) (node (lf 3252619) (lf 828755799320117260) (lf 3252619) (lf 3252619))) (node (node (lf 12013707411) (lf 6715389547731715719196) (lf 12013707411) (lf 12013707411)) (node (lf 103915996995733) (lf 100061598548022) (lf 103915996995733) (lf 103915996995733)) (node (lf 6107586635) (lf 1130507969470382092) (lf 6107586635) (lf 6107586635)) (node (lf 3424565) (lf 936831191771381782) (lf 3424565) (lf 3424565))) (node (node (lf 103914386186381) (lf 85767947386908) (lf 103914386186381) (lf 103914386186381)) (node (lf 105565935550638) (lf 117654858416186) (lf 105565935550638) (lf 105565935550638)) (node (lf 15906676933) (lf 1130512369261789222) (lf 15906676933) (lf 15906676933)) (node (lf 3482023) (lf 1071961176327831594) (lf 3482023) (lf 3482023))) (node (node (lf 12148056197) (lf 864785692495446060) (lf 12148056197) (lf 12148056197)) (node (lf 8486466157489704943750) (lf 1116998268758081600) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 141303419117745) (lf 5682272789415183171592) (lf 141303419117745) (lf 141303419117745)) (lf 1116987274648551468)))) (node (node (node (node (lf 1597573) (lf 900819985864507403) (lf 1597573) (lf 1597573)) (node (lf 1368229) (lf 963864885371519020) (lf 1368229) (lf 1368229)) (node (lf 13490495625) (lf 109958277054536) (lf 13490495625) (lf 13490495625)) (node (lf 991351) (lf 999873890375434248) (lf 991351) (lf 991351))) (node (node (lf 774704907479523466) (lf 123154631229516) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 35737416605713) (lf 8486466143189543338036) (lf 35737416605713) (lf 35737416605713)) (node (lf 5839151171) (lf 1117018059967332442) (lf 5839151171) (lf 5839151171)) (node (lf 3162383) (lf 765693303332274196) (lf 3162383) (lf 3162383))) (node (node (lf 5838921751) (lf 8486313007608072929308) (lf 5838921751) (lf 5838921751)) (node (lf 105015642742935) (lf 8486511180285328752694) (lf 105015642742935) (lf 105015642742935)) (node (lf 105784551419033653416149022) (lf 1130507970141470742) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3547567) (lf 936845484885409824) (lf 3547567) (lf 3547567))) (node (node (lf 12819095703) (lf 1008892085552283676) (lf 12819095703) (lf 12819095703)) (node (lf 1153027620231119024) (lf 136347495776314) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16712081639) (lf 138000521166896) (lf 16712081639) (lf 16712081639)) (node (lf 3473791) (lf 108863999901766) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1409392645) (lf 123154362794042) (lf 1409392645) (lf 1409392645)) (node (lf 1515657) (lf 819754092120686644) (lf 1515657) (lf 1515657)) (node (lf 5436448843) (lf 117654858416204) (lf 5436448843) (lf 5436448843)) (node (lf 2039929) (lf 999900281473581064) (lf 2039929) (lf 2039929))) (node (node (lf 1695919) (lf 1008923970718318603) (lf 1695919) (lf 1695919)) (node (lf 132504104607917) (lf 100060658876470) (lf 132504104607917) (lf 132504104607917)) (node (lf 48934106488855) (lf 9150666049822886068324) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244321) (lf 6272631657866327261206) (lf 3244321) (lf 3244321))) (node (node (lf 5972959253) (lf 85767007715356) (lf 5972959253) (lf 5972959253)) (node (lf 12953526453) (lf 963875879145439290) (lf 12953526453) (lf 12953526453)) (node (lf 6510223393) (lf 1130517866014703642) (lf 6510223393) (lf 6510223393)) (node (lf 3162451) (lf 828753601907441700) (lf 3162451) (lf 3162451))) (node (node (lf 2886000675) (lf 7379508371979579588652) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 105560230428736) (lf 1613893) (lf 1613893)) (node (lf 1117024664420122824) (lf 138004682752062) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 85771235721244) (lf 936853182003937342) (lf 85771235721244) (lf 85771235721244)))) (node (node (node (lf 73735) (lf 1008911878707740736) (lf 73735) (lf 73735)) (node (lf 24741897609229) (lf 1008905279020417076) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040730831) (lf 126450951569484) (lf 16040730831) (lf 16040730831)) (node (lf 25636552766) (lf 828743704692031500) (lf 25636552766) (lf 25636552766))) (node (node (lf 11879456905) (lf 1080987064931844192) (lf 11879456905) (lf 11879456905)) (node (lf 12148170915) (lf 864791191127326774) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769431) (lf 1130512367248523272) (lf 66526963769431) (lf 66526963769431)) (node (lf 3391789) (lf 130854232965142) (lf 3391789) (lf 3391789))) (node (node (lf 85772310036618) (lf 864776897476165660) (lf 85772310036618) (lf 85772310036618)) (node (lf 1564735) (lf 1117002666804314170) (lf 1564735) (lf 1564735)) (node (lf 15369789635) (lf 1130496975964553252) (lf 15369789635) (lf 15369789635)) (node (lf 3408231) (lf 909828290939273254) (lf 3408231) (lf 3408231))) (node (node (lf 10773348927599370608674) (lf 9150404810258172526636) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 98531217785703672605851654) (lf 8412724209487914467392) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1974385) (lf 138004683014238) (lf 1974385) (lf 1974385)) (lf 819749693805658123))) (node (node (node (lf 352267) (lf 1008916276754251848) (lf 352267) (lf 352267)) (node (lf 8707655931444491223180) (lf 8265042163909842763828) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 101553310987325458780586000) (lf 9150593984532266614870) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3350935) (lf 792710506137124876) (lf 3350935) (lf 3350935))) (node (node (lf 14161207443) (lf 7895981168451274506268) (lf 14161207443) (lf 14161207443)) (node (lf 103915996881045) (lf 100062672289846) (lf 103915996881045) (lf 103915996881045)) (node (lf 12765570287405265141786) (lf 1130525561656688652) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3424567) (lf 130851950755862) (lf 3424567) (lf 3424567))) (node (node (lf 846763051944411276) (lf 85769021128732) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 105015575691422) (lf 126450683035706) (lf 105015575691422) (lf 105015575691422)) (node (lf 1892455) (lf 138004682555430) (lf 1892455) (lf 1892455)) (node (lf 3424627) (lf 101166881636400) (lf 3424627) (lf 3424627))) (node (node (lf 125906229502117) (lf 9150449846254446313516) (lf 125906229502117) (lf 125906229502117)) (node (lf 40136939708425) (lf 1008916274136842312) (lf 40136939708425) (lf 40136939708425)) (node (lf 811091) (lf 6493929528659879837704) (lf 811091) (lf 811091)) (lf 900818890580885556))))) (node (node (node (node (node (lf 286725) (lf 963869285632622644) (lf 286725) (lf 286725)) (node (lf 56628540137507) (lf 8486403088396713525292) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535120437257) (lf 1117002666804346952) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023651) (lf 7674521149379438624776) (lf 2023651) (lf 2023651))) (node (node (lf 1663115) (lf 109960223342664) (lf 1663115) (lf 1663115)) (node (lf 11879702695) (lf 963869282075770932) (lf 11879702695) (lf 11879702695)) (node (lf 132506252353737) (lf 8855473100950141190230) (lf 132506252353737) (lf 132506252353737)) (node (lf 3383707) (lf 7453340366678639755276) (lf 3383707) (lf 3383707))) (node (node (lf 3557007381) (lf 8855211860285916020764) (lf 3557007381) (lf 3557007381)) (node (lf 846777897163456660) (lf 8412679167994082541622) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 794653) (lf 1130507970007253012) (lf 794653) (lf 794653)) (node (lf 3473723) (lf 828755800259641370) (lf 3473723) (lf 3473723))) (node (node (lf 4228128799) (lf 8486466129995403804700) (lf 4228128799) (lf 4228128799)) (node (lf 175926222913568) (lf 1035951066443415610) (lf 175926222913568) (lf 175926222913568)) (node (lf 1612353544697462822) (lf 1130512369530224682) (lf 1612353544697462822) (lf 1612353544697462822)) (node (lf 3449251) (lf 909831590682116158) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1204363) (lf 1035927978913873974) (lf 1204363) (lf 1204363)) (node (lf 1515687) (lf 1080958476085837868) (lf 1515687) (lf 1515687)) (node (lf 58829174317131) (lf 1008916274808094792) (lf 58829174317131) (lf 58829174317131)) (node (lf 974935) (lf 828753600028393480) (lf 974935) (lf 974935))) (node (node (lf 1302673) (lf 7114162187) (lf 1302673) (lf 1302673)) (node (lf 1369155862660481040) (lf 98963160776756) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 14430134467) (lf 136347495776346) (lf 14430134467) (lf 14430134467)) (node (lf 3326223) (lf 855785094202769428) (lf 3326223) (lf 3326223))) (node (node (lf 963857191810515078) (lf 819740899189112860) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9076653869361651925158) (lf 1026920777712959542) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123160269340830) (lf 1130525562327777302) (lf 123160269340830) (lf 123160269340830)) (node (lf 3227975) (lf 12348751904) (lf 3227975) (lf 3227975))) (node (node (lf 2214830097) (lf 8855464061865049227292) (lf 2214830097) (lf 2214830097)) (node (lf 5570601027) (lf 8265042170506912530496) (lf 5570601027) (lf 5570601027)) (node (lf 1892553) (lf 138002266783818) (lf 1892553) (lf 1892553)) (node (lf 136348502523915) (lf 130855441203274) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 9463472261) (lf 7114014727) (lf 9463472261) (lf 9463472261)) (node (lf 10994736873683535806474) (lf 819754094268170292) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 44535388872717) (lf 126450683035724) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712130745) (lf 1071961174046130184) (lf 16712130745) (lf 16712130745))) (node (node (lf 3288473613) (lf 123151745499147) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607889) (lf 1035927976698921014) (lf 132504104607889) (lf 132504104607889)) (node (lf 103367511432038389123694614) (lf 1130480481410842632) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3309861) (lf 747680007421476886) (lf 3309861) (lf 3309861))) (node (node (lf 1261056276323024904) (lf 1035913683047759900) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 34638576050203) (lf 105560230330426) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101313232) (lf 138000118136864) (lf 15101313232) (lf 15101313232)) (node (lf 3178845) (lf 855785095276511268) (lf 3178845) (lf 3178845))) (node (node (lf 11476983971) (lf 9150395803058917769260) (lf 11476983971) (lf 11476983971)) (node (lf 11953832472922519257092) (lf 8412679173491640680512) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1630361895557480490) (lf 1130525565549002822) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 85771235835932) (lf 999906875724726340) (lf 85771235835932) (lf 85771235835932)))) (node (node (node (lf 1237127) (lf 1080969472745799744) (lf 1237127) (lf 1237127)) (node (lf 97318390292621) (lf 864790089602433076) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714439) (lf 1117024657037197388) (lf 16040714439) (lf 16040714439)) (node (lf 17248952545) (lf 6272586616372495335436) (lf 17248952545) (lf 17248952545))) (node (node (lf 5570207763) (lf 1117018060974129252) (lf 5570207763) (lf 5570207763)) (node (lf 1482805) (lf 8265042165009354391606) (lf 1482805) (lf 1482805)) (node (lf 66526963769417) (lf 138004682309640) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211569) (lf 882787996242837526) (lf 3211569) (lf 3211569))) (node (node (lf 2214830107) (lf 900805693421453340) (lf 2214830107) (lf 2214830107)) (node (lf 4362592287) (lf 126450682921018) (lf 4362592287) (lf 4362592287)) (node (lf 1876069) (lf 1130517866685792292) (lf 1876069) (lf 1876069)) (node (lf 3441003) (lf 1071961176059396134) (lf 3441003) (lf 3441003))) (node (node (lf 15369281699) (lf 94564040261676) (lf 15369281699) (lf 15369281699)) (node (lf 127008023060679) (lf 1026926275271098432) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175194289) (lf 630578720528236552) (lf 16175194289) (lf 16175194289)) (lf 94567328743468)))) (node (node (node (node (lf 548883) (lf 1026919680415924276) (lf 548883) (lf 548883)) (node (lf 10847144912192639614982) (lf 1008900880974053420) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912455614661) (lf 8486466154184659615816) (lf 114912455614661) (lf 114912455614661)) (node (lf 2056403) (lf 828747002958528520) (lf 2056403) (lf 2056403))) (node (node (lf 81000833945388945089052676) (lf 117656804573260) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819226795) (lf 1035926877187440692) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229322158224) (lf 1035951066443415642) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3260681) (lf 828744804740546580) (lf 3260681) (lf 3260681))) (node (node (lf 12147925139) (lf 7084360458003596869660) (lf 12147925139) (lf 12147925139)) (node (lf 11437512784544503578646) (lf 1008906378532306998) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332690034775) (lf 1130488178931875862) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277119) (lf 101165405241370) (lf 3277119) (lf 3277119))) (node (node (lf 6375596059) (lf 1026906483659063324) (lf 6375596059) (lf 6375596059)) (node (lf 141300197744817) (lf 125351439925306) (lf 141300197744817) (lf 141300197744817)) (node (lf 16040911047) (lf 1130525563669954602) (lf 16040911047) (lf 16040911047)) (node (lf 3187075) (lf 130854635896894) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597587) (lf 105557411708939) (lf 1597587) (lf 1597587)) (node (lf 1450149) (lf 1026915280154820652) (lf 1450149) (lf 1450149)) (node (lf 99739700883462732043010058) (lf 9150611991234194735176) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7986667575) (lf 792708307113869320) (lf 7986667575) (lf 7986667575))) (node (node (lf 1433739) (lf 131950724382796) (lf 1433739) (lf 1433739)) (node (lf 132503030849709) (lf 8486511179185817124916) (lf 132503030849709) (lf 132503030849709)) (node (lf 1720468) (lf 1035951066711900256) (lf 1720468) (lf 1720468)) (node (lf 3490073) (lf 909808494495481876) (lf 3490073) (lf 3490073))) (node (node (lf 2214780949) (lf 8412535038512355262492) (lf 2214780949) (lf 2214780949)) (node (lf 9076653868811560468630) (lf 8855473083357955145782) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 1130494776270176282) (lf 1843297) (lf 1843297)) (node (lf 3162443) (lf 999903577189629984) (lf 3162443) (lf 3162443))) (node (node (lf 4362346513) (lf 9150620974244193681436) (lf 4362346513) (lf 4362346513)) (node (lf 14161584323) (lf 8855337980866691924032) (lf 14161584323) (lf 14161584323)) (node (lf 16711983305) (lf 16846274744) (lf 16711983305) (lf 16711983305)) (node (lf 810733698323546123) (lf 122058139484248) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 10000375941) (lf 136348502523962) (lf 10000375941) (lf 10000375941)) (node (lf 783720904639398026) (lf 8855256909476329340980) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6376005711) (lf 1026943867054456908) (lf 6376005711) (lf 6376005711)) (node (lf 2056429) (lf 1071965572092706824) (lf 2056429) (lf 2056429))) (node (node (lf 5435957257) (lf 131948912263175) (lf 5435957257) (lf 5435957257)) (node (lf 3959857203) (lf 7379562420672666271798) (lf 3959857203) (lf 3959857203)) (node (lf 1108007568553951430) (lf 137997836353544) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3260711) (lf 7305703369191469744150) (lf 3260711) (lf 3260711))) (node (node (lf 85231410240267290920763402) (lf 7379562406379015110684) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414162721943142426) (lf 963880277192015930) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1859683) (lf 138001997414432) (lf 1859683) (lf 1859683)) (node (lf 3514795) (lf 1071961175925178404) (lf 3514795) (lf 3514795))) (node (node (lf 8338730055520019054755) (lf 819749695282135084) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490495621) (lf 9150548936441364922432) (lf 13490495621) (lf 13490495621)) (node (lf 131957302001836) (lf 1130525565817438282) (lf 131957302001836) (lf 131957302001836)) (node (lf 1026906483658555403) (lf 130855171981382) (lf 1026906483658555403) (lf 1026906483658555403)))) (node (node (node (lf 9740205138888510980100) (lf 963880277192015879) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130303739125925) (lf 8486367063997741006900) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843434573) (lf 117654858448982) (lf 62127843434573) (lf 62127843434573)) (node (lf 3187075) (lf 909804095509102604) (lf 3187075) (lf 3187075))) (node (node (lf 5570256915) (lf 136348502524010) (lf 5570256915) (lf 5570256915)) (node (lf 1387137825643986964) (lf 8855337975369133785142) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12691900407449987498056) (lf 1130494775330652172) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3326257) (lf 8191246163922941165590) (lf 3326257) (lf 3326257))) (node (node (lf 10477894764999764770828) (lf 900805694495195164) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115691372719) (lf 117653784674362) (lf 106115691372719) (lf 106115691372719)) (node (lf 195719848296484) (lf 1130500274633703462) (lf 195719848296484) (lf 195719848296484)) (node (lf 3408241) (lf 792726998811541546) (lf 3408241) (lf 3408241))) (node (node (lf 12148121765) (lf 7379562415175108132908) (lf 12148121765) (lf 12148121765)) (node (lf 8486430125394151096454) (lf 8855473088855513284672) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507057660081) (lf 828743704423596040) (lf 132507057660081) (lf 132507057660081)) (lf 94567328858156)))) (node (node (node (node (lf 1138821) (lf 864791193341919286) (lf 1138821) (lf 1138821)) (node (lf 8486322024707295297670) (lf 8265105209906579554348) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512009) (lf 1008916274136957000) (lf 13490512009) (lf 13490512009)) (node (lf 1728691) (lf 891787497707929608) (lf 1728691) (lf 1728691))) (node (node (lf 6346382602072256233604) (lf 123151745384455) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040583343) (lf 963869282344288308) (lf 16040583343) (lf 16040583343)) (node (lf 1080987069898621072) (lf 1035953265466703962) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 3195149) (lf 7305604288900155785236) (lf 3195149) (lf 3195149))) (node (node (lf 810733704834072708) (lf 810733700873879580) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015777091735) (lf 1080963973643976758) (lf 105015777091735) (lf 105015777091735)) (node (lf 6376087639) (lf 1130496975025029142) (lf 6376087639) (lf 6376087639)) (node (lf 3440961) (lf 101166210138144) (lf 3440961) (lf 3440961))) (node (node (lf 10671579287) (lf 1116978477548650524) (lf 10671579287) (lf 10671579287)) (node (lf 9445602264933595545776) (lf 1080990361923141690) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9076870067985174806694) (lf 1130512369932877872) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3383707) (lf 130855038550084) (lf 3383707) (lf 3383707)))) (node (node (node (lf 872488965) (lf 117653516009483) (lf 872488965) (lf 872488965)) (node (lf 12416589961) (lf 9150620983040286703660) (lf 12416589961) (lf 12416589961)) (node (lf 13624688778) (lf 117653784674380) (lf 13624688778) (lf 13624688778)) (node (lf 16577781943) (lf 909828288926007304) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695879) (lf 117653784674311) (lf 1695879) (lf 1695879)) (node (lf 11879686289) (lf 9150666023434607001652) (lf 11879686289) (lf 11879686289)) (node (lf 52232775721043) (lf 9150621013826612281444) (lf 52232775721043) (lf 52232775721043)) (node (lf 3440925) (lf 82469277925398) (lf 3440925) (lf 3440925))) (node (node (lf 5972959255) (lf 9150404801462079504412) (lf 5972959255) (lf 5972959255)) (node (lf 12953526455) (lf 9150666024534118629430) (lf 12953526455) (lf 12953526455)) (node (lf 53332690018385) (lf 1130507970409906202) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211601) (lf 114355115524128) (lf 3211601) (lf 3211601))) (node (node (lf 2617548835) (lf 6715425585324827770924) (lf 2617548835) (lf 2617548835)) (node (lf 15235342531) (lf 1008911876090331200) (lf 15235342531) (lf 15235342531)) (node (lf 2040049) (lf 1130517868430622782) (lf 2040049) (lf 2040049)) (node (lf 864776894657298443) (lf 882809986475393086) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 13221666949) (lf 105562445021248) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 98961147248692) (lf 1417261) (lf 1417261)) (node (lf 14027448523) (lf 1117015860944044108) (lf 14027448523) (lf 14027448523)) (node (lf 1941693) (lf 130851011231752) (lf 1941693) (lf 1941693))) (node (node (lf 9731940489) (lf 136348770959450) (lf 9731940489) (lf 9731940489)) (node (lf 3691405347) (lf 8265006136212335362102) (lf 3691405347) (lf 3691405347)) (node (lf 1108007568553853078) (lf 1130500272620437512) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3244331) (lf 936849887629803542) (lf 3244331) (lf 3244331))) (node (node (lf 711654513434574986) (lf 8265006121918684200988) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12685058221) (lf 1035937872303685690) (lf 12685058221) (lf 12685058221)) (node (lf 7181492323) (lf 138003608223776) (lf 7181492323) (lf 7181492323)) (node (lf 3457381) (lf 7453250308979743342630) (lf 3457381) (lf 3457381))) (node (node (lf 55528894341157) (lf 8412535047308448284716) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687899719) (lf 105560230543424) (lf 56630687899719) (lf 56630687899719)) (node (lf 131957436039342) (lf 138004682899536) (lf 131957436039342) (lf 131957436039342)) (lf 1116978478555529244))) (node (node (node (lf 1138699) (lf 109960223211592) (lf 1138699) (lf 1138699)) (node (lf 130304007577741) (lf 900818886621462580) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192781) (lf 8486511197877514797142) (lf 62128917192781) (lf 62128917192781)) (node (lf 3285391) (lf 7453250294686092181516) (lf 3285391) (lf 3285391))) (node (node (lf 14161191059) (lf 774704901707366428) (lf 14161191059) (lf 14161191059)) (node (lf 99517816152213) (lf 1008906378532192310) (lf 99517816152213) (lf 99517816152213)) (node (lf 6107586587) (lf 1130512367516958732) (lf 6107586587) (lf 6107586587)) (node (lf 3473717) (lf 8191291199919214952470) (lf 3473717) (lf 3473717))) (node (node (lf 103914386137229) (lf 1008892084881031196) (lf 103914386137229) (lf 103914386137229)) (node (lf 105565935550622) (lf 1080981565829988410) (lf 105565935550622) (lf 105565935550622)) (node (lf 15369543845) (lf 1130514568285077542) (lf 15369543845) (lf 15369543845)) (node (lf 3539313) (lf 909820589123387434) (lf 3539313) (lf 3539313))) (node (node (lf 15369412773) (lf 8412580083304722071596) (lf 15369412773) (lf 15369412773)) (node (lf 1646665) (lf 9150666030031676768320) (lf 1646665) (lf 1646665)) (node (lf 9445818464107209818288) (lf 675614713043927048) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 1116987274916986924)))) (node (node (node (node (lf 1138823) (lf 963870384875814966) (lf 1138823) (lf 1138823)) (node (lf 12416589991) (lf 9150548925446248644652) (lf 12416589991) (lf 12416589991)) (node (lf 14027399305) (lf 1080973869248626760) (lf 14027399305) (lf 14027399305)) (node (lf 8121147495) (lf 130851010773000) (lf 8121147495) (lf 8121147495))) (node (node (lf 774704907278172292) (lf 125351037075467) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 62126769446957) (lf 8855401024664405458996) (lf 62126769446957) (lf 62126769446957)) (node (lf 12470404365078690807826) (lf 126450951569498) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3211535) (lf 101165002129428) (lf 3211535) (lf 3211535))) (node (node (lf 84023517546408279781031942) (lf 9150395794262824747036) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505322663) (lf 1008906379203444790) (lf 135802505322663) (lf 135802505322663)) (node (lf 123710025162959) (lf 1130512368188047382) (lf 123710025162959) (lf 123710025162959)) (node (lf 3178821) (lf 96762929217568) (lf 3178821) (lf 3178821))) (node (node (lf 14966579351) (lf 8855446047466539712540) (lf 14966579351) (lf 14966579351)) (node (lf 1153027620096901296) (lf 1117024657037197370) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16175128777) (lf 1130525564072607792) (lf 16175128777) (lf 16175128777)) (node (lf 3539327) (lf 999907981276201030) (lf 3539327) (lf 3539327)))) (node (node (node (lf 2483134469) (lf 123154631229498) (lf 2483134469) (lf 2483134469)) (node (lf 828759099600830600) (lf 7084369478396991160372) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535388921869) (lf 1080981565829988428) (lf 44535388921869) (lf 44535388921869)) (node (lf 206716307161176) (lf 130854232850440) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 7600842271574581133446) (lf 1026938371845161046) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 132503030833297) (lf 963870381587251254) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232641372183) (lf 1080990361923174502) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277089) (lf 6493992586751244533782) (lf 3277089) (lf 3277089))) (node (node (lf 5972860937) (lf 963856087936090140) (lf 5972860937) (lf 5972860937)) (node (lf 136902151184565) (lf 105559156588602) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332287299617) (lf 137999044771866) (lf 53332287299617) (lf 53332287299617)) (node (lf 3359063) (lf 7674593222366639472676) (lf 3359063) (lf 3359063))) (node (node (lf 3422871587) (lf 810742496027377708) (lf 3422871587) (lf 3422871587)) (node (lf 55530236715075) (lf 1080969471202000960) (lf 55530236715075) (lf 55530236715075)) (node (lf 58830516477995) (lf 1130512371275055172) (lf 58830516477995) (lf 58830516477995)) (node (lf 963856091224653852) (lf 1071971073274806334) (lf 963856091224653852) (lf 963856091224653852)))) (node (node (node (lf 188423) (lf 1026926274868150283) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 1026919677798334516) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198023) (lf 1080990361923141708) (lf 13893198023) (lf 13893198023)) (node (lf 210014640521278) (lf 666609716570521612) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 14026940553) (lf 1117015861950873696) (lf 14026940553) (lf 14026940553)) (node (lf 12148170899) (lf 8855301946572114755638) (lf 12148170899) (lf 12148170899)) (node (lf 6510288983) (lf 1130514566271811592) (lf 6510288983) (lf 6510288983)) (node (lf 3440941) (lf 7305766419586253045782) (lf 3440941) (lf 3440941))) (node (node (lf 86871821664394) (lf 8855301932278463594524) (lf 86871821664394) (lf 86871821664394)) (node (lf 35738356244535) (lf 117653516156986) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789603) (lf 1130500274499485732) (lf 15369789603) (lf 15369789603)) (node (lf 3424615) (lf 936849888703545382) (lf 3424615) (lf 3424615))) (node (node (lf 10773348923200854310916) (lf 864785690750566444) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217821732469624815622) (lf 8486511185782886891584) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 24696987728) (lf 5460866824533992112136) (lf 24696987728) (lf 24696987728)) (lf 94561892663303))) (node (node (node (lf 614411) (lf 1008916277022687304) (lf 614411) (lf 614411)) (node (lf 8707709976289488486540) (lf 8412616116499787612212) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 101553901283135817486237712) (lf 8486529212276024311894) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3449251) (lf 855785093665898508) (lf 3449251) (lf 3449251))) (node (node (lf 12013756563) (lf 774704903854850076) (lf 12013756563) (lf 12013756563)) (node (lf 846777897163571364) (lf 1080963973643862070) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 794715) (lf 138004682342412) (lf 794715) (lf 794715)) (node (lf 3522871) (lf 765696601867157530) (lf 3522871) (lf 3522871))) (node (node (lf 103364630315148) (lf 1080949679992700956) (lf 103364630315148) (lf 103364630315148)) (node (lf 1581121) (lf 7114276922) (lf 1581121) (lf 1581121)) (node (lf 65427854647335) (lf 1130500274902138922) (lf 65427854647335) (lf 65427854647335)) (node (lf 3252619) (lf 1071961176730484784) (lf 3252619) (lf 3252619))) (node (node (lf 125905692565637) (lf 900814488574951468) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852103) (lf 1026930672914759752) (lf 48933703852103) (lf 48933703852103)) (node (lf 811059) (lf 828744803935240200) (lf 811059) (lf 811059)) (lf 900818886352863243))))) (node (node (node (node (node (lf 548869) (lf 98965375369268) (lf 548869) (lf 548869)) (node (lf 1324087979878400006) (lf 900814490588217388) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 48933166948361) (lf 963880277460566088) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023635) (lf 675614716802023432) (lf 2023635) (lf 2023635))) (node (node (lf 1155085) (lf 109960491778120) (lf 1155085) (lf 1155085)) (node (lf 12819243183) (lf 98962086920244) (lf 12819243183) (lf 12819243183)) (node (lf 123709085524113) (lf 1080981565830152278) (lf 123709085524113) (lf 123709085524113)) (node (lf 3178761) (lf 891789697939456012) (lf 3178761) (lf 3178761))) (node (node (lf 3556941829) (lf 9150359765465805717532) (lf 3556941829) (lf 3556941829)) (node (lf 1499191) (lf 8486466144289054965814) (lf 1499191) (lf 1499191)) (node (lf 630813) (lf 1130517865612050452) (lf 630813) (lf 630813)) (node (lf 3506491) (lf 7453250302382673575962) (lf 3506491) (lf 3506491))) (node (node (lf 6375612447) (lf 963856089278496796) (lf 6375612447) (lf 6375612447)) (node (lf 106115691421881) (lf 123152416636986) (lf 106115691421881) (lf 106115691421881)) (node (lf 16040911075) (lf 1130514568553513002) (lf 16040911075) (lf 16040911075)) (node (lf 3473785) (lf 936853188446388286) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1335435) (lf 100064887128118) (lf 1335435) (lf 1335435)) (node (lf 1368201) (lf 1116987273641672748) (lf 1368201) (lf 1368201)) (node (lf 58829979623499) (lf 9150593976835685220424) (lf 58829979623499) (lf 58829979623499)) (node (lf 974903) (lf 747672310840082440) (lf 974903) (lf 974903))) (node (node (lf 1433745) (lf 9329000524) (lf 1433745) (lf 1433745)) (node (lf 11216124835161333661712) (lf 1080962874132348980) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14430134419) (lf 1117024657037197402) (lf 14430134419) (lf 14430134419)) (node (lf 3227927) (lf 101165002588180) (lf 3227927) (lf 3227927))) (node (node (lf 963870385950048390) (lf 7896026204447548293148) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653869361651925142) (lf 8855464076158700388406) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123160269275294) (lf 138004682424342) (lf 123160269275294) (lf 123160269275294)) (node (lf 3293511) (lf 122058139484192) (lf 3293511) (lf 3293511))) (node (node (lf 4362346525) (lf 9150611967044938924060) (lf 4362346525) (lf 4362346525)) (node (lf 5033746499) (lf 8412616123096857378880) (lf 5033746499) (lf 5033746499)) (node (lf 16712081637) (lf 138002669437008) (lf 16712081637) (lf 16712081637)) (node (lf 774704906874748956) (lf 114361558040656) (lf 774704906874748956) (lf 774704906874748956)))) (node (node (node (lf 10000343173) (lf 7114014731) (lf 10000343173) (lf 10000343173)) (node (lf 10994736881380184383498) (lf 8264961099116549947444) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1695823) (lf 7114276940) (lf 1695823) (lf 1695823)) (node (lf 17249018041) (lf 7674737322161552801800) (lf 17249018041) (lf 17249018041))) (node (node (lf 5435957261) (lf 123154631229530) (lf 5435957261) (lf 5435957261)) (node (lf 8855301943827497320592) (lf 100062672142390) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 135804653068487) (lf 1130484879457419272) (lf 135804653068487) (lf 135804653068487)) (node (lf 3162407) (lf 6494019608349008805910) (lf 3162407) (lf 3162407))) (node (node (lf 1261056276323008520) (lf 85769020981276) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 1414164371814629418) (lf 1080969471201902650) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 17181712606) (lf 138000520839200) (lf 17181712606) (lf 17181712606)) (node (lf 3277151) (lf 891813892295540772) (lf 3277151) (lf 3277151))) (node (node (lf 15235080355) (lf 819749694074175532) (lf 15235080355) (lf 15235080355)) (node (lf 13490495683) (lf 8486466149786613104704) (lf 13490495683) (lf 13490495683)) (node (lf 16175177957) (lf 138004682817606) (lf 16175177957) (lf 16175177957)) (node (lf 1008892084880637959) (lf 8191291226307494019142) (lf 1008892084880637959) (lf 1008892084880637959)))) (node (node (node (lf 1368199) (lf 1116998269764829248) (lf 1368199) (lf 1368199)) (node (lf 130304007577771) (lf 7896071253637961613364) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040845519) (lf 1008923970718351446) (lf 16040845519) (lf 16040845519)) (node (lf 17248952513) (lf 7453178237092054122508) (lf 17248952513) (lf 17248952513))) (node (node (lf 1812127763) (lf 126452897759334) (lf 1812127763) (lf 1812127763)) (node (lf 29140480991253) (lf 8412616117599299239990) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510288969) (lf 1130485979237498892) (lf 6510288969) (lf 6510288969)) (node (lf 3244337) (lf 1071964473520586774) (lf 3244337) (lf 3244337))) (node (node (lf 15944730714125) (lf 8265042150715703230492) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228341815) (lf 7114162234) (lf 4228341815) (lf 4228341815)) (node (lf 195719848542276) (lf 1130525563267301412) (lf 195719848542276) (lf 195719848542276)) (node (lf 3457387) (lf 891803991590617126) (lf 3457387) (lf 3457387))) (node (node (lf 99517413499043) (lf 94565114003500) (lf 99517413499043) (lf 99517413499043)) (node (lf 127008023044291) (lf 8855464081656258527296) (lf 127008023044291) (lf 127008023044291)) (node (lf 132507191877809) (lf 5534689829625983565832) (lf 132507191877809) (lf 132507191877809)) (lf 963864884028997643)))) (node (node (node (node (lf 548899) (lf 1080962874132037643) (lf 548899) (lf 548899)) (node (lf 12282290339) (lf 1035922479140929580) (lf 12282290339) (lf 12282290339)) (node (lf 13490512069) (lf 963880278534307912) (lf 13490512069) (lf 13490512069)) (node (lf 2056371) (lf 693629115311538184) (lf 2056371) (lf 2056371))) (node (node (lf 81000834017446539126980612) (lf 6040420359) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040452267) (lf 98963160662068) (lf 16040452267) (lf 16040452267)) (node (lf 1080978823360086160) (lf 123152416637018) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3293449) (lf 675621313871790100) (lf 3293449) (lf 3293449))) (node (node (lf 10537312389) (lf 7379508363183486566428) (lf 10537312389) (lf 10537312389)) (node (lf 11437512780695877238806) (lf 1026920777310224438) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510338139) (lf 137998775877654) (lf 6510338139) (lf 6510338139)) (node (lf 3350935) (lf 891797394520850458) (lf 3350935) (lf 3350935))) (node (node (lf 4228112407) (lf 1035913683048022044) (lf 4228112407) (lf 4228112407)) (node (lf 106115557171377) (lf 1080989262411497530) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040911015) (lf 138004682588202) (lf 16040911015) (lf 16040911015)) (node (lf 3219847) (lf 891820490707484740) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597603) (lf 109960223064122) (lf 1597603) (lf 1597603)) (node (lf 12416491657) (lf 8855464070661142249516) (lf 12416491657) (lf 12416491657)) (node (lf 99740291233317385788735498) (lf 1035937872572366920) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712130775) (lf 855785093397463048) (lf 16712130775) (lf 16712130775))) (node (node (lf 1695883) (lf 136348502523980) (lf 1695883) (lf 1695883)) (node (lf 12953460911) (lf 9150593965840568942644) (lf 12953460911) (lf 12953460911)) (node (lf 14094467220) (lf 1080987063388291168) (lf 14094467220) (lf 14094467220)) (node (lf 3162395) (lf 8191264177221939052564) (lf 3162395) (lf 3162395))) (node (node (lf 1543675913) (lf 8486322014807327686684) (lf 1543675913) (lf 1543675913)) (node (lf 106115288719541) (lf 9150620988537844842550) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510338137) (lf 1130496975293464602) (lf 6510338137) (lf 6510338137)) (node (lf 3195211) (lf 891820483057057824) (lf 3195211) (lf 3195211))) (node (node (lf 6510092321) (lf 1080949679992946716) (lf 6510092321) (lf 6510092321)) (node (lf 15235326147) (lf 9150485886046581620800) (lf 15235326147) (lf 15235326147)) (node (lf 2040037) (lf 1130511271360757822) (lf 2040037) (lf 2040037)) (node (lf 819740903416971292) (lf 15973417048) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 11074117765) (lf 136348770959418) (lf 11074117765) (lf 11074117765)) (node (lf 95669055742090) (lf 9150404814656219037748) (lf 95669055742090) (lf 95669055742090)) (node (lf 5302214727) (lf 1035951066443415628) (lf 5302214727) (lf 5302214727)) (node (lf 2056381) (lf 936823495189987336) (lf 2056381) (lf 2056381))) (node (node (lf 3288604689) (lf 131950455947354) (lf 3288604689) (lf 3288604689)) (node (lf 3557187619) (lf 864791189114060854) (lf 3557187619) (lf 3557187619)) (node (lf 999917328870719638) (lf 1130493675550572552) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3309863) (lf 792716003695263766) (lf 3309863) (lf 3309863))) (node (node (lf 85232590831888008332066826) (lf 864776895462899740) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953559221) (lf 109957203165242) (lf 12953559221) (lf 12953559221)) (node (lf 6913040483) (lf 138002265882656) (lf 6913040483) (lf 6913040483)) (node (lf 3375461) (lf 891802892078989348) (lf 3375461) (lf 3375461))) (node (node (lf 1351717) (lf 7896026213243641315372) (lf 1351717) (lf 1351717)) (node (lf 15369543813) (lf 1008911876090445888) (lf 15369543813) (lf 15369543813)) (node (lf 131957436235982) (lf 138004682850378) (lf 131957436235982) (lf 131957436235982)) (node (lf 85771235967004) (lf 1071971074080112714) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 9731907717) (lf 963880280480464968) (lf 9731907717) (lf 9731907717)) (node (lf 130303739125901) (lf 864790091615698996) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843434569) (lf 1080981565830021206) (lf 62127843434569) (lf 62127843434569)) (node (lf 3195139) (lf 738667310608580620) (lf 3195139) (lf 3195139))) (node (node (lf 10134659219) (lf 136348770959466) (lf 10134659219) (lf 10134659219)) (node (lf 169328347742228) (lf 9150485880549023481910) (lf 169328347742228) (lf 169328347742228)) (node (lf 6376087627) (lf 1130496974353940492) (lf 6376087627) (lf 6376087627)) (node (lf 3375413) (lf 1071965573032230934) (lf 3375413) (lf 3375413))) (node (node (lf 86322065875085) (lf 8855337961075482624028) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691372703) (lf 1026938369496236090) (lf 106115691372703) (lf 106115691372703)) (node (lf 15369789637) (lf 138001058676774) (lf 15369789637) (lf 15369789637)) (node (lf 3441009) (lf 101166478983210) (lf 3441009) (lf 3441009))) (node (node (lf 11611185285) (lf 864785691555921964) (lf 11611185285) (lf 11611185285)) (node (lf 8486466154191170060422) (lf 9150620994035402981440) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 17248952529) (lf 7305577260705321746440) (lf 17248952529) (lf 17248952529)) (lf 1008900880973791243)))) (node (node (node (node (lf 1204357) (lf 900819985864507399) (lf 1204357) (lf 1204357)) (node (lf 12416508069) (lf 8412679162496524402732) (lf 12416508069) (lf 12416508069)) (node (lf 14027399365) (lf 1026930672914874440) (lf 14027399365) (lf 14027399365)) (node (lf 1126035161941164210) (lf 936823494652723208) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 702640716170477700) (lf 123154362794060) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8781505959783715651750) (lf 8265105214304626065460) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728595) (lf 125351439925338) (lf 1728595) (lf 1728595)) (node (lf 3244301) (lf 693635712381304852) (lf 3244301) (lf 3244301))) (node (node (lf 1237015) (lf 8264952078723155656732) (lf 1237015) (lf 1237015)) (node (lf 105015642841239) (lf 1116992771199811638) (lf 105015642841239) (lf 105015642841239)) (node (lf 6376054863) (lf 1130500273559961622) (lf 6376054863) (lf 6376054863)) (node (lf 3473729) (lf 91265370996768) (lf 3473729) (lf 3473729))) (node (node (lf 12819095707) (lf 8412724189696705167388) (lf 12819095707) (lf 12819095707)) (node (lf 1153027620231151800) (lf 1117019159478976570) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16711999717) (lf 1130514568956166192) (lf 16711999717) (lf 16711999717)) (node (lf 3408255) (lf 909835988728627270) (lf 3408255) (lf 3408255)))) (node (node (node (lf 2483101701) (lf 9060433978) (lf 2483101701) (lf 2483101701)) (node (lf 1515697) (lf 1080958476085968940) (lf 1515697) (lf 1515697)) (node (lf 113263322349706) (lf 1026938369496236108) (lf 113263322349706) (lf 113263322349706)) (node (lf 16577650871) (lf 936849886690279432) (lf 16577650871) (lf 16577650871))) (node (node (lf 1433759) (lf 117656804606038) (lf 1433759) (lf 1433759)) (node (lf 16174686381) (lf 864791188308705334) (lf 16174686381) (lf 16174686381)) (node (lf 52232775721031) (lf 1080989262411546724) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178785) (lf 999881586956828694) (lf 3178785) (lf 3178785))) (node (node (lf 5972877321) (lf 864776894657544220) (lf 5972877321) (lf 5972877321)) (node (lf 136902151184567) (lf 900825483422728250) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690018337) (lf 1130512368456482842) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244369) (lf 122052099637280) (lf 3244369) (lf 3244369))) (node (node (lf 2885984291) (lf 810742494819418156) (lf 2885984291) (lf 2885984291)) (node (lf 14161633475) (lf 1026926274868248640) (lf 14161633475) (lf 14161633475)) (node (lf 1974473) (lf 138001460691006) (lf 1974473) (lf 1974473)) (node (lf 900805696441352220) (lf 891817185730150462) (lf 900805696441352220) (lf 900805696441352220)))) (node (node (node (lf 13221798021) (lf 963875882433953856) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131685) (lf 963869282075623476) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448519) (lf 1035953265466703948) (lf 14027448519) (lf 14027448519)) (node (lf 140754267504828) (lf 666609712812425228) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 11879456909) (lf 1026943869403299936) (lf 11879456909) (lf 11879456909)) (node (lf 3691405331) (lf 8412580088802280210486) (lf 3691405331) (lf 3691405331)) (node (lf 9076798001593970114710) (lf 138001058430984) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3309867) (lf 101165136805910) (lf 3309867) (lf 3309867))) (node (node (lf 711654513434574986) (lf 8412580074508629049372) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12685058205) (lf 109958276907066) (lf 12685058205) (lf 12685058205)) (node (lf 7181459523) (lf 16846274592) (lf 7181459523) (lf 7181459523)) (node (lf 3539301) (lf 882806693175001126) (lf 3539301) (lf 3539301))) (node (node (lf 55528894275589) (lf 819749697295401004) (lf 55528894275589) (lf 55528894275589)) (node (lf 56630687948871) (lf 1080969471202115648) (lf 56630687948871) (lf 56630687948871)) (node (lf 1080995317645164718) (lf 138003608223832) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1116978478823964700))) (node (node (node (lf 106507) (lf 109960491647048) (lf 106507) (lf 106507)) (node (lf 6936768500368374268044) (lf 7896107282434980642868) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62127843418129) (lf 1008923971389489238) (lf 62127843418129) (lf 62127843418129)) (node (lf 3293443) (lf 765688908372852748) (lf 3293443) (lf 3293443))) (node (node (lf 10403111059) (lf 7379472334386467536924) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447573) (lf 1026920777310109750) (lf 103916265447573) (lf 103916265447573)) (node (lf 6107521051) (lf 1130514566540247052) (lf 6107521051) (lf 6107521051)) (node (lf 3522869) (lf 1071971070590451734) (lf 3522869) (lf 3522869))) (node (node (lf 103364630364308) (lf 1026906483658948636) (lf 103364630364308) (lf 103364630364308)) (node (lf 105565935485086) (lf 123151745499194) (lf 105565935485086) (lf 105565935485086)) (node (lf 130307497435301) (lf 1130517866820010022) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359091) (lf 855785096081817648) (lf 3359091) (lf 3359091))) (node (node (lf 15369281669) (lf 8486367059599694495788) (lf 15369281669) (lf 15369281669)) (node (lf 44535120453701) (lf 963880277192048712) (lf 44535120453701) (lf 44535120453701)) (node (lf 974947) (lf 6051207670890045292552) (lf 974947) (lf 974947)) (lf 864790088797028363)))) (node (node (node (node (lf 1204359) (lf 1008906381149601846) (lf 1204359) (lf 1204359)) (node (lf 11879637129) (lf 1008900880974168108) (lf 11879637129) (lf 11879637129)) (node (lf 936859236700815496) (lf 1117002666804461640) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8121147479) (lf 6272631650169745866760) (lf 8121147479) (lf 8121147479))) (node (node (lf 9961593097067841011718) (lf 125353654517836) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 62125695672337) (lf 1008905279020679220) (lf 62125695672337) (lf 62125695672337)) (node (lf 1761491) (lf 1080990361923141722) (lf 1761491) (lf 1761491)) (node (lf 3244303) (lf 81369766297620) (lf 3244303) (lf 3244303))) (node (node (lf 118209782145171) (lf 819740897981153308) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505322647) (lf 8855446061760190873654) (lf 135802505322647) (lf 135802505322647)) (node (lf 123710025162911) (lf 1130514567211335702) (lf 123710025162911) (lf 123710025162911)) (node (lf 3227973) (lf 104465953177632) (lf 3227973) (lf 3227973))) (node (node (lf 14966841503) (lf 9150593952646429409308) (lf 14966841503) (lf 14966841503)) (node (lf 1597507) (lf 900825483691229248) (lf 1597507) (lf 1597507)) (node (lf 1974503) (lf 138004682637360) (lf 1974503) (lf 1974503)) (node (lf 105562176487435) (lf 130855172767814) (lf 105562176487435) (lf 105562176487435)))) (node (node (node (lf 4630618117) (lf 125351036928011) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 7379517383576880857140) (lf 1400875) (lf 1400875)) (node (lf 5167996997) (lf 1117010363385823308) (lf 5167996997) (lf 5167996997)) (node (lf 25233924214) (lf 7231979435594699227144) (lf 25233924214) (lf 25233924214))) (node (node (lf 1187857) (lf 1026938369496236043) (lf 1187857) (lf 1187857)) (node (lf 12953460881) (lf 100061598400566) (lf 12953460881) (lf 12953460881)) (node (lf 103367511432038939215151174) (lf 1117019159479009382) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293473) (lf 7674584207470803320854) (lf 3293473) (lf 3293473))) (node (node (lf 5972959241) (lf 85767947239452) (lf 5972959241) (lf 5972959241)) (node (lf 16711622837) (lf 1008911876090232890) (lf 16711622837) (lf 16711622837)) (node (lf 12986944728738332016672) (lf 1130525562596212762) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3424599) (lf 7674611236765148987428) (lf 3424599) (lf 3424599))) (node (node (lf 11476967587) (lf 7896017206044386557996) (lf 11476967587) (lf 11476967587)) (node (lf 55530505150531) (lf 1116998268757835840) (lf 55530505150531) (lf 55530505150531)) (node (lf 199018786078794) (lf 138004682801220) (lf 199018786078794) (lf 199018786078794)) (node (lf 963856087935844363) (lf 999903577189843006) (lf 963856087935844363) (lf 963856087935844363)))) (node (node (node (lf 319495) (lf 1035933476472012864) (lf 319495) (lf 319495)) (node (lf 1351106279510458380) (lf 1035926877187293236) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14966972619) (lf 1117019159478976588) (lf 14966972619) (lf 14966972619)) (node (lf 17249018097) (lf 6051207673089068548108) (lf 17249018097) (lf 17249018097))) (node (node (lf 14027202705) (lf 1035953267681312868) (lf 14027202705) (lf 14027202705)) (node (lf 12282388643) (lf 9150449851752004452406) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882121) (lf 1130517864806744072) (lf 66526426882121) (lf 66526426882121)) (node (lf 3457325) (lf 855766398478565398) (lf 3457325) (lf 3457325))) (node (node (lf 1286173) (lf 9150449837458353291292) (lf 1286173) (lf 1286173)) (node (lf 4362592315) (lf 6040420410) (lf 4362592315) (lf 4362592315)) (node (lf 15504007363) (lf 138001058660388) (lf 15504007363) (lf 15504007363)) (node (lf 3457383) (lf 101166210547750) (lf 3457383) (lf 3457383))) (node (node (lf 10773348927599370608644) (lf 900814488306401324) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 98531217821735768226848774) (lf 1008911876761583680) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 24696987696) (lf 6051162634893771505672) (lf 24696987696) (lf 24696987696)) (lf 94561892663307))) (node (node (node (lf 1155211) (lf 1026930675263766600) (lf 1155211) (lf 1155211)) (node (lf 8707709974640019669132) (lf 8486403092794760036404) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 101553901350691461298454544) (lf 1026938369899003990) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3482023) (lf 891813890684928012) (lf 3482023) (lf 3482023))) (node (node (lf 14161240211) (lf 8264916049926136627228) (lf 14161240211) (lf 14161240211)) (node (lf 846777897163571348) (lf 1116992771199696950) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 745549) (lf 1130485979774369812) (lf 745549) (lf 745549)) (node (lf 3359035) (lf 101165404782618) (lf 3359035) (lf 3359035))) (node (node (lf 1302559) (lf 1116978477548535836) (lf 1302559) (lf 1302559)) (node (lf 35738356162593) (lf 131948912263226) (lf 35738356162593) (lf 35738356162593)) (node (lf 1612353544697692230) (lf 138001058709546) (lf 1612353544697692230) (lf 1612353544697692230)) (node (lf 3375481) (lf 891809489148756016) (lf 3375481) (lf 3375481))) (node (node (lf 125906229436549) (lf 7896107278036934131756) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453641) (lf 1035937872303718472) (lf 44535120453641) (lf 44535120453641)) (node (lf 679987) (lf 7010438362724686807048) (lf 679987) (lf 679987)) (lf 98961147199499))))) (node (node (node (node (node (lf 286731) (lf 1008905281637974068) (lf 286731) (lf 286731)) (node (lf 1324114368157466630) (lf 963864884029259820) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 48933703852041) (lf 8265105225299742343240) (lf 48933703852041) (lf 48933703852041)) (node (lf 2023603) (lf 8191029983444245594120) (lf 2023603) (lf 2023603))) (node (node (lf 42334217805837) (lf 1080973870792310856) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040468655) (lf 1008905279020564532) (lf 16040468655) (lf 16040468655)) (node (lf 132506252353681) (lf 1117010363385987158) (lf 132506252353681) (lf 132506252353681)) (node (lf 3211529) (lf 936825694213242892) (lf 3211529) (lf 3211529))) (node (node (lf 99516339626131) (lf 6715425576528734748700) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638307581975) (lf 963870382929657910) (lf 34638307581975) (lf 34638307581975)) (node (lf 1567305452923486236) (lf 1130525562193559572) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3522875) (lf 909828290133966874) (lf 3522875) (lf 3522875))) (node (node (lf 2080595991) (lf 8855401011470265925660) (lf 2080595991) (lf 2080595991)) (node (lf 106115691421873) (lf 1080987063388209210) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504007367) (lf 1130517867088445482) (lf 15504007367) (lf 15504007367)) (node (lf 3506553) (lf 104465953390654) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1597579) (lf 1080963975456096310) (lf 1597579) (lf 1597579)) (node (lf 12416589989) (lf 8855446056262632734764) (lf 12416589989) (lf 12416589989)) (node (lf 58829979639883) (lf 8486529204579442917448) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986798679) (lf 6494019600652427411464) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695889) (lf 131950455947340) (lf 1695889) (lf 1695889)) (node (lf 1369155863667154960) (lf 1116991671688183860) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 14161584277) (lf 8486529217773582450784) (lf 14161584277) (lf 14161584277)) (node (lf 3293463) (lf 7453376399873705295892) (lf 3293463) (lf 3293463))) (node (node (lf 963870386419851398) (lf 819740900128636956) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 9076626847213796245654) (lf 9150611981338590085174) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008928926440472734) (lf 137999044313114) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3342663) (lf 15973416992) (lf 3342663) (lf 3342663))) (node (node (lf 6509830173) (lf 1035913683316555804) (lf 6509830173) (lf 6509830173)) (node (lf 13356277955) (lf 8486403099391829803072) (lf 13356277955) (lf 13356277955)) (node (lf 16175112393) (lf 16845832280) (lf 16175112393) (lf 16175112393)) (node (lf 774704900767711243) (lf 999913478834339920) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 11074084997) (lf 9329000506) (lf 11074084997) (lf 11074084997)) (node (lf 10994736881380117200906) (lf 8412535051706494795828) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5436465227) (lf 131948912263244) (lf 5436465227) (lf 5436465227)) (node (lf 140754200477880) (lf 891787498916200456) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 2214731785) (lf 125353654517850) (lf 2214731785) (lf 2214731785)) (node (lf 1466419) (lf 1080963973643714614) (lf 1466419) (lf 1466419)) (node (lf 122609976533143) (lf 1130485978969063432) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211559) (lf 7453250300183650320406) (lf 3211559) (lf 3211559))) (node (node (lf 1269787) (lf 1080949679992553500) (lf 1269787) (lf 1269787)) (node (lf 1414164371814629402) (lf 1116998268757737530) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 140752589668560) (lf 16845832224) (lf 140752589668560) (lf 140752589668560)) (node (lf 3318163) (lf 936849888569327652) (lf 3318163) (lf 3318163))) (node (node (lf 12013887651) (lf 7084369473998944649260) (lf 12013887651) (lf 12013887651)) (node (lf 15369543875) (lf 963875880487796800) (lf 15369543875) (lf 15369543875)) (node (lf 16175177901) (lf 1130517869235929162) (lf 16175177901) (lf 16175177901)) (node (lf 1008892087498440732) (lf 1071971073811677254) (lf 1008892087498440732) (lf 1008892087498440732)))) (node (node (node (lf 1630343) (lf 109960223096904) (lf 1630343) (lf 1630343)) (node (lf 103915460059301) (lf 864790090541957172) (lf 103915460059301) (lf 103915460059301)) (node (lf 8781650092566125297862) (lf 1026938369496268886) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17248821441) (lf 693631314334793740) (lf 17248821441) (lf 17248821441))) (node (node (lf 3422740499) (lf 1080990363466727526) (lf 3422740499) (lf 3422740499)) (node (lf 169328347856932) (lf 8486403093894271664182) (lf 169328347856932) (lf 169328347856932)) (node (lf 8120967257) (lf 1130488178260787212) (lf 8120967257) (lf 8120967257)) (node (lf 3260721) (lf 7674737329858134196246) (lf 3260721) (lf 3260721))) (node (node (lf 18143888187405) (lf 8412616103305648078876) (lf 18143888187405) (lf 18143888187405)) (node (lf 4228341791) (lf 131948912148538) (lf 4228341791) (lf 4228341791)) (node (lf 195719848542244) (lf 138004682539044) (lf 195719848542244) (lf 195719848542244)) (node (lf 3285391) (lf 936839987864404006) (lf 3285391) (lf 3285391))) (node (node (lf 125905692565667) (lf 1080958476085575724) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023109831) (lf 9150611986836148224064) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175177937) (lf 5682263782215928414216) (lf 16175177937) (lf 16175177937)) (lf 94564040146951)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116991672695062580) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12282355879) (lf 1116987273641558060) (lf 12282355879) (lf 12282355879)) (node (lf 14027399367) (lf 8855401035659521736776) (lf 14027399367) (lf 14027399367)) (node (lf 1859795) (lf 101164196823048) (lf 1859795) (lf 1859795))) (node (node (lf 95118293082253) (lf 6040420363) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226791) (lf 1080962874132234292) (lf 12819226791) (lf 12819226791)) (node (lf 1080987069898670224) (lf 1080987063388209242) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3326217) (lf 8191029990041315360788) (lf 3326217) (lf 3326217))) (node (node (lf 12147990677) (lf 810733699934355484) (lf 12147990677) (lf 12147990677)) (node (lf 101717107957911) (lf 1035927976699183158) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510338135) (lf 1130493676490096662) (lf 6510338135) (lf 6510338135)) (node (lf 3375425) (lf 1071971070858887194) (lf 3375425) (lf 3375425))) (node (node (lf 6375596055) (lf 85769021243420) (lf 6375596055) (lf 6375596055)) (node (lf 141300197695665) (lf 1117018059967332410) (lf 141300197695665) (lf 141300197695665)) (node (lf 16577781959) (lf 138001058758704) (lf 16577781959) (lf 16577781959)) (node (lf 3416479) (lf 936856486981271620) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7158066364012550996100) (lf 109955995090955) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1515685) (lf 9150611975841031946284) (lf 1515685) (lf 1515685)) (node (lf 113263322349706) (lf 1117002666804592712) (lf 113263322349706) (lf 113263322349706)) (node (lf 16712130743) (lf 882806691161735176) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302663) (lf 136347495530507) (lf 1302663) (lf 1302663)) (node (lf 132504104607919) (lf 8486529193584326639668) (lf 132504104607919) (lf 132504104607919)) (node (lf 1605780) (lf 9150666047623862812768) (lf 1605780) (lf 1605780)) (node (lf 3195163) (lf 693636811892932630) (lf 3195163) (lf 3195163))) (node (node (lf 5972877333) (lf 819740901202378780) (lf 5972877333) (lf 5972877333)) (node (lf 12416639157) (lf 1080963973644107830) (lf 12416639157) (lf 12416639157)) (node (lf 6510338129) (lf 1130500273828397082) (lf 6510338129) (lf 6510338129)) (node (lf 3244363) (lf 107758045659168) (lf 3244363) (lf 3244363))) (node (node (lf 87046201075363972919820304) (lf 1116978477548781596) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13624729795) (lf 963875879145537600) (lf 13624729795) (lf 13624729795)) (node (lf 1876169) (lf 1130512370872401982) (lf 1876169) (lf 1876169)) (node (lf 85765799510027) (lf 130856783380574) (lf 85765799510027) (lf 85765799510027)))) (node (node (node (lf 13221601413) (lf 900825487650652224) (lf 13221601413) (lf 13221601413)) (node (lf 94569476931722) (lf 864790088797077556) (lf 94569476931722) (lf 94569476931722)) (node (lf 6375989323) (lf 123152416637004) (lf 6375989323) (lf 6375989323)) (node (lf 2105581) (lf 1071971069650927624) (lf 2105581) (lf 2105581))) (node (node (lf 5436088337) (lf 131950724382810) (lf 5436088337) (lf 5436088337)) (node (lf 3557187603) (lf 7896071254737473241142) (lf 3557187603) (lf 3557187603)) (node (lf 1108007568553951382) (lf 1130494775062216712) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3326247) (lf 855785094336987158) (lf 3326247) (lf 3326247))) (node (node (lf 85232590957989897477251082) (lf 7896071240443822080028) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953559213) (lf 1008916274136809530) (lf 12953559213) (lf 12953559213)) (node (lf 7181475939) (lf 138002668584992) (lf 7181475939) (lf 7181475939)) (node (lf 3391845) (lf 936838888352776228) (lf 3391845) (lf 3391845))) (node (node (lf 29140078338083) (lf 819749696221659180) (lf 29140078338083) (lf 29140078338083)) (node (lf 1026930679425286276) (lf 1026926274868363328) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131957436235950) (lf 138002668650576) (lf 131957436235950) (lf 131957436235950)) (node (lf 1080949679992307723) (lf 999913472794493008) (lf 1080949679992307723) (lf 1080949679992307723)))) (node (node (node (lf 13490069641) (lf 963880277192015883) (lf 13490069641) (lf 13490069641)) (node (lf 97318390243469) (lf 8855301945472603127860) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750395977) (lf 1117010363385856086) (lf 53331750395977) (lf 53331750395977)) (node (lf 3227907) (lf 828753600296828940) (lf 3227907) (lf 3227907))) (node (node (lf 10403094675) (lf 1117024658043895920) (lf 10403094675) (lf 10403094675)) (node (lf 101716973740181) (lf 963870381587398710) (lf 101716973740181) (lf 101716973740181)) (node (lf 6376087579) (lf 1130500272888872972) (lf 6376087579) (lf 6376087579)) (node (lf 3391797) (lf 1071967772055519254) (lf 3391797) (lf 3391797))) (node (node (lf 103914386186389) (lf 963856087936237596) (lf 103914386186389) (lf 103914386186389)) (node (lf 864796144030826654) (lf 1035945568885194810) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 125909316706469) (lf 1130507971215212582) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457393) (lf 7453340383171314171946) (lf 3457393) (lf 3457393))) (node (node (lf 15369347237) (lf 7896071249239915102252) (lf 15369347237) (lf 15369347237)) (node (lf 8486466157489772093574) (lf 1080969471202246720) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16174948529) (lf 666607517547266056) (lf 16174948529) (lf 16174948529)) (lf 94567328989228)))) (node (node (node (node (lf 1335429) (lf 900819990092513334) (lf 1335429) (lf 1335429)) (node (lf 11208532105) (lf 8486466138791496826924) (lf 11208532105) (lf 11208532105)) (node (lf 114912455598217) (lf 1035937872303833160) (lf 114912455598217) (lf 114912455598217)) (node (lf 2023543) (lf 74772696530952) (lf 2023543) (lf 2023543))) (node (node (lf 774698310208405636) (lf 123151745384459) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1450033) (lf 8412679166894570913844) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 1080989262411497562) (lf 6107619411) (lf 6107619411)) (node (lf 3260685) (lf 8191048004439824875540) (lf 3260685) (lf 3260685))) (node (node (lf 3691175955) (lf 8412526031313100505116) (lf 3691175955) (lf 3691175955)) (node (lf 100617327796375) (lf 8412724203990356328502) (lf 100617327796375) (lf 100617327796375)) (node (lf 6376054815) (lf 138001058545686) (lf 6376054815) (lf 6376054815)) (node (lf 3522881) (lf 909820588183601184) (lf 3522881) (lf 3522881))) (node (node (lf 14966579355) (lf 8486511165991677591580) (lf 14966579355) (lf 14966579355)) (node (lf 1153027620231151792) (lf 131948912394298) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1892581) (lf 1130517867491098672) (lf 1892581) (lf 1892581)) (node (lf 3441023) (lf 936857586492899398) (lf 3441023) (lf 3441023)))) (node (node (node (lf 4630585349) (lf 9328869434) (lf 4630585349) (lf 4630585349)) (node (lf 1450121) (lf 9150666019036560490540) (lf 1450121) (lf 1450121)) (node (lf 44535388921925) (lf 1035945568885194828) (lf 44535388921925) (lf 44535388921925)) (node (lf 1117028512710705334) (lf 101164197281800) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1695903) (lf 1008923973335646294) (lf 1695903) (lf 1695903)) (node (lf 106114751766673) (lf 900819985864540214) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232775720983) (lf 1117018059967381604) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211553) (lf 130851950297110) (lf 3211553) (lf 3211553))) (node (node (lf 2214764553) (lf 900805692213379100) (lf 2214764553) (lf 2214764553)) (node (lf 16711622839) (lf 105558217064506) (lf 16711622839) (lf 16711622839)) (node (lf 53332689952801) (lf 1130514567479771162) (lf 53332689952801) (lf 53332689952801)) (node (lf 3342673) (lf 15972630560) (lf 3342673) (lf 3342673))) (node (node (lf 3422855203) (lf 7084360466799689891884) (lf 3422855203) (lf 3422855203)) (node (lf 8338874188302428700867) (lf 1035933474257207360) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2040009) (lf 1130525565012131902) (lf 2040009) (lf 2040009)) (node (lf 900805696709787676) (lf 8191246185913173721150) (lf 900805696709787676) (lf 900805696709787676)))) (node (node (node (lf 1105927) (lf 105562176700480) (lf 1105927) (lf 1105927)) (node (lf 26941055131661) (lf 98962086772788) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966989007) (lf 1117018059967332428) (lf 14966989007) (lf 14966989007)) (node (lf 25636552798) (lf 6272559594774731063308) (lf 25636552798) (lf 25636552798))) (node (node (lf 14026940557) (lf 1035951068658057312) (lf 14026940557) (lf 14026940557)) (node (lf 12282405043) (lf 8486367065097252634678) (lf 12282405043) (lf 12282405043)) (node (lf 53332287348809) (lf 1130507969201946632) (lf 53332287348809) (lf 53332287348809)) (node (lf 3375405) (lf 999900282413105174) (lf 3375405) (lf 3375405))) (node (node (lf 86871888846986) (lf 8486367050803601473564) (lf 86871888846986) (lf 86871888846986)) (node (lf 12684992669) (lf 1080973869248479290) (lf 12684992669) (lf 12684992669)) (node (lf 15504023779) (lf 1130494776941264932) (lf 15504023779) (lf 15504023779)) (node (lf 3359079) (lf 891813892429758502) (lf 3359079) (lf 3359079))) (node (node (lf 10773132750418740527108) (lf 8855256905078282829868) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 98530627489893313900199942) (lf 1116998268757950528) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407076245678) (lf 16846274648) (lf 131407076245678) (lf 131407076245678)) (lf 810742494416699403))) (node (node (node (lf 221195) (lf 1008916274136809479) (lf 221195) (lf 221195)) (node (lf 8707709976289488486564) (lf 900818887560986676) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62128917192777) (lf 8855446079352376918102) (lf 62128917192777) (lf 62128917192777)) (node (lf 3318163) (lf 7453277316283856453644) (lf 3318163) (lf 3318163))) (node (node (lf 12013723795) (lf 774704902915325980) (lf 12013723795) (lf 12013723795)) (node (lf 101716973625493) (lf 1035927976699068470) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232909840411) (lf 1130517865075179532) (lf 52232909840411) (lf 52232909840411)) (node (lf 3359031) (lf 999881586957287446) (lf 3359031) (lf 3359031))) (node (node (lf 103364630364300) (lf 1035913683047907356) (lf 103364630364300) (lf 103364630364300)) (node (lf 864796144030826654) (lf 125351037190202) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1062975421309026468) (lf 1130525563401519142) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3391859) (lf 891813893100847152) (lf 3391859) (lf 3391859))) (node (node (lf 99517413499013) (lf 864785693569187884) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166964805) (lf 109957203198024) (lf 48933166964805) (lf 48933166964805)) (node (lf 974899) (lf 6272568599774962565128) (lf 974899) (lf 974899)) (lf 900818886352863239)))) (node (node (node (node (lf 1335431) (lf 1026920777309929479) (lf 1335431) (lf 1335431)) (node (lf 1450151) (lf 1026915279752085548) (lf 1450151) (lf 1450151)) (node (lf 1663051) (lf 8412724213885960978504) (lf 1663051) (lf 1663051)) (node (lf 8121147447) (lf 6493992579054663139336) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187979) (lf 126450682920971) (lf 1187979) (lf 1187979)) (node (lf 62126769446929) (lf 1026919677798596660) (lf 62126769446929) (lf 62126769446929)) (node (lf 1728707) (lf 1117019159478976602) (lf 1728707) (lf 1728707)) (node (lf 3260687) (lf 828753600833699860) (lf 3260687) (lf 3260687))) (node (node (lf 118209782210711) (lf 7084369465202851627036) (lf 118209782210711) (lf 118209782210711)) (node (lf 135801968320663) (lf 9150593966940080570422) (lf 135801968320663) (lf 135801968320663)) (node (lf 123160269340878) (lf 1130517865746268182) (lf 123160269340878) (lf 123160269340878)) (node (lf 3293509) (lf 108863999754272) (lf 3293509) (lf 3293509))) (node (node (lf 2214846493) (lf 8486529180390187106332) (lf 2214846493) (lf 2214846493)) (node (lf 4765294659) (lf 7896107289032050409536) (lf 4765294659) (lf 4765294659)) (node (lf 16711999689) (lf 138001461477438) (lf 16711999689) (lf 16711999689)) (node (lf 117656804573195) (lf 936859785516154954) (lf 117656804573195) (lf 117656804573195)))) (node (node (node (lf 2483200005) (lf 125353654517818) (lf 2483200005) (lf 2483200005)) (node (lf 58827831877675) (lf 819754093328646196) (lf 58827831877675) (lf 58827831877675)) (node (lf 5167996941) (lf 123151745499212) (lf 5167996941) (lf 5167996941)) (node (lf 206716307161176) (lf 7305766411889671651336) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1140957193) (lf 1035945571099918422) (lf 1140957193) (lf 1140957193)) (node (lf 16174817457) (lf 1008906378532044854) (lf 16174817457) (lf 16174817457)) (node (lf 103367511432038939215151126) (lf 9150666050922397696102) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178789) (lf 738672808166719510) (lf 3178789) (lf 3178789))) (node (node (lf 1261056276323024916) (lf 1008892084880883740) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 16711688377) (lf 1026926274868150330) (lf 16711688377) (lf 16711688377)) (node (lf 141302345490641) (lf 138004682457114) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178841) (lf 765702102512386084) (lf 3178841) (lf 3178841))) (node (node (lf 12013838499) (lf 810742496966901804) (lf 12013838499) (lf 12013838499)) (node (lf 55530505183301) (lf 963875879414054976) (lf 55530505183301) (lf 55530505183301)) (node (lf 199018786078762) (lf 1130514570432561222) (lf 199018786078762) (lf 199018786078762)) (node (lf 85770967400476) (lf 130854635110462) (lf 85770967400476) (lf 85770967400476)))) (node (node (node (lf 581639) (lf 105560230330375) (lf 581639) (lf 581639)) (node (lf 1351104630041640972) (lf 1116991671687921716) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040714443) (lf 131948912394316) (lf 16040714443) (lf 16040714443)) (node (lf 17249018081) (lf 6272568601973985820684) (lf 17249018081) (lf 17249018081))) (node (node (lf 1204243) (lf 125351439925259) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 900819986133090358) (lf 12282388627) (lf 12282388627)) (node (lf 5973401673) (lf 137997836812296) (lf 5973401673) (lf 5973401673)) (node (lf 3522861) (lf 8191210135125922136086) (lf 3522861) (lf 3522861))) (node (node (lf 18143888236565) (lf 900805692481929244) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356211743) (lf 123151745384506) (lf 35738356211743) (lf 35738356211743)) (node (lf 15504007331) (lf 1130507971080994852) (lf 15504007331) (lf 15504007331)) (node (lf 3359083) (lf 999900283486847014) (lf 3359083) (lf 3359083))) (node (node (lf 11611185315) (lf 94563100737580) (lf 11611185315) (lf 11611185315)) (node (lf 98531217821735768159698950) (lf 8855446067257749012544) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 202317723467824) (lf 6272523563778688778248) (lf 202317723467824) (lf 202317723467824)) (lf 900814492802809900))) (node (node (node (lf 1269899) (lf 1026930675532202056) (lf 1269899) (lf 1269899)) (node (lf 8707709976289488437388) (lf 8855337974269622157364) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709085573321) (lf 8855464093750886432854) (lf 123709085573321) (lf 123709085573321)) (node (lf 3514795) (lf 909828289194442764) (lf 3514795) (lf 3514795))) (node (node (lf 1220629) (lf 8412490002516081475612) (lf 1220629) (lf 1220629)) (node (lf 828761849185206420) (lf 963870381855916086) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 745501) (lf 137998641659924) (lf 745501) (lf 745501)) (node (lf 3391803) (lf 84668301180954) (lf 3391803) (lf 3391803))) (node (node (lf 2214846491) (lf 963856088204754972) (lf 2214846491) (lf 2214846491)) (node (lf 175926223028272) (lf 136347495645242) (lf 175926223028272) (lf 175926223028272)) (node (lf 1612353544697692198) (lf 1130507971483648042) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3408249) (lf 936845485422542896) (lf 3408249) (lf 3408249))) (node (node (lf 8412526040113556504708) (lf 900814489514475564) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166964745) (lf 109958276939848) (lf 48933166964745) (lf 48933166964745)) (node (lf 1666396739890462770) (lf 7231799291609604079624) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 98965375254580))))))
set_option maxRecDepth 524288 in
private def p30784 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c483d509d845a36aa84dc2a12022081284cc78b0d89425e840815b04de4236326864920070de48018374a10342040549096a103056c8468d550c9a192c840827d212e066469281312131425e0ad908d050a425a84cc22919c5425e82e8374a12b1e34357508199f6056c8468d5501824204142807504a609841288d67005200b401d906f1a7e058404486910cd61ab484a8375016e06740cc84351bb234946e680e509ee053284ac15b20ba4236326864b04f609fc040828b2119421e0ad864d0c96027c05180a506ea0adc843827b212709fc846c1bd04a1421e0ad80a3014a0dd415b8d9d06f6029c04f825301ae034c2188dd31aaa338c6e6908100b201ec83850858f161c82836c78d0d35056e0ad8daaa0c31934324906082af01fc0ab5065a0da058403e8cfa8d4f1834300806300ca0c9c832415b82b601840588ce3210a35520adcd5502b636741c4837106263494119813119c5056e3398d8d02b609546b386a71aaa08b46719085a10e0664842508786f20c4c842c1311a4941be0ca90588d4f056c3398d8d016a0a146ce82551ace1a9c6aa87e7045a338a3f3c1370262342469280ed02411a9e3398d8d02b60a146ce82551ace0c4c692822d19c60dce0988d5482b7056c83787e706e20dcc0ad906f0fce0dd41478371210619cc6c6860d0c020d6469283270d4e0cdc3118a250cb23f8c7ef506f8fd6182c30080a3033a06640ca8dd91a4a41bc6e6901721091f9e1bd86731b1a056c3f587e7210601e48499096a10b371426a84bb1421056e339815b1b1941e63c98774a0bb0e246d5505186f2400e199839a8ce70204842415ba0060dec0ad9051210601e482e8dd920f2029405580b9051e0a146bc8d9d00ba19ca83cc07906f6018c1bc8305063235e402e81b9040a1b14364866b0ce21b8434e90791b3a421c1505079a1060af46aa90790176111422b809d019e374a83ccd550c9a01f403f8cfb02ee34fc0b087a8a0bb01e40ad806320a2420c834905d06f20c1418c8d7900ba06e410286c90ce21a7404e80bd1aaa03040678cfb1ba601f483c80bb1a7e114c27b8dcca10f02f46ce80c3019233ec671807d0086025a82ec0ab017241e48465003a10e056e82890831a4a056c6ec900306ea02e414585291b1a12c4353c6a701be039482e50039a4a016c828908306f6400c05280ab01720a141458d9d1b1a01e43395003a0a2425a509c0832005056e692805b20a2420c2898a1300f613dc69f807f02b6421406f8d8d0d4e0dec84a909786f20ccc6d5509580fe420c849c0a501720a143398d9c8d4f016c1b88375060a0a3c08d8d790d4e06e410290918cee1b32509c50d0a26142482886490c1618046e68083202e135450984ef1a7e056c0158435211f114c2a3508d9a7e13dc2188dcca1171e543b0c78f0ec14226366809d0cee1a82843c37306e14216145824ca1073554840c17d02fe060469f8d2520ff01fc83c507d8372081283dc3731a4941e607a815a8ce719cc6aa5077854241d604e90738dc21e2c34c507181a20a84370866b0d320274223844920cd19ce06682a10dc21b9c33586730d321aec04e90691bb2149429581af02ba41b40ab8d3ea0df34fc6aa906d0c9a13dc47d817702ea012c04b506d82ba057c0b08d0919f641ae0258092a0d3114422790679b8a405c6e65065815e02c41bc506381461dbe05283788cfb19f43b75061814a036482fc39b06e91a0e30c86830cb1417682c8d3ea0b70f24254505980fe056a7f2c6191fc9415e305860107d60fb423084cea0ab11842a05053862236aa1b9c3131b550dc61b980b506e141460ce81951bb213bc69f46fb8526175c05b83748d031a0437d502fa05e1bf2827d0390d071a0c3c8504d8c32196a815d02b0df9412e31f904985d2411e3bf86ef8f1e1bba33dc7810cf61c4c1bf46838d061df431f44bd8c4e0f4c25e504585ae0bf2821c0ff05d141063178661066a191a81fc6190c7d40f6803802ea077127481a50398c4a196a81bc1ad070140d608784aaa0670e04185870f0def1e4c37b46f18de20e0433d8712a0631e44817c7930dd940b616482e88ef3046418546ab8ef217fa33fc67f0d5540ae3c9877ca053121c2a450278cf61be4185473b8f261cea161c7830de10abe16182af01754096014802b0ac1408e31584db2043046425f42498516092280fc29f03560e0a80ec3c3001e1c6c3c58668a037195c2ed84938f221e4c3b444898912029c249501985e603c408950178106116c1d78434a02b0ce4809c34d05f54046362878b0dc1403e1a78654a01b019c1f5863107d1402e1f585870b1e1852804c0ad016600ba803c1bf03821852802c06708b60fa2801c45d0869400623280ba9fff115c2484ffd8e423fee3c5873089a70a1c2ea44cd89a618142664ff999b613dc6704ff7899e13343188522885f020c1d4842e8a471154033840b074e0faa28fc523016e147a7fac4570a49105e03080db082e01c2217c453085d3fce0fe81e9005d3fc61ab86549fdf0d4432a4fed8c7a159c7f5c77f0e9f1e3c3a74fe98c2618140c9819506493f9e23f848501753f9631e86591fc71df47f0c7930f213f7e30e84e10c7d055607e81549fbb187c31f4fdb893e12840174fd98536177a7ebc2d106b60d127eac1c30512084a7e9c47108ee314a204c3d30811) (ReplayFast.packedGroup 6 0x44e46938a49a25e342a114d12d032a400c8818d8e844f18343008227225a08a45249135229206541938375043e4142524c2291a611bf6311850f0cb51bee37d815a8453089c89682530ce6440c88e81951a4e342c89d8d2c844f2cc41138d91046a2cc46cf4227844e2cc46998253225635fc52486fd0f261bb412a8229226f0b2c1734227966244f4182914904a644ac6bf8d9f044e09546c88233226e335a8a8d0dd1b61453e68c914b82623522895c07f2255089e6cf807f04a6357c116822719ae36448a58cf104ae35fc8a6c1bd049d452e89a8d192266340e0968d02a29344b48a2c19506f144f61828b3104a634cc339912d06f234b40cc8d0b1a4e34c489dd139225f04c46644b3186ca2cc2895c24f049a00a405a9058966344ec1ac8a490dfa1e4c3be82530c9a1834300864906ba2cc48a2807f226a0c9456c8393055a09346be4b3196620ccc19b8a6d17e12cc656c833f166229b630c863c94931834300912b06b244ec1a582d10596451489a835d149244f410a912f06562b62524c60d0c0229b48979015064a2922536c64d0c1a29b456c832f05f545161298d2d0102093c1268017037a02941408d291a5e096c04b8ce6a27744ec8a2822f1a61451e10f8322a28b34a412a8d2f228708d4698513b86ca44ea8a0c64d0c920e5289fc227072d44ee1ac835d227544f689a864d0c1a1804324913ca27744d4326860d0c02192489d913d864a0e5456c513ba26a1934324913b15b208d41cb513b8c1a1804898c223065544ae1a3834905a20b2c114d131045244ac6648d31227308cc1168d2f04aa34a2114cd3319ae44d468c822919e244cc681812b1a9108a612c82571abe08a46c85131a26234cc89bcd49226a04c468c5135832641fa899c07f01de05b40ac5131a25a44ac89883750332342c0988d26a26334c4897c33306722922895d12d032a44ac1ba512d8526056a895c19520fe18343009051057e0ab41c48379064e44a610885cf02b541460ca864d0c92056c1499050a00706543268649052e056c1499002a24f0b441b28346a24b04c40968cfea2470a4c88cc459217f17842e947918f261e4482650b385960d1c37e87930efa18f2830c0a320c13fe67fc8cc8a0bf446414b864d0c9242fc88c90b3052e056c149864d0c1a180432483270332417a890c58b0bad35668668d69040a06cc1188d58a23f119429250b3852e056c32686490736447a3f3c05b1b16360c859818f0fcd447e1b882110df54426228844f221144760cc831306f1446e077906ea0d7028c054906aa233056c1499103222f02dc88ac5d70b3a174a888c06303324442889c5cf0bae176422282a4a2230c4c09050f7a1ee342c0bf8d0ca0db027483686d0a21f361480b8d82a0a70204145824d04a2094c0d89052a21b429c83e510b8ef61b22344c77b0d1144266b990171ae142a602d809d2152046a883c0d1013944163c986fca2070dd41998378a20304c46a650ff87fe372287ec0b706f143ee823863ca1f308e466550f78302061c6935049a09218f2349c78d0d2541d683a82a2a1eb42842f950f384aa35841178da2a1c701f487150f19fc21d32877cdc121c2374283cc5ff20f21d32876c3b9095143ae06b804d012543a603c805d0372431c873c24321cb1b1c3c686d0a14f429c36450e381ae025a870c4612171437e0268096a1bb020c21850db8d321e2c34850d9809e025a86bc07d0086024a861c06300e21934021804502f1428622990c28d4703340648cca8cf31c9c33bc09d0cf21a8a335c6c50d9a19ac33b86850e4a428286ac69d01394286850806aa1a71dec39150d184d20932867c4190951433602e805f1ae1432e10390c983620942863c1b9040d43160678d44a18701f421850c1818e351285ec22d217942fe1cd8370a17b09dc04b50bb80ba081483e81b11af60a2c12850b9898e14a285bcd95202e364a85ad0171b8542ce06f80e520de34b2858cd35202e34da152c2a5013942be04482a10d2642b63c686e2a1571dec35250a98d4a429e3bd869ca14b04c46a342a58d420a94374c6770dd1428e0c3818b1a45428600283d8a13f01dc03c8d2ca12f01f404b50819aba09546be47e78976046a0adc64d0c96056c840807d0fce19c4147909704ee42760e18250a12f19c48418daaa10f102c1e7508387120c441b84671a10619c282ed011054119c63f38d671af206cc02e908100fa421c0ad90971b3a0a141318d8d00f24274338837906ea0c141c482050d921dec353869d0176111404e467182b642041318d8d00f201740ce8dd920d2027434e86710d9241f4182905ca13b056c84b8d9d1aaa031c671909d0332427c82ed05d06e1427e306860104660c9a84ec28505620dd284bc7e71ace35e40d9908100fa056c129864d0c960a5c13b828b04a200a48378d3f00ee425c82980cd1aa9425e145908100fa094400f9087088a41a405d819d1bb1414e02e809d20ee1a741bd867106e21b2418282048fcf42040ad825304d209bc6c68d9d00f21f9c0be819d033237646928d5520d2016c066809d0d3a19c436490531af241dc83e837b060a0dc2829c7e702fa42040ad82691b1a01e41378d9d033a376483481991a4a016c6aa80cd013a1a6433586e104a60a841bd905306e141ee03e80948fcf35543f3909d19c51f9e84b80b10fce)) (q (ReplayFast.packedGroup 6 0x35460cd918b016e02d48b08d248e1301dc0be80b7016a02a46a886cd0d8a1b243a3878b0ef61a843708709013a0da41a18d1304a209340168253086a0a8468e8d15088e45ea8c8d1910411465605b80b522c1464e05b80b50bae174c2bc85d9040e464680882a6a31f09446a1518d8f1e1dde3bb85fea31704540348d20a31306e41a18253048145e61b0917895a32b441b28b3aa30f1a7c04e47ef816a02a40d881b90fdd46162028db4a30712c4295851ea30315e42eb51499b1a09846b348b98c021924305807900ea01ec6a18ced1b0a443c80b90a1097613542a38d870a6e22e22c8c5910bad20468a48810a1930df483b4811902243240988d40a2ff113c22890690bae16442188dbea2ef0df41535149a19204c41118d46a27b359c10a8daaa19344d44088d1119fa349267fc53708f933f605b80b50b1b16342eb4811832e44d40be80b500b233f467f8d0d1a46031c8ba881122ee027434e877b0d92354605a80a920fa08148648d12902344d40ca8cff1a3234340638cfd0c1a1804100832b00b2193432483971a2a0df4408913c99ff01a48bf8cff018e1a8c6a24cff99fa065c89a817d016e02a402c8d51026233fc6a9913319d201d48c086cd0e8e45228c0c0b5015241f410290c91a8545fe098917ea14f429c104517f816e02d48b08d54a2fb178c6aa517986ba2af28a5cd4d202e352a385c7670e1533f68a58195226a016432686491a1a34640638cfd072e45bc1be913d06ca20aa89ed1351a1a065468c837d032e348c8ba817d016a027434c878b0dc20a9c2ec913c99fb44d40cb8d2322ea3434063817d016e02d4054805922ee027434c878b0d2245e467280331aa233f4077815902ba022c2188d1d087645ee68f912f1a4945e689a8d0d226604dc67e517780f201d4689826319c945d622784511a3a405c68d514b832a0c1c8a55173889e02728b8c4311b6145be6c883071a2942ae14291448d6342ac35846d58e8e1b528b6c313213945ae8b58d3e84c306f4130516b8686363238ec77b0e3945a60de827aa2cf03b488851658e1a1c9a131c07d04c609328b1c28722c3178c2e950dba1b602728afc69b01393fee04e847d1ff61a628aecd7b068636428adc0810385450e33b838284c30204130824e9aa304b48a14d219aa234828acc19522af0a141ba515580f20902898d1310139454e82c80ef02f545361ae837ea2931a8404e844f086235328a3c7950dff1e3c37f5125a0b203bc89a912519fa450e09b8d0c8cef1e0438942898cee1cda0e1c1c3051209428a0c7470ce944f689a80b72277174c69251318ece1a7a6a8cd511a1a04f46634d51826a04cc6654d219a4235440988cdea25f17942e9509d87120dc23c0c7830f01210e350809c8ce734cc89a8d188ce304ac174422985960ba2113c2270ce208a44218673213a3522894c2231b3d427689a8d19026241466cf823919ad34a610a8d9e8fdf09446bf4673a26a193432486731a521fbc326860d0c02192c1958325041e427410a833304ee4142339c7ef0c9a1834300864b06f64144681832b064a083c84e8672908708a469988432252340e1bd8b311a0544a6324864d0ce208a469988431a530e5c80148439086089c182820f1a5634a41468d3ea1cf03fc255505193ca0d744fb4d2980ba34b484f81b921ce41f2421c2290ce2089c69488431a5534a669987ef0c9a192484e8d2920a227941ae89f706660e4a828c64d0c964142694cd330c9a192c694905184ee0854698500396622d0a694d00313c9210e33882290c9a1924100839710851fbe326864b010201f413d87ee9087210c6934a4980ba41f410290c91a59210e1148d2b00ba19c46978d33044e060c1be80cd10c241dc22291151a7d08a6338822920be34ba339c21504ed19c6113860d0c02210c8968d29044e210c3388371071234c2338c227108644b452482b1057e19cc696821f1a5643a42bc85cf0ce129261138843225a183430083750332292411a8326949344b41ba81991a16349c10e912e9087210c3068601149234cc82882b1166208d48a35051949234cc421860d0c020d741b289f713aa0ccc8a3500386ca2752598c36506ba2b62524c235226a210c3068601064a29241588b3113a929263068601064a210c5248ad916630d946cf4a4990860d746cf48438c1a18044f282b105522d0c4219143226a08d4192900290870dd40ca8a48844f18343008843044e44b45988d29a26a45240ca910306ea0c9c15f91289663089c4218a499a62349c8968233223a2922113c843044e2cc48a14d0386c22b12598c60d0c0244d411a8325158a45046948b429087089c30686011662210c89a90511a06364489d9131168544ee3268649072d340e32686491a060e5c5a15139a08e0b9a681d051226a18343008d0322630d848988ac49a07094c89591351a3235fc12a82571abe33c411691331a06335a828d1350c9a1834300864907260c945a19003958a34a61b08d9e908734c46978227108e094c80180a5108634a412a825b1a5a339c1278017012d210e1138b311a5e400c4238253042a08b466480c9229a34ac05c8d331a5e21144218d2d052a06e412386d30da21dec3c686c90dc641f486383610af20a9c2ec85cca007089c4238253049a34b412a822f1a512cc61298673225a08a46968d31223a) (ReplayFast.packedGroup 6 0xffc2bc85cd0bc2373a8bac0770312016404e86990f161cc48da828923b60a0c1228dcd08ca174c88c85250bb2371c2959174848b473c03b818900b2027434e877b0e461a6c3c686d10d5e1a643c587310d0a0d0c8da8289085247641fe918307ae109421d84b1227a211c122852904a6029c232809719f5476e8da91db238637328edd1cf00ee062402c809d0d3a1dec391869b0f1a1b4435786990f161cc41a191b5051210a412391d723b214a414391cd896247341eb4247851201641fe918307ae109425882470a5206e42328d78a3b30a2402c91d70a5212c41eb83df07fe15e42eb8dd6a3af115c2328dd2a30701641fe83d7230611e28e7d1b5239e4756041845d0861474e32484610a4a02ec06e8548a3a3115c29451cfa36a47141448dcd239e42c487083731a49473e6c68081038635e40c480770512016404e86990d3a1e2c3bd86850e4643446e290e108c2349429480e5060e12c485450d1874a43448e6c3ff1bad4346040828900b20f5c03584b1006600d42948cfb1ace02e486851498d3a1dec3648d8d0102070c6bc828900b2452414081b304a2081400f8029060a0c1c0908d24a38b11948e291cb852216328e2c28908ca47148e490e12242362409a8d12a393471c6df8d83088e42fc6e051c7889a11246c290bf1b8d47161448465031201dc02c809d0d3a1dec39186c9238a471c6c190cb051a46028e3c4650a5212c40c4807721c244846b491c11a2544861469120a19701646b88d8301020a3486551c58512119429484b100b2466c1d283df07ae15e41ff85d7051a36228cdcd85217e466a8e1c46522c547060728307215146d68da84ef1bb1098e1408262a37f05fc6a951a58106114c06e91a5086946f611a8daaa3770f5c1ce8432a373056c6dc4d2980b237146948dbca36f016483e51b5a33a13bc27a8dcaa3670a9c808907ca35b111c02c83a5235946c62eb8579088e032c03b8059013a1a6c34e878d0ef61abc36887230d9210a48d78dc30b22431c6bb51af80b246b61fe83d88cd741f4362866b234f1e2c2bc86e1234e173a86cc25321b1340602c8251037a34046b251a38102094400f91a2a35733d413d870984ae1c228d1c64d0c9602041268251017606f48d151a98962048a8d3c5d9054d469601080baa347035c13f51a181020a34128802d08be10d28cfc5791aa1466e02c8d851b8e020414680cb233542fe22c828d217d4676041845f0861466e12883fd037a3584680c09d006a34028ccc5d30b22364c2f28dc0a32f376425d8d248ce7362c6768d8709ee42846c242898512031c3398d54a32734946dc80e5231f0d0c0a850659aaa36e4832834304a605440048240a317348c27b8d1ca2ff456c6c185911b1945ee3bd866ea2970274680c6990f161a1403546a19a86057c68042898512087c3504ffb80b23fea89ec059006201aa884c4bb1a393fee04e86990f161a1402c8d29806e0fe40354cfd8a6e3fea214c343001600340a88429048d1a8635082890446363a350c28919fa1a846aa4811897642a2350c289016e02d435085d302b620441be912890231a8414480b7016a174c0ad86490c9a0e5c694915b1022427c0be80590c9636e469f8d8d22d61c2459d8b4304f641dc83884271ba642846e64d29816e02d42e9828922b6363412a913c8d430a248ad864d0c92192c350867302b60e5c694821904ed42c66e2844d1b9934a6408828922b604c409e91091b1242c412a8d28a21336dc0cd8d18a1631c2469f50738d320272694c2891a52066c6b282151b5134a60988d0f042a345a384c37d0686276a350c289016e02d4054917f0bb22044144915b213e05f402c867302b6027435086990f161b848bb8d288d43027483a86990f161b848bb8d7f04aa357a339ccfd051320440be80b7016a016438486a1033244ec2e985d9051234ac6a08d6f1aee442403b80c7013a1a643c586e10ce645dc6b54673a32a44ea144c0b522761c2405480590ce60a246a980c7232a366c1be9193036206e41288d8a851302dc05a913b0bae15e4408817d015201641448d27018e41cc8588251005a06c421a8d5100f634da858d09f1a5a06e46a85073889e11448584289816e02d489d85d70af2174c0be805900ee0a24839917b1aa2113c228914aa2f703240658d450bca353a839c0b5015206c40dc918e8513031c03b8673016e02d489d85d30bb205f402c919522f60a2404e837d20e60a9a8bdc0b7016a175c054844f08a234bc1be9193036206e4128910e9a5f162c6c94289902244ec6978077016e02d42e9918b02fa0164144917a9a5f4654697518ba2fa35128bdc0b7016a44ec2e985d90bae46542c585e11b26365c29b917587fa11f23f7c34316e919ce05b80b52276175c2bc86a103321c248c5817d00b219cc6a487ef1b6e01dc0638d5122df113c2288db1202e36ba89dcd55027a375a85ad0b51b95354684482068d43462c3848d2322ea34446a888111a1601dc0be80b7016a016469285d70ba615e410386cd0e8e1a8404e80c9019634542f28d1e8e13462c0cd819d1a3234343848d1706fa08d468a4709a316066c6888d51016e02d402c8709040e15e42eb8d249aa302d405481b103720944689470980b2462c0cd819d1a3220446858d111a1a031c38480b7016a1b143c586e11aa245bc15385d92275))) (q (q (ReplayFast.packedGroup 6 0xff405f91490686429e0a8800100d5423610d8d9e848b00348ad80bf00ee0164232845f08c641941228daf1b0636fc1a1809d0d361e3435786d10e5a33ca832c189031636da122c07700b2027412283fd08be119400682830d32025c3c585790e62173c2ec847d1b52117c1fe8d9f1a5f143c35042458436003204bc69d0ef61c8c34d878d0d5e46b48d782451b61003604b800d088a458c0ad4cff9ffa3692006c00d012e0a14144837506b246e415f85d2801b00340ad8096801b0a2404b828506ea0e2422c800d1b49091e853809c801b025c232824708c60a141448375071200346d04247831646fa006c097050a0a241ba83891ada119404b828505120dd41c48da9012e01dc1fe8289050a0de41828059013a1a6434e878b0ef61cc439186c9048e46bc006820a848f0a142bc85cf22fa176467f4097812e091c6d98d2f23723ff6143912e9a5f025c1238db308b246e2123c247088a34bc8b18ffd06e5373e2228dce9ffb11141e88dcfa1ba42c2697cd2f20d23762697c44522c5091e0c4807700b2091c8b1809d012e1a6c3c686d10d5e062405f80771ba6452406e834320ca053a123c097048e34ba6ddcdc508aa374a697c18900ee016404e869b0f1a1cb436886af017e374c8a484531b9a0d0c679c4290d4f053c1ecc5050855091e05c8189012e01dc02c845f08b2118c6e38dc1074a027434e877b0e460f7c1ec83ff1b9d025e04b824722023ff204bc097088a1124223916320cd025e12384690512192404b86918a9214921cec05907fa0e7204bc24708ca35e404b83fd2305025e03b818900b2027434d878d0e5a1b4434c878b0d0a1194230845d016602fc3488dbf012e45d4215469180ee062402c809d0d3a1dec391869b0f1a1abc05f82890d220d0c0a880df001603941eb91a91a491a4603b818900b2452404e4247848e1a443f786a71ff91fbe225844721691a9e34886a68e4f101c6eb472580b2027434c878b0d0a01ac0018d508577020412682bb01751a4612386911b5e118c8dc4691848e016405f8691088a01dc0c4809d0dd71a6c3c686d10d5e062403b9067229210a434d878d0e5a1abc0c48445014e02b405f807720ce45242158343086e10ec0a78dbd19f6057402780948d23062422280b9015a01dc22f84631b7e35c404e86990d361e2c3c686910d5e1b443968097085600142148d8304c6093467982530119025e05380ad00ee10dc21d8dbb19e6098c0278d832312025a123c24722c646e412384490d4f01dc02c8189013a458c33cc4690c92151c05f8dd91aaa452429b87ee873b0f5c1ce83a5086a3732123c2471b6e062c8dc80b9089201dc02c845f1b6219e41ef91ac8bc733c41318d7e848f11241e8846900ee01640c485e308ce027434d878d0d5e1a9c2589197016602fc144824702451a9e34e877b0e4602b41fe844900b246ea2f1c189089201dc02c85e301391a8602c869b0d3a1e343bd86af0e4609141eb45e388be02e4224869b0d3a1e343bd86af0e4609148d783df8af2178c2e74247831202e405680770052037c076825102a205341a186a0848b062405f807700160e940a88343233502fe14491b5048a091c05e80c7019202fc0658d491a8a33a4142837500fa353c1c484570d4d091e8da8289239e149412291b907be091c8dc85e585260a2484643df8c920a1c2e985e50a91091e12391b5051209146d790e1229d0f6e144805905260dd41bc85d30bae0dec18285d90af2162c69791911ae1091e12291b9239e091c22683db21ba43fa1edd1cf23ba1c94123844d236a0a2429484b1048a0f6c055829322e10f6e14480590ba6175c2ec85790bc236cc6cb91e306ea0f6c1bd86ea848f1c948ee91b50512473c29484b1048a016412383ff1b6a0a4c1ba85d30bae0dec2ec85790bc2478c6cb83df0dd71c9c153870d0dd5478e1ce83a5086a371a123d1b50512473c29484b100ee01648f1809d0d321a743c5877b0d0a1c8c12383d6a3c709140bf911505263522392d1b50512473c292852b0a5212c4122805907fa1c948dc83dd85220f72392d1b50512473c292852b0a5212c412291b90e430ff4224805907ba0a4c1468d7f1ade06e439083d7073a0e9421a8db08e431c84392878b0e8e1cc4366847d040e17642bc85cca3c3051c0bf90f71a92477e18c837887bb11242e985d70bb215e41ee51dda39e09147fed163237110d604184348d4f1a9c05d43dd87ba3ff423e51cf848a46d4880c4652371091612280c7019235148e791b508ba44028e7d1631aa9440612280cb236a115c27a8dc6848b46d48ea82448843472c8334245a36a0a241228dc9084244022c8c2910b2110868e78245068610842138b649b9311346a6813d1b9109168da8289048a13d4880cdbf21c2440468e437385120dcc8e651db850645828ecd0ef1a3d467e02c919ea39b37148708d24a383062403b91c0a30711842328dc4a2eb0164123c00500d509168da8247048a43ce6e68465239509168e780770312016404e869d0ef61c8c34d878d0da21abc8da82890852091405c8291239a14a2123d175239e01dc0c48059013a1a6c3c686d10686091c6b98d95037243cc1204247a39e01dc0c48059013a1a743bd87230d361e3436886af0d321e2c3988343047a0d648da82890852091c8eb91d90a520a5425883d707be) (ReplayFast.packedGroup 6 0x3a604b80bf00ee016404e869b0f1a1abc1ec834316f6054400480eb01d211ec5bc85530c42166e2be918d0eb111ee2c5919f1ae10f6603b8059012e0dcc04e869d0ef61b241ce83d91b0610c4033858b07e6100c1f583a71b010f6614691210bae15e4865439d817e01dc02c80ad0172119423190651ae236bc04e86990d3a1e2c3bd86e10d920e742bc85cf0bb241d4153825322f20934182907d1b050e766b88059218e432a1b9c00d017e01dc02c8d911b26062480b8463224236542c88d7b22ba35ac0dc8b7b233e02742dd8b790d3618843c6857d0d5e1d640a8878f01d603a43bb4097812e19e404b91b9012e0dcc8ad807700b2027434d878d0d5e1a643c5868507fa36341a1842c86e7025c1b9807700b20e7433c809c873b0ff414486990d3a1e2c3bd86850e461b241ce84b10a52465c03184b1051201646bc919700d6000c1028305024d025e1b983fd017e025c1ac82930ba6175c2cd85991fca307204bc37323960a2404b818920ca14a429284b10a561c8204bc37307fa01dc1448059012e027434c869b0d3a1e2c3c6877b0d0a1abc39186c9085a0d0c6b7872520fa01ac2bc8305000a175c1eb80b1096204640938d18801701dc02c800d013a1a743bd87230d361e34357823d017e0a248ae883502a2037c00580e507ae46a468a409787b20dcc1fe807700b2027421891a1051a460404b443180ee016404e869d0ef61b2434d878d0d5e1a643c586e10d0a02fc6b48d7f0e4a01ac2bc8001000617340a882050bb20d6c15343d9801a36446bd91a1051a47142188d9a86e70dcc33c83d922b60dcc3354467868646e2216c0bf00ee0164853437387b202e4144846506e641948ef90a286e7117c23283d922b602e41fe828900b20dcc1ba837906f60c14188831908ce0ff4006807700b2027434e877b0e461a9485a847b1b5210b4884447b9b3612ec68a446787a2362c6c28d13074a1f9c25d86a922ca0f5a1b9c45f08ca029c05c80ad07fa02fc03b805906e6027434c869b012e1e2c3c685790d0a1cc435785cf227a176423e847b08ce372c6db843b068633e40a7809582ba0252233c3fd0a6634bc6da437388be11941ec915b07fa01dc02c8d7f06e6362a1ecc3d908ce19e60c491b888cf0f64233823d0cd70ff403b8059013a1a6c3c686af0d321e2c34280bf028e01ac00091b922d60542233c0b9015a11a41ec8d8d04a200b41e8807700b2027434c869d0f161dec34287230866119c8688dcc87b302e41fe800d0512016423283d9031641946bb8d9b06ea0de41bd83050cf219ac6c54679817202b4128824d0362094c84d43d988ca02e40068077051201641ec8379060a1a846bb809d221a19e2350c6a1051202e41ec8379060a0dd41bd845f07fa003403b8059013a1a743bd87230d92204421691b71ae510b603b8059013a1a743bd87230d361e3439686990f161cc41fe80bf074a46b421683d70af212c42e791130bb208fc375847c902302e402c8d95074a0f5c6c784bb223a3452350c3d9001a01dc33cc0b9015a0ff4144837506f619e4126825300b2027434e877b0d9241dc14480b906f20c1405690bb1ad519e602c8d7b1ad2027439291a70d310f6623280b9015a0ff405f807707b235dc6db8d010e4a362c2bc83430b9e16d45a6443187fa01dc02c809d0d32025c350878b0af21cc42e785d90a1e11f21ecc45f014e02e405683fd001a01dc02c809d0d32025c3c585790e62173c2ec847d08f634bc6d88d91087610dc83a8cf121b236b21b9c09d0d42091625a8d88801b0a2414b800d00ca0a0c122844506e60f648bf9199237241a405f82891bb20d0c6e7883723a50f661b9844505060f4422683d9234a3ff485843d9a1ba371a1b9c4450892111c2104245801a0a0c144837307b20914006828322b6019414b80bf051219e48cc91b908623632353cdb308aa36ba33ccdbb08b2118c6e043d9848a00341ec90830cf233fc0ad467987b20034144828306f20c64182824502b601dc22c83dd1a3e039440843d9801a0a0c1ec9161237201dc02c800d050609141ec9161013a019405f8289229210c61a18837017603746e943dd88ca11646e843d9848a00348ad80bf00b20f748dc807700b2027434d878d0e5a1abc12280bf22920d0c7fd8151029e36f40058dd3085e0f646e643dd80ee117c22c8dc71b66361c1d28343013a1a6c3c686af0e5a1a9a122c00d05060a24122837383124782122c245001a0a2414190a4848b091400683dd0862472c1b98dd8886301dc02c809d0cf209148ed800c87bb091403b805907fa33f41ee809d23721a743bd87230d361e3435780bf00ee0a2402c8dd90a5212c41eb91490016463a1eec00d0506456c1ee84311b6d0f761fe828900b214a429284b10a560f72218c0bf1b1646c41a184311b9533f603b805919fa027433cd1b90a1219e267ec3fd048a0034141807700b2174c2ec90ff19fa352287fc00d050609142eb85790ba617648ad83fd017e01dc02c8cfd1a8602741a18097086320dc2184245801a0a0c1448245214b0de48418319214a345a6d0c4631b4142d61eb800b074a046c68e508d96ea1bae2878b6a848b4234122818920ca11846d74245848a46e4122807700b20274375908d801a42d40c4908ca16b09148dc824500ee016404e869b0f1a1abc34c878b0d0a)) (q (ReplayFast.packedGroup 6 0x1194000828906860f641198205199d0f6600481b902a235cc27b8d76854f1924326823507290a26000823319ad091634f87670e8a11146c28d2d1b06361c6c58d4309ee14dc122851880030a240004291a2b242ac1c4832685130a24892414f860e046a000c0011a76000409e8d26817f11647fe400d831a064469191351a79000600080c9018e00346a240978ee61c6438b8382801b46f400684591ffa000406490c0801b000406580c91b2e08d46d24001801a00040ad403180b246ca000c001001a11141499114801b003405f864d0c92025c0188d9d029e0d0c1cb8d55048f0df459d414f9b7200c6018814f052244620a7c001088a0a240348247029e45bc6db8daf0a52131c690414f848e053c04b800d017e0a24326860d0c0219241a182a7072e062c59d832b06fa43846a542a7854e02fc04b8343106a053c1448d7707b22af41838d23024203b46ea813b1a0d0f661a180bf0c1a1804191833316760df46a942a7812e0d0c05f80010a222dd428486490a89091e018814f012e0004222844d22a20004228844d001a02fc1a1824723aa3722123c23d0c9a192c6e590a104f633e412b89e28063025c0008445006202fc144860d0c0236cc8e583431aea091c6e090171b8e113c8ec90ef060e0cac55e4247800200c422684511b8e47546e8414f80021114018800d029e0a448cc919d089a36520a7c00d1b22000405f82890c9a18343008649029e364c85b844f1b3643841cb832b031745e4568414f8002003422684511b2a47546cd4097812e44ea074c37d15a1025e000800b1afe025c887841f089e47146c5409788a2471c8ea8d8a801711148d0912123910006000815b000200342f24001812e46e400080970062062c03b80590016027434d878d0da21abc05f8343106e05440a7800901c20574120825304ae09546e98d0919f6359c02882a6800300048ad8d8d012f00c40c5807700b2002c000809d0d361e3436886af052203a412380971b65091e1488031017e01dc1a1883702a2053c00480e102ba0904129825704aa44646828cf71ac6472c02880a7012503a6148915b1b0e025e22c858c8003062c03b805901d2027434d869d0f1a1dec35786c9000246e46bc818b00ee02fc1a1815101be20d4144805920fa0c1409091928003025c018818b00ee016404e86990f161a14005800d051200046d98daf0d4e35bc6bf91a3014a091c2918dad006e46140354247810215e46a8840f0362093c12990750bb21232000c0e91af2025c018818b00ee0164074800b017e374c1ec8081048e15e4005807700b2027434c878b0d0a3714000852300d636f42028dd687b303a46c642478102027434c878b0dc2091c6a88305036245e4127837384a60a8204bc031031601dc02c80e9013a1a6c3c686d10d5e1a643c5868500160f446e9809708ce02fc03b883702a2053c00480e102ba09046848d2904a6095c0298cfb054f035c049409781d246e40748d79017e003401880e91ba6062c03b8059013a1a743bd86c90d321e2c370800b0512025c6c68081234602941b985d920ea0a9c1299179049e0c140d8820486e700c46e983d100ee016404e86990f161a146948311882a123204bc0e90316002c05680b91b1a094404b824c81d303a40c5c18902fe3522074c0e90316002c05f807700b2027434d878d0d5e1b441888d6f068620dc0a8814f00120574120825304ae095467590eb1aad0c4634e877b0d92116402c90c70af217842e6418b801a002c01880bf0c9a183430086491aea36cc0dc8189068610b412a8d63045e0c8c1c99179167503a600580e908b242fc6bf818908620fcc2f085d3014a1232074c00b006235d46c38db301020a34128824d0312025e0d882530859002e005815b001600c400691231b2d002e0068d9d006200346cb84591b22062405f807700b2027434d878d0d5e1b44396800b1b2642dc8908d7b22ba33ca005c00d1b2206240188d97217e35ec00583ff1b3100c600680bf051218343008031088a112422387ef20ce10841ed80e9202e43846d88d73012e4712074c449088e1fbc8ea8dbe812f0cac68e8343060e2af2018c0e902b603a4188847b01d2025c1448dc5006206240c383d920c900c607491b906e60204074807700b2027434c878b0d0a062c6bc80010e4e01aa000c07700b2027434d878d0d5e02fc0188001000600cc0a6842d19f60574129809a88f703a423d8311a372062403b8059013a1a6c3c6872d0da21abc34c878b0d0a456c188447b81d2025c6e2846120ca03a40c591b901d202e4056837304a209340d882531af210b603b8059013a1a743bd86c920ee0e761b0820486e701dc02c809d0d361e3439686d10d5e1a643c58685062311a400686490c9603a42f98097017e051c8338d8d22d610a42168b7d08e210aa0c5c00d1b3a03a604b828901d20a4c1bc818b23960c446d0418b801a0dcc1ed828905260de4182807700b211942318d711b86062c829809d221a360a1b9cd9308c616441ed40e9812e02fc03b805901d2456c8e5846508be118c8328dbf1b5e360c04e869b0f1a1abc368872d085210e421540e9812e0dcc144839d01d206240c390651b5e0f6685c8d1881d3025c1b9839d00ee01640748daf1ade44846bf81b9233e175c2e680ab014a176483a825304ae095467890df1abd) (q (ReplayFast.packedGroup 6 0x2427a81508483090412a82311acd098e00681a90c9219341cb8d9d02ee098c1a1864b04f613d433542639ad2350c676805d06fa05842f284fb12a1091e00681a90c9219341cb839d048e098c1ec83da84c710b4123858d057635da0d4c1a9051a02041268253047a00340c4807704c635cc6ca8d4d00ba0df4066800b20ed098e00681a9051a445c325864d01020a341268251037a09fc0d8801f04a608f40c480770002002c13184650176034c23d8cd284c719243268397031201dc214847b01a602ec22c84630a8e433428c8d751a82098c6bb451980ee062428c869d0ef61b2434c878b0dc2081c2bc85cf0bb219cc6a980cd22ed11ee0008ccf19961a8c02e90c8885300043248cd31a8a366c06984f7017611642a38d970a6e2f341ae8b74835306a405b80b522290f6e3398d76873b1924326800d072e35a41ec847a835300340d48d850686000466d80611b2a193432483971a9a0df41ce80d300860edc23285250a92106c03843b7967619246e5850d0a8a2cf21cecd851b2a193432591aa835300343268649072e06a46b48d6b1a820a661a1867883531924326800d072e06a422c807700ba0f6429285290a5612c42dd80d707b60d0c0dc86a70d520edc34a86a108521a4414c82410da61dec364839c8d431834300844d084e1a846a5442983720d0c02e818900ee02748e0869b0d3a34343c6877b21c21abc36887230852352a354c001199619e61be8b430cf22cea353c00d03520f64324864d072e1164292852b0b76035c03e80010c96334c02190bd1b1d1a865a190e10656340a214c42904820f5c12983f32186435a1edc4590a4a14ac29486490c9a0e5c0008cd11af6350c1be80cd076e1a8434843b78086018403e860d0c121804305846703160cac08e90e1082e0edc11683da8d43062403b860d0c0205240d786bb0ece1a7c04e842723922cc4870832a8b7701740c480770c9a192c13d81770bca0d0c0dc85bb0cd61a84674825701862794120842720d91a861a1866b0d2b0df4348cb430cf3109459b45bb868600046698d4519de058447982590b76356a2f2c18900ee35ec6768d4302c2030c1be8411835e25644a886bb084e44c21ecc05d0c9219340068397031201dc123842d08220d0c33c85e509ee354c1be80cd1686109c04e869b0f1a1abc36883d904aa35941168da88cf3366c339c4f70bcb08e423344118086021406d80610c9219341cb8469031201dc6bd8d431b1619cc06680e9089e0274182869d0ef601c436484111ab110b6326864b04f605dc21683430bca19ac27b8d530e1233e2335cb3b13c60df412b8ce88bcb35146778d9b02c213dc49e442d9af633b46a18d8b02c20df427b8950848f00046688cd319963fe41a18246835306a46b48343001a35ac3268649072e35041be8b3b09ee10b46bb45e3888e441a2ddc22d1b1d119e326860d0c0219241918393031506a600684670c9a19241cb81a9085a163602e818900ee11ec1a181b90a321a6c3c686d10482094c28845198a32365c6a78dd1019a45ca28cc447013a034486245118086034c84b447b8c92151c6bd8d431b16361c131c37d09ee14dc5e641a98c921934006839702ee10b4326864b04f619242a3847b0686098c27b893d16ba2dd459d89e3010e06a4674447b8c92151c6bd8ced1a86362c6c3843b06fa14dc5d94467800233441a1864904c210b6232869087b7072c017400d801a46f215dc4f707b500368ca800c84c733e46a98dd102c210ec49c42618c92151c0008ff919c23374665853716e90916562842d1579003600691bc82530374062c4570175003612280810502094413180010c1a180430580bf018a1194231800d1a7a34d46998d37199234ac69c8ce7025210ec1958d0b09aa0c1c25d8aee801b0914062846308ca02fc040828104a208f400086010c16003466b8db11b66178c6db8daf025210ec27b8d1909aa12ec61940c581020a04128801f0576174a006c077001a02fc122808105020934129825104c6098411e90cd23864724233812908f635cc68e8dbf1b8e33d46e5830701ca12ec06290a888f7470c300860d0656433403b8263017e0204140825103620934129826108f6039428884f70562062a288cdd11b86359467c83a5007610ec062808d001e45ec34a447ba316347c672843b16ba0d9457844678002119c66d41298052007c30686010c1608cc19184cb0251119e0008cdd199a330c01d843b018a436c0464245848a003433c8d3e801b119c69991c30019119e8e19064886324741b08934885b109455c4245848a46f21edcdd90c920f6a1eec2ad01750f6e2a38dd306862dd429b8d54851300046714245817e0a2469c8d27019e09148b14289a2c602fc144846508c609141ed8431085a354c06783dc8863371c0678d4c885b0d0c32485470c02182c27b84cb21190f6e6d980cf1a910a9e0008ccb019e3372144c00119a208cc6be424588c643342328445017e427c000809d048a0a9c14483db199208cc69843db88ca00041ed8421846e335a1edc3050002062c7fc82331b4613dc6d44289888a118c866809d0d3a1dec36480ad050e0a245248d2a8513111423190cd013a1a743bd86c908ca18343008289064641f46b78d731aee13dc0c543d987b20902144c44508c6433404e869d0ef61b2434d878d0d5e) (ReplayFast.packedGroup 6 0x1c2c20b473985ae0bea0d8c46103611cde20683de8e5b112c33c472b8096425a394c38d0ca91c9e0cd81208be317c42f5865484df0354026826f212d1c96142819d02511c5e0ce87168e4714ec23c472188ca1b7a38cc31d062a185238bc29320011c3623083b68e130b2c1a245ed88aa0eda2f3c5ed0bce1952383c0a501460dd237cc02d079d1bd618290a88dd71a2403546e188661bb236fc2930ba91b761d185648db3066413cc0ed024109d613c865304e91b4639884788d9b00a407b82fd03fd1b261d383ce8d8b012c04d46c38ce60e021d5c3ad07561852360c0c30076096c35646bb8652048a357c6d322161042194c63506450c86190860706510da63858368801b017400646ad80ea42ba355c05d1aa11aa630f90b28d4f019c80546a58a1222e2350c06720ad002e11e800a800300047fc406b80b201aa0a5c0770295081602e8204811b01d4046424380f2090a0a6c0770299022603a808887af017c1eb420b80ba082a104c05d0411046e02d811a885701ec215408b80ea022a34fc7830d551a763c1875a8d371e0c39e46998f061be234ac7830ea11a463c786d8884f1dec21344298f1610a233cc78b20e5107e3c5841e8ceb1e2c39546738e321c5a337c7190e0d19b638c86f48cd71c6436f46698e961d222ffc74b0e8117963b887648bc71dc43ae45bb8ee21ca22c8c7710ea510ce3c984328b1b1e4c3af45198f261d5a283c70d0e6d126e3a386c288f71d9c35d44218f1a1082233c78d0d8110ce3ba85fe885b1d0c28344298e72126a007c675001d109e337800e884319b4007441f8cd2003a20bc34303120da2208c05d20f90fc6681900287df44b488143ed8c5a191a124c08104910fae0289018813701f404d43e9810610ca109c06504250946040825084970204125424d81020932127c081049d0f7e03383ea8243018c090412780c6049a038c06100e1024e03e8092813301f404c412580c60492091c0630245055603f815482a701fc0a9415980fe05621edc06707d90f6603383ee876f019c1f4409d883e02721cec3af20090e660328fd48723000467043258002337a15dc00119b50a9e0008cd88533000466942918002333a131c001199509860008cc6848f0004661424580023322120c00119ad08ce3b886dc845b0d3c13b422781da03e42554221819a0df415041c3a15a1b420d8c06707e1063612d81d682a30e643288390813b00243068601013a44d4148409d8012027484e81b081d3143c508409d846e06a4182809c817f1e2c356409d80120a141c48375015245b487b823300020274667400981d200246d1400da0fa08fc82e400981d2367c00480bf01d206a403d81470c1a180489a8325044e192432683930316109c006915b042e05446c78d47031a016c066837d210241da0a8c07b226a05440e1400d8012051c3068601226a03a419282270c9202fc32683930019087603a80c304b600ec04440e9801202fc074800119b608846b9822d1ac206cc6d891351a3a016c18382050d8a1e2c370860d0c020cac6ca8147044e193432483971a9a03341be8ab5054208fc129912b1b0903a611c80e88437003c8a086cc838744d46868d151a1e060c066837d20ee094c12a912b1a2503a603d8147044e44d403f80010c9a1834300864919ae334c663805b031a0e5c3518ccb04360df489581c304a60cac83b842701d1054602f8d1b02a2349210dd1350002334c6638ccb06fa086c0958cc4843700046688cd30c9a192c89980ef198609ec82c825713e2065c2768ce0817f000405f821b043a33520d8c2370353000466a40bf800202fc210400d801a062a05fc009017e08cc3268649072a002489a860d0c020cac6d1818b226a051c113800d884a345c00683071ad900360068acc829f016c02e8d10817f44d403f8001199e336c6658cc703060c1c04ecce300f601740008287017e33741538447013a1a743bd86c9029e082c0d881b904a233420a7c28707bd00260008009029e33241108d30829f053c8948008829f1924326814f072e00248ad81a91b2a35346c2837d068643cc1db41a98012053c324864d072e08948ad800119a2334c14c8cca829f053c0d48008829f0024141814f08ca45820a7c0090002053c10e8cd6829f00240a781a9843a0a220a7c00922b602fc10e814e82a3118c2c8414f800233441a182608013002469880010472332204ac049082d0026004800120a100361ae8244801306a46e68009001a02540cd860d0c020cac324864d072e053a04ac00d035209046ce400983523734324864d001a0e5c0d480091b3a09040a880951a8e000487c414f89ea062a04acd7900ba03341be8081031201dc0008ce3048e149429484b1012a1ae435d877b0ece1a9434f809d089a4734072814e812b14ac0698043012a06ba123c05d010202e48eb824d04a641c20a8c64d02ee054405c85250a5635540c4807706fa03341238ceb02c21ec42084247831201dc02e841102c233ea120c00d03520a2412382411af1091e3398d52848319243268397019a01740c480771bb241a427b809d08ce03a434e83050ef61b2411682050366359a103c05d040d0546040864d0c96424c1264009801a06a40c48077052a3674123828900c2098c03e80d30176115c23090cd1b1a0d0c6e985e30d361e3435786d10482))))) (q (q (q (ReplayFast.packedGroup 6 0x19c7b78fc90952127429048958a76369444a88da9edf14ec6d284e911b523663bf86ef205922561f9802100220f3c44a85a90b2e236446b84710c3618f47a9cd230f093bce05980af0a5123062f3848c8a7b10cc3be453b8a5614f429d84e507e601846d88e4c8cd3183c30184d08a7b14ec1f98ef307fe230432087870cd214f405980a10916018c0988ef091833bcc1ff853b07e602cc05088c109223c960318d7b9de204c479948c19de60fe46d2859d11d20f4c46085a911c615346df86170cae35ec3ca4efb89163d9a779c4e51d8f019c798806700c604c47744eb58c6236fa74dc6ef05d93a6676a8e9182623c8a745c3f91f1d372e1f98db08a7714ec20184071b9611bc23b83f300ce3f040108011114e39a62d483ce9caf04c47464e498c32195a29dcdcb00ce0184724853b1c2539266e5806100ce391a70cc35d2099372e1fd8dbd1b95381e17a83510681376637782e69baf15342b24d439a8619026eac1d30ad5374e6e78e309ba30d3c15c839a9b6f018c0308db69b9f0ff42018f8c9b9b172432a4dcb80ce018472883fd1f9137263168dbe8dc31b841734dc59a761592479c8f3198d36966de8da49b7f019c0318ce09b4b36940318ef71b8a371c0988f349b4b37146e48dbf1b8e018c0338eeb07fe3ad42db8da49b7f0cfc6df4dc99b8a04d46e3c06700c601847288e07097239226e2c0611b8a394403180611c0e04cc70c4dc59b7e0cfc0318067099a22dc42a8dc500c606b475a4dc580c6019c2668855116e06b409a8f349b7f01846de8e391b7a36fa6e1c621203537060318067099a02cc05084911f9e3bcc7e283ff097221b26dfc06300ce13347d58f9b1dae0ffc25c85b710d936f605980af0a4936ee71b81331bf536de6da8db71bd6018c0308db9825637ea6dbc0631b6a01847074db59b6a04c409b8e8a9b6b3a6c0968eb09b6704c47924db1816602842454daf86c240e46d6c37f1b5319cc3cd4da590f206b44274da380c601847698e3502623c826d0c187031240ca6cec1b3040d366e23c86eb0e69010e02180d300e1366600c8021004e00b46cbcfdb09591cbe223843708560f0c38e872e9b2b40241ef4d9388c60f7a6c8c28f23bd363e05380a50bad210e1d484348237061c072811a831f016c0c788429b1b05b40a94d898eca19026c3c54119be3f9a6c1c3571b03454c0bb4d7f8042004424183ce9afb1dfc6bdc74f0ac935e630d863a9aef12746bac6350c2935ce333900e9ae318bc6b7c3370c8d35b62a785649ad718d42674d69877e15926b3c6530e5705dc39581749acb18d426548b991720ba2568c54f15a216f26b0c2db02160c026afc5530b79356e1b083808137013c04d4d5987260a5c2ee4d579f2638ec1fc8f9c9aab1a543b64d538a9e159c479c8f30ea9354603e80810b9207e413e4d4f83d609d26a6c1eb0605352e23885da9a9318143234d479a4e35043e1c7c309fa1ee26a2cfe10cb1350e3bf86ef0451350628284ff112134f624a90ec9a7716443794d398592040c1744d3580fa01fc0bc4d3386ca3f9268dc77f0dde44da0b2c23f0102346c699816102ca3a62699cd1b00fa020472b815f1cd134c605580a901060de40044d2f847e16fa695c62b0ef134a611f84251ede3b1c1838f529a4f0d4468645858b0a1852692c7d509fe234a68bc3531a2d348e33e85da9a3f171c13d4d1d8bca1c0a68dc07d010201fc7318efb02ce3a42409c36506ba204a68cc54f0acd345e0f5827c9a23187c6884d15a04e1e5a688c30b0c7e1a043c44d0f86a205da686c07d00fe05da685c02301520482684c69f0f2d2de61a78b789a0f0f243854d059d02058479148378c5a198432341c98a1a20da0e3c1c703921852681c0791085340629380a3091d1cde1d3873699ff064486a4cfd8366075a67dc6210cb133e623183d899ef3f6c66a4cf5808e01c23c8c7910ef933ce2b58cf19fd618f266fc06319bd33be2a7856899d71d642df4ce98bba339e33e878499cb1d947ee4ce38a9a154c5914ce1893a134266fc0670999337620384031dc5336e0c380e5029503ee07d90588d0f10843434cd984ae06e48aa4cd780aa00ba66ac55d0c661852669c0a7014a174a0e1c2a10386455222dc46107b10ebe22d83ae99a30b5c1aa82fc86df0654145836e866318bc198864684e709cc06a90968e270b0c3894ccf847e3dc2666c365209d3326664839a99973f8432b4cc98e4a1522663c54d0acd33162bf8cc38a321d325bcc2b107352d360f582fa9663198432a415381de054a1d7c3af07bd2b462b286950ec52ad632e865494931a443b548f38cda0b9a45cc5fb0ac913e628984f8913f22e444f434986ba0d22464c07500f2097245cc4fd119120d631a84d49023127425647ef879212ba3f3c6670a811ec633186548907198c24185488f270b241b0830a8f1f1274255478d869a19523c5c2d705fd1e0e1a682fc8b1b163436b477b8e020b0c11447778cca0afc1cd47758efe18fa3b8c10d09591d9e2ad8559005d1d9633b83808ebf043c180425d853609723aec2cb06951d6e03d80790b851d663c087628eaf0ac41c945c38a9e170a3a9c28b22891d4606b874b809e41ea3a4c19302411d1e1d384c70e191d1605c848c8e87013c84b47418ac218521d9c3b30762185239ec35505f51c2e24e84a8882f) (ReplayFast.packedGroup 6 0x437e3c285e30af9436e2a6861b1fd943661648629086541462a99050a1af0afc1c950d19a760bb2866cdad2105432e3198326a16f42dc7ee50c98c3618f2863c1d3218b0b2417350c3809a41ea860c29704ed41a61b09068a17f035c83d445388a6117c2f950bd88a610d2361c6c30f3542ee0f78276a173015c43c50b7859244e285ac2930be542ce3188592a0670d3c81950b18c821dfc377822905d20b2456250af9d3618fa823d0470c8142b60d38954a15702dc1bb50a989ce308a853c50f18cd42760d2909ca14b0ccc1904b31869e2cc2851c35b19c9427e02b8888909f015c427509d86c23392441c0571105426e05b8120a00700a4015900304a122a605a80b71151424e32f8654a123128c017508da28618fa844c2b504fd420e31283610cb114f62a9861b0a7942061ae8a6d20561c2283ec22920e7411c53648a9915209427fcc61b1ff2357a838d0650f031e043cb506da0621962834c6f12059419e30c87e10ec541963108656a0bb0b0c1764e9b9d361dfa82bc4a50c29414e3318546856f0adc13f502f8eba40bc89b47918f2218fa828c3d30af9413e1ae8b8ea0670ac413f50279fc233ea80cc66d05d1236646c8fdc9ba319b48164dcb8bca1e6432c4d9b83f615da3c0c78114d91fe602b87f89b2318647f64d3f8eb2170269bc365224e34b68a386589a03032c6cd4ccd8c4a3332366c0ed0d991ab606186ac99ff18842be472f87421cba67ec05d19fd1d2622b8d0080630324018408d80760232352c05d1b9513e601a8cfc82cf125c27c4115822a1a9201cc03902cd1bd63328dd0854f06646c8418786c240e20acc0f50e91027603b807b1a6e01e469691a11a7d007e0ac802b02ae02dc21a81950011000600f80b104a200740579059213e018c0308261048a039403382a7004202cc21a82bb089a027400083910a5212c40c380090d461bd41bc500f832e03f26a8c3531aa1402e32f83ec82ab065c0aa489b89f61404447458d8b8a17642c6889aa00b400441e5003817210d2800c07700f21d72454c02d0869228e0e9825e8fc31e0431e458d915201d403c87e103a6228c12f858d0eb522a62e388a89ffb35242544ffb8d2a159a7fcc7590c7d339e2ef8ce70c813f5630983269f9f035c04c4fc9833a1492105c1b904153f1666385670a9e31627e0c56b1aaa17727b8c19702a53dbe2af802e912b186444a4f2d874e17b2792c6650be5364e2c58d928837036c20d807081fb03f482c4efb81ea4442775c3571ca3198c72845cf81da0c3c09045cd8b9a02e42e74ee78cb21e5c34c869d061217ec2bf4cc58a9a33146634ee388ce1b1a770c049083201c26bec61b0a9a35f431e453d8a7a18f2763c1371d65393609c8df29c8b1b1c1034d03a122081a36ad1550daa340a6decdbd0999384e0ff823a9c23113433c4e0189de05323d1c29b0705059e0b387a29b9701e40dc84208f470304045479f8c1e12b2000c509016602bc033806300c2008400e860b0c02098421a905909aa12ec00088b4811b096c04647298f0a19021c7c38f0e5108160d982048f3b08fc7eb45e186c233ea29bc6130c0e13520c7c61d0c7d015e02b850919be019403180611c2217843d18dcb1c0211447098e2b1c9a381471280d109761e7c117818f1c4242440d98205060a0c1c72085370f3a1502709ce010a12337c03083fb096a150c70988b69c03019c030850919be018c7228e471c0214cc25b8543116d372e03380631b963b1c20381351dcd372e1ff83fd1e491e7605880af0cce0dda2f0cdcb00ae142473480b300421e742f085e7086a3a660ad80089cd319442a24e158cce1512709c5351c2938460318061046a38446fd8e370266383a708c06700c638447cc81351da1384603183ff1d311e8e0338e110f460ffc701c3fd1f491e8e7cc853f880e3e5a29bc50919be018c0308e171c9a381429b84bb116d148600e801106a60d5c089405780ae148429f854900ae1e8c1ff83f900c639a479781311dc537fe0e982ed1aff34ec2b548c18166028446047a38a42015c29f854900ae018c03387a31af73ba40988f308f47015c20285210f3a1e8c03380631e5a04c477047a38b5235fa3cec0a107e602cc246453f8cc60fcc05980a10f3a0ff41ff853f091a3f3a29fc0630a7e35ea3cec7a300ce04c43ce47a380ce018c7748eeb080e14fc773479d826a3cc202bc52100ce018c0308dff00ae384c72340579c2201847018e4d089208bc710854900ca018471281b300c6381405880af00ae199c32f82351c2e38ac0c080cf0f3a39041bb8305040a442c86a86830f451e760c08057060e0df4102879d2111380e030806307f6380c0998e149d6b1e445364e1180ce01847188e3707f638d26ffceb51cd237fa151c2a30dc7119c3714dff80c6018477d8dff0266384277dc06100ce018c1fb8e139c0204cc7094eb581420fcc059848d00c217847294e6981420fcc059848d004200447344e518b8e195204ec061013a0a626e0c61f199743ec816457b84b2389a04ec0b300ca01840108435013a0aea29dc2f50ca91486290853b07e602cc0578ccb07fa0ffc2bd88d71d6a149c2ce8dc08af70fcc05980a100ca15ec77d4ccb8a4214ec05980af00ca01847b78e511c4a15ec46b8eb50a4d15ee6d288db0af6225631d8ccb0ef9148644a80b3015e)) (q (ReplayFast.packedGroup 6 0x21c2926c35102f548962848544a24b06741ba4e39879a38e276cc3071db132468929225192141b686e8008a0cf18d48334f419b1e17ca155c27d04fe0aac128410786aa05ec0bb81071e8137ae16b8cd49b730d7483691369b6b36d47078db91bd5492e212908aa493114c004524784aa0dfa91fc3c71b312d7e91f8b7509fa2d7a91fc4fb0a022d727b5c2550e113d0603f802e9e7f19440bd4e799eda3de412b8e809ceb020c91f4e6d9cda3dac73c82591e8139b6736825504b639d2736ce6d04ae3cfa4e2c36106ba271282fc29920be0022922c4570a4d0a06140824ca4870a04125448b8146122a7bac3591fc9064e0c981229cf73dd473d825b1e8547c60de824e990f31bc8f88c86a48300040bb817b00fe48e4077911b00a6002491fc3a9005d3a761f48559075215da72bcec71d3a395c6f74ec7a47a3b1c702523d825604b470b523b8516094291cc02d0052416483780b7246f10d40045235864e0c8c0cc81228de31bc417351d38146474a1d7c3af1426132a2ebc2930bad48ce23083de8f2718943c9522786ba0e026bac2d71ae91aee35d832088a7114c86e4e919daa3a4471b5213a426489a918c35d156d48be1d3922aa2f7139c8bd522d864e03e607c8614a0af18d482b522b85b20b6c0174e3986aa0f1c71c522985ba0b7c0174e39821e488a6d9ce391b663b5a913cb4706ca2b72912c50f18dd488e6b0830105b200ba910c10f0605487e31a84a505be185225ec4970a2612f290ecfdb005e0424255521b8c260c8a90cc35d06c22aea204c4710811485e7c38f7906fa3c8a90ac35d0689484e1b0835d159120d608f88348d331a643cb521181e203cc30a520f9a3629b2906c35d19f5482e0478176a41302ec0478d82a40f0cfc805520588d21522901c4e109d227f2370c61f0dc1480630984a89aff35fc17351ff89fa300a8fec4d10e4e132a8fdcad902322f1a4ffc9fb09fa27fa60ccbff09fa30628fcca7709fa29ca6ecc54f1ad12a8e0e98dd8951f2a9427e8a8e951b2a3427e8aa281af035c3a151f78cbe35c21bbc0a501460dda630cca309fa3182680c4371a0147d61d383daa3e7153c2de487389fa21ca8f8c425187940862899020a3df0ce43bb51ed8cce172c3c651eb82323b528f4c509030d479e30f8cf0a3cb470c17d51e386c20dfa8f0cce9207d408624b9020a3bf0ee46be4ab3946e074c55951dd866e402a8edd0e30a91476614d916aa3af36a432c51d3814e14a28e7c4e118e147362808a88a35f13ec8d744d5a3aa13528e5c665055e0e6a8e4d09702ed471e31886151edf15747b74aab9afa2aaa3c0c7811c911e4630c87908e531ca42b350d78cca435a370c1d30dc212540e982c905ce1bcc2c890ed0ad1471614d8fd90a720e0a8e1c1e103e200ba8dfc6910e2146f62518cd4a37713f462b47298b221ca23bac61f0ee93fae31d8feb1a3146de6a28768a19b0d8486646e185921b826d6c29b1b5946d61b08b0a8c570b24315869ea33b074c8ce51b3828e05d28d8d0f11a3146be2808a0881d314340744dcb9b9646ae2a785bea0bb074c82e825ea353074c6a94097812e177a8d3c29b1fb2469638a837ea06f40dc8d1c71305d1467e1d583cea33b0b24479519b8c3a464238ac67d0e29122e05b848aa2a703e4092506789461852811d15320cd05e602781788a17125c2859022a33318846055197853617728aac5190ed11b4e327839a884f06d421386d322a919ee14d867a99d733ac31e5195a02e132a773c6251dcd464e164861f061146462a990dea31f156c0f18576a317015c433850110f1210e22e8842a313154c2df51858c3e18745205183821e12ba8c0c50f0a1a2a4a8bec4e709c22a5289fd13f07292a1e8be8a86a2ff425c0bd517d8a0213ec542517b89c213a460351798ab6072a84dc61f0c3a2b3a26ad01721ba426c26a51778a0213ec578517585360dfa8b9c4fd191d45c67a9903ea2df14046195149892a17f48a4516d8b8a2ad28b5cdad0cb145963c284711a45458e2ad85571b29458624a84a8a2bb144c724515999d229b28a9ca6d0efa3f842769064a2a309542ee514f8a26195a8a4d0430959282e50e84fd1415451658584fd15e5417682e86daa2870f4c67f514188ee1884287901aa27b074c89cc6191bb1411e1d483e89fdb411c1764dd994da3fb43bf85fb1bb13236646850109f63112646cc8d09fa313a875d0eb227144ee2808bfea1d7140c8755139989e14144cc50a78a1a429a899c50109f63102898c3610df941a608181a520d144be55384fd152144a689484fd09f6314a894cc910a023122654cc9909f632a2892c5130a1a31e2543ca8709fa2a72891cb17224313ec5864bb3a2422ecc27e8bcca24313ec2808bb09897312c27e8c88a23b3f6c25451198a2631c288bc3b919e144567f5863aa227014c1e75067a0ce357a887c0ff205944363188614a21303fc2565107a20e25f4280899ca20f14142818c52a2073f8481c50ffa1fe14042818974a20344045d9850512a544062808503129943fe6258505132943e687c8a870a0a245287cc5010a06243a48bca890a0a245a87bc05500a212b2845cd5f211633ea33dc67b0c7933c66788d6ca1e7357c8459064a11f423c86e50ef85922bca875c4fb131d1dd6164918d0ee9437e1e984dd21be18fa870c5190ef9) (ReplayFast.packedGroup 6 0xdec83f8d0f02260d341968e0b1c6238cc1cd817f087e06ba228c6670a921514076819b024610bc25887270e8e115c02980c1010a0dec295832520fe343c089834d065a3e641cd8fa1087e3c2c0bf81ae887f1ae4869928b07e611320aad2750cce055409c85451d26395a0aac6670a9249d43c78667087e11440aa817f030a3a3c07a8e9682ab199c060927502d2055421f803306f614ac0d786eb0d7111460988e93027a3a3221fc5451d2637ba0aac085249a199c0aa878f07e63cb4060927502d20dec2958de702fe06bc35b869308a237b4019808b085e10fc753445180be0dec06081690a5649d43c78de702fe06bc35a807508a210bc6f783ff1c223aaa6f7cdef1bcb04cc6f24451a4ea1e3c6f384511d271e3c0cd84ab0942048a228c05f06f603040b4852b02fe06bc35a8075085e11447088eac88a3017c1bd80c102fe06bc35a807508a219e26f3c3f31e5a379c74983ff1d293a3e0c281811d1d4a4612b82a09d5f0eb41e74e0d8ae63cd2124c1c7049137c66f88e0d02623aba947c387251505562a2815509554a361e7802b02250e361c6928b8be20374246528988163cb2943c0ed022537c609e81331be14a1605180b709194a0600a9280a5070b441a3456f8ade3cd20e1c1b504aa070a940c02b079d49fe1e7927d805a00ac17083aaa4f7249c27e8922a4eb199c93a5279857e123293bcf57060e3e0293ac0950a9149ce4cb81ad12ad49c64b2850d12c53fd632f85488327066c7fa40f581ea064a391c3fb0e45391602d805d06191a963528e44a4df010c11d422d8b8e08b2935c0ed02493cd602a81fe9daf03fc3c74d59821e33426aac61b0cad3426684865a9703331c80a874f06b21dac6ac499d88e20efc2e2c5db1aaa1592269cb8106ca2c5a1e8c95307a23b5c2e2899d0b66266c3278653132e134c15885d90b5a172a269c33f07260d6467d879909a616b44ca45c59dae265c1e885c51336266479a8972a32b3f9470091589e6b29b43bf87850ec219f447ecd5f0872176a2e2c5c70b8a23f44ca89991e6a452e3bf8a6c9daf167476b50b99c02196279ac761229646aa76bc99b0b42267430c8597132a29b43bf87850ec219f44cc89731d8733c48f984370bb538061ac926a95470d641008322922b178c3cc47c5869a3b0a269c54d0b22178c33e856519fe176c1fa85b712c90f464a983d10efe1e143be874f0cfa3f8426985a1067e19844cb85ad132a16cc4cd8cfb198e17741ac829707260d3c8ca44d3927e26747f2895309a626541e8877f0dde0d944948aa3122a44dc2d4899b0596267483e83670efa3f843c2867d0f921f147248e010bb6371c8ac4e018dfe176c8ac844b053a09548af834b212a03847004aa3869a07cc76144d392a6267430c83d10efa3f843c2867d09a6266c76b88fd1546245419c86590bba0d6414b81509daf254c1e88785069e0ac42f289989aaf0ccc0a8476d8322371a269c3d10efe1d3c2da859d12ca265c2a68d6912e50f4676b899b14da26742d0833f0b5a16dc4cb899512ca153479a8297046e17743b5876d0e9e1a742b28cff07720f441fc83f51aae38d422c84d29e6b29b44ce85a1132e16b44ca854d0cc20cfc79a91952172159c1a68755127e24543369136a32b23f40e98915069a0e6a76bc5b31dad129625284d0a29708fc49f50b98b420cfc3308997072640c61ac901599f643c46634f3585620d3c536899d067e3bde330839a9daf29b44ce4ec7865a4112761c32d0e71371e068844b20ed17962a785910bca49bc2b34da59eea0e5c14b91589427284c8ca4d158c4a345481c48db80b2452a062c0db00c20674062444d889a0e941eb474788161d1a43cc1311d7d20e63118d150df9136634488791072369405980af0a4e207434484d900c63bdc6e381310d12136479a48d782261e3a46ac3611d6922de8188228916b13ec42b47bf89f6140c3df488b85960d1a43cc501111520e6344850f0a1a22d240ec6890a0222b2344d0b911b61a2445b88078f02142466f46898d12235c02b85a310f11f1e3088603064d1a26344881d2172236c30e80570c7a21e43bf85af0e9e235466381cd10721f1c4034859859610ca41cc0b1015e0194031832f05ae0c8480a83748f8f42e446d863d0efe1d3c2a6856507721df441c87a18dde0b2c8a484328d13046485c88db00ce018c34484e11dd11a2676b90b911b6018c03084e11d66395c344833910b2069408787c68d13018c03090b911b613847028ec31d66031c76380570c3a1e844038fdf209642bc3be85fd006a1cec03584bf0d12114467e86829daf018c25880b3015e3b5425a85271dad3b0e03180652172236c2708ec28d0f1a1c03550b98b6e42e2937d1ab039a08f413b526da0f609fa935c29707251e7e2e4879f0aed49a60e38250843706cc10d8204998b188466251ef869a47ba046c0c30119499e80b800899ef00b467b4da182fe3682133c26723e149960228070969b0d4c5a6526386a619528e5c2af2396194c2f947658eca18f2930c2cb24bf040c825525d8a0a2be28d1d1a3244d0ade04782b69e933de47a486c11d0145ae1ae916aa4b704743345259823a134491984cea0af48a482b504d89de413292bc2cb06ba1bc292ac3510eed494e1ae8a5090f7139c274887aa4a3183c254524f89fa234a438c4e109d2))) (q (q (ReplayFast.packedGroup 6 0xd543af4e6386ca0b4408c84e11a21398611f838c9cbb07dc08883008c07184430183229cb7112c0c886789cb30d441cb4e55a1c6006485e472d819e1cb2719c34d1d8d336e1fe8cda9c5306cc01a8cdb03b61a3624d868c9c4f19948e54d93874e364a6edc6630a9136661d38d988d63006403840f981f21ac46ed40f99cb604f472a40cb8196236a07bc0f701f1387e03c90d48bdb103c2f64cd78756335a70ec19b0245336e065806a8ef7404410446b1847239622c4c77b1115052e110837d0306052a08dc11b0d62336a2c2c5890b09364e2068d929c2313fc6204e0f8b8e0ad46754ac3a09e2f9a4e3c9c715aa0d9459f49c786c20d7456041af835e0d841ae8ac2938b27144e3836513b5382e7918e0f026a3ac259ec2491e3909665698365167904ee09a813b027a3a2212bc25704b2095473042579cba095c75d4d6b823e35aa1d8c3b1095137ee6fd827c9bfb29144e881d3162d19c63388380957f0d741b08abe9a3f036c9324d1786c248c2463caef0a0a2492462c6232331227656f85051241226624e910c908f19cc8a647ff802600940ff8dfb1a3d1f0e7ee902b1fad041e11f8106829301f40408d16820f020c03e808100fe021c7398e63084a0524423401b803601f40138013004a35043ff81070f85224644e84fd118d2016402889909f62242402c4fd0a0223123ffc80509fa1ffa6fdc013004a37ea68fc3571a3d34d630984aa919f03440e147d186aa043c69a4187919e13fc3e840898112061a6fdc2b503fd37e61dc870a9bef19446864df580fa0204327865104f937c611f91051fad347e03e80811a3d37860968ea29bbb0b2c8d14ab5956a37c46ee82551bc137c612b82591c3d37be332878c9bbf02ac05483749b77009c00983ce8eaf0d3c3ab4ab59bbe387412d8e268ec7171c55a462b892e109431587630b79366e6b68cf10eaa17dc80c4d878c3a2dd688a8d6c927f24fc5ba8503127924fe27f84fb127d34a62e483cd1b35348606a907a99d70d4c0f5827696830d748eb922685cf164c2dc41bb836606ec17348fb8c3e43ec86248798bf60b9a3d4d0790ac91e9622484788ecb084c11d47478a3a151239cc61f0ec91be628d8d868dd30b2c11f834a8dcf46c432c46e38aa633aa360c33f0ead1af61ad8fd706fe08f486046b78a9e18f43bf877d19e21ab61dc87a08d2f005c37c42eba2120baa345d057005d0b3616682e88bfb03240da803504aa0a8437181d6818f032c0638f188af713f44b74575a46e0ea4004447b893a1e3c2548053250d114630c8cf0887f1e3c1f5c05309510e361b282d106890e160e191aa86e71194133408d8a0a023217bc32f0e710a3617e864d0c2909c62548605243506be5a0836515ad05f6146825082ab11541ec40df8bfa1302044cda91ab500ce333837b24ea05a40aa843f1a420924044810f06a21954019887901be0e24360834281bf49d421f80891a42199c1a885450a92092422b8397082a0e32019c66706a244fc12486670a92151422b805301820dec2958389068605f412985c701be06bc0c082671c1200cc35642678526174a0bec5751e6a00b41e784830b95037e35e86e9068603041b94089818249d40aa843f04923484029816906f614ac06f82531ae6022443c827105ee0d0c08980ef1be205fc150814b835e11ec3734089818200ec044869708f606bc0be817f02a637c206fd275087e092406f814b10f109266f78dba81bf092421f866702aa15142a4816924ea14ac06f837b0076099c12c8d2108ae014c945838d069a044c01492431bde38a206fc52b06f6030493a816902aa199c2a48545087e092401d826704b2037c69080530792120c1c28131026638dc2e5838e870b0e146fb8dfb0672044c0149242870b0dec09e8ed5071201ac76e868b030638ca133c0c10f4a1ea404487250d2e11ec0d78183030237f409e8edc849310fc0b4927506f60d0c6fa81550cce014c0a5839b069a044c0148e0c8297037c93a8155087e348402981690cce0bdc08980291e6a0ccc10a83c90aea24844af857b11ea19541338937070a258c694896a81bf030493a8155087e348433385490a8a115c253816906f614ac1f980df0e8e0e9c806834307d606040d7814b0d6e0924349821d10f10fae1f983a7201a114469083eb1bf51146690813d02623b541f5c6c1049221e21a1c343027a04c476643439c2237e2124c2f707d6401c2b7861482970dec06081af0d6e1a4c6908053073605446f7834d02260924014921108a215bc43c40df87e6348422b805301820dec945838d251e0d340898f710052037c6f8817f035e1adc84a814b1bde490c71483431c591d1e47d83f30cce15141bd852b1c16194c1cd87471beb1b0443ccdf5027a21e2719c47b035d382e690805301820dec3c68f71022637c4014817f035e1adc35e86930dd2087412792911c1523ee47d81311c2304cc7154e0b9c1604f40988ec89beb38840998df49c17383470e4def827a04c476a4ded8052044a6f3c6670a9203742a2845724f123ee7668df907fe3b2a3a3c05305ee15d494646eb89fa23ea35cc6670d6b10542a4457b8cce10bc2a4443f82aa05a493a843e88a300ec10e857b011110fe33385450a9214ac2178451027a10fc0d49167001110fe21780ed0336048c25887270e8e115c02980c1010a) (ReplayFast.packedGroup 6 0x46042de8a9c9ccb01d403d8e648d173fa40a946698c6a1344334860b0c261a2a734c07900ea01ec739468ba0ce1a2a733ce67097612dc7da4e679f6e12e47de4deb896a3b421dac3b51bd5382e70580089abf186c864848721b633a43c281c30cfa03442ed46e38e9e1d846b6843d1abd121e30d86e287a3140428283d08487121c2f941b98372090a6f0c1351e6d35e66f08e2c9a9b0d4c6a6499b933625ec2818c509ad72b8c58c83d316012a5605180b7092116f62898a94886f10dc2de4d059fba2af67f1908292cf35e43acc759231125765fd850512cd084e18c8212929b037424844db896245ec26d8c24926b0cbc66849338c26127c25091c30ebd1b0e3618cfa923f45ec60884e518f1246e25a84b71db523560cb845d20b200ac21a434389fa264a0b4d04f0b2503c61ab80f102d20d0c8834751866e249a1a1c35706a61d4424e878f0e164a541a18ea3081a48ca1a1c62d093a0d0a45bc62d245d1d460b480f106ae11ee2d09106868711ec26742838a060a0a0b4c34302d20b2c76b861920911cde27f8c128aaf071c13a434381e20d5c1a990f8850713ec280897082d30d5c49f80f19dae05a4141873705a203c42ab835706a61d441a182e90dda1bdc6ee81330f251d460b482830e6e194430f863d0efa15147f085091c311cde0b486510aae0a0c1a98ed70e6e151428488d48e6f297c291d02d06571bb42a28fe123d105a6141835306560d5c2ab81691cd214242918ed7116e161e49984ff1629155e316835706a6194424e870b0a8a11ec268851b0b421cda291ca4309fe241a28ec51d1ad5148603e8274898b0dd414290b48863194422a905486570d5c1a9832a86872a9c27f891a865718d4326849d087e1e3c385811301da487c67084cf0a36161a141c34f06ae07b60f6895109fa25320f6c4ff0a0a2ec20b4cabd09fe247208dc11b0861055e0ef81ed005d046e1ae8365123d03c61ab83530ca203c421f878f0e16044c077811b0a921d4473381691dfd046e1ab835301e20d3c3c7843f02261c2c32686510a8a152408d84c50a4648442ab908682371c2c2a487510f1e10fc08980ed093a4a54670863506823412078c35706a60d3c07889091216193408d929b1235046e328929281e31e3c734851d06ae0d3c326835301e20dd405880ab06e218d428d8ea3093a12a421f9229022618542c3925a81e30d5c734851d02ae146c328864d069e0d4c2a4849d095210fc3c7809501fe1484089802301da03c408d82290cda1bbc3c48711207e0a0c4ae862d252a161c908428386ba0cac913411b896224d41418f291dfe046c759428385060cae72081311db90a0e1be836106862474094863505060caa08dc3610235161e2c38736a53718b423d849d0e161e3c94a843f099e3a8c206811308c203c43535293a44a4a4a4cdc5010a0a266a94cc35b2505451e19b83eca237446c81f5039a24e451c81c5297843e456c13a52958c5a11ec2685089a1122f740d28998916f22dc70c415f82be489a949c35d0f214a461ae888aa51f181c306861324d11bf61b286fca51b0d9481c4677835a19da061c0c325211b061a786c0856f0d4415b4e5d86a639722b7c1c10add031e06480c6845b0ae4116443f893a10fa67bc02719ed48b616f922c8557171c15552798c3a437a920c64d2481408631190208d9b0054366523d825e48f28b1c55922c53016602850f182540f6028903ca4eb08dc7bc5237809e0ea41e7438b870e0e2c32a4fd58c0a3f526e9cdd31f2d48c608681091edd421e1d39086a113069c0d689588cef489c33b9088a45f173c1f652238b8e3fc290dc35b239504fe08c813ea3d70d4482b45279ffe115c0518526a3af197c32351cb85a234aa113c22702453326333835119923a4a8dbc3c5095133a6674863ca36311942e951a581fe46ca8d1c211214946663108256a27f13848f5512d8a9a35a2892c1a51fbe446e33b9226a17717241a782b12175443630d8d7d077243243bf87a10ef908760e988f2811b1b1c349808d043924562a69065122a33fa72fc6670f19095e8db85da810b021412b8e5ea213155c88650fb89a203b48fe50d1a08227aa860d0d1198d0a3e11d8213851e084a85fc661217d1a960dc86a4a17f0d3419d82fb217b181c323453b8c0a182c29d8646a04f409c3a645cf893a1e3c2548053079e00ac1d683a9074e132c268819b222204842e780091aed42561b289e89d770d6475d509185a2463243cc1d30e9e1bbc43c8566a113139c81f4d1b9a3640fa83fc35d0df90abe15786651cb1415e15e839a9d8b0a4c0ce8ec520ae0d4483cd11b02f5415e14991249d8b343c1ba4eb99d4615848128017022535fe1658d7e84b7019c9174085810a095c75c825b1d89413e1d983b6809705dc0258174a05708fc8c4501981e6424268ec5bf1a3a0d12808c76703f23a227b8c35303f2488a796c04b217d3c6690c8ace99cf11c4673409788e2025a766c4730bb53b2e2e381ed21113b261ad81a50e713b1e1a687c500a23b1a75dc23d06893ac60d28d88827f190409f867f0f0d3ab68d285dc9d570d4c0f582f69d4f26242828c3e9d4700ac00c81129d2f13ec27f83d09d2b065c82c458387a6160a749c66706a20e52705c37302b517162a685c4849309247054e8f8592497a746d12d06e93a262e485768ebf)) (q (ReplayFast.packedGroup 6 0x300c2808c24905329e42808a7290430364038481d821e24d240dc49f095105a6307861302d1205e3e8810f100212aa1eec2bd07b9035606a8098800300046cb4669800219a2407c00120792006000893282af00040ab47f9800248c23f8c00119911f4e0008f708f7f000480847bb800240623dac0011edd1d9e00091c6855f000415747258002335a38bc0010ecd0f7600083dc8e2b000488e46af8002389a344c0011ce9136e000921c89b3000491544bb800238e220ec00124510e3e000920884e700048e1414d800233da097c0010e2d04a6000872481f3000409440f780023fca05dc001017503960008fe6805f000401740bf80023f6a059d2850a8d02be168929906b634446d0838101ca058c0a680bf0859028627e8c148127141427f8bf6810f1dac8cb40678a022ff2032c00123c9018e3d18715232d018626d891e80af1abc66c4021a2ca18ea00ec0ed0245004607b81228003218c0108001240e3bcc4318e150041000601080b3015e000438584d90a523852000c0010042105444088628003008400e80110cce0d44032800101664a2c2a44011803a427c010835100ca0004008868900c20ce4199838f00ae1fe440b84e70c3e0b2482580ff04e605ea030c05700ca02cc01082bf129a1a244438da308e6219a00ec021003a0ce41a6806100ca36fc303822b05f50076008801d02261e3c030c0610022007420e81131b6d0186043802106663b6c008801d083a044c030806710350186031806100ce1eec4008e8f020604ba033c4e100cd021e008801d083a044c050806500420ac404987f10fa6203c08180f9010e22b2247c39f07851076010833910b904fe270813e80cf018c0308e5680cb019403384150b6a123c01080b3015e38540c7c70b0a51019e010806706a2019400088c080cf019c03284690042018c030801d0022063c3e9880f022636d4199909f105216d469c88ef1a461bca0c7c06700ca007400881130f1e13640c780b1882a12ba033c06700420d3419c86670735019e010833900ca1a246d8841510ae1efa032c0b1110612ec010806500c6019c7ba90a480cf019c030841d077216bc2d18820897702c444185af00c2019c2d185b5083a0ee430f863d0efe1d3c25d8d6d1bae239225dc4bb11b902c6441806700c2207420e88e30b4623a42a6802101620ccc41487b5101e0ee46eb874d0eaa19b44258229105b436407f8495095520762d78882816302cc058806500c6018411d85b50b5e168c0e688e311d2331c3a68fe1105a20a42ea881d19f520b6010806500c620b23dac5b50b5e168c3da88e2905b40c485247b591d21ed4477481d9db233123dac021069a0ce440e806500c208ec0e680210cce2e020c7c78f111221f4010806500c2015c3fc886d031e205c199823b105a073468d418f831e1df437b861d00ae008433382c91d1e34ac3da83591cb122260108667016202bc1a68e3306720de41c94883a3160084440c6670a9121f627484e110d921ce69a82fc9083199c1a8839a900f142470a462b886e0c0221cc10f087117460878d350ebd150669a8300825f04ec6f2812e88731d7c21bc6130959008602b80b30142008421c88070a8222042e8848d086d150602b80210872201c2db85a311d210dc2348541117e3d4c7ef454199be14243158540900f221c2d188e68ba316842d18888886f015c01085d1086e210440385a310d921062a088bf19be1424315ceb506ba21022e8c5970b5e220221bc437110600842d188e4886f187401085d10c7a1e1433e84370bb517460338061083a0ee467885a311b910de31e877f0ec2015c43e854f19e210dc43344398042015c2ce85b51101008643985d1004216d447788bb11c622b421c88ea825f018c030813b1be604bc6f445d18b6e008221cc06700c21b8c3b585db08d210741dc843915a1008645d88730af2217402b80b30162028403180210022427c43e85b3067a0cdc2a687f9102e0b2447981d51b9221b408c88830ba210d443383cf091a3bbc7728ef50c561cba45dc8730b5e16b484f487390e6015c30d85410c7a1df47f0920d105921ce2d78873119a12ee2bc80b30162175483884bb0a12337c45d48cd90e6015c2da85a910f921ce7338872914f0d6c9238fd690e7015c45388cd0b6a21ca466c4fd1199229e02b88670b6a229a733d0c90f0a19f43bf874f0a9a158c31c857900ce01842ec8565077216e420e84690bb5123e05980a1091d12ee03380630f0212ec25a84b71dd936f61ab82769987186c67448b59cce3b7a432c5c90d79218e03380631b7a1362411cf15060e3aca410c8211afa208a42ec06300c2092242bc10f06aa12b430982fc90ab15341e98565198633fa427c5c724c512ee03380630975150645a854110ae21522a0c54110c6176405980b100ce018c432884f0af2175425dcfcb09763be2427c85d0b46213a6e1ce671db921962a08eff10ca186431f877d1fc2213c8328dc29dff16dc4274dc38b4621722a0c8570a82215242bc84f19be14243c085b710c91506431884f1dfe150427088648a83197c2cf854110ba11a46e1851310ad3bfe2588ef290c73bfc43148b5916a1a2277fc5b5109d05e602981789db7187430f881a85cf08641734ed785164a3a768c501169105160d5908d01920512739c46d0bb52a7621b85da8b7b) (q (ReplayFast.packedGroup 6 0x12fe31d877d0e761dfc37f8d05224e2f1c8fd84bf17a51a9e30691ec8cef069408d429d8b460f9c8bd829d06f6351c8b284ab021e23c214ec6190c761df47f081c3053a2c6c56c867715890a766828bdd178e1bf45a141c3a07e1dfc3b086190d0647844e389c523560a747f5829b047e070a1f3c5a307cd15d656291c313a90f9e318849d0f1e10fc254810b21f60f941f3893306e215d43b3809f1a1601c412482ef0d4d1d9e12d876692670d3419c8d4704b60192478d0eb127e448c81f89330efe23c43b0894ca24744fc891479180521e428e6c1f100a60c0a8e3c53104e60c0a251c02b07ca128a4e8c3e515e523c6478850313a1470e56c91a1853645328c9c29b23c5462e1ae86829267187c31d87850cfa1dfc3b08feb0a9e1a0c8f085bf06ca24ca85cc76b0f2a42e42ee40df8232037c6955181938e19628b2c339069a184c250849f00c944fe699893ea27725d46b6911d8f9a263c27e89788f9b13fc2828c448f5b22446a087cd23ce1eb2851c3cb11e70f1429888f28f871f0c94c835b2146058c8e588f88f23008c3c85119900a12a4257849f0a61396605280a306f23962887d24d01de343a886d0c9227d43e634c8658989744cc62550e982021262861c4e7239d1556861898089331bdc08c830d0366081c36384210aaa126421950d9a10629aa7f9c499231910e6327865104ed07f60878439095a07f47f950c9824a49ac25084aa9cc7398c6364e11926226b4481895b0f3a251a4bac9750a0a3842861c505186925ce27d89729edf3dbc54450b581fe2362853d09f09b54296089802f078a000284fc3c50e2936de8538db6a10f421c33687890c7e423630f861b1641421e89b90c515813b2e1ab80911d952db600b81df24d92aee5b689e1218e2aea52aca8d14ca29544de879d14812c1630d8b04a0cf0f2c1e284d8a09718c41f1849d2095128e25191fc95e7184c16d91fc855f029405180a706f20aba494caf31251415659b8e611771412e87d878e9253248c2808928960b187430f8b04a07b13f42808c8aa06324b42828af6a033140c58c50118b5214b2733ce6704ed3fce0f480be9fc702947f140f7821e48fc2e884ab094203da7f7c78f1d4634424bdcfef12f613f44c84fef8a0a13fc6234b8d977614144ad4a2d996a2c945168b8d0f862f927f3d1d30a8d3f8e1bc8b4895f72bec28289309fbf0f1c16c8530909f213c70791a100113f6e48784fd12253f2e28284ff15e12bce281850515e53ede318849d0f1e34441f290fa967f2bd427e8b0c93e727cc5f18e61167d3dd656a8b170cee2b027b8c50317b13dbe27e8a9e9ed724ac2828af49ea70dc44e38f868f8708fc3e14f29878e136a026c04d00a205ea77fc3cd078e3bce20e8d77093a3b4438b4c69986e13f46344eef986e14144c14eed8cce3fba772c1f305ed3b7e15888409dbb17246b94129872a151409485489db713fc2828c429db3127428e4ed18c6a496275ac1a524e539d62818bda9ccf430c13d4e3992ae14145db4d1ba07e1e24339877f0dfe0d7468d8f6b229931564cf850518a9389e2808b609be7083426d4dc98a0230da6dfc015212d36de88c8c888097012c84b8d0e9b6301142564da381e209f20a6c0190299337e16b8313024603b417e47918c1e157425585318222337a1f5c3eb09550e0681f87890ce60e0429887909b2f12ac2548ea32225115622a904e9553473455440e581ca1522691c5131c31345e1968d588ee30f2c3b84d11887e0f3c3854cf7823a19a266fc10b005d25d64c584fd12e933664aa8cd789fe2f3a389d1370e264532664c10d09b530162808c3497f70b5c7198bfb17ff03b41934bfda45a48d25fdc2730f892e8e251876697032ffc282896a95cb44ec6114ae39a7a10ca499c8cf0bb5219e31885ce90730d645a44807a21e1e3a3afc1cd0ebd1cde602850d0a26301a354c119107114b60498c1d23fe024e04988e71a662272049c0930a5a1cdc3548d331fca0d6451e913d13920ac45a488668d530d445728a7b06ca1aa48d2907c8e6f2d4455b8a51227a277457182b106b22d24431452d94f23f92049cb81102e24cc39b83650126201c29640938c3e18ec3c8877f0dfe4a0c277809312c51cde5c08817126629e45368eb50efe1bfc94184ef12c63b245d0452d9d6a14b439b92709703205c44e493391ce2adc30f893316a12d3e158926f20652d263338e5895c729b43be8fe10c3e1962568c3391a9924ce08785d1095e07344994ab5a1d2464a423c29b108d1fc669387f11c29201e4038eb494f3345c5658d1706ca2cd24b6c1c7049d25962828bf491d7024c475495f8a9a44324a6c23f23551b862a786e0926b13845a54135810a04d455a48e391c625b2499c3b919e5247e24e876691e702fc25548ef9856139c60f48eb92c613f44af44bf892e13bc25f48e991d214142818bf891d32594280895e83ef0d4c256862b0942127c0fb81e5005d239e49b850516911d16052874491cb0aa415980ba91c7141460048dd929623362828b9c918312ac257849f079e013c0bd48bfa0de396245dd0591a1d22b654084e114e9222660184fd1839221e5fe84fd182d220e60d84fd180121f61dc91490ee921b62708bf4814302845fd486795c6140456f48639da22d3a42ecb9d0a022e8a42bd27f0951019e0338c209097) (ReplayFast.packedGroup 6 0x8f42bf829704ea08049374627960a18ec3c285e3151a189c574892f16522c1c1e9925f0bf633fa313c8d901fe189c343879f07721b3439181cf13591c8e3c285bb08122e02366c1cf12f1076e36080070c72076a315cf111e663c8c11182391e2a385c714840307fa3cbc8fa8f3083b707bc6a883530c6e04ac1e383cd0ada076c26c84a705f6185411c832482570d4c6b0812b022218aa360c639000e16e2343c103134d189e08189848bef1ee40d290ad17b10ec61d883da8b7f26845f18ec9171512fe8968bb8897703fc31542438cc6090a24cc34f24150516067814483fb12ec3e881fc81ef1f4407b446d8cc21b021afc0771cc90c36326864b0385032e01a80ca8437017410d42cd80b21a1a0edcd510fa5073e30f8e8e83770614396414b819a052a0a2c4490e4504ae6a887be820b189c82840078b46001a007c6410efa1bdc89e881d13ed001e2ce85970c7214b40078105028a06ec0038b25160618740108af4800f003c31c852d020a05140dd86410efa15e430f90b703b6001c42d803f1785001e2bc8007039e0b243c486730efa1bdc3c2867d0efe1a4409582cd007f00fc37b82c91c8a43a2166c8c911c104ae45e8c7f1ce6407c3d181a102561aac1864007800e28520edd0b70c3e18e429681bb0c82094c6828bc3000f00fc3be86f705923914080811909320c340038d9d1dc6076a0ddc6410efe1bbc3a7877d0a9e35b468c8dd90dce0ee41729149086618745774145820a18e4296800f0c821e1c33f87850cfa1dfc37788d91a860b3417485fb0bee06ec5928ad51ce605141af919713a50d7e40f8ad50c821dfc3b082530d0616fc1b186d4837719043bf8d4311b21d3c6ec8ab8820b18e4296810502d21d9a082c6410efe1d3c0078dd902d21b32007c5970c7214b40b48a8d0c821e24339877d0dee1e1433e877f0dde15e43dd800f17c631f446f8b23196a187416490b70232407c0828d2b061a0d7c0dd82070d561b1c23684671fb2076a007c169097e18e429687bb151a19043be86f70efe1d3c2bc913d227207540e882e50f9a003c400881d93aa286490d89e4801f19043be86f7213647ec56c886110be0c340808d03001d200607f835711811f361dd85510ac91eee54686410efe1bbc3a788d905d22c8c2fd8d6915f11ee64aa81ad132912fe2d184be8f2311c47ec4783948e376451f46e78c821dfc377874f0a9e21f46b644bf8dce12fc37385970c7214b43c189c70d0512fe0b484bf0f211eb6081898512b2486c4a244bf8c821df439d84be8dcf05a42cb86390a5a1b9c5464791a1622a323c1c54f0c821dfc3a786ef1bb235b41dc91490eea3f2c49146e7a30a18ec3bf874f122e37643734767948e341453444bf820612fa373c90f0da713fc54246cd94c6341451f44bb8fa212ea25fc92f130a40844c74187834a356a0b4c169030e168c14ec2b115a20ce41a981110d9a456c3698cea838709fc13e82a904a1061e0b484bf169a35342cb85a31d5604440c382db0c0e183430984a915e636ec3b3418782d23aac25f8d4d022207ac0e185970b4618e42ce852d030e1b3414b84e905391b365a681eb0476010c0388d4f014a4a3a0c3c1691d5612fc6a681eb0386168c94b915b043e3cb4675864f030e15248bd41878a92061a25fc5970b46219c25f46a7991a35b462545d18f9a25e225fc16903d6088c2cb8eab0b4618e429685d10dce1a9c2548e5d0d9a183c05f84e9039608f430c863d0efe1d843a7913b12ea0efc8d584be853b186431d87890ce60a748f08b8c897f18645b284bf15f11b9e1dc86190c7a1dfc3a7913a8d9b1eb44488d41077e1ee2353c61305de12b20b4c59702d109ce30984a1093e09cc17f4677a14612a21c1cbb90a0a2562193cf6b06e614141938acc86e724944978923077e361a193c50515de449455c429d870619dc1bf4293938a046c2829054830f24a4682910082d316740b483730c660b5c108832f064e0a4c1a687c50d9a0b5c319832f04220c8c1938199069a337c40e818705390a4e1b982d70c660cbc1088323064e0664746829307cf048c3c88bfc8527168c149437387ce1b9c0b486190f7618ec3bf86ff06e61a9c08788010a0a2d9c57d84ff1cc50d2e0b1834a8d4f0ce4353878286e7351c8b283730a0640d4400c947135a24c473089028f7718e427485a30a591b9e0b486190c7218f43bf874f07ce168c29684e9145a1b9c3e8810f100212b41dc8d6d0f762cba373c6190c7a1dfc37f8e110dce2b6c563887f86ba3ac23ddc4bf172d1b9e84e8b8c86e7289c6568b1d1cc22e1a0e1c355244105a60e182d70c660cbc1088323064e0d642d18169069a1f1436686830f8a073416b8633065e0844191832703320d3466f861906b20a742748372853b1f140f08ec71c661eec14e4373910a1b9c43f429d9d8e0b5c319832f04220c8c5fd87b507ca35941b990b285270b5c319832f04220c8c19381991d1a455c3838375053a02ac2ba416985ae18cc197821106460c9c0cc8e8d22ae1c1c1ba80ab01720a4c14e857519be05a417c84aa8aeb0b5c319832f04220c9c08e91bd04e50a76197878b24ca08ea0e1c3e70b460a7431c852d09d2070c1a683390cce15d2478c9450a0a2d922bac6831c0247820e1c6190c761e2433981c30aea186431d87890ce612fc5a1919313c9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c1431d877d001e062c40b8307015e062c2a98b0521bd02be3bf876113de40ac59c400f83fa16a40ed800f039e154c06f800724f2154c582863b0f0a1dfc377877d097e19f42f18a9b232e02ba0fec1db001e073c2a980df000e2c1431d92790efe1bfc37781fd142a2a5c3ce8aba86e713f463341fd8dce29520edc81700d1073e00780df00d2001c5828817039e16a444f863b0efa076c1b987850cfa2ac44e08fd908e22a2a0edc7850cfa285c6418fd908e230da0e7c63b0efa1bdc2c081cf0dce486c52e41cf913e0dcc557400f81be01a40038b050c7618e440b8341151a236400780ff039e076c2d4877d0dee31f490d8b8a83b71e1433e85b9247e0f6c0ed83d31f31076e50c8c850f2230e20e7ccb10b52076c65d8ce718b1037e0348007160a18ec3c285e30c720d5c06f81cf17522e9c40b834103fa171c15a85a90bca2e920fec093175607bc34341cf81be01a40038b050c761df431c81cf20221df437b87850bc62c1431c809303de07f41a0803f0d0e303c3138a7e807f227c53e803f1815073e37b8c0d0232205c3c98a8c81bf01a40038b050c761dfc3a7877d1a0a062c40b81cf0b5218ac06f8bc31bb22eba315cb050c761df4183c89f0c5629aa0e7c639000e2c1431d80691a0a062c40b83410f0a178c0e78105060e2f220e7c007160a18ec3c285e300d234140c58817039e1df444f862b86e62f120c5cb050c761df439d91fb178e2fa41e984c1092e2f4a06fc3d30e761bdc08c84c101be125c0c5458195321b9c63d44bf905a40b21cccd9907b50c1e2a9863b0f0a19f42f185db0d0e15f401081cd03de0fd46798c34807f1dfc377877d218a00fc81642a384ee09fc1cc926e80d3001c0348b050c761e142f18307125e12fc49041cf94ca041453540af820a26f2034c069015e141415181cf14c50a8e84e8069815e001c582863b0efa0a8c2c0855300d2252c86f894e80d3001c582863b0efa02bc37b8069121a2584313c1190f25160644f891913060dce85b803f11b101a62c08007160a18ec3be82a300d21e142d4867d0c4e0dcc4bd46278e5a24022c0c007160a18ec3be80af05461bdc31342a38d8225aa057c007015e0a8c183cb050c761e142f1925d0a0a2b7c577810515ed0a8e0578007124a24b4497919b124102be1518069000e2c1431d80af060e23a42c087750b5218aa2c0c007160a0c1c474863b0efa1cec2c08307015e0a8c0348007160a18ec3c2875906e616a44cd4307815e0a8c0348007160a18ec1838723119a001c58287758c761e142f18505176e04145d747238f0a19f428285a90c5627ec8cb8c008c571dfc282877d0dee1e142f186ff0f8618ac0828b5a8c5706943ba4307815e01a40038b050c761dfc37f8307129623d43ce8936815f0a8c0f98563000e2c1431d87890ce602bc84485a9091218ac88087a3133502be3c1852b0e4602bc5d4478392d625e4391850113311dd63c4867318b61e8c50643078e46001c582830712ae46444a7430780d20a8c3918007160a18ec3ac85a90c760c1c3c247598efe1bfc480879d12851cb64d4879112ed1c8e0038b050c761df439d86f70d9a1c8c5e391fb07a613042fc90de8e47001c582863b0efa1b0429580af800e2c1431d87890ce61dfc37f850509fe02bc5b246cd99022fa490d8b908d831cec37b8959134e26141e9836101bd16064a9894f0a17142c4a8432792e625c2151c2a3064e024a25fc925020a24b21a5d12d15f10a8e03480070546024c2c084bf19ae2c1431d877f0e9e35b41dc8dd90a9e1bfc59b9091092a12b407f82d113da2ebc11f834b027d160684e84bf960a18ec3bf84bf012618ec3be86f70efe1d3c2c0912d0d8116062a9927912dd12fe3a78969133e37644bb4307860e0dce33e85e3020a465c47c43078c761dfc37f8e108547001c582863b0efe1d3c1518ba917d212fc5f142a3960a18ec1518b050c761df439d86391d9206942968b9117162dc46be83d3023204fc1dc84c101fe125425642a38efe1d3c4b589a7134244b44bc41db99760a6c518406983b616a40344143a2c21dd2034c2a3000e2c1431d877f0e9e18e4296806902860c1c3c18505160a498455c4307920e24b4495895f1239050e546892f24c22b12034c63903b614b41518341000e2c1431d877d0dee0dcc3138069039a3fac8438a5b152e486c5344069839e18ec28282b50f0e19fc3c285e30d9a154c2c08201047601a453181a51d620c1c0a145818b020f4c54146cd94d63b2452e46278c4e1b9c360c98112aa486c4a046279222242c90d890886e718ec3be86f7151a1eb446c42a383b60ad40038b050c761dfc3b082e303d6383c1a9823d07320a8c1f8862706e6462480c437392560dcc490462783b60fc40f583531ac204940038b050c76383c11e82b505c60e6415186270eb218ea313c77d1fc2189c73a8eb510463622313c997130644c44ab43f18b8e07ac15a835304fe198c3d883710012213c87a42a38b8e09fc02185d904a60fc48448f111e363c5470b84f901920a8a1f8c5c70f620fc41b8824083b718e40ed83410d8207bc0038b050c761e142f186270d9a40c42a9868715d6437c58446cd8c761dfc37786cd0e4634e4682895a8e47341453746cd83de18ec3be8fe10f0a178c343889f21b242dc46c803f1ddd1a1e2a984871986) (ReplayFast.packedGroup 6 0x18f43bf86ef031633c41dc84af01fe40b40d0412d902e04b216ac61f0c7a1df437b82d106b60c2c0998738825b001c27484e10c3e04b431e877d0dee1dfc37782d5069629e439c8139026640b418582d114a10d2e3f78d07069603fc816880286970f243f784a9021a183c38a81e71d110b5600384e10c3e18f43bf86ef0e9e0b543c7870b01fe0ee48168d6d1a66296a16ac2d5060f2a0c27e8a9285ab187c164829306e630d2096c00709d2187c096863d0c3e1df47f085af14f21962096c12d0c3e18f4149877d1fc24602096c2c902590b4e3c782cd81fe4122149c63d0efe153c6788d3d2319073e88b870a80b704340848716800f016c0e78ad90c821df47f080070b2e2ca49068ac483b7165c0f785c90b5e0a8a003c05b039e19043bf874f000e2c8c0ed8a8d02d22ca46fc8dd683b719043bf86ef0e9e1c2c3c783b901fe22e20e7c05b01ce001c81d81db0c720d0400381cf0b2e068a0fed1772289076e003805b0c821dfc3a7870b0b520ee42ce8d6d1642408c58641cf8c821dfc3a7870b077235b47a941b7a3c21a0c724876d0bb5016e682805a8293061c4d3405b80b60e0c0a4805b02d22fa407b91830357477c5f141498c3e016c31d877f0dde001c4038a8c80b7341402d861f0c761dfc37f81cf05261a0a02dc05b0b9206ac0a4800701e207cc0b4812b079a0f1c6b084d900ca08d4675823d0c3e18ec3bf8761231206da0e7c05b01ee06ae0d5805b0b2e173431c83411f5906de0d78682835716a402d412d85a2293a02dc05b000e3f743bf874f025a04fe38583b91ada25d2096d03b000d016e003861f0c761dfc377874f0f1e1c2c07f83b9205a35b43b3403f856a171c151400fa32e281a003c00f0b5e00fc096805b000e24bc0d2911b1589001e01f805b1646001c594800f0c7204fc1a085b5034717347d6413fa3be460a02dc05b007e039e7e5927a80b7205c31c8341007e003c0038b050c761dfc8648ed50b6a016c31d87850cfa1dfc3b08b2115ea23f4592405b80b60fcc3b0874f1a32153c6b6875b00820ee42548495093e0fa48c68fa1036e039c1d0841f0e3610f41e1412d807e003c0038b0515ae2b64671863b0efe1d3c56a8d6d0f0a19f43b08acd153a16d456d403f801e16bc01f40af94b21404529403f807e003c00390c90c72205c1a08b050c761dfc377874f00d2432476a910d015e0ee420c8d6d1c6e2a5c096902c815f12a4257849f01fe0fa48168fa1150610945494069951a40b407f84af083236d201fc00f0b5e003c0038b05007e02bc034814119b218ec3bf874f1ada0ee468c80410ec21d6c3c285e3039e154c1f987870cfe12a4257849501fe42446af813f0b6a256a0a0c94f0a0a2eba034c141000e003c01f80af160a067c034863b0f0a19f40d190c90232069475941a391fe465c2da89a28343244427f8a92833f050c28284ff1865050e2bd897e8283050c31c8007001e00fc057814106822c1431d877f0dde44340c5ca971a7226020a1c639000e003c01f80af02820d048868007160a18ec3bf874f1ada0ee42a9800f0f0a19f43b085b502862a6c54e8a8282832c1431d87870cfe0d4c0f58d61024a062c0d0819f12aa04647b881eb06a60b8c1f885411d7e2f9407f8487198617f40a0419f83d60d4c1f98b050c761dfc3b0874f1a3235b43ad83b9008206ac31d87850bc6073c3c3867f0efa1cec0ed84bb027f046409f8141033e068c46d41db8a16254a0d5c74f1ada0ee42a98b0507e212a424a90911abe2d120d0cb050c761dfc4a78bc30342140c5e041a18e9e35b41dc855307e212a45e484952122357a0c5c1eb06a62c1431d87850bc6062c0e780691ac2049431d87870cfe04641f985411d7e03fc09f8141034a06840d580350f96236a034cb0500d1073e2a983d50af901a631d877f0e9e34646b6804107721d843ad83f3095212bc24a80ff00d214f20c5cb050c761dfc2a9874f160a15546b683b90952125484880df96d613fc49d40af8b7e00fc2a68007160a18ec3bf8d7d077212a424a909111e100fe0078007160a18ec3be86f70d9a38e401f8c550c761dfc3a78d190a9e35b402083b9113e0fcc31d877f095212bc24a80ff231a01a616a82d30c761e1c33f877d0e76046409f84c1028206ac1cf82cc807f2f1484e8982801f01a40038b050c761e1433e85e30c72003c01f8acb15ce2ba404980f7068202bc4e491970b522baa057c1ef0b521a1c575403f801e001c582863b0f0a178c057803f01be041456740df801e02bc01f8553000e2c1431d87850bc618e433e806903b60d040c580df24f227348cb85a91611037e58281ef0b521a1c4138b0901be0f4c8fa8f9883172c1431d85530efe49e43a78b031bb22bba01fc0af001e01a40038b050c761e1433e85bb15b22c1c01f818b13aa465c2d48b2e8317209406f85a907722cbc2048af8807f2c1401f863a815f003c0038b050c761dfc3a780af160a18ec3c2867d0b522cac6a58af681bf17240f78e890f3e463c2ac8cc8815f2ca45908dd915ed00fe3bf874f06962c8a007c007160a18ec3bf876101be003c01f8ba913d62e9c8158b34807f001c03480df001e205c582863b007e02bc04985a90aa61e1433e877f0dde1df425f89b9232e29fa057cb050c761df437b8c0d0c4e2a3201fc03f1859003e06f8069000e)) (q (ReplayFast.packedGroup 6 0x9f2181c5b90da6181c4e840b5867202d42d983b2816b02d411883028767001c8834303816a07840f884c1005602fc18182fd095a181c1d38db523fa0492181c1e103e202fc0f9833906e20bcc124802b024a048405b906d174616e431683b30dc102d619c837106060bec6b086130c1a181c16c91c712da02d42bd804301b2334c25483a723fa3e2c53c89c51cda137c2729219178102d605a82488dd7184c7ef84a8816b49ac13c90fb016a028c1f2868c88e711cc720403f83d6167401f46e78af6010c06c80a50a7d1b8631690fa8da700ac09282488d9b02d405182c48d8339041fc8fb48d1b0b143b245cb8d0e00221a6c97d09fe312219cc3390b960d3443945e98a3e17a2343c5cd02b519d67e484cc8bd332447d545cb9a8e172c0f0833900660d348b2810b236e471a2e5c3392026351c0199067240116ee4cd91e1220d14fe9348274881335e4767428f8e160eac6884261a4660f7c122c409099d06061478e8682ff05fc0c08245226a098226cc5490a8a03742f884d588ae123223dc4d500560fa2239cfb908063eca20fc12f1e49102605b827887ab3bc466e8e048067205c019433b9c563dfc1fe8f7c860330c46018473184900ce19c8032810b0464042414d8c26127c298830080670d34019857b013e4594255810b029a00b416c8064829b0d34019857b01460af404f815100da02942608379069a00cc2bd82bd0736027c8b2833b09520f1c32491ef05ae05342dc429da39a020c1d484c0851f101c1fe8e8483d314f433a4033869a0a741ea866700661f1480983031a8e183416c8e5f03d23f7c14785ca848f10244d741e9883e00ce8f7834d08f601546a381e9053a0f5423d8055069a155483d85cb1cbe091c019826288f712a46a3916480af003402b43d5869a0f54809860d08f637bc33285e9073511ee1a683d520260c0c6a3847b1fbe42fc2dd910688f7107c1ead1ef08f60f540f985b888f705a423d40618a7e01821cec39d20be163a0f4c1e9078e130626c84c08a7f45ec29f467f9816144c60b46759f32380c71b462b8d1a13e219dc34d06763bda147c2bf0b3a0a3a313ce211e9e0ff47a645e5910a21a441887df0f6e041c43a45c39c4a3d941fe8f668b7f1dbc24645bb8c7205a42dc40c5818a15122c7c58f07664024827428f851e0e4a2d3c4df1435160622b85448af733d403881110605155633390568857374c2158e8b1c6914fe27284df18f114f629e8e3507f638c229ec3ff0a7d0f5619d866107aa191a285c50f1f35130629882fc897f11bc63144bb89123e92215cdcf07ea38ba213c0b921f90f5630083d4883f4804809440989fe328a1eac33b0cc2191c30290bf09521e342b9829d0b950f0e38b841d1aed0e7e870863c86b723ac30c835b069641441c1cc3309fe25ba1b9d03d188613ec626435b89fa14144bf905113190d2e76d89768287050c185c3270a0613fc61f43078aa6419425a857c85ab0b5428286ea85ab23dc27f8a08825b0b54282812c85ab2d7427f8938852710b433a842a82bf4a440af822883f3073412f41cf839a44e20d5c36519f5067e040807d04f9062e2e3808100fa37ec13d41498eb6109c2e141438a0a13f42808988825704ac7ed412d89fa24f2095c5050da501a62a78ae30ac9001e003812b00d213842748b0715d21c2c8258d0707722ca46be8b2280d304b4034800709d204ac30f81430c7a1e243398149030e25aa0a4c70b0772187c31e87890ce6412c68381491afa061c4d0414382562ea4825870b17d2341c0d5412d80d204ac30f849d102e12ac54680ff199501a600384e909c204ac30f8639178e3034864863d0efe1e24377867300d2061c4c24069902e0d04034412b825a001c274812b0316050c683889c831704b4003812b02861c2c1dc861919e23daa0a1c4e1118d04b6003812b09c213a440b8143025a341c3c78a3d01fe41f455b4143800e205c09581430f1e03fc38583b908a2291c83e8ac082871384096caef09fa2bfa095c61f000e13a4096818b05aa18f43bf86ef02561e3c68380ff205a23ac683881714a104ae003812b09c213a4096818b0c3e18f43c486730efe1bbc0a189fd033e06864b28960833f205c53a85a9205a303c09c87a28287001c09584e1025a062c30f863d0f1219cc3bf86ef0fde03fc81685a7033e06840a181a50a0a1e8c61d41a1942213fc47c419f902e0c1a0c5c12d000e13a4270812b0c3e062c68389eb0c7a1dfc37f8e611669062e30f8b9f0fde03fc5df863d0efe1bbc8168a65102e13fc4a7413f89c2067a096c61f025a2af431e412d800e1384095861f0c7a1dfc3a786ff025a205c0a0870b077235b44f9412d8c3e18f43bf86ef0e9e04b4385878f077203fc6b6902d14d104b653289ef0dc22f0a095c00709d2062c30f81a105aa18f43be8fe1025a04ac0b485e116a504b630f81a10c7a1e2433981870c3e068431e877f0e9e001c16a84e1025a04fc49d41a1800e13a40c5812d034204ac46e41a18c3e04b400384e1034218f43bf874f0a0a073c38583b91ada2ed20e7c00709c2187c5e1829305a22ce20d0c94f039e2552095c1f9079204aa0c5c00709d21384096861f0c7218f43bf86ef0316068468388ea834316bc4568d3912c1062e30f863d0efe1bbc3a7818b0e161e3c1dc80ff1ada40b448b418b8c3e) (ReplayFast.packedGroup 6 0xee01f833d0672000c2da859d220e186401d863d0efe1e24880812d12520dcc16a86ff0ce6229c86d403b8bee00ec4e38f7519ca336208dccb718ae32cc9258c9880d7363c121403b89d223ba001c03f067a0ce401d81f3000e000c6608bf3166618945cd908316821e543cd81a50dfe19cc4d88e6106aa219451b4003807616bc01d80f705c600ec2b1833906e207cc01f833d000e484c0c685cd1e96046c12980030d7e42642e4806b029a33ec3ca86ff0ec208d41118ceb1ec608f48c482051fae2e62035c00715ba2eb4312806a8237001c909811b030233ec3cd867306fe0a6c09a418d8b2e00ea08dc00715ba046c3128d2c830f30bc6018425183906060038b2d04b628cc1b08dac829b001c12d8da9165a061c4d5413594660604482406b84ae11c45de403b867200fc19e8135000e484c01d8cc1197e2ccc5cd85532116188467d8795212213c4652403b826a0ce4003803f067a0dc490985cd007605340f58f4b04a60fcc171818d046a088c11c8f7b1ec6390c14f80350c5601aa0c6c33d06720b8c5f88bed17ce18846e5823504723dec2fe8e42829b001c0a64181831a06044ec418d86c206943614181834a018a0a6c3f305c605340c088171361060627f8ca4829b484c0c0814d031a07643108cfb0a9a40543ca87970f32095c3a7869d0cfa375c2bf857d232e010422081b3091e075c24d871e83b32cb451982d1053645346d787110dfe0d1c2778c9e831b2e544f48cfb0926465a0a6c2d9171e0534517418197da2f9c56e89f9168e33ec80a82d10f2a1e6437f867d22a20d120a6c8470f3504d62d1803a8237001c5f88add13f239845a3409b929214145b44097878a14c201dc03f067a16e401f8239102e00ea042d1bb193100ee01f822f046a0ce419e803b0a5a1e3c2a084af21920d4c1dc86970136001c1278247012e02146b6874d01ce04b46f882d4807700fc08d833d06720dc42968fb7000e484c01d802d0d2e10dc2f683b708c2150a01dc33906e200fc19e822f04460bbc17a8235000e484c1208d611f6e049429681110af20b8c2c78437094e161401d8f2d026a353c3a28250826b093c7df81350b4d00ee179803b0b86189c19d809b0e9606cc103825306ee1b1c885827d08ce1b9427c82211c2d00ee179803a823700fc19e85b9007e08e401f833d06720ecc01f822f046a0ce419e8817023500ee313833b0b8606cc10386c708ce053401d818c829b06046f1411b9ac212241b8852d03b21a5c6dd814d10ce018408d84ab07d609f4177839c83b314b41b884890ba6046c239403f83b216d4151803f03b216a46dd86e685e31c9417f42a3895e00fe0ec85b503b216cc01f855f05b600fc32881d9054610242d4855f05e2193419c80530772181c31b919e8c0f14b430383710e8e09e459e4607835e484c4e38dd70c3213a488a440982161c2c09282a3007e102419c865303b216d408883710ca2001c9098b3d1a3e08dc7a080708ba71c2c030455d809201c2151c59d03b3157419c81d90b6e0a8a2aec5a303b10c06088871483b30ce41b881d9060229e4369443188620f6221bc4370dd61b02180c30103e600fc17c81d90ca216e4272cd4909550c063038677060207642728339007e402c8fa837105b6432459e81af05f614ee1e984df1f311396180803f0ca21a3401f8409060110de7d88e3d07fe3eca204c6510ca614ec254430183b20ce4151c37109c90766151803f05f20ce41a985a10dce001c05580ad03b10a8e01f85970cee168419c8437208e0a8c30382db8ca20c02151c00724260dc4151878f05fe0b6c0928408854715741514437807e19dc2d0865106721c2c21b81110e36174c0384437886e0bfa38dc70b000e484c1b8926b16791bae20283f71c7d1b9e13984aa812f315c4d28cb9145e2f9c0d2829b012d1b86370836506c22cda370cab906ba2b32369c5cd1f151a3685e82fe8cef19dc19c855f0b4217341b88f8a8cef00fc19c83550237046c8808503157d181e69a82fe8abf0ce401f83b386aa0eca2aec00705e20d4c32688990222042c2af87b50aba402405581d88817102c0bd45d586e213022bdc57b0ba7347c7f3408595ba27e40428bca8817425c05190588603347c2a441d98ba607620eec0b921550766040837111da1fcc4269213199d000e0ec800303b90bf605280a70ba900fe40b803e85f73c641b2921916710bce17983fb080e392a179ce4f07fe3f1a16ccb8f17ce4834659425b800e2fb48418b2c816b3f4c180406d817e19da01fc03f00da07840f880b505fa0b8c00d909f0a6102d630982f3095501b601f82fb1ac2184c30382d9016a01b42548677015202b46fa85450a9214a420591fc816b0bec16c8613007e0ce403684a90cee027c05584830b461064346406d807e0bec900880520cd00fe01f80b50af6036c2a180a700da028c04f823105f6358430986070952096c8fe85288857123421544e58b9a001c260d2131f150c0e2388256816b02d443942a3800e0dc429692131f0e137c6438f8284fb3ee472083fd1f6902d605a81c9a192092205ac10b007e092413c87270e8e150c3319284807f0ce401f809f1bbe15ec68580ad0152149459e8db31026072441d403f816a2d3430681eb0c26181c373803f05b2353408885310dd60c0c2d086470c9e0a8c1548d2104a2))) (q (q (ReplayFast.packedGroup 6 0x2492090630e85036606c827e8263165c2e48d731d3a172a088c5a9000204442d781310256039c0a6861f05920b4a098c12b01ce141427e861f05920b4c098414d87061374475413192c613744bf411192f6165c2d780010221046e47e896882231864010878f01ce42d4095402191d600842e8834b23360e0a085c4e909c2303a083c2fb14f20f4c0d740dfa40a3f6204cc6350c2a13441898008803702646c7801a81ab2ec48ae8bae815b048c12440a9875601b2013c025004e158204bc41121ca06e2036d0070e8101ae1de8148803703547e785f28007138463a400180021684001832f05ae0004108801b00d618c419183391bbe000416b83390c620cbc10883232196047c746811d0222247a00dc339000201ac318800305ae0cbc10883232196047c7468eab003633443c585750faa1fcc426816511d900ee0bd803b02e901ae0018339000218cc16b814d04220c8c86581991d1a0f9a032c21701be01c201fc09f00e1000640b814d0002006c03285b71a4a1c2c2d7803f093a12ac2db8eab012e07842da80ac80cb000424e814d007e0b5c03285ad07da19241f58d771d5e1c2a032c14d007e000419c8eab05ae006c08380650b72072c8834065893a3b94121864d1ae900060a6803f00ca18bc00082d7021648d410c814d007e019417b86510661019600d814d007e3aac0838001022201ac0f0806d0672006c03581f30002053401f8eab23e20be40e686c50482441c05486630af60b54475806509be198c19286550a9217ac73c40a9823604c43a7876b036501ae0b485b5003605a42d4833903e209040358c910a3e174c7e1406b8036053401f8eab020e00040b481f100d60834180406b800204440a6803f05ee194c03580710ca202a42a44241823623ac1df834c83e3006c883814d007e0bdc326801b1d56041c00081690b521a5c16b8241049e194419c82db0a9202a418f831b167a07c416a812d00ca23ac11f84df1ed907c65f8835d173105a60a6803f00020444085801b1d56041c16b833902d216e412c806c82d300fc17b8651003616bc0b44001829a00fc16b8339208a1e2c32681e103e607c4123862f04320c8c6ef8000848f053401f801b1d56041c373411b9586046a0b4c169220d090e0f985590ab614c43c5410791da1f5442687f31162041c46941eb869a14141a141318ad233bc2a68cbc80cb30f427e8c6e8037006c7558002803701940f98003065e3b94329801b231e15dc2d785a90f160b5c39e85590222042c098401b80ca07cc001832f0f16014c772864d0ca20b5c39e833905c6042c1e4801b0b5235dc0b4917b03d505a62a291d309aa1522098c53122c6402404f85e500e210aa00dc01b0e2d00d601a8cda81073cdc72981311df10196041859d00c9037e3838322815317bc11d406b858201aa032c00305ae020c0a686390672037c31a849d039605a4255810b048621ec12380650e160e9c1d483ab1aca134432586490012064c05442478c9a090434b85d2848716d404141cb8c6a1c2c76c85b5208e0a3c0c0ce8d001105a66ac83390b6a43fc875910111d218645ba83bf127e21fc19340df8302053404180031ab2037c241822081bf06048bd80df03c207c488c880511e5037e19c814d000606046ac8243218618640b4860509520ee46eb874d01be35120b4c00305ee19340a6878b0216060416b81692469060619c814d0006186431d87850bc61dfc3a78d59010616d44ba835b1702072c0c08bb88397141489689a6830330e44bc912516c905a6001820d029a0b5c041878b048216d443840df81be0d740f640a9833a1312041c16900060b5c0548639029a02b40f08181004e020c2b085cb1aed060624e84ab05f20784085863505ae1c2c14e85cb0e4902b624e82d706720bdc3268d7709520eb42b0820d039616e420c823a8153000c16b814d067202b40c080230152377c10c86ba830302b40f881e10302000c0a68d59017e12ac2548097044313a447540ad8672000c0a6863905ae1e2c17b810b0ca2096412380a9015a14a41104259841a072c91a85b90476181486742478c720534001878b0602025c2dc424389ce265c5ed8c73224a2e0a120c10b022200bc1d58300844315144024207a02a2a8c66241d986ba19ea0e5c6cd0502455c30181ca830305a40a6800303b20ce40e68d59030225d20f5c1eb22010766001814d1ab20ce417b865103b107ae8c5893e83b318e430c863b0f0a25ec0f682d50cfa0a6c7ec92050b7500061398001051a409417841b385aa25ec8cb81ec8303060431d8feb0efe1e243a78673198e32ec5c88a3123422fa20c0c5f50e51037e27080de829b0cbc001403b809e102a001c0030b520ce401d803f067a026e0039212807700ec19c800307e2205c01f833d0302161c0d9803f067a0604001803b0cc6026c0ec89af120a05344d241d9834a489404441b38076000c19c83f1067200fc19e818117ce27e456e8b4705a22fc42a7823f1a39060619c8006829b189411f8dca80770ce40c080030076383c11e803f067a0ce40a681b317122c7c5f08fd70cde075e3cd908283671a0c001803f067a13a42da852c829b00fc19e814d007e0cf419c81b309c614b42da800283670e045d941818302063655f825883031404370414d8a0213ec624403b902e00ea09ad1b51799) (ReplayFast.packedGroup 6 0xe5212dc6671d2647ac12d42c58c5e0b06307861317f90abe8138dd685470fac85342a1802a0fac3099234853b43c46eb40b5816a32bc25f8c30848f01440ff40918122091a149d23b22b60c8a147d1b105cd0a363bd82a081030204290424f80520b741069234836f1e540d9c6ef0dfe02ba06ac3a10525000e0008002816738544408457090a012c0cb80d501650656332922282371cbc8f940b387ba0e5a057c229234a222a001c00309ce046c05982530006140427d8af1015e2d72059c0030a0228fc52981b3199902be536877d0dee1dfc37f861906ca1adc14e400394da1dfc3a7877d0c3202bc05981b7051e06540018069049e43ba001c1950ac60a340018b852096257c655428d89d2024a0dbc0b3015e29b43be8fe10f0a19f408d825306f60a3c1468897112606da146c0af0166046c146828f049e29b43be86f70efe1bfc1298b1b170a0d9414ec95f156a1c22147d17318a10a360598a451a662962127ca6d0f0a19f43bf87610c323b0a0d9c50d0a022a1208dc0b3023506562b1917d093a13a4254809320960ee4555411b950e44f40d940b3842e199c0ca82b1169202cc08d85448167065415880af042e02cc5a441e1a2ce3bec0ba40b3884e02cc0ce8379014a12344404195842e065415e804b0372065c70a4195832a085c3338b490a8a22040ce848501a90656057824f032906e602581e120b1065610b80af169202cc0ce8379014a0352059c4270cce1f9c05985be815f085c33282bf015e171c9118453051a0022057c5b50ac6065404980af1a6629b43bf86ef03720a3c89b40af94da1dfc3a780af227a27946ec89de851f158c0dc8dfd0a0244f44e54195842e0afc3328b49032a488c146c15b084e16742eb4195842e0afc5a48d27055e012c0ca80d485030d8433d427d8d2e3cd2139c0ab04b325d410bc001042d05261678148842f04ac0f8c12d03e2114488e41f187720b2c30c82cd095d039e073837b07a20c2a098c54d2285039e055897501ce0ccc3338b7901ce1f14098418f86661bd20b4c0010255039e00080ab0c3204ac31e877f0efa1d3c4ba80e7223a0b24034413194da1dfc16a88790255046e333819d0a921ad423f818e8007139c00141119f9e2202085cd3b1ba9035612c804a8157165c010c5af0c72044401085a90b9a02ac8bd85d310f6127431a83c71dfe0ebc74c40ab826200845af868306ba2eca010c5af0041027e70e85448043044401085a90262027c2e48357033e05a405581310c3218f43c285e30efa3f8439d810b0cfa03540e5811b0cb2352c1ae893481ab186431e877d1fc21e1433e802106ae172409881f11c92478414b8277047a259c33f8d4b01aa09f461b41f18c7a1df439d87850cfa09ca085c61902160a040f8821709fa306c64e905118d9085e6428ca11a462fba055c3c7079a127431a8ed9075e3b44146409f804216a4098852b02ba000404f86190c7a1e143be85e30cfa3f84055828f0c3218f43be873b0f0a19f42f1877f0ec209cc44a85db08960a7410b8d4b0cfd0a7647e85531ff215f41d2829389da0a4a139cc191a9609ca147c28109fa306c6368c9d20a23282055c6190216480c8cb811a813f044401085a9026218d43858ed90f1e10fc1e3904702120a34012809f015636541ba8071058a3384004828f0ada35da147c30f062e08ea146c3c703020f0a140cc3b18be30048288c5a83e32dcc5c98b57097a2df20a6c5810a91046e0f88b9f17520c1c5d34021828604c42d486190c7a1e1433e828d0b5200840008111051e053430c863d0f0a19f42f1877f0ec20a7428282811a96046a14ecb810a0a13744c2428f9a0e0902010c5af00410a361e484a90c1e3a242bb864f05aa25ec06f81ec850326b4471898720a226a213ecb631a46310a139cc59188a12f461c41f189ba07c210bca0d16c62a2c68d8bb683e32f246a58bae80b7183c02d84ac826316bc0f882b1026207c410b86390b52093c088828110f6174c1e683c7083a136c10f917884430f341e383c283e3085c1a88131022218e40f8887b22f6174c3c783cd078e04241e1864b0c923a7482f800900e20db41f79056842f0884098c217056204c42cb86410efe1d84646837316be154c69781b2848f04340bd4131848e16a410b811102620ccc15e8e9304b7012c1b68259a0de07866df81e080970d44025424f9c2a220406e84d4848f085c6f382970c7216ec15f82178b2e04440108351042e172413b827f22b60ccc9374217804204440f88217048e193c402824f24a215da127c3c7079a1074127851100e202941268f3f021200bc1069178849f0f341e38df30475091e10b802106a20e4c1ac86828043044400082410c3216a4010897a8487474444042418f1e10fc24e8ea31da2044a10bc333022107ce199823a83e30ccc42041e1a21e22ea0edc51f1f563e647d28e3707fa1cda0e5c4e910d905961ab82b103b50446088816503f906e651f8501148904460b28111000e42ec11e861f0c7a1dfc37f838d16bd04460b28111000e0d44000861f150e18f4665877f191a2d7c07f86ff036646cc37441b3a35e282a0b2c1110b5205942e480071ae60adc70a88810c12115c1888e8882cb04440038e151102115c0b2864b0cce0d442d485af09b24a147f1848c82d33a2402d879e82cb3bb43048e9d0aee)) (q (ReplayFast.packedGroup 6 0x1be05390dc80b3016473780d305cd01667898f5f030a01d41788f5b08960bcc05e80590cf21cc40b0847880b30bcc17880591c4601bc2a1887685e70bc47ad8f5d08020fec7aa8f571b263d82169c1331d81054e0a98e9e82c310ec169415382ba05840a98f0085e3036c173ce231e260b6609e8f5c85a7405c7ac42c5847e0d1468e866f0bea1e6c32c41898b4216cc343846c8307060c0c48efc84c71074194417f82fe098a160ce5b0da1070e0f781c2854308d47d6429d915241620fbc10f03ed0a361998b7884c3327c27e8c5c84b7188c8a740e581ca370a09bc00115190306182811900563ba411c926b1c8e3cc409b8ea880570fcc06091f507b60554015812507a909562e38dbc849b2a442808aac802f005c6f6423d825e01f4762420f8232489468a420985920d8481b41a1893a18b438584ab078e098487d40e381c6083a0afc20b11f5038e0718c090b52038c60485ad0342303c6088209181629b43be8fe10f0a19f47f28359118a057c5cf8ce905e20a5c5a48c06843f07bc055415f9696082446280e318120b2c1ae8db90cb207343ca879b0dfe19cc0af9215229a258411e829704aa27f42e48dbc81c7082460588c51696087c071824d181d038e1ae82cb0a9a33ec36191990f2a1e6c29c874f0dde1bfc8c6815f0aca08a494880e3074611042798429085909365a5821f045a16cc608422d86ba3f9210fcb4b059608242b188c5181621bc4358b9f043e3044296863d241e44f43bf8785039a27f419986ff0cfa0d3c1268c0f21ae3aec116424da0e2176c7f282d322b1087e12685b3181e0cfc10f8c0c849b2d2c1048c0b069e27f4125c1d3226e1bcc2c88cc6843f08246058661118a42e43718bf4810f21e4043420f800229d2105c1cd015508262d08c110412082c2cb8c08841730342a78d90841316846088c0d039a02ac604854f0c3229b43bf878519e21d8433e859d181e2a745fa403f8c4a43e41844013802600fa0afc6730cda19bc0af41fb975a0d745ac41dba4a629820dec1fb03ce00ba0d3d09513b100ee25584af094200ea0cdc199003905ee3fc84ac8277000c0034129837a00040ff4123853a419207dc1d301f503f61b8800881f7000452640f99ba21d5207ac3e30c6243ea077c58b19f1039e72b813b01ce48f472640e7827637946f440e5923622d2062c45b02aa150a060c3d907b6029c35840ad85b20f6a030c0ad0b420182056c0ad018a018405685b3058a18bc3238651054212a40728109246a0304021830b02ee028c07d40c18912030418840e59d46044c20e8bfe818b018416284aa815b03148bd82250422083407280e7021a042438a91f50159039e25784ab23ea1284056c1db091602b2072c21904e5031606285b300c301842f440c5842216e410680c5017e050c086862f01fa05d43288646818b08440a18489041a089418884ab021a1c54060d1f50a7a076a018c333003600c4060905b0666006c06280310182165c0108573095100c600d85af0036084401880c580360ccc062830104b60bcc00d40c58b5a0ccc03085a9016a12ea018c2190041006e19980310cce006c3f880c501ce03041f5811301da0c841b580e481cf00c400d820f0cce039c072c36d01c9039e19987f1018a199c3ab820d048e16dc07381ea818b12ac257860509420f2c12790a480630ccc00d8031018a030486740c5844a00c6018801b018a0ccc06084ab01ea0db4077814281eb0ccc15e82b1064203d407680f906a204348e440f98b6e441c089805101cd031610f8031803616dc1998031047607346ab836d018212ac07f801d0a3e03146d986190c7a3a6c2de40c18c0a0b02018c20d003603040188142818b147c6488db28183355c15383331b6900c608690a6803700c4060801b0cce0dac062854880630ccc018801b0cce03041b680f9070e04a207cc3330cce2de4319824f042208ec0ff8e0d002a014407c40318182006c820836d06d60ccc018866705aa16e481482f681f3048c7ea84ac818709cc0f540c18036199c820833302a20afc15685490a8a03e40cd91a30b7100c615f85b880374104199837b00c2006c0ae835100620db4060804302f6043403882bd04623d22060c33306a20b9c74840318666082486b85b880374104030833306f60c1400d80431d0200c41b58f230182069c2bc86330422093c7ae80c304a60ac41468f7881870ccc1bd830504963db4105910b0dca030c93a41a780c23c8c02185b9057e1bd41268e79034e08c407340318666018410485b9057e054200dd04100c20ccc1bd83051c6e0c6c2dc85d90cca0afc7bc815106d63c8c5bc82d5049a3db400d80311cf23d740d3821901cd0c6e104836d066638dc79181371d4a00741244209866608447ae8633049e15e41bd83051f0e468c0a8820901ea0ac492186cb1e16105c7b643118a3e173439b8fae861701c47708db085cf03d4173430782ae09d2180c5c903de42ec8ad8b4e85ff142480d42f98df202ea17bc0bb0902107c82942f58c5e475a179c5ad03d50bc62ed852f20c90bbe2868c1485cf00740ba40fd9fd203f216dc54f13390b667518d98802300448128122834f28a40d3890485ab193c329839a81df0d4415882bd05aa03f483780ef0ee245fa0bcc10d02f212b216ac2b1057a359c1c542d386ce371a166c35106da) (q (ReplayFast.packedGroup 6 0x60c7d48e3b01963f02155c2d705be10fc0788d0d11ad070e16e80f10b92070a0c5c2dd01e20aac0f782dd01e20aac2e382d705be183431a849d0316055c15a83a704f6132c2689269023e02e429242ff881a35920fdcbad03f62a0461281ad0de10bb616f8e95106a416206cc04301b201c2122c02f1a1a044a100c201023a18d420684a48403000412085972501072e7bb8f8106fa3c7a0d8c6310945066e386859f0361042e08590c6827f0cfc04940f981f20be2091cd3b1bad03e675183df2466127412240938b6600040499041024604fc07c80932082048c17f866107da290454385b7147a0f4c02882ed1229048e2db812301262a1c2b186610c8e181418f41238b6e024c17f81cb0cc216841f690410b5a2a5c050802b823200aa07cc0010246024c17f81cb0b4219841f690411496046407c802b87a6137c0158ee924d63aa2091c0930cc20fb40008a9a8127024c18d40f98b6e220a049c5b301f2024c17f86610b420fb42db85ad23ea028429d8c7e81f30ee404981cb208203e42d981231bfe275a091c66116f103e616482ff0a9a0ee40e58dc505d1024e17f81cb06360ee4091809301f2375a049c66107da066c2d680931b6e319c3f884ff1301024e33083ed063616dc2d68123012616848fa853b05fd066e0cd82ff20ca1e6433e81230cc20fb42db85ad0126352c61a419b85fe41943cb869d0d36048c18d85d90cc2191c30b85a107da16dc2d691f50126160c1e9820119fe17e426192771f3a1c847cd41238b6e0c6c1dc82ff0642066c09182ed0b89066e33083ed0b420c6c8fa82ff2082066c2d6853b16050c862d6831b07720bfc33085a107da4104190854d1bae048c2e2874d0a3233fc2978d6a86430a8c5819141162d0c7e3f88d96863719847fe42ff85fe16841b942ff8cc2191c30287f105fe0b8c2db85ad1b2d0bfe00085a1060216cc55886610c8e185c17f431180022a62176c50908d21f9a0e5c0ff0cc2139209fc5ad148d01be037864081ef0004547406b81ee01ac27e813f09c230e40e583b908a1072e257918301fe2a0c83e8b5a81ef01ac27e81cb00d613f409f8311015603dc3f781cd01fe0c6c83982ec86371384541431180d613f42708c3480d70c4409f86190c7a1dfc3a7877d063601a46788d19058e1d7c31e877f0e9e346402083b90efa01a42a7876109c22a4c61988b3227a1e84167843d00d50c6e2708c6a862304fc18884e118cd0c4630c863d0efe1bbc05580f7039a0c443f780ff05da13845494311815621c40f181f51e521c5217fc667110211a417f8544861708a45af4309839a2a1c9078b5e8603000454342f9893a43ea17bce1b1bc23ada179cd19151907de3e881f685e30984091808485df21e4388876b2389018631786390b6e0cdc2d680610c92191a173c00106810b6630f87e085a7062459842c1828a33ea0ddc5b31105068653691590f0a140c7f287810a0a19f40dd85da812316ac38582c10341008e00a802280cb0d5c0484047808e0192160c3c91dfd027e076809e854702840cd85ad03fe222415180ab039a483c47342a38b52087c16085a911060a8c53642c191060d44333833323290a8e3bf86ef04d22cd44ee827185364562134c20b226d07fe42585a9043e165c53687850cfa1dfc3b088830f02176c2978b5f1842308c8158a00833702840cd8ade8377034422582c0833716b45768a6d0f0a19f42d488830b2e2b9c7f290710322206440a80ab0bb607340f7847508d6483c4e49187232e0da20b0c335106d024e0b08ba5060a024c6158661033614241778545183d066e4ae8161174a00cc53d835116a20d940db928c82c32d441ae81611fca30aa0b0c35d185200042d08a7b184e0b2c310920d0aa6422c3cb869f09e230520a9cb1906c22f6a0a2c54d0f2a1e5c3cc874f0d3a19f46eb8cff07ea176a098c62906c24762092c365058903ee24e82a281e7375c3a7876b0e9a3f8467d85c520ca17843b685dc81df1d1c17c405980b2276205ec1cd04e5022e93e911280a304c48aa85da803b0f243f78051003901be3bf86ef05da04aa02fc5590aed016607d8b26809f1d4c13d403d99e22a32016c61b073e15fa00cc02d003207fa01cc40d23e9008e011802919ed00de9098f1c806b11942eb4005800a3c4a00ec11301e612a2002c01d000a3a7c09c8f5c800b0b6471180051dc203b4385819b04e2049200ec2d31eb90016789800505b2388a002c0051eae3d7478980351ec204cc20980ef098e3b02002c0d31cde3d7401a82f11eb600f47aa80050876013a002c2f11eb6112478980d31cde3d7417980a3028a1cd439990d30d2600e474f8037000a0f5c25884b9003a3b0201bc0d31cde00dc789403d9e26034c73782f305e23d6c221803d028a1cd438e848e809f210c7ac4037817a028c01c8153011500d61788f5b1ebe00d42998f5c806b3d7c02c8f57006a39bc789807500be0bc47ad844b05e602f405381bb0e6211e421d90dd1eb100d602c8f5700de3d847ac80d31c460bc47ad8f5f05e600dc01a8f54806f112c01b8d00806b3d641d28f13030a017c1788f5b08960bcc05e80351ea2387c86983d7096a3d7201ac04f1eb2034c71182f11eb6058401a82690ae604a201ace23006a3ce20b0c2f11eb6112c17980bd0d0a1a3c8428507235a11f42bc85d905f9) (ReplayFast.packedGroup 6 0x5e40848d47005e12a4013807d00a6024405b8a95086a403434b81e7015602d47e68e4f01063f1c04cc3ff030d024601380230122109c8068674812301fc31885cd093a03c402781790212008c6a3802f0952009c03e8053096202642668ff70122403204cc07f0b9a1274078804f02f204240118d47005e1264254802700fa014c2588fff0a4a0246222869703ce02ac1588165016a088c7878e4f1dea3eec7b480c7238101fe24e80f1004e013c0bc807d00aa043c07f80530046065472882e7000e01fc1b892131f0e38b420385e71f0901fe5d68c2515da0824540407d80e2034c0bb405580461274698860108f6002483186d9099e04bc0ad405380461274316878f027e43ec029837124cd014e385878f004618b481d8027006a37dc04585950121013e011849d00fe05643c7810d021205b4027862d0e16134492083a7006a00bc407864f0305013e3c7810f02da0424086807f004e008c24e805500a618c43da804f104206a444c82e1037e071c6d185c910ad013e07880230f1e05b402a8053009e001c1b8807d2426367a03ec07f0f1e043408487b50c62043c0b68023093a226417081bf0aad013e0a882d5009d014e3858053004e16e43c7805502120434011815900fe009c07885c9078e06f406c824880ab008c173878f02da0ac402a822f04e9015601182e70f1e05b415880f10ea60e5c327822f2065014e15a878f0b8e05b4078810900aa09ec029802306de01f432e82e706de001c0be84c080fb3fc414e800880a7199415c88be806b03c40138dcd116d009e011904b0b6e008c01380350006014c894403580a600d202ad16904fd014e01386b90e15009e078802700a639442db802305ce1c2c29583f30962001c0d185cd09d61cfc84290471f4611342068f9c806f0dc401b40538046001c01a85b700021c2c1dc802304c209346eb87550f1e19b407f8229205a2b2201ac5b70e160f240008023093a32a455480350a02423458b82c921ce412201acaf521ce3702013c0230e16411c0048427093a12ac07a85d702b5008e24e8099006a008c3858055078a009c25583e90012168c00081df019603ec3ff8686804f008c0528099006a1c2c31a849d0b4602a2011c0990286008c029802700fa06542dc407d8c920a32013c035045e00d404c849d21ee18d40528047200e008c0548d77004e1c52029c02300020902023c0470351008e04c849d014a070401a8053093a18d43858ce1004608c40c54053893a0f94254849d006a43dc04c83ce806b02640528635093a047401a802500fa009c1868614806b014c05d870b078a12743b8878f021200bc106849d00a61c2c17f80530e1618d424e8035081a134201ac05301761c2c24e8771078a00d408f819304c608d424e8053006a02ec08f80a5028602643c7903b0e160f1408e8771021200bc31a88430302071c07f81931aee152c28483b9060e095421c808f0b9a0a5407782f102c20dcc6be913283270c4c8ab90cf047502ee3c7849d09520fac0c940358f1e00d402980a5023a02646bb80270f8a3ae407d81c50e16106415881f2806b04743e280530c6a03c424e864b033e12ac25483eb208e032c00482b706da0dac05d83e1099600d40ad411d8b46014e3c7811d00a6026424e80a50c96070666a8d10823b026402981430b8e16e2029c43f00a61c2c04c8635093a1b24268405381e202640528635093a0474385805301b2062c8cf41938002032a0c5c18b0752284a0c5c1a9222200220c1c1c71b4502662d7843f014a127404c91091aee156407885c903de067c77940999a0e182469480a5093a12a41e390470b2e002424e80990352418403840998012182404c4143814a12743858183078e0f240a186490c120fb42ca90470012026604c83130d41060e38580a50286192430483ed0c6a12742e79047081a02620a1c337028505865438b5f04521bcc37685911fc215948328ca68287029431a870b075635dc3c7849d07d603c400080cb021204fc1f682451a1a193c0e081c7038a098c13b87c7050a047c1ba40cb8402044a052c70b05be0b74308860d0c6a03c424e843f014a01f40178221074e0f140658161051a0ac4199864f0cca054476b871906d609dc14785368197032c21f82dd05be029403e802f078a0e9c021860d04420ee416b82c70c6a12740c185b3056a050c07f84cb09a2173c0c9811f062e07a411d911f014207347d681fb2152366c5434143887e0b7416f80a500fa00bc1d380f1093a0bb40ba80cb0285060e21f82dd05be029403e802f074e060c08f86688307032c21f82dd05be029403e802f078a0e9c021860d04420ee416b8635093a132c26885cf062e060c472846505423c9c09e8e3a819710fc16e82df014a01f401783c5074e010c306822105ae18441638635093a147467084cb1b2e173c18b851b1dd6023c805838f091a07a405085b90b260a1c11d81cd23f2354c60c40a5887e0b7c16b849d014a14743c78d830225029631a849d087e0b7416f82ab005e0e9c268830f062e062c16b83c503860ee430680cb030601c405282310a7d060e24481e9047602840e688291afe218a065c635093a10fc16e82df055600bc1d384d1061e0c5408f818b078a122426581c30d120ee414b82df056623941548071088a119494781e91f16416473488830142))))) (q (q (q (ReplayFast.packedGroup 6 0x18743d08862822b280476689fa815f0d7405740fb96be472c63840f586a241e468740f3817a44da078c2c91a2903be7338b6d02f90086188802118f6285c0e980ef178a03c4641829b0e262dba078c5b3004231ec50b8261000244f454c40218b5a0082077c13f062209840108c7b000629b43bf8dc918e621e450b83330c323b7c5b7806b24c2260a010c26100022a64536877f0dde008489b8b6e8043073401040bb8c4215342c885e3198e08142bf402d8a9a0c14536802d20e2456486d8fe50f0a08142f1867d221633fc2ed844901a202ea02fc3c700bd037e30982c705d503664ee800116b2028489e8a50808f18340238d5c802f005c0d040d3802e4072065c0171cb5031e00b821a8187005c35540bb802e33f205cc017084102a600b915e814f005c86a40a5802e41d204ec0170549024600b907680ff01f4441913d0c72158c33383330b720844002805d0122073c03f4091802e46540d0835111e901fe76f827280fb1674536877d1fc21dfc3a7800100fa2a3453e8d6d20ca0ee438580e30a2629da03ec07d00fe198c0e982730122280c4af89dc8123171c9118357056a3b2c06c84530352002419986fa80fb000403e407f8002073403ed14b0e9e1bbc1798d19226e2d5203dc9f1035a287203cc5a1154101de26f8e051c8e04641e98b0e80eb2a94511913d192d01ce49e850516b901b64c585051881011654285051225010e01c83b0806b0004022402f8c4a34da014c0ff0075007e00b80f280330bdc099813d1c11005e00b8019003e01dc03c8a6d0efe1bfc1a488448033005c00c863d0c32005a00cc01900521dfc01a80170006237c00b821f005d00d63b0807b00f21702017c02f0fb21dfc37f8079071a1f72017c035000200ba01ac77f0d2201e403a825f039a1bfc8008017000602ac41e402f802e000c3bf869100ea01e440481f90156005a014c0170efe1d84014875b005e44f409b402f8efe006401486ff006a1dfc3a78029005e1d843ad86ff00850116011801a8087010c546402f812201cc03b807b00ea3b1c19682d70f8a38cc0f281cd198e159c44f854b0c6618540178f071cfe05b4345402f8c6648441da802e806b158c03b807500f21f7480087d71d8e0cb43e28e33025239c47818d8d02da41aa014c0010efe00a401a8a8d0efe1bfc021d001108900d600b8079090e165c44f40298dfe000480288088033005c00c914a803f005c03d80791a7e29b200cc6ff000200d200bc045003e006400b401f803e010c01480010fad00a6021801f002e00a428187ec8053010c00b801f005201dc03a81a5020605ac35982c31a7247dc3ec40438086005c014807500f20694081806d20ba01f2021c001002e00a42d9880d034a01b200bc01700fe005c04e80430f9d027600b8075008a1ecc00f87a700f2097436b910520021eba021c01f002e1e9c014807500f216a42cc87cb113e228c0e9854d1ff61b6a01ac7f5200220aa00fc01f09fe1414447401f802e02743e4801f0bfe010a00fc0290cbe005c3e0801f00ee01ec0b380350f79010e3828042813b005c28184fb0f8101fe00087aa8087005c022807700f21ebc1a487b2803314144284017802e234400c80178086005a036c07500f201b200bc89b002d010e022807700f601e403f83570122424c021826d01323c140b68ea11e2e04e47b94043808639a404cc65f0131010e32f854500ea01ec021835f06ae0244849826b04ca39dc129852b02ba0274741814b1cd50276807828b06de18bc29f404386ae010c0bb4099a3aa423a048c09d2472024491d8251001202e486e4091813a44d403d80791a26361408a88d51b1501fe32f807b00ea01e403f809d225633b46c290a111aa151a03fc045000216dc03f87f50ff61f5c3fe80910b662032048c07500f211c412e829b1492177a03fc091212601fc04c85710e15026603f80938cbe22da03fc0910126424c03f882f1056026436d866b0d2a1dcc052884922da16342cc883d225a227a052c65f01bd026603a8079114620f412e85a910910246048865f0f1e1c2c0b9816f0a9210bc1af4091812601fc048883309be20ba049c07700f61f943ee90010e0a17fc0b387e8812301fc2d0882f106601dc03a889f08620f4c74281711e1901fe03b807500f24004817870303a608cc03e825d0b5a216a03ec5b30b5a2382036c25d237e1e8a022c13f0051010e801829c803f007c04e402991a2006627e88ae802f230c27e88968027000489e8a868023004c2ce85a9057e19943bb8b7902a20d440088017048e08ec1098248802306a46da819900520c6418a831d0476004400c849d00d900a60cc8121005200541538e128027024c2da82310b3a0afc00980450086493406140138026106c03880a3014e05442eb86ae80ab0c2c5434053806e008c00381ea809f0e9c8894037893a12ac0788027009e12740bc807d00a6008c02a82e7000e0dc49098f871c5a04f401b405580fe1274254802700aa043c0298023012249f41e386310b7102460118d47009e12742548055021e04240788179004e00bc04881c72176022a048c055004e024476e8d10812301fc31885cd093a03c402781790212008c6a3802f0952009c03e80530122132413c8a95208e1a5c0f380ab016a3f347278fc701323f42048c07f0c62173424e80f1009e) (ReplayFast.packedGroup 6 0x223436a407580561864022801d00d20d5c53687850cfa1dfc3b086ff0dde02bc5e78bd31d862ec2034c02b008a01d404f8069014227c411689e2814300ac022913d04e22f3a034c0a100ea00ac8ac802b14da1dfc377809f226e0b8c03a89e3053601a2050c20b0055027e03a802b008a00045338271137d01d603a8001154901d601582e300ea082c0158a6d0efe1bbc89b8b7c80d30114533913716750116022809f189601a41588045013e2ddc0008a9f005600741a88b4906b20282034c045013e2ddc0008a9f005600741a88069143d02860d9914a80d301a464a409f805600741a880030666027c3338edf0aaa0b340dc409f80022a1c5af8045005629b43bf874f0efa186464680a10d4d0116022802b003a087c2b1800106a216a45528a23194201cc034ca6d0efe1bfc83e91a50dd101160158001008a0c2405540458056045400e40418b6a004a015c01d005600dc637862300022a9c5bf82cb00823264651854f008a1bb411480ff21ce12bc24a83b90f5101160208c9900560074651854f006e31bc3118001154e2dfc1658859092a439c11486f30b2201a2020cca3008216a465240418056165c130801d189200dc2d78c6f002604148aa8d4a805700745128b7f1946000455382cb058a04941ac835d162a2f5c1998e9322510076000802b00260114139801d008101de0e990c080cf2c342d28b12808b07ac03f802b805607ac02281690206186427480bd215d0116022802b13260004489859703e2262a022c02b132613a4022897f1326263430c863f0f0a178c082898e808b00ac4c98619000213a431f877f0dde244c1f9878f048203fc81689268057019c022802b12a216844c68077201616b44c585b3066e264405d892680ef00ac4bf84df00ce0fcc2d080c5131a0f4c7cc80c10ea100ae0618067019a01dc32f84ab0c0a191c3c783f30b420cdc1cc9153005501de06680670186197c1f980010b42034c04f80ad005747dc32f802b20d22bfc58784df07a6190c7cc402b8206191c2d982390b5a00ac8348aff161e2c4c03b885508060142015cb0d18ce00ac64940d38c5a451c07c40cd808a07b2061c0c323ee019a061c5b30002290c0228a67154a16b42d08a9f154202ee0a285e0814b033405240a18a9e1ab203fc5b7002501ce5be806d8b522dda022c045027e07ac13981cd241e01ca022c0010089019e1418ea68083085c036403f8b522a7a018cc670b4a31b2017c4010025005e31183650ef1004e0098017110d007e0008030802716840094017803e030c01f8017002600044dc85b300fe220c05082d314c2076c05d401f803e030c0008a50803f030c01f8017003e06ac01787950f36000437f86731372019c91381ef0d7a058c1ab890c803f004c05085b30a9a0d9401f8621110606ac80a8ee7233200bc3ca805d0406424400f83a301d6010406940c3818603640d587950e9e1bbc11480ff002612bc2d683b91bae028206cc03f13ba030c47380e3060a15e44318357002e004c84985cd031229e48dc40c38186038c44140c3807e004c06189c921a200fc06189dd06ba02ec15140c38bb215e400b8013018603641ab86550b9a46e46d583370026062453c40d9913a35c400940c38026197c47480130cc2197c328886301b2217205dc54d19f61b0c75691990f2a1e5c3cc80cd017614e43a7869d0d9e375c67f850708821e9201fc0c3007e004c151821d03a60b1c1658ab70c5e0cdc10340c38002038c441803f0c42004c51e8a510186410453040c3853645aa01fc0c300fe02840008013233a00fa069c44101a5038e2d980128187004c09881ba80ff16b400940678026000401fc13f14c1005e03380170ca6192c00981190ec6172444180a1000229845288a8d14e6038c03f8a3d007e433203fc07f002500fe14f835d0c4a0b44841802f1b9600fc3ca8da1036a1d8437180c3084647ca071c1190b92019c000801714c229441ae801301424054071411980ce004c0008a51137216cc00b8067000229841ae801311060a6c1bf870f1fc24834071c5a114f9019e03382a30ca6192c03380a1002e038c5d4864f1b9a27ac16481251669038e329864b00ce02843278dcd13fe194c32580670142004c8b688830536433415140d986ba06dc906406780ce03645fc84fb17ed0366033850109fa304a03fc62f0c9e35ba033c06723ee004a033c01700ce2b7c5ce82c921060d8403ec07d0f2a1e6c37786730ce101f684186990f25019e2b184fd15c20b24009864f116e038c00b8ba10c9e0d84107400d81a2003200bc13f002722240008013002e028409d8a6d0efe1d3c03382f3151a35b40208a6d0efe1d3c6b683b90efa3f843c2867d0ec21c2c07180d900fa220a033c889002e028409d8a6d0efa3f843c2867d0efe1d8437f86ef0e9e004c89c81d503e2019c01b835701c601f403f888301b22ea40578b5481b335b42ed825b0235019e44480170142186489e8a6d0efe1d3c3be8a051ada153c1dc87a101b1005e4448013002e158c0af82a2802f16a444180010fee019c00b890c80cf16a44418067022b199c1a88da480cf000410f89b90b52220c1388a608027004c0ff80a08027222409d800115ca20a400988830b3a019c4af886280272224536877f0e9e35b41dc854f000220a43c2867d0efa004c08a802301c6)) (q (ReplayFast.packedGroup 6 0xc142b18619007a019c016804c80cf29b43bf87610f02018e8f984ed003900fe00b803b14da1dfc3b0874f06f6279468c91ab119e4562016c211000a025c3ae80e1018d003600b80030666000401d802d1382084400289b5151a000c53687850cfa1dfc3b0830506f6176c8d5800d22b100ee536877f10f203dc00b800114da1e1433e85dd0bb603443bf88790ec21d3c1bd8a8d05e625341c24031a5223864277801c802f00ec0188016807744f401d804113d900ee018803b002d00f62a886dd10b100ee0188a6d0efa3f843bf86ff0dde027c10b803b13ce4564536877d1fc2186432b8fe50062027c295821714da1dfc37786ff0efa3f8489c803b13ce0a7c3ed861903a207543c2867d0e9e0d8c2ed80cb08961cc4054803d05d217ec1678565017211043e68478807b1f6c0e881d501fe0b9408080b90f1e15447f989e0807702bc70c8651244900c6018803b003900c68a58879006100ee27e803b045a277a01dc031227a276c2ce895f13e900c6000803b006216d430c8013077e00f2018c22d14a5005e10b8001002e29b454787850cfa00b40188013007e00ec53687890ce60d748ba8041137500fe4da8a4f0f22294a018c03b00620104529403b8082298a018ca6d0f1219cc1ae91750b46270200bc817151e186400b89b31472076451d40178c322a3c00b89b50502293a00bca6d0efa1bdc1688063002e26dc01d801d09fa158c018903b0e16412c1dc8d7d007d018e1b0801d05b21c043cb904d2505002e005864904722de2005c0630c960d44158827722b61924129837b05320a4402e817f072e1a8c0ad800b0121018e11881a900c6002486e845f0511018e324864b04a60d441bd80f5071208540f0817f011e0a640a7815b0d4608f41c880630bb2114c04e844f0575018e0a7837b04ce111404840618cce0ac45a480370a8a0674121405180822eba01dc14104a644f45328355021e00ea003c5cd000e0b9c2ea404d946228d40168a2a808b01440188573008a01440e68001095e1c2c07f806b00dd0116018821f0026001c022804d09d200048f08683052e20e4543404d8062057c0098051000e073403080ff009a07f2030c4e91fd901361a8804d0cce493484b826f1cb10116022800100a2073454786190c7a1dfc3779137158e01140008a8f02be00c2028c0ab006101162d48030808313f400e403f941a44f454540318062001a019c513003900c600984e90062000c81f803311b203fc00e877d0e761e3c27e9021186900ce0018b3e806300cc0018f6e805713ec00ec02b0b5a00c403a8013003a00ac01f84691fea2f3423b85b317a900fe018801d007e01045ea403f806200745e7803f01262f4201fc03100ea004c00e80510b8a37e45df4031827e00aa010c3c7079a107200ec001003a00ac01085ad153d0086000801d005601e400e802b0b662a9401082c100fd008600e835d14ad007601585a1003a008401881ad03a6495c01f804116f900fe018801d05de008601881ad003a094c01f82c906c208246ad86a901fe1c3c3c78fe119f6008201fc06d006206b400e802b00c6019a018c01d005600fc036803100c22c2c32f8595161e01143b48fe1244a4192018c03f003a094c01582c906c2024c034865f0656083c81680ff0f1e0084098803080d300ac6448c8b0b4a04c464740458056465c033403f80d2010400e802b0cbe00fc022801d010e2c4a034c01d03a60104647829b0e262d7a030c06d16190076039801d006e01a4171801d00e60d5c686802b00c201a403d8c6506f62c2c09a82c91a561a040eb407b80f645bc0d6850f011245da03dc06905c6007403983571a1a0184015407380d20b8c1bd802b0fd6287403d807301d2022403089ce80e701a41bd807b0f1e03fc6ee89e280d301a40398a1f0056024c5108041144601fc2a6899d1411024e2d0802a80e701a4022807300eb16dc0154073802601cc01585b3002601d41b08b1315e20b6c5884075802601d40498b1315e22bfc238862304ad024e015865f0592024c1078c6c81270b2401582c10cbe083c2d08c6880eb024c0154073961a3104312836100e6171c1818c9680e700ac00e835706f6424c04c80fc80db011462580698b5a00aa022d1f7005501062d9802a807f0cac863402b80560104022913d007d011603485a9008201d4036823f005601145e7800121022a7a036c06d00d1010603485d9008201cc020801d01420d5c0158a6d0efe1bfc3778045007e44dc0e680ab015e2f3a01fc041000200fc0344041800201d40158a6d0efe1d3c03480ad0176010454240bb80ea00ac536877f0e9e35b41dc854f0efa18643d040ad80ea00ac536877f0e9e01a45ae80419bb20102050c9e3008a27c4116802a80eb01d42d4806880eb325401580690b3a29b43bf874f00ea311464d912d0906004a03ac0750056027e1168b5e80eb01145e94069805601a410f8075013e000454f409f8056186403a8a6d0f0a19f43bf8761013e00045528ec31509027e09b8075803a01a41ab825300560114536877f0ec21bfc377874f0efa186403a8bd51196328464b91390a9e35b40ea83b9188e452405783bd087a0524219407580ea2dec022802b00ea2cec8ac829f16ee01a4015861914da1df47f086590f0a19f42ed8e490322112c129877f0ec244e40e88ec32356) (ReplayFast.packedGroup 6 0x7421a85a9001d01be03580230096381c027406b8e160f34035405b804603b40ac82790226028c02d406b8046056413c80a300024a1c02dc0370e55013e0258064804f012c011849d004e341c00185a300d2002404d8084804f168c6838001093a43b4025800300d21e3c07f8027004601bc157807700d5012e3c785ad0c5a008c2db82f9009e1c2a023c0911c61008e02585ad0046011c0868064808f008c02583cd1021008e24e84ab0046042403240238046012c000811300ae1c2c76c83c700b6011c1e1405b8c9219348ed8d80808f016c023404b80021e3c025870b00f202b42db83370b4217347d68489009e3ea40558f9c815b16c432e88b680f347740254073803637fc543404b80461e3c00180ff0e160ee400e84fd007a37fc01d402d807600440168031035a3772010c02106c200a2012c545029a14a200fd0f300e5003e2448063015a3e7a004ce15027e000400f850900f20ccc032800916920d64831804b028e003c01090390049003e03085890dda440c0074079803e04fc420806480c301e4174401f827e385411a82bf055a0af4032804b1d26065c00f8378802b144c27e8034801304fc0328e15001203fc1a88175032e005400fcd27066621041ee845d0a36382c00f401581fe0d440ba8061249a056428880e6801303fc1a881750cce002415f839b169200542f38880802b065c1f7400981fe0d440ba8061249a414c8718e55002a02bc2f8906f001102be82980ff249a01842888e5506a2417c2f340ad9f4e13dc784408386ee077424840198032020a009c3f5002502ae1fd801281530fe400940a587fa004a050c3ff0025027e2018012813b101400940998776004a04bc3c10025024e1fb80128123101c009408f89be004a044c3d30025021e26b8012809701840254085a1da0aba040c0110076092c01e407f8216005a03dc3bf002501e616582c9001d01d601d81d3007901362378012807f063c01f834f057219942e3804d1ca2492483180ef02b5013601f804c80e7165c034400380060212037c00304990166001805880db000c897406b8006069a034c00304c1019e0018ab280cb000c0f54063800602d202dc003249d015e0019128809b000c8834047800622c2022c00315f900f60018a0e8077000c5484035800630f2018c003177900b60018c528053000c53840258006297a010c0031499006e0018a28802f000c58f401180062da2007c0031591003600189c280173184001c00d14da1dfc3778003000204ac134812c8007000c2d4800c80070074001800f1122087c27e800b14da1e1433e88531156465c3f1400f803a003400d80ab03ea078c05f81cd043e005c0228a6d0efe1bbc00084fd001e0084319802504d200448118b64804b002c0008a8f14c609c44dd4021804a1852007c0ab039a087c00b804514da1dfc377800b0002008406f870b151e2a340078a62804b0734022800b045e011a00dc0ab043e00042b7805a801f29b43c2867d0bc6004c2cb801b020a003a00dca6d0efe1bbc0008010802f16bc006c01d001629b43be8fe10efe1bfc001800109fa2ed45b080311511002e005800d002e0d44536877f0dde00040148054802f0074006837b1d2d003600b8013001a0ccc3f8830500160dec139811123e213a47408f6d046208641158e37000a39e47bc80c900ae025a00bc00d06661fc42d78258801b01146a3800d0b5e199c005825906a202ca006c0450b5e000c625400b80060034022821f004e186400b8061218618fc3be8fe10dee006c00580250dfa4482012c0031809006e00184d301f62c5a00bc003043e25d2006c21f00460004001806b001a073400b883f241e202a00bc333004600046d3801a801b0ccc1a782b10002020400d864b0c02183413b824f0525002e7138003808200342b18017000629b43bf874f0dde085c68b800b004a00b40e6856b1a323f1417983b9114a18cc06f803c805b0ac40058081006900960128217002e29b43bf874f001a127c25082b1005a020403280be805b07340ab8d19114900960128017001a085c00580030ac600d200bc217005a29b401d80010a561dfc3b0874f001a0d5c0ae863900a601ac00b8d6d22e222548f9844b01a900ee3be8fe10efe1d84006863900a601ac01d8063112900ee01d8bb8807b05ec30a402d805a003410b8037007a167401f8baf176e29b43be8fe1003a144c6aa403f8016065201ec00d042e00b42b188ab1776000c0058034805b0dec536877d1fc21dfc3a78639001a014c016803b0a9e35b468c83b9039a09cc0fb8b5f0c321e84543403b9872313c83f8b64805b0dec53687890ce61df47f08639001a014c129802d114230e45b28e19244e453428b8515014900b6536877d1fc21dfc37f86ef0e9e00346b68d190772073413981f7005a3bac2ce801d0c1612b481180ff16c608a4545402d96ce00c4547401794da1dfc37f86ef16ca2a340578bb880232d8c89b8a8a801b005c001800d002200b4000833314da1dfc3779255151a03cc4f2402d80020044536877f10f22a32008c017000629b43bf874f1a3207343e2800d06660042006c03b14da1dfc3a7877d000200345478619005a153c6b683b90f42279a016c03b146a003653687850cfa176c01f800d002e000c536877f0dde44dc0ea803b04520ccc37f874f0efa))) (q (q (ReplayFast.packedGroup 5 0x814885808d1cfa48dc7ca8447014e061428f8f9a808f01940308039008e3e62032c065005e024471740659f22027c71b406381563e342318f9280c302ac0528e3680bf008c7cc405b9e4602ac78f405980a2122200cc0190105015e00c81068007066c00140538032054a028c2f50005013e00c818c809b006417d404b803206ba022cff50005010e805800280831914001403f8cbe000a01ec643000500ee2d88002806f0064028403580320dc2019c01917d500c63238002805b00645ef40298a1a31c2013c019010e2a1c5ec8ad317b6245431282c90a9a12cc2cd4025800616dc0018fa5001a00947cb80a1012638d47c7855d0b660bf47d44025801a008e003804280430cdc001401f8b6e000a00dc5ad0005006609f8002802f3eb47d784b71bd5005600a80171c7e02747da4017812602a472040159f6638f40508fb08023072c0499216801b168400140098012002e2d980028013000c32f8ff5250a0092001c0010012005c036800700220b2c00c862306ba002c00186590f2a1bfc1a3801d0a2613d400f40038012005c00e801106ba005400682cb0006001c005854f09fa00d431184971a1100660208034802b001c00a801c802301040084017808200c2007c6230066196a006c00100d900260048056800f012c00c800d000e009c385800104f900360258027001a003c00b800900c5005e3c7802300960b9c3858007001e009c24e809b06e216e431890fb1b263e2a007c01b0012012c0008007003600fc0068003004e008c007804b007e001c0018023008a00f401d82c92352002a007c04d001e005a00dc02300960b9c0038001001a11a4001802701360dc47a1805f006e01646ed8075001f01ec0268a870216006a006c0010096015c007804b000e000c011870b0012014c06b802d0052008400682e706e2469c73d8f430bde019a016c04b000e1c2c1dc878f01fe009c6888003004606c4030812300d1003e000804b0046013c016878f0a8604244408727001d00b6032804b000e000c011849d005a03fc25683b900b61404543807f003500b6003804b00ca000c011802d00e6140402dc0450076042c01e402d800e012c027880500ca000c0138023093a0ee404c807b012e12bc0228075005a0204084810d1ac63d1c1a8806900b6247c11186311d7a0b8479d8117038e1a9479e40658096006202fc007004e3fba00cc03700c9001e3c7870b0ae6001a007c2e700bd001e02580270b52001c0318489001e017c11c85970b9a006202fced31f4a04cc79040078012012c2d480230b2e001a007c06b0ca6017c037865101da009c025802302b209e439380b70e8e) (ReplayFast.packedGroup 4 0x1401281c901b600340aa80190396485c00880130036002c0008023092200a40128459004e0072014c4b9010e12d40448a871ad6014c078402798d23ebc2e28028804700fc2a24019800a009400580dd0912123401f814c80270014012800b004e2a5400c8013001a001c0118127005a2cac584802f163900b6002802500162a549228361005900be04380891f3100b60058f871e3a03947c4853518ed009e009800d0016000401f80310c0a009c5588b2b059212ac1959042804f0014012800d00860554005802d004e2c22016c03f0062181425580ff0086004c0058001005a02242918a9a805b00fc018860509520014012800d0086055478f8f99027a02547184013800a0094006800b0066004c0218155006e009e044808f1f31004e005800d006600140128a95005a001c0118037248a02242854005800e007c0028469003600340058001002601148fa802f015602447188237004e072c21386df1f39009e0138036805f003400991f500163e6403080491f5a0bf40384013801a00bc7c880131f320f642318fac805f00340174005801a007c0038005007200be01780ab1f1a018c1ec4039800a003400f8f910026017a002c00d003e001c0238225000a08c411b801b001600e402d80510156068a028c0cf00ba01441828f771e8a)) (q (ReplayFast.packedGroup 3 0x4c00584a9095e182c30984550029002e003801b006a4a24864800b0a4e039200dc01d0013001c20a8008800b10540008013006a00140a6906d0036022a00ec0350046000c257801f002b347c00a4003800e4a2440d8002801f01141808045006a0b8c010801d0a26003c7de8f2b0f2a1bbc09c80548043001c28f40198112023c7234017859201f2002c0410009004e01e800480230084002c01f000a00940058059000e0014012800b250a089c1248005004a036c0088037001a0554005848d08b2115c00b4011801600448318005004a109c24640118022002c002802500861222008c005004a072406d800b09aa) (q (ReplayFast.packedGroup 2 0xac0038001009e01140118003003e00249358d1f009a00340258057011e35ec00c4001803e00d400580010046002400180050029002600484ae80170114000c007001600045438b5f001a2c0401b8c69002e4832005c035000e003c00d800b002649ac0584013800e103c01d874901c9002e0078035000e) (ReplayFast.packedGroup 0 0x22)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30784 : (runProg 6 (evenMask 217) (s30784,get4 s30784 0) p30784).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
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
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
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
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h23 h28 h30 h46 h55 h63 h64 h80 h84 h93 h102 h106 h108 h109 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s30784 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4278,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z917,Z5251,Z917,Z917⟩,⟨Z1829,(R Z5660 u102 102),Z1829,Z1829⟩,⟨(R u121 Z2954 121),Z6757,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4494,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),Z5361,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2064,(R Z5807 u117 117),Z2064,Z2064⟩,⟨Z3339,(R (R Z6997 u28 28) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u12 Z443 12),Z4932,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R Z1339 u122 122),Z5474,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6124,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3593,(R Z7322 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z710 7),Z5023,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5566 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2637 u52 52),Z6464,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3860,(R Z7734 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4346,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1004 84),(R Z5287 u109 109),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1873,Z5688,Z1873,Z1873⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6802 u108 108),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4537 u102 102) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1203 u20 20) u23 23),(R Z5392 u109 109),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5832 u109 109) u117 117),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3388,Z7112,Z3388,Z3388⟩⟩,⟨⟨(R Z540 u76 76),Z4954,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1388,Z5494,Z1388,Z1388⟩,⟨(R Z2449 u109 109),(R Z6220 u108 108),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3642,(R (R Z7448 u28 28) u80 80),Z3642,Z3642⟩⟩,⟨⟨(R u12 Z764 12),(R Z5043 u117 117),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R u1 Z1666 1),(R Z5590 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6544 u28 28),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3947,(R (R Z7755 u28 28) u108 108),Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4402 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1044 u23 23),Z5318,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u46 Z1935 46),(R (R Z5726 u102 102) u109 109),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6852 u108 108),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4614,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1227 84),(R Z5425 u93 93),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2213,(R Z5869 u117 117),Z2213,Z2213⟩,⟨Z3489,(R Z7217 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z4973 u93 93),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R Z1443 u76 76),(R Z5516 u93 93),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z6300 u80 80),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3739,(R Z7518 u108 108),Z3739,Z3739⟩⟩,⟨⟨(R u65 Z847 65),Z5203,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1728,Z5618,Z1728,Z1728⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),Z6636,(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩,⟨(R Z4091 u109 109),(R Z7799 u108 108),(R Z4091 u109 109),(R Z4091 u109 109)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4455 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1103,Z5340,Z1103,Z1103⟩,⟨(R u71 Z2021 71),(R (R Z5748 u102 102) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3303 126),Z6906,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4683,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1282 u93 93),(R Z5446 u109 109),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u12 Z2252 12),Z6020,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3545,Z7265,Z3545,Z3545⟩⟩,⟨⟨Z654,Z4993,Z654,Z654⟩,⟨(R u63 Z1560 63),(R (R Z5536 u93 93) u102 102),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2556 u117 117),Z6380,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3803,(R (R Z7596 u28 28) u55 55),Z3803,Z3803⟩⟩,⟨⟨(R u84 Z892 84),(R Z5226 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1796,Z5636,Z1796,Z1796⟩,⟨(R u116 Z2910 116),Z6720,(R u116 Z2910 116),(R u116 Z2910 116)⟩,(R Z4211 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4291,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z942 u20 20) u23 23),(R (R Z5260 u102 102) u109 109),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨(R Z1839 u52 52),Z5674,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u121 Z2958 121),(R Z6763 u55 55),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z268,Z4506,Z268,Z268⟩,⟨(R u71 Z1167 71),(R Z5367 u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2077 u102 102),(R Z5817 u109 109),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z3353,(R Z7038 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u106 Z473 106),(R Z4938 u93 93),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R Z1363 u28 28),Z5478,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2401,(R Z6168 u55 55),Z2401,Z2401⟩,⟨Z3609,(R Z7357 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z719 7),(R Z5029 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1637,(R Z5570 u93 93),Z1637,Z1637⟩,⟨(R u116 Z2644 116),(R Z6480 u108 108),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3864,(R Z7738 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4362,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1008 84),Z5296,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1888,(R Z5694 u117 117),Z1888,Z1888⟩,⟨(R u57 Z3033 57),(R Z6819 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4543 u102 102),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1209 84),Z5397,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z5841,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3430,(R Z7154 u108 108),Z3430,Z3430⟩⟩,⟨⟨Z545,Z4959,Z545,Z545⟩,⟨Z1392,(R Z5499 u117 117),Z1392,Z1392⟩,⟨(R (R Z2453 u109 109) u127 127),Z6240,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3656,(R (R Z7457 u80 80) u108 108),Z3656,Z3656⟩⟩,⟨⟨Z774,Z5048,Z774,Z774⟩,⟨(R u65 Z1692 65),(R Z5594 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6560 u28 28),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z4056,(R (R Z7762 u28 28) u55 55),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4411 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1070 u93 93),(R Z5323 u117 117),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1984 7),(R (R Z5730 u102 102) u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3195 126),Z6866,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4631 u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1239 57),(R Z5429 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2235,Z5968,Z2235,Z2235⟩,⟨Z3501,(R Z7234 u108 108),Z3501,Z3501⟩⟩,⟨⟨Z609,(R Z4977 u93 93),Z609,Z609⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5521 u93 93) u102 102),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),(R Z6316 u80 80),(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,⟨Z3762,(R (R Z7527 u28 28) u108 108),Z3762,Z3762⟩⟩,⟨⟨(R u65 Z856 65),Z5210,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u106 Z1752 106),Z5622,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u126 Z2816 126),(R Z6660 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4095,(R Z7827 u108 108),Z4095,Z4095⟩⟩⟩,⟨⟨⟨Z141,(R Z4472 u102 102),Z141,Z141⟩,⟨Z1108,Z5346,Z1108,Z1108⟩,⟨Z2030,(R Z5791 u109 109),Z2030,Z2030⟩,⟨Z3317,(R Z6934 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z404 1),Z4702,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5450 u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u12 Z2262 12),(R Z6044 u80 80),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3550,(R Z7274 u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u46 Z667 46),Z4997,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R Z1574 u23 23),(R (R Z5540 u93 93) u102 102),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6404,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3826,(R Z7626 u55 55),Z3826,Z3826⟩⟩,⟨⟨Z899,(R Z5233 u93 93),Z899,Z899⟩,⟨Z1813,(R Z5643 u117 117),Z1813,Z1813⟩,⟨(R u116 Z2917 116),(R Z6733 u80 80),(R u116 Z2917 116),(R u116 Z2917 116)⟩,(R Z4223 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4319,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z952 84),(R Z5277 u109 109),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1851,Z5678,Z1851,Z1851⟩,⟨(R u121 Z2962 121),(R Z6785 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z290,(R (R Z4524 u102 102) u109 109),Z290,Z290⟩,⟨(R u71 Z1174 71),(R Z5371 u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2081,(R Z5821 u109 109),Z2081,Z2081⟩,⟨Z3372,Z7056,Z3372,Z3372⟩⟩,⟨⟨(R u106 Z486 106),Z4943,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1372,(R (R Z5484 u109 109) u117 117),Z1372,Z1372⟩,⟨(R u63 Z2409 63),Z6184,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3615,(R (R Z7407 u80 80) u108 108),Z3615,Z3615⟩⟩,⟨⟨(R u7 Z725 7),(R Z5033 u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1653 u80 80),(R (R Z5577 u93 93) u117 117),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2658,Z6500,Z2658,Z2658⟩,⟨Z3880,(R (R Z7744 u28 28) u108 108),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z35,(R Z4376 u93 93),Z35,Z35⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5303 u117 117),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),Z5705,(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u121 Z3058 121),(R Z6841 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4548 u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1219 84),Z5409,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2189,(R Z5853 u117 117),Z2189,Z2189⟩,⟨Z3445,(R (R Z7192 u28 28) u80 80),Z3445,Z3445⟩⟩,⟨⟨(R u12 Z551 12),Z4963,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1424,(R Z5504 u117 117),Z1424,Z1424⟩,⟨(R u46 Z2458 46),(R Z6256 u28 28),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3689,(R (R Z7470 u80 80) u108 108),Z3689,Z3689⟩⟩,⟨⟨Z811,Z5054,Z811,Z811⟩,⟨(R u65 Z1700 65),(R (R Z5600 u102 102) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2709 116),Z6580,(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z4069,Z7769,Z4069,Z4069⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4427 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5328 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1995 7),(R Z5735 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3203 126),(R Z6878 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4643 u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1248 57),(R Z5435 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2239 u108 108),Z5984,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3519,(R Z7250 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z625,(R Z4983 u109 109),Z625,Z625⟩,⟨(R u126 Z1542 126),(R Z5526 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2515 57),(R (R Z6336 u80 80) u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3778,(R Z7568 u28 28),Z3778,Z3778⟩⟩,⟨⟨Z873,Z5215,Z873,Z873⟩,⟨Z1765,(R Z5627 u109 109),Z1765,Z1765⟩,⟨(R Z2874 u117 117),Z6680,(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨Z4112,(R (R Z7845 u55 55) u108 108),Z4112,Z4112⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4480,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1115,Z5350,Z1115,Z1115⟩,⟨Z2042,Z5796,Z2042,Z2042⟩,⟨Z3322,(R Z6972 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z421 65),Z4922,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1320,(R (R Z5456 u102 102) u109 109),Z1320,Z1320⟩,⟨(R u46 Z2300 46),Z6068,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3566,(R Z7283 u108 108),Z3566,Z3566⟩⟩,⟨⟨Z686,(R (R Z5004 u102 102) u109 109),Z686,Z686⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5555 u93 93) u117 117),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u116 Z2598 116),Z6424,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3830,(R Z7659 u55 55),Z3830,Z3830⟩⟩,⟨⟨(R u84 Z904 84),(R Z5239 u109 109),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1817,(R Z5648 u117 117),Z1817,Z1817⟩,⟨Z2924,Z6748,Z2924,Z2924⟩,Z4246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4323,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5281 u117 117),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u116 Z1860 116),(R (R Z5683 u109 109) u117 117),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6790 u80 80),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4528 u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1196,Z5385,Z1196,Z1196⟩,⟨(R u57 Z2097 57),(R Z5826 u109 109),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3382,(R Z7070 u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u12 Z503 12),Z4947,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1384,Z5489,Z1384,Z1384⟩,⟨Z2423,Z6200,Z2423,Z2423⟩,⟨Z3620,(R Z7439 u80 80),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z748 71),(R Z5038 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1657 u80 80),(R (R Z5582 u93 93) u117 117),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u116 Z2697 116),(R Z6520 u108 108),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3884,(R (R Z7750 u28 28) u108 108),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4394 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5313 u93 93),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u46 Z1926 46),(R (R Z5721 u102 102) u117 117),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z3071,(R Z6845 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z332 71),Z4595,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1223,(R (R Z5420 u93 93) u102 102),Z1223,Z1223⟩,⟨Z2198,Z5860,Z2198,Z2198⟩,⟨Z3471,Z7203,Z3471,Z3471⟩⟩,⟨⟨(R u12 Z559 12),(R (R Z4968 u93 93) u102 102),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u84 Z1431 84),(R Z5512 u93 93),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u46 Z2469 46),Z6276,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3697,(R Z7491 u28 28),Z3697,Z3697⟩⟩,⟨⟨(R u1 Z823 1),Z5196,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,(R (R Z5604 u102 102) u117 117),Z1712,Z1712⟩,⟨(R u116 Z2713 116),(R Z6600 u55 55),(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨(R Z4080 u102 102),(R Z7787 u108 108),(R Z4080 u102 102),(R Z4080 u102 102)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4442,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,(R Z5333 u93 93),Z1082,Z1082⟩,⟨(R u71 Z2013 71),(R (R Z5743 u102 102) u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R Z6891 u28 28),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),Z4662,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1270 121),(R Z5439 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2248,Z6004,Z2248,Z2248⟩,⟨Z3528,(R (R Z7256 u28 28) u55 55),Z3528,Z3528⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4987 u117 117),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1553,(R Z5530 u93 93),Z1553,Z1553⟩,⟨(R u121 Z2541 121),Z6356,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3786,(R Z7591 u28 28),Z3786,Z3786⟩⟩,⟨⟨(R Z886 u20 20),Z5220,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1788,Z5632,Z1788,Z1788⟩,⟨Z2878,(R Z6708 u55 55),Z2878,Z2878⟩,Z4195⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4486,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1125,Z5356,Z1125,Z1125⟩,⟨Z2052,Z5800,Z2052,Z2052⟩,⟨Z3328,(R Z6988 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z428 65),Z4928,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1331,(R (R Z5460 u102 102) u117 117),Z1331,Z1331⟩,⟨(R Z2321 u61 61),Z6092,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3575,(R (R Z7289 u55 55) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z5008 u102 102) u117 117),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5561 u93 93) u109 109),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2613,(R Z6448 u55 55),Z2613,Z2613⟩,⟨Z3837,(R (R Z7693 u28 28) u108 108),Z3837,Z3837⟩⟩,⟨⟨Z908,Z5245,Z908,Z908⟩,⟨Z1822,(R Z5656 u102 102),Z1822,Z1822⟩,⟨(R u57 Z2945 57),Z6753,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4266⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4280,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z932,Z5253,Z932,Z932⟩,⟨Z1831,(R Z5661 u102 102),Z1831,Z1831⟩,⟨(R u121 Z2955 121),Z6759,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4498 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5364 u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2073,Z5808,Z2073,Z2073⟩,⟨Z3341,Z7003,Z3341,Z3341⟩⟩,⟨⟨(R u12 Z452 12),Z4934,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R Z1340 u122 122),Z5475,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6136,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3594,(R Z7333 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z713 7),Z5024,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5567 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2638 u52 52) u55 55),Z6468,(R (R Z2638 u52 52) u55 55),(R (R Z2638 u52 52) u55 55)⟩,⟨Z3861,(R Z7735 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4350,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5289 u109 109),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1874,(R Z5689 u117 117),Z1874,Z1874⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6808 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4539 u102 102) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1205 u20 20) u23 23),(R (R Z5393 u109 109) u117 117),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨(R u121 Z2123 121),(R (R Z5833 u109 109) u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3390,(R Z7128 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R Z541 u76 76),(R Z4955 u102 102),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1389,(R Z5495 u117 117),Z1389,Z1389⟩,⟨(R (R Z2450 u109 109) u127 127),Z6224,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3645,(R (R (R Z7449 u28 28) u80 80) u108 108),Z3645,Z3645⟩⟩,⟨⟨(R u12 Z769 12),Z5044,(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R u1 Z1668 1),Z5591,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z6548 u28 28),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3967,(R (R Z7758 u28 28) u55 55),Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4405 u93 93) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1046 u23 23),(R Z5319 u109 109),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1937,(R (R Z5727 u102 102) u109 109),Z1937,Z1937⟩,⟨(R u116 Z3106 116),(R Z6855 u55 55),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4623 u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1228,(R Z5426 u93 93),Z1228,Z1228⟩,⟨Z2215,Z5956,Z2215,Z2215⟩,⟨Z3495,(R Z7223 u108 108),Z3495,Z3495⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z4974 u93 93),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1461,(R (R Z5517 u93 93) u117 117),Z1461,Z1461⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),(R Z6304 u80 80),(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,⟨Z3742,(R Z7522 u28 28),Z3742,Z3742⟩⟩,⟨⟨(R u65 Z849 65),Z5206,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1734 u42 42),Z5619,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6644,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z4092 u109 109),(R Z7812 u108 108),(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4458,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,(R Z5341 u102 102),Z1105,Z1105⟩,⟨(R u71 Z2022 71),(R Z5750 u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3304 126),Z6920,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u1 Z396 1),Z4686,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1288,Z5447,Z1288,Z1288⟩,⟨Z2259,(R Z6028 u55 55),Z2259,Z2259⟩,⟨Z3546,(R Z7268 u108 108),Z3546,Z3546⟩⟩,⟨⟨(R u46 Z656 46),(R Z4994 u109 109),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u63 Z1563 63),(R (R Z5537 u93 93) u102 102),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2560,Z6384,Z2560,Z2560⟩,⟨Z3805,(R Z7604 u55 55),Z3805,Z3805⟩⟩,⟨⟨(R u84 Z894 84),(R (R Z5227 u93 93) u109 109),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1799,(R Z5639 u117 117),Z1799,Z1799⟩,⟨(R u116 Z2911 116),(R Z6727 u108 108),(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R Z4212 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4292,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z943 u23 23),(R Z5261 u102 102),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1845,Z5675,Z1845,Z1845⟩,⟨(R u121 Z2959 121),(R Z6769 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z269,(R Z4518 u102 102),Z269,Z269⟩,⟨(R u71 Z1169 71),(R Z5368 u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2078 u102 102),(R Z5818 u109 109),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3355,(R Z7043 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u106 Z476 106),Z4939,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1364 u28 28),(R Z5481 u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2402,Z6172,Z2402,Z2402⟩,⟨Z3610,(R (R Z7358 u28 28) u108 108),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z720 7),(R Z5030 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1641,(R (R Z5573 u93 93) u117 117),Z1641,Z1641⟩,⟨(R u116 Z2645 116),Z6484,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3866,(R (R Z7740 u28 28) u55 55),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4371 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5299 u117 117),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1893,Z5696,Z1893,Z1893⟩,⟨(R u57 Z3034 57),(R Z6835 u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4544 u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1212,Z5398,Z1212,Z1212⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R Z5843 u117 117),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3437,(R Z7159 u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u12 Z547 12),Z4960,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1393,Z5500,Z1393,Z1393⟩,⟨Z2454,Z6244,Z2454,Z2454⟩,⟨Z3661,(R Z7458 u80 80),Z3661,Z3661⟩⟩,⟨⟨(R u12 Z775 12),Z5049,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u65 Z1694 65),Z5595,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2706 116),(R (R Z6568 u28 28) u55 55),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z4059,(R (R Z7763 u28 28) u108 108),Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4414 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1072 u117 117),Z5324,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1986 7),(R Z5732 u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3197 126),(R Z6868 u55 55),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4637 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1242 57),Z5431,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2236 u108 108),(R Z5972 u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3503,Z7241,Z3503,Z3503⟩⟩,⟨⟨Z620,Z4979,Z620,Z620⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5523 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2507,(R Z6324 u80 80),Z2507,Z2507⟩,⟨Z3763,(R Z7538 u55 55),Z3763,Z3763⟩⟩,⟨⟨Z859,(R Z5211 u102 102),Z859,Z859⟩,⟨(R u106 Z1753 106),Z5623,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R Z2821 u102 102) u117 117),Z6664,(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,⟨Z4099,(R (R Z7829 u55 55) u108 108),Z4099,Z4099⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4477,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1109,Z5347,Z1109,Z1109⟩,⟨Z2033,(R (R Z5792 u109 109) u117 117),Z2033,Z2033⟩,⟨Z3318,(R Z6940 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z405 1),(R Z4714 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5451,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2263 u42 42),Z6052,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3551,Z7275,Z3551,Z3551⟩⟩,⟨⟨(R Z673 u30 30),(R Z4998 u117 117),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1584,(R (R Z5551 u93 93) u109 109),Z1584,Z1584⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6408,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3827,(R Z7639 u108 108),Z3827,Z3827⟩⟩,⟨⟨(R u84 Z901 84),Z5235,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1814,Z5644,Z1814,Z1814⟩,⟨Z2920,(R Z6738 u28 28),Z2920,Z2920⟩,(R Z4224 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4320,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z969,Z5278,Z969,Z969⟩,⟨(R u116 Z1854 116),(R Z5680 u109 109),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u121 Z2963 121),(R Z6786 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z294,(R Z4525 u102 102),Z294,Z294⟩,⟨(R u71 Z1175 71),(R Z5382 u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2082 u102 102),(R Z5823 u109 109),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z3373,Z7061,Z3373,Z3373⟩⟩,⟨⟨(R Z487 u76 76),(R Z4944 u109 109),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1373,(R Z5485 u109 109),Z1373,Z1373⟩,⟨(R u63 Z2413 63),Z6188,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3616,(R (R Z7413 u28 28) u80 80),Z3616,Z3616⟩⟩,⟨⟨(R u71 Z742 71),(R Z5034 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1654,(R Z5578 u93 93),Z1654,Z1654⟩,⟨Z2665,Z6508,Z2665,Z2665⟩,⟨Z3881,(R (R Z7747 u28 28) u55 55),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4387 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1013 84),Z5305,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R Z5717 u102 102) u109 109),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u121 Z3059 121),(R Z6842 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4589 u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1220 84),Z5415,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2190,Z5855,Z2190,Z2190⟩,⟨Z3454,(R (R Z7198 u80 80) u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u12 Z553 12),Z4964,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u84 Z1425 84),Z5506,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2459,Z6260,Z2459,Z2459⟩,⟨Z3690,(R (R Z7479 u80 80) u108 108),Z3690,Z3690⟩⟩,⟨⟨(R u1 Z814 1),Z5193,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1701 65),(R Z5601 u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6584,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z4071,(R Z7772 u108 108),Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4428 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,(R (R Z5329 u93 93) u102 102),Z1076,Z1076⟩,⟨(R u71 Z2007 71),(R Z5736 u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3208 126),(R (R Z6880 u55 55) u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4644 u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1250 57),Z5436,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2240 u108 108),Z5988,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3521,(R Z7252 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R Z646 u93 93),Z4984,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u126 Z1544 126),(R Z5527 u93 93),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2518 57),(R Z6340 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3780,Z7572,Z3780,Z3780⟩⟩,⟨⟨Z882,Z5216,Z882,Z882⟩,⟨Z1773,(R (R Z5628 u109 109) u117 117),Z1773,Z1773⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6688 u55 55),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,Z4114⟩⟩,⟨⟨⟨Z194,(R Z4482 u109 109),Z194,Z194⟩,⟨Z1118,(R Z5352 u102 102),Z1118,Z1118⟩,⟨Z2044,Z5797,Z2044,Z2044⟩,⟨Z3324,Z6976,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z422 65),(R Z4923 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1322,(R Z5457 u102 102),Z1322,Z1322⟩,⟨(R u46 Z2302 46),Z6076,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3568,Z7284,Z3568,Z3568⟩⟩,⟨⟨Z695,(R Z5005 u102 102),Z695,Z695⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5556 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u116 Z2602 116),Z6428,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3832,(R Z7674 u108 108),Z3832,Z3832⟩⟩,⟨⟨(R u84 Z905 84),Z5241,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1818,Z5650,Z1818,Z1818⟩,⟨Z2928,(R Z6749 u80 80),Z2928,Z2928⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4334,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1001 84),Z5283,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u116 Z1863 116),(R Z5684 u109 109),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u57 Z3020 57),(R (R Z6792 u55 55) u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4531 u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1197,Z5387,Z1197,Z1197⟩,⟨(R Z2105 u42 42),(R (R Z5828 u109 109) u117 117),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3384,(R (R Z7072 u28 28) u80 80),Z3384,Z3384⟩⟩,⟨⟨Z519,Z4950,Z519,Z519⟩,⟨Z1385,(R Z5490 u117 117),Z1385,Z1385⟩,⟨Z2432,Z6208,Z2432,Z2432⟩,⟨Z3632,(R (R Z7440 u80 80) u108 108),Z3632,Z3632⟩⟩,⟨⟨(R u71 Z749 71),Z5039,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1658 u80 80),(R Z5584 u93 93),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u116 Z2698 116),Z6524,(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3886,(R Z7751 u28 28),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4396 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1017 84),Z5314,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1928,(R Z5722 u102 102),Z1928,Z1928⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z6847 u28 28) u55 55),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),Z4598,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1224,(R Z5422 u93 93),Z1224,Z1224⟩,⟨Z2207,(R Z5863 u117 117),Z2207,Z2207⟩,⟨Z3472,Z7204,Z3472,Z3472⟩⟩,⟨⟨(R u12 Z561 12),(R Z4970 u93 93),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1433,(R (R Z5513 u93 93) u109 109),Z1433,Z1433⟩,⟨Z2472,(R Z6280 u108 108),Z2472,Z2472⟩,⟨Z3716,Z7496,Z3716,Z3716⟩⟩,⟨⟨(R u1 Z825 1),(R Z5197 u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1715,(R Z5605 u102 102),Z1715,Z1715⟩,⟨Z2738,Z6604,Z2738,Z2738⟩,⟨Z4086,(R Z7790 u55 55),Z4086,Z4086⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4447,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,(R Z5334 u93 93),Z1088,Z1088⟩,⟨(R u71 Z2016 71),(R Z5744 u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6897 u108 108),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),Z4666,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1271 121),Z5440,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u12 Z2249 12),Z6008,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3530,Z7258,Z3530,Z3530⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z4988,(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1554,(R (R Z5533 u93 93) u102 102),Z1554,Z1554⟩,⟨(R u121 Z2542 121),Z6360,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3787,(R Z7592 u28 28),Z3787,Z3787⟩⟩,⟨⟨(R Z887 u20 20),(R Z5222 u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1789,Z5633,Z1789,Z1789⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),Z6713,(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64)⟩,(R Z4197 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4488,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1126,Z5357,Z1126,Z1126⟩,⟨Z2053,Z5802,Z2053,Z2053⟩,⟨Z3333,(R Z6992 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z430 65),(R Z4929 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1336 u122 122),(R Z5461 u102 102),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6100 u55 55),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3579,(R Z7295 u80 80),Z3579,Z3579⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z5009 u102 102),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1606,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1606,Z1606⟩,⟨Z2633,Z6452,Z2633,Z2633⟩,⟨Z3854,(R Z7704 u55 55),Z3854,Z3854⟩⟩,⟨⟨Z909,(R Z5247 u102 102),Z909,Z909⟩,⟨Z1823,(R Z5657 u102 102),Z1823,Z1823⟩,⟨(R u57 Z2946 57),(R Z6754 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4267⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4284 u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z938 u20 20) u23 23),(R Z5254 u117 117),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z1833,(R Z5672 u109 109),Z1833,Z1833⟩,⟨(R u121 Z2956 121),(R Z6760 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z247,(R Z4500 u117 117),Z247,Z247⟩,⟨(R u71 Z1163 71),(R (R Z5365 u102 102) u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2074,(R Z5811 u117 117),Z2074,Z2074⟩,⟨Z3351,(R Z7018 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u12 Z454 12),Z4935,(R u12 Z454 12),(R u12 Z454 12)⟩,⟨Z1341,Z5476,Z1341,Z1341⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6152,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3595,Z7337,Z3595,Z3595⟩⟩,⟨⟨(R u7 Z714 7),(R Z5025 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1633,(R (R Z5568 u93 93) u117 117),Z1633,Z1633⟩,⟨(R u116 Z2640 116),Z6472,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3862,(R Z7736 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4356 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5290 u109 109),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1879,Z5691,Z1879,Z1879⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6814 u108 108),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4540 u102 102) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1206 u23 23),(R Z5394 u109 109),(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨(R u121 Z2125 121),(R Z5835 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3425,(R (R Z7133 u28 28) u108 108),Z3425,Z3425⟩⟩,⟨⟨(R Z543 u76 76),Z4957,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1390,Z5496,Z1390,Z1390⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6232 u55 55),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3649,(R (R Z7450 u28 28) u80 80),Z3649,Z3649⟩⟩,⟨⟨(R u12 Z770 12),Z5045,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u1 Z1672 1),Z5592,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2703 116),(R Z6552 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z4054,(R (R Z7759 u28 28) u108 108),Z4054,Z4054⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4407 u93 93) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1047 u23 23),Z5320,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z1977,(R (R (R Z5728 u102 102) u109 109) u117 117),Z1977,Z1977⟩,⟨(R u116 Z3115 116),Z6864,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4624 u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1232,(R (R Z5427 u93 93) u117 117),Z1232,Z1232⟩,⟨Z2232,Z5960,Z2232,Z2232⟩,⟨Z3498,Z7227,Z3498,Z3498⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R Z4975 u93 93) u117 117),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5518 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),(R Z6308 u80 80),(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3754,(R Z7524 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R u65 Z853 65),(R Z5208 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u106 Z1740 106),Z5620,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u126 Z2809 126),(R Z6652 u55 55),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z4093,Z7824,Z4093,Z4093⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4462,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1106,Z5343,Z1106,Z1106⟩,⟨(R u71 Z2023 71),(R Z5789 u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3305 126),Z6926,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4694 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1296,Z5448,Z1296,Z1296⟩,⟨(R u12 Z2260 12),Z6036,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3547,(R Z7271 u55 55),Z3547,Z3547⟩⟩,⟨⟨Z657,Z4995,Z657,Z657⟩,⟨(R u63 Z1566 63),(R (R (R Z5538 u93 93) u102 102) u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6392,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3806,(R Z7614 u108 108),Z3806,Z3806⟩⟩,⟨⟨Z895,(R (R Z5231 u93 93) u117 117),Z895,Z895⟩,⟨Z1805,Z5640,Z1805,Z1805⟩,⟨Z2914,Z6731,Z2914,Z2914⟩,Z4219⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4303,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z945 84),(R Z5263 u102 102),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u116 Z1847 116),(R Z5676 u117 117),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u121 Z2960 121),(R Z6775 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z270,(R (R Z4521 u102 102) u109 109),Z270,Z270⟩,⟨(R u71 Z1171 71),(R (R Z5369 u102 102) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2079 u102 102),(R (R Z5819 u109 109) u117 117),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3357,(R Z7049 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u106 Z484 106),Z4940,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R Z1365 u28 28),(R Z5482 u109 109),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u63 Z2404 63),(R Z6176 u80 80),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3613,(R Z7379 u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z722 7),(R Z5031 u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1643,(R Z5574 u93 93),Z1643,Z1643⟩,⟨(R u116 Z2646 116),(R Z6492 u55 55),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3868,(R Z7741 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4374 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1010 84),Z5300,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1897,(R Z5698 u117 117),Z1897,Z1897⟩,⟨(R u121 Z3047 121),(R Z6839 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4546 u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1213 84),Z5401,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5847 u117 117),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3441,Z7160,Z3441,Z3441⟩⟩,⟨⟨(R u12 Z548 12),Z4961,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1421,Z5501,Z1421,Z1421⟩,⟨(R u46 Z2455 46),Z6248,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3663,(R Z7461 u80 80),Z3663,Z3663⟩⟩,⟨⟨(R u12 Z777 12),(R Z5051 u117 117),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u65 Z1695 65),Z5596,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6572,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z4064,(R (R (R Z7765 u28 28) u55 55) u108 108),Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4416 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5325,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1990 7),(R Z5733 u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3199 126),(R Z6874 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4638 u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1244 57),(R Z5432 u102 102),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2237 u108 108),Z5976,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3505,(R Z7244 u108 108),Z3505,Z3505⟩⟩,⟨⟨Z621,(R Z4980 u102 102),Z621,Z621⟩,⟨(R u126 Z1539 126),(R (R Z5524 u93 93) u109 109),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u57 Z2509 57),(R Z6328 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3775,(R Z7548 u108 108),Z3775,Z3775⟩⟩,⟨⟨Z864,Z5213,Z864,Z864⟩,⟨(R u106 Z1758 106),(R Z5625 u109 109),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6672 u55 55),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨(R Z4108 u117 117),(R Z7836 u55 55),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4478,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1112,(R Z5348 u117 117),Z1112,Z1112⟩,⟨Z2036,(R Z5793 u109 109),Z2036,Z2036⟩,⟨Z3319,(R Z6955 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z415 65),(R Z4716 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5452,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2297 46),Z6056,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3563,(R Z7277 u55 55),Z3563,Z3563⟩⟩,⟨⟨Z683,Z4999,Z683,Z683⟩,⟨Z1585,(R Z5553 u93 93),Z1585,Z1585⟩,⟨(R u116 Z2589 116),(R Z6412 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3828,(R (R Z7648 u28 28) u108 108),Z3828,Z3828⟩⟩,⟨⟨(R u84 Z902 84),(R Z5236 u102 102),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1815,Z5645,Z1815,Z1815⟩,⟨(R u116 Z2921 116),Z6741,(R u116 Z2921 116),(R u116 Z2921 116)⟩,Z4227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4321,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z998 84),Z5279,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u116 Z1856 116),(R Z5681 u109 109),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6788 u80 80),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4526 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1177,Z5383,Z1177,Z1177⟩,⟨Z2083,(R (R Z5824 u109 109) u117 117),Z2083,Z2083⟩,⟨Z3375,(R Z7064 u108 108),Z3375,Z3375⟩⟩,⟨⟨Z493,Z4945,Z493,Z493⟩,⟨Z1379,(R Z5486 u109 109),Z1379,Z1379⟩,⟨(R u63 Z2418 63),Z6192,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3617,(R (R Z7419 u80 80) u108 108),Z3617,Z3617⟩⟩,⟨⟨(R u71 Z745 71),Z5036,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1655 u80 80),(R Z5579 u93 93),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u116 Z2694 116),Z6512,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3882,(R Z7748 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4390 u93 93) u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5307 u117 117),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5719 u102 102),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z3060 121),(R Z6843 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4590 u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1221 84),(R Z5418 u93 93),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2194,(R Z5857 u117 117),Z2194,Z2194⟩,⟨Z3469,(R Z7199 u80 80),Z3469,Z3469⟩⟩,⟨⟨(R u12 Z555 12),(R Z4966 u93 93),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1427,(R Z5509 u93 93),Z1427,Z1427⟩,⟨Z2461,Z6268,Z2461,Z2461⟩,⟨Z3691,(R (R Z7483 u80 80) u108 108),Z3691,Z3691⟩⟩,⟨⟨(R u1 Z817 1),(R Z5194 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1703 65),(R Z5602 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z6588 u108 108),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z4074,(R Z7778 u108 108),Z4074,Z4074⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4434,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1077,(R Z5331 u93 93),Z1077,Z1077⟩,⟨(R u71 Z2010 71),(R Z5738 u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z6886 u80 80),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4650,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1251 57),Z5437,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2241,(R Z5992 u28 28),Z2241,Z2241⟩,⟨Z3524,(R (R Z7253 u28 28) u108 108),Z3524,Z3524⟩⟩,⟨⟨(R Z647 u109 109),Z4985,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u126 Z1545 126),(R (R Z5528 u93 93) u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u57 Z2524 57),(R (R Z6348 u55 55) u80 80),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3783,(R Z7589 u28 28),Z3783,Z3783⟩⟩,⟨⟨Z884,(R Z5218 u117 117),Z884,Z884⟩,⟨Z1782,(R Z5629 u109 109),Z1782,Z1782⟩,⟨(R Z2876 u127 127),(R Z6692 u108 108),(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4116⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4484 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1123,Z5354,Z1123,Z1123⟩,⟨Z2046,(R Z5798 u117 117),Z2046,Z2046⟩,⟨Z3325,(R Z6978 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z424 65),Z4925,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1326,(R Z5458 u102 102),Z1326,Z1326⟩,⟨(R u46 Z2304 46),Z6080,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3570,(R Z7286 u55 55),Z3570,Z3570⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z5006 u102 102),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5559 u93 93) u109 109),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2605,Z6432,Z2605,Z2605⟩,⟨Z3833,(R Z7688 u28 28),Z3833,Z3833⟩⟩,⟨⟨(R u84 Z906 84),Z5242,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1819,(R Z5654 u102 102),Z1819,Z1819⟩,⟨(R u57 Z2939 57),Z6750,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4342,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1002 84),(R Z5285 u109 109),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1866 u108 108),(R Z5685 u109 109),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u57 Z3021 57),Z6794,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z4532 u102 102),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1198,(R Z5390 u109 109),Z1198,Z1198⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5829 u109 109),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3385,(R (R Z7078 u80 80) u108 108),Z3385,Z3385⟩⟩,⟨⟨Z535,(R Z4952 u93 93),Z535,Z535⟩,⟨Z1386,Z5491,Z1386,Z1386⟩,⟨Z2434,Z6212,Z2434,Z2434⟩,⟨Z3635,(R (R Z7444 u28 28) u80 80),Z3635,Z3635⟩⟩,⟨⟨(R u71 Z751 71),Z5040,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1659,(R Z5587 u102 102),Z1659,Z1659⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6532 u55 55),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3923,(R (R Z7753 u28 28) u55 55),Z3923,Z3923⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4399 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,Z5315,Z1023,Z1023⟩,⟨(R u46 Z1929 46),(R Z5723 u102 102),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6848,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z334,Z4599,Z334,Z334⟩,⟨(R u84 Z1225 84),(R (R Z5423 u93 93) u109 109),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2210,(R Z5864 u117 117),Z2210,Z2210⟩,⟨Z3473,Z7210,Z3473,Z3473⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z4971 u93 93) u109 109),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u84 Z1435 84),(R Z5514 u93 93),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2479 u64 64),Z6284,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3719,Z7507,Z3719,Z3719⟩⟩,⟨⟨(R u65 Z843 65),Z5199,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1718,(R Z5606 u102 102),Z1718,Z1718⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),(R Z6628 u55 55),(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩,⟨Z4087,(R Z7791 u108 108),Z4087,Z4087⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4450,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5335 u93 93),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2018 71),(R Z5745 u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3301 126),Z6903,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4674,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1276 121),Z5441,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2250,Z6012,Z2250,Z2250⟩,⟨Z3531,(R Z7261 u108 108),Z3531,Z3531⟩⟩,⟨⟨Z652,Z4989,Z652,Z652⟩,⟨(R u63 Z1557 63),(R (R (R Z5534 u93 93) u102 102) u109 109),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u121 Z2547 121),(R Z6364 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3789,(R (R Z7593 u28 28) u108 108),Z3789,Z3789⟩⟩,⟨⟨(R Z890 u20 20),(R Z5223 u93 93),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1790,(R Z5634 u117 117),Z1790,Z1790⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),Z6717,(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64)⟩,(R Z4199 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4490,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1127,Z5358,Z1127,Z1127⟩,⟨Z2055,(R Z5803 u117 117),Z2055,Z2055⟩,⟨Z3335,(R Z6994 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z431 65),Z4930,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1337 u122 122),(R Z5462 u102 102),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6104,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3589,(R (R Z7297 u28 28) u80 80),Z3589,Z3589⟩⟩,⟨⟨Z705,(R Z5010 u102 102),Z705,Z705⟩,⟨Z1614,(R (R Z5563 u93 93) u109 109),Z1614,Z1614⟩,⟨(R (R Z2634 u52 52) u55 55),(R Z6456 u28 28),(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩,⟨Z3858,(R Z7714 u108 108),Z3858,Z3858⟩⟩,⟨⟨Z910,Z5249,Z910,Z910⟩,⟨Z1825,(R Z5658 u102 102),Z1825,Z1825⟩,⟨(R u57 Z2947 57),Z6755,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4271 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4286,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z940 u20 20) u23 23),(R Z5259 u102 102),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨Z1836,Z5673,Z1836,Z1836⟩,⟨(R u121 Z2957 121),Z6761,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z267,Z4502,Z267,Z267⟩,⟨(R u71 Z1165 71),(R Z5366 u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2076,(R Z5812 u117 117),Z2076,Z2076⟩,⟨Z3352,(R Z7027 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z472,Z4937,Z472,Z472⟩,⟨Z1358,(R Z5477 u117 117),Z1358,Z1358⟩,⟨(R u46 (R Z2370 u42 42) 46),Z6160,(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3596,(R Z7356 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z716 7),Z5026,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1634,(R Z5569 u93 93),Z1634,Z1634⟩,⟨(R u116 Z2642 116),Z6476,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3863,(R (R Z7737 u28 28) u108 108),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4360,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1007 84),Z5295,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1885,Z5693,Z1885,Z1885⟩,⟨(R u57 Z3032 57),Z6818,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4542 u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1207 u20 20) u23 23),(R Z5395 u109 109),(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,⟨(R u106 Z2171 106),Z5838,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3428,Z7152,Z3428,Z3428⟩⟩,⟨⟨(R Z544 u76 76),(R Z4958 u109 109),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1391,Z5497,Z1391,Z1391⟩,⟨(R Z2452 u127 127),(R Z6236 u80 80),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3651,(R (R (R Z7452 u28 28) u55 55) u80 80),Z3651,Z3651⟩⟩,⟨⟨(R u12 Z771 12),(R Z5047 u117 117),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u65 Z1689 65),Z5593,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2704 116),(R (R Z6556 u28 28) u108 108),(R u116 Z2704 116),(R u116 Z2704 116)⟩,⟨Z4055,(R Z7760 u28 28),Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4408 u93 93) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1049 u23 23),Z5321,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u7 Z1981 7),(R (R Z5729 u102 102) u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z6865 u108 108),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4628 u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1235,(R Z5428 u93 93),Z1235,Z1235⟩,⟨Z2233,Z5964,Z2233,Z2233⟩,⟨Z3500,Z7232,Z3500,Z3500⟩⟩,⟨⟨Z599,(R Z4976 u93 93),Z599,Z599⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5519 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2504 u80 80) u110 110),(R (R Z6312 u28 28) u80 80),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3756,(R Z7526 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u65 Z854 65),Z5209,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u106 Z1746 106),(R Z5621 u117 117),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u126 Z2813 126),Z6656,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z4094,(R Z7826 u55 55),Z4094,Z4094⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4470 u102 102),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1107,(R Z5344 u109 109),Z1107,Z1107⟩,⟨Z2024,(R Z5790 u109 109),Z2024,Z2024⟩,⟨(R u126 Z3306 126),(R Z6928 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u1 Z401 1),Z4698,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5449,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u12 Z2261 12),Z6040,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3548,Z7273,Z3548,Z3548⟩⟩,⟨⟨Z663,Z4996,Z663,Z663⟩,⟨(R u63 Z1569 63),(R (R Z5539 u93 93) u102 102),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6400 u55 55),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3823,(R Z7623 u108 108),Z3823,Z3823⟩⟩,⟨⟨Z897,(R Z5232 u93 93),Z897,Z897⟩,⟨Z1808,Z5641,Z1808,Z1808⟩,⟨(R u116 Z2916 116),Z6732,(R u116 Z2916 116),(R u116 Z2916 116)⟩,(R Z4221 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4306,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z948 84),(R Z5266 u102 102),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u116 Z1850 116),Z5677,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u121 Z2961 121),(R (R Z6783 u28 28) u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z287,(R (R Z4523 u102 102) u109 109),Z287,Z287⟩,⟨(R u71 Z1172 71),(R Z5370 u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2080 u102 102),(R Z5820 u109 109),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3359,Z7050,Z3359,Z3359⟩⟩,⟨⟨(R u106 Z485 106),(R Z4941 u102 102),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1370,(R Z5483 u109 109),Z1370,Z1370⟩,⟨(R u63 Z2407 63),Z6180,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3614,(R Z7391 u55 55),Z3614,Z3614⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5032 u109 109) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1650,(R Z5575 u93 93),Z1650,Z1650⟩,⟨(R u116 Z2647 116),(R Z6496 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3875,(R Z7743 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4375 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5301,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z5703 u117 117),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u121 Z3048 121),(R Z6840 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4547 u102 102),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1217,Z5403,Z1217,Z1217⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z5850,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3443,(R Z7184 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u12 Z550 12),(R Z4962 u117 117),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u84 Z1422 84),(R Z5503 u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u46 Z2456 46),Z6252,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3665,(R (R Z7464 u80 80) u108 108),Z3665,Z3665⟩⟩,⟨⟨Z782,(R Z5052 u117 117),Z782,Z782⟩,⟨(R u65 Z1698 65),(R Z5599 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6576,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨(R Z4067 u93 93),(R (R Z7767 u28 28) u55 55),(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4422,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5327 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1992 7),(R (R Z5734 u102 102) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3201 126),(R Z6877 u55 55),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4640 u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1245 57),Z5434,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2238 u108 108),Z5980,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3506,(R Z7248 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z623,Z4982,Z623,Z623⟩,⟨(R u126 Z1541 126),(R Z5525 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2512 57),(R Z6332 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3776,(R Z7557 u108 108),Z3776,Z3776⟩⟩,⟨⟨Z869,(R Z5214 u109 109),Z869,Z869⟩,⟨(R Z1761 u102 102),(R Z5626 u109 109),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6676 u108 108),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨Z4111,(R Z7843 u108 108),Z4111,Z4111⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4479,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1114,Z5349,Z1114,Z1114⟩,⟨Z2041,(R Z5794 u109 109),Z2041,Z2041⟩,⟨Z3321,(R Z6961 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z418 65),Z4722,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1317,(R Z5455 u102 102),Z1317,Z1317⟩,⟨(R u46 Z2299 46),Z6060,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3564,(R Z7282 u55 55),Z3564,Z3564⟩⟩,⟨⟨Z684,(R Z5003 u102 102),Z684,Z684⟩,⟨(R Z1600 u93 93),(R Z5554 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2596,Z6416,Z2596,Z2596⟩,⟨Z3829,Z7654,Z3829,Z3829⟩⟩,⟨⟨(R u84 Z903 84),Z5238,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1816,(R Z5647 u117 117),Z1816,Z1816⟩,⟨(R u116 Z2923 116),(R Z6744 u108 108),(R u116 Z2923 116),(R u116 Z2923 116)⟩,(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4322,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z999 84),Z5280,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1857,(R Z5682 u109 109),Z1857,Z1857⟩,⟨Z3018,(R (R Z6789 u80 80) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R Z296 u102 102),(R Z4527 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1182,Z5384,Z1182,Z1182⟩,⟨(R u57 Z2095 57),(R Z5825 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3376,Z7065,Z3376,Z3376⟩⟩,⟨⟨(R u12 Z496 12),Z4946,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1381,Z5488,Z1381,Z1381⟩,⟨(R u63 Z2420 63),(R Z6196 u28 28),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3619,(R Z7428 u80 80),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z746 71),Z5037,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1656 u80 80),(R (R Z5581 u93 93) u117 117),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6516,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3883,(R Z7749 u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4392 u93 93) u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5310,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1925,(R Z5720 u102 102),Z1925,Z1925⟩,⟨(R Z3069 u127 127),(R (R Z6844 u28 28) u108 108),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z331 71),Z4594,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1222,(R Z5419 u93 93),Z1222,Z1222⟩,⟨Z2196,(R Z5858 u117 117),Z2196,Z2196⟩,⟨Z3470,(R (R Z7201 u55 55) u80 80),Z3470,Z3470⟩⟩,⟨⟨(R u12 Z557 12),(R Z4967 u93 93),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u84 Z1429 84),(R (R Z5510 u93 93) u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2463,Z6272,Z2463,Z2463⟩,⟨Z3696,(R (R (R Z7485 u55 55) u80 80) u108 108),Z3696,Z3696⟩⟩,⟨⟨(R u1 Z819 1),Z5195,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1706,(R Z5603 u102 102),Z1706,Z1706⟩,⟨(R u116 (R u84 Z2712 84) 116),Z6592,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z4076,Z7779,Z4076,Z4076⟩⟩⟩,⟨⟨⟨Z88,(R Z4438 u109 109),Z88,Z88⟩,⟨Z1079,(R (R Z5332 u93 93) u109 109),Z1079,Z1079⟩,⟨(R u71 Z2012 71),(R Z5741 u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),Z6889,(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),Z4654,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1265 121),Z5438,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2247,Z5996,Z2247,Z2247⟩,⟨Z3527,(R Z7254 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z4986,(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u126 Z1546 126),(R Z5529 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2535 121),Z6352,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3784,(R Z7590 u28 28),Z3784,Z3784⟩⟩,⟨⟨(R Z885 u20 20),Z5219,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1787,(R Z5630 u109 109),Z1787,Z1787⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z6700 u55 55) u108 108),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4191⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4485,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1124,(R Z5355 u109 109),Z1124,Z1124⟩,⟨Z2047,Z5799,Z2047,Z2047⟩,⟨Z3326,Z6986,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z427 65),(R Z4926 u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1328,(R Z5459 u102 102),Z1328,Z1328⟩,⟨Z2310,Z6084,Z2310,Z2310⟩,⟨Z3572,(R Z7287 u108 108),Z3572,Z3572⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z5007 u102 102),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R Z1604 u127 127),(R (R Z5560 u93 93) u109 109),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2611 u122 122),Z6440,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3835,(R Z7690 u28 28),Z3835,Z3835⟩⟩,⟨⟨Z907,(R Z5243 u117 117),Z907,Z907⟩,⟨Z1820,(R (R Z5655 u102 102) u109 109),Z1820,Z1820⟩,⟨(R u57 Z2941 57),Z6752,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4265⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4345,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5286 u109 109),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1871,Z5687,Z1871,Z1871⟩,⟨(R u57 Z3022 57),Z6795,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4535 u102 102),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1202,(R Z5391 u109 109),Z1202,Z1202⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5830 u109 109),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3386,(R Z7097 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z538,Z4953,Z538,Z538⟩,⟨Z1387,Z5492,Z1387,Z1387⟩,⟨(R (R Z2448 u109 109) u127 127),Z6216,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3639,(R (R Z7446 u28 28) u80 80),Z3639,Z3639⟩⟩,⟨⟨(R u12 Z759 12),Z5042,(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R u1 Z1663 1),Z5589,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2700 116),(R Z6536 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3939,(R Z7754 u28 28),Z3939,Z3939⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4400 u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1032,(R Z5316 u102 102),Z1032,Z1032⟩,⟨(R u46 Z1933 46),(R (R Z5725 u102 102) u109 109),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6849,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4602,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1226 84),(R Z5424 u93 93),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2212,Z5866,Z2212,Z2212⟩,⟨Z3488,(R Z7211 u108 108),Z3488,Z3488⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z4972 u93 93),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u84 Z1438 84),(R Z5515 u93 93),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2488,(R Z6292 u55 55),Z2488,Z2488⟩,⟨Z3725,(R Z7508 u108 108),Z3725,Z3725⟩⟩,⟨⟨(R u65 Z845 65),(R Z5200 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1724,(R Z5617 u109 109),Z1724,Z1724⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),Z6632,(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩,⟨(R Z4090 u109 109),(R (R Z7793 u55 55) u108 108),(R Z4090 u109 109),(R Z4090 u109 109)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4453 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5338 u93 93),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),(R (R Z5747 u102 102) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3302 126),Z6905,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z387,(R Z4679 u117 117),Z387,Z387⟩,⟨(R u121 Z1277 121),(R Z5443 u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u12 Z2251 12),(R Z6016 u108 108),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3534,Z7262,Z3534,Z3534⟩⟩,⟨⟨Z653,(R Z4991 u102 102),Z653,Z653⟩,⟨Z1559,(R (R Z5535 u93 93) u102 102),Z1559,Z1559⟩,⟨(R u121 Z2548 121),Z6368,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3801,(R Z7594 u28 28),Z3801,Z3801⟩⟩,⟨⟨(R u84 Z891 84),(R (R Z5224 u93 93) u102 102),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1791,Z5635,Z1791,Z1791⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6719,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z4208⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4492,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1128,Z5360,Z1128,Z1128⟩,⟨Z2061,Z5804,Z2061,Z2061⟩,⟨Z3337,(R Z6995 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z440,Z4931,Z440,Z440⟩,⟨(R Z1338 u122 122),(R Z5473 u109 109),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6112 u80 80),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3591,(R (R Z7303 u80 80) u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z707 7),(R Z5021 u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5564 u93 93) u109 109),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2635 u52 52) u55 55),Z6460,(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩,⟨Z3859,(R Z7723 u108 108),Z3859,Z3859⟩⟩,⟨⟨Z915,(R Z5250 u109 109),Z915,Z915⟩,⟨Z1827,(R (R Z5659 u102 102) u117 117),Z1827,Z1827⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6756,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4272 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30784 ok30784)
