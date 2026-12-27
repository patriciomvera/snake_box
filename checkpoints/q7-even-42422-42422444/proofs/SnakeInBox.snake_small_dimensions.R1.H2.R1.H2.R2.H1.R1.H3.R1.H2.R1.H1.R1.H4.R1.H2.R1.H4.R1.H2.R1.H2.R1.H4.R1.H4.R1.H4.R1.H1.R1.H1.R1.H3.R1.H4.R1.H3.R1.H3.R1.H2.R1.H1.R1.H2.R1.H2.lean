import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s26737 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 981879286095626284) (lf 57349) (lf 57349)) (node (lf 10773132750418740527108) (lf 1008900880974135340) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 114912455614661) (lf 1026943868799320160) (lf 114912455614661) (lf 114912455614661)) (node (lf 2023603) (lf 7674593220167616217120) (lf 2023603) (lf 2023603))) (node (node (lf 221195) (lf 8456192011) (lf 221195) (lf 221195)) (node (lf 103915728511117) (lf 8265123228703135580212) (lf 103915728511117) (lf 103915728511117)) (node (lf 15101206735) (lf 7453205256490795139080) (lf 15101206735) (lf 15101206735)) (node (lf 3178765) (lf 8191237171017337569328) (lf 3178765) (lf 3178765))) (node (node (lf 3422724115) (lf 1117019160485757030) (lf 3422724115) (lf 3422724115)) (node (lf 1387137825643986964) (lf 1035933474257109050) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 105785658228184424395685918) (lf 7305631306099873546252) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3359035)) (node (node (lf 10805747853) (lf 1035947767908483096) (lf 10805747853) (lf 10805747853)) (node (lf 141300197744801) (lf 1116998269160849472) (lf 141300197744801) (lf 141300197744801)) (node (lf 9076870067985174806694) (lf 7674737328758622568468) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539313))) (node (node (node (lf 1204359) (lf 900818890580885556) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 8486529189186280128556) (lf 1368103) (lf 1368103)) (node (lf 1486230763019452426) (lf 5903588682303826657288) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 16712130791) (lf 7674728328156437577760) (lf 16712130791) (lf 16712130791))) (node (node (lf 1155205) (lf 109956934729739) (lf 1155205) (lf 1155205)) (node (lf 16040468655) (lf 1035926878798266420) (lf 16040468655) (lf 16040468655)) (node (lf 1794259) (lf 6494019600652427411464) (lf 1794259) (lf 1794259)) (node (lf 3162391) (lf 936857586492899398) (lf 3162391) (lf 3162391))) (node (node (lf 1220629) (lf 94566456066072) (lf 1220629) (lf 1220629)) (node (lf 105015642841239) (lf 1008926169741606970) (lf 105015642841239) (lf 105015642841239)) (node (lf 17248821471) (lf 909831587729326092) (lf 17248821471) (lf 17248821471)) (lf 3162439)) (node (node (lf 10805829783) (lf 1117024657037197336) (lf 10805829783) (lf 10805829783)) (node (lf 5570601027) (lf 9150593976835685220424) (lf 5570601027) (lf 5570601027)) (node (lf 1974473) (lf 6125057705276382412822) (lf 1974473) (lf 1974473)) (lf 3359103))) (node (node (node (lf 4630683653) (lf 900819990092513334) (lf 4630683653) (lf 4630683653)) (node (lf 1368201) (lf 819754096684089396) (lf 1368201) (lf 1368201)) (node (lf 13557596300) (lf 7231790284410349322248) (lf 13557596300) (lf 13557596300)) (node (lf 1720444884563640414) (lf 7674737337554715590692) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1302663) (lf 125353654517846) (lf 1302663) (lf 1302663)) (node (lf 11216124835161333678096) (lf 900819986804178998) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 65426780905495) (lf 999900281473581064) (lf 65426780905495) (lf 65426780905495)) (lf 3277089)) (node (node (lf 47832447000599) (lf 1035927976698888216) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953526453) (lf 1117024657037197370) (lf 12953526453) (lf 12953526453)) (node (lf 1892579) (lf 7231844334202947633172) (lf 1892579) (lf 1892579)) (lf 3244369)) (node (node (lf 10625756967207516225552) (lf 8412535047308448284716) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1459205866317692932) (lf 119855223881814) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 69826438291535) (lf 828759098526138390) (lf 69826438291535) (lf 69826438291535)) (lf 94567060045848))) (node (node (node (lf 1122439) (lf 109960491499578) (lf 1122439) (lf 1122439)) (node (lf 11745452195) (lf 864790092957876276) (lf 11745452195) (lf 11745452195)) (node (lf 16040730831) (lf 7453160220494521352200) (lf 16040730831) (lf 16040730831)) (node (lf 3252619) (lf 7453376409769309945894) (lf 3252619) (lf 3252619))) (node (node (lf 5436088337) (lf 1035951068658057312) (lf 5436088337) (lf 5436088337)) (node (lf 3691421747) (lf 9150566945342316298294) (lf 3691421747) (lf 3691421747)) (node (lf 120410684874907) (lf 7305577262904345001996) (lf 120410684874907) (lf 120410684874907)) (lf 3457325)) (node (node (lf 1261025489527668744) (lf 1080969471201902616) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 864796144030826654) (lf 105561572687936) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 61029808365639) (lf 828759098391920660) (lf 61029808365639) (lf 61029808365639)) (lf 3391845)) (node (node (lf 3422871587) (lf 8043645201829859950636) (lf 3422871587) (lf 3422871587)) (node (lf 98531217821735768226848774) (lf 8486511200076538052698) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16175194289) (lf 7674737329858134196246) (lf 16175194289) (lf 16175194289)) (lf 125353654517784)))) (node (node (node (node (lf 548869) (lf 1026915282369413164) (lf 548869) (lf 548869)) (node (lf 12148056227) (lf 1116987273641639980) (lf 12148056227) (lf 12148056227)) (node (lf 14027399367) (lf 1117015861346893920) (lf 14027399367) (lf 14027399367)) (node (lf 135255098540210) (lf 7231916398394055458848) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1269899) (lf 981890280943468608) (lf 1269899) (lf 1269899)) (node (lf 846773498580123788) (lf 9150566944242804670516) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16174948553) (lf 6272631650169745866760) (lf 16174948553) (lf 16174948553)) (node (lf 3293453) (lf 8191291214212866113584) (lf 3293453) (lf 3293453))) (node (node (lf 5570224147) (lf 1117024658043895920) (lf 5570224147) (lf 5570224147)) (node (lf 846777897163571364) (lf 109956934729786) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1008928926708908190) (lf 828753600296828940) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3506491)) (node (node (lf 87971266199692) (lf 1026943867054456856) (lf 87971266199692) (lf 87971266199692)) (node (lf 106115288670369) (lf 1035937872303800392) (lf 106115288670369) (lf 106115288670369)) (node (lf 16712081639) (lf 6125012669280108625942) (lf 16712081639) (lf 16712081639)) (lf 3506547))) (node (node (node (lf 1335443) (lf 981883684142137396) (lf 1335443) (lf 1335443)) (node (lf 10846928735012479320070) (lf 8855473077860397006892) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14698504387) (lf 6493884492663606050824) (lf 14698504387) (lf 14698504387)) (node (lf 2039929) (lf 7674755349754201849888) (lf 2039929) (lf 2039929))) (node (node (lf 647185) (lf 1026930675263766600) (lf 647185) (lf 647185)) (node (lf 12819226791) (lf 900819985864540214) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 7674611221371986198536) (lf 14698569875) (lf 14698569875)) (node (lf 3293463) (lf 999913478834339920) (lf 3293463) (lf 3293463))) (node (node (lf 1243022085866012676) (lf 98961818288152) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 7010591510958326464662) (lf 119855223881786) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101206689) (lf 6124994653782087483412) (lf 15101206689) (lf 15101206689)) (lf 3293511)) (node (node (lf 12819095707) (lf 7084360466799689891884) (lf 12819095707) (lf 12819095707)) (node (lf 6644359235) (lf 9150611991234194735176) (lf 6644359235) (lf 6644359235)) (node (lf 16040681643) (lf 7305649325995941199894) (lf 16040681643) (lf 16040681643)) (lf 3473791))) (node (node (node (lf 11074084997) (lf 1008906381149601846) (lf 11074084997) (lf 11074084997)) (node (lf 1515685) (lf 1008905279020417076) (lf 1515685) (lf 1515685)) (node (lf 5436465223) (lf 8191020976244990836744) (lf 5436465223) (lf 5436465223)) (node (lf 17249018097) (lf 7305703377987562766374) (lf 17249018097) (lf 17249018097))) (node (node (lf 1695903) (lf 131950455947350) (lf 1695903) (lf 1695903)) (node (lf 16174686383) (lf 8486403093894271664182) (lf 16174686383) (lf 16174686383)) (node (lf 1843401) (lf 7305793433487435923464) (lf 1843401) (lf 1843401)) (lf 3211559)) (node (node (lf 84023517546408279781031942) (lf 109955995090968) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 172627285393450) (lf 8265042170506912530496) (lf 172627285393450) (lf 172627285393450)) (node (lf 1859747) (lf 6125057704176870785044) (lf 1859747) (lf 1859747)) (lf 3162451)) (node (node (lf 15100813471) (lf 864785690750566444) (lf 15100813471) (lf 15100813471)) (node (lf 1876165) (lf 1117015860944044118) (lf 1876165) (lf 1876165)) (node (lf 16175194343) (lf 104465953898518) (lf 16175194343) (lf 16175194343)) (lf 100064618266648))) (node (node (node (lf 1122313) (lf 119856096297018) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 8412616116499787612212) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972615) (lf 5903651732698609958920) (lf 14966972615) (lf 14966972615)) (node (lf 3350935) (lf 8191291208715307974694) (lf 3350935) (lf 3350935))) (node (node (lf 11879456909) (lf 1117015861950873696) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 9150611981338590085174) (lf 3959873587) (lf 3959873587)) (node (lf 120410617757850) (lf 5903633720499123699724) (lf 120410617757850) (lf 120410617757850)) (lf 3244337)) (node (node (lf 10404368998033136959498) (lf 1035937872303685656) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 864796144030826654) (lf 8855419045659984740416) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 65427854647335) (lf 7674638249566820237332) (lf 65427854647335) (lf 65427854647335)) (lf 3539301)) (node (node (lf 12013838499) (lf 8855301941074556616748) (lf 12013838499) (lf 12013838499)) (node (lf 1035937878814244998) (lf 8486529214475047567450) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 17248952497) (lf 6125039693076896153626) (lf 17248952497) (lf 17248952497)) (lf 136347495104519)))) (node (node (node (node (lf 286739) (lf 1116987274648551468) (lf 286739) (lf 286739)) (node (lf 12148121765) (lf 8486484153190006341676) (lf 12148121765) (lf 12148121765)) (node (lf 114912455598217) (lf 1080989263351119972) (lf 114912455598217) (lf 114912455598217)) (node (lf 8121147479) (lf 104465953980448) (lf 8121147479) (lf 8121147479))) (node (node (lf 9887652990688889487364) (lf 1026926277485690944) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3288719403) (lf 8855446060660679245876) (lf 3288719403) (lf 3288719403)) (node (lf 16174948497) (lf 6272640657369000624136) (lf 16174948497) (lf 16174948497)) (node (lf 3244303) (lf 114361961480272) (lf 3244303) (lf 3244303))) (node (node (lf 12013707411) (lf 94561892663320) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 1035937872303685690) (lf 1499191) (lf 1499191)) (node (lf 122610177917086) (lf 828759097855049740) (lf 122610177917086) (lf 122610177917086)) (lf 3408193)) (node (node (lf 103364831641740) (lf 123153758814232) (lf 103364831641740) (lf 103364831641740)) (node (lf 7121298999747529801888) (lf 8265123239698251857992) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1892553) (lf 6051252714582900473878) (lf 1892553) (lf 1892553)) (lf 3424633))) (node (node (node (lf 872488965) (lf 1035926877187244043) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 1080958477025542188) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698504387) (lf 8190984947447971807240) (lf 14698504387) (lf 14698504387)) (node (lf 3080313) (lf 828759099465662500) (lf 3080313) (lf 3080313))) (node (node (lf 1187979) (lf 1080973870792310856) (lf 1187979) (lf 1187979)) (node (lf 62125695688749) (lf 1080963973643714614) (lf 62125695688749) (lf 62125695688749)) (node (lf 1613973) (lf 7305703361494888349704) (lf 1613973) (lf 1613973)) (node (lf 3162395) (lf 999907981678854214) (lf 3162395) (lf 3162395))) (node (node (lf 12147925125) (lf 1035926877187244056) (lf 12147925125) (lf 12147925125)) (node (lf 9076653869361651826838) (lf 1117015860944044090) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1859683) (lf 7231799298206673846292) (lf 1859683) (lf 1859683)) (lf 3490121)) (node (node (lf 14966841503) (lf 8412526040109193527340) (lf 14966841503) (lf 14966841503)) (node (lf 15235326147) (lf 9150666034429723279432) (lf 15235326147) (lf 15235326147)) (node (lf 15973564586) (lf 855775198732140566) (lf 15973564586) (lf 15973564586)) (lf 94567060045835))) (node (node (node (lf 11074183301) (lf 1116992771199516679) (lf 11074183301) (lf 11074183301)) (node (lf 828759099600830600) (lf 98964502691892) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6375989323) (lf 6051207670890045292552) (lf 6375989323) (lf 6375989323)) (node (lf 17248952513) (lf 909828290939273254) (lf 17248952513) (lf 17248952513))) (node (node (lf 1140957193) (lf 1008926169741606923) (lf 1140957193) (lf 1140957193)) (node (lf 106114751766673) (lf 981884780365398070) (lf 106114751766673) (lf 106114751766673)) (node (lf 16644833480) (lf 7674737322161552801800) (lf 16644833480) (lf 16644833480)) (lf 3326247)) (node (node (lf 100066162565254) (lf 125351036928024) (lf 100066162565254) (lf 100066162565254)) (node (lf 1414162721943142426) (lf 9150485886046581620800) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1603336999258325028) (lf 7674584206371291693076) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3490139)) (node (node (lf 15101075617) (lf 1008900880973905964) (lf 15101075617) (lf 15101075617)) (node (lf 47833655337027) (lf 125352782102614) (lf 47833655337027) (lf 47833655337027)) (node (lf 16040911023) (lf 999900282413105174) (lf 16040911023) (lf 16040911023)) (lf 105562176487448))) (node (node (node (lf 79791760533807327459983364) (lf 125351036928011) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1351106279510458380) (lf 900818889976905780) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 62127843434569) (lf 8191047997842755108872) (lf 62127843434569) (lf 62127843434569)) (node (lf 3547567) (lf 104465954111536) (lf 3547567) (lf 3547567))) (node (node (lf 14026940553) (lf 123154631475296) (lf 14026940553) (lf 14026940553)) (node (lf 12148170915) (lf 9150666024534118629430) (lf 12148170915) (lf 12148170915)) (node (lf 53332690034775) (lf 855766401967898636) (lf 53332690034775) (lf 53332690034775)) (lf 3424565)) (node (node (lf 120407194820755) (lf 119852807929880) (lf 120407194820755) (lf 120407194820755)) (node (lf 21475368992) (lf 1008911878103760960) (lf 21475368992) (lf 21475368992)) (node (lf 16040911075) (lf 936849887495585812) (lf 16040911075) (lf 16040911075)) (lf 3162479)) (node (node (lf 15235113123) (lf 8043681230626878980140) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453701) (lf 9150621008329054142554) (lf 44535120453701) (lf 44535120453701)) (node (lf 974947) (lf 104465953931290) (lf 974947) (lf 974947)) (lf 94561892663303)))) (node (node (node (node (lf 1106053) (lf 98959939239947) (lf 1106053) (lf 1106053)) (node (lf 15369281669) (lf 8412724198492798189612) (lf 15369281669) (lf 15369281669)) (node (lf 14027399305) (lf 1117024657439916144) (lf 14027399305) (lf 14027399305)) (node (lf 8523800631) (lf 999900283084193824) (lf 8523800631) (lf 8523800631))) (node (node (lf 11611021453) (lf 1116998270033264704) (lf 11611021453) (lf 11611021453)) (node (lf 7449468971) (lf 9150611980239078457396) (lf 7449468971) (lf 7449468971)) (node (lf 6107619411) (lf 7231871349203642138632) (lf 6107619411) (lf 6107619411)) (node (lf 3178773) (lf 936856486981271620) (lf 3178773) (lf 3178773))) (node (node (lf 14161207443) (lf 1026915279751708696) (lf 14161207443) (lf 14161207443)) (node (lf 1396180759362289686) (lf 123151745466426) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 53332689952801) (lf 891813890684928012) (lf 53332689952801) (lf 53332689952801)) (lf 3547567)) (node (node (lf 2080595991) (lf 125352782102552) (lf 2080595991) (lf 2080595991)) (node (lf 9445602263833815416992) (lf 981894678385999944) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 2040037) (lf 7231844335302459260950) (lf 2040037) (lf 2040037)) (lf 3539321))) (node (node (node (lf 1409392645) (lf 1116991671687872523) (lf 1409392645) (lf 1409392645)) (node (lf 127005875298467) (lf 8264961099116549947444) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027366541) (lf 6124985639985762959368) (lf 14027366541) (lf 14027366541)) (node (lf 17249018041) (lf 891813892295540772) (lf 17249018041) (lf 17249018041))) (node (node (lf 1695889) (lf 119855827861590) (lf 1695889) (lf 1695889)) (node (lf 62125695672337) (lf 8412580088802280210486) (lf 62125695672337) (lf 62125695672337)) (node (lf 47834326425623) (lf 882806691161735176) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293467) (lf 8191291225207982391364) (lf 3293467) (lf 3293467))) (node (node (lf 30238247673875) (lf 900819985864507416) (lf 30238247673875) (lf 30238247673875)) (node (lf 136901614297269) (lf 1117018059967332410) (lf 136901614297269) (lf 136901614297269)) (node (lf 6913024067) (lf 6051252713483388846100) (lf 6913024067) (lf 6913024067)) (lf 3260747)) (node (node (lf 35736342700049) (lf 810742499382820908) (lf 35736342700049) (lf 35736342700049)) (node (lf 8338874188302428700867) (lf 1026940568519524438) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69826572574823) (lf 8191102048734865047574) (lf 69826572574823) (lf 69826572574823)) (lf 126452897726475))) (node (node (node (lf 73735) (lf 100064618856502) (lf 73735) (lf 73735)) (node (lf 10994466657705893576714) (lf 8265006135112823734324) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449862223) (lf 828744803935240200) (lf 7449862223) (lf 7449862223)) (node (lf 3187075) (lf 891817190964641830) (lf 3187075) (lf 3187075))) (node (node (lf 2214731785) (lf 1117012563684425818) (lf 2214731785) (lf 2214731785)) (node (lf 16174817457) (lf 8265123229802647207990) (lf 16174817457) (lf 16174817457)) (node (lf 52232909840411) (lf 5903624713299868942348) (lf 52232909840411) (lf 52232909840411)) (lf 3260715)) (node (node (lf 18143619768329) (lf 8456192024) (lf 18143619768329) (lf 18143619768329)) (node (lf 1548469) (lf 1026926274868330560) (lf 1548469) (lf 1548469)) (node (lf 125909316706469) (lf 7305658332095684329492) (lf 125909316706469) (lf 125909316706469)) (lf 3342687)) (node (node (lf 2617548835) (lf 1116987273641410604) (lf 2617548835) (lf 2617548835)) (node (lf 56630687899719) (lf 1117024657037197398) (lf 56630687899719) (lf 56630687899719)) (node (lf 202317723713616) (lf 7305793441184017317910) (lf 202317723713616) (lf 202317723713616)) (lf 9060401176))) (node (node (node (lf 13490069641) (lf 136348502523962) (lf 13490069641) (lf 13490069641)) (node (lf 97318390292621) (lf 1035926877187522612) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396716465226540187664) (lf 828750301493461000) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3227913) (lf 999900284157935664) (lf 3227913) (lf 3227913))) (node (node (lf 7674638256168252833928) (lf 1117018060974129252) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1482805) (lf 105558888153146) (lf 1482805) (lf 1482805)) (node (lf 69825498701855) (lf 8781325796003048243212) (lf 69825498701855) (lf 69825498701855)) (lf 3408183)) (node (node (lf 12684894363) (lf 131948912230424) (lf 12684894363) (lf 12684894363)) (node (lf 106115691421857) (lf 1026926276613275712) (lf 106115691421857) (lf 106115691421857)) (node (lf 16040911047) (lf 7453367392674450538516) (lf 16040911047) (lf 16040911047)) (lf 3408241)) (node (node (lf 55528894275619) (lf 8855337969871575646252) (lf 55528894275619) (lf 55528894275619)) (node (lf 1477224663142154308) (lf 1117012562812010586) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 679987) (lf 7674584212968361459744) (lf 679987) (lf 679987)) (lf 864785695783780396))))) (node (node (node (node (node (lf 90117) (lf 1008900880973791239) (lf 90117) (lf 90117)) (node (lf 10773348923200854310916) (lf 1026915279752052780) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13490512069) (lf 9150621011627589025888) (lf 13490512069) (lf 13490512069)) (node (lf 1859795) (lf 8191102054232423186464) (lf 1859795) (lf 1859795))) (node (node (lf 352267) (lf 900825487650652224) (lf 352267) (lf 352267)) (node (lf 103915460010125) (lf 8412697181293080428596) (lf 103915460010125) (lf 103915460010125)) (node (lf 16174948559) (lf 7674566185375712411656) (lf 16174948559) (lf 16174948559)) (node (lf 3195149) (lf 7453376415266868084784) (lf 3195149) (lf 3195149))) (node (node (lf 5570207763) (lf 1117019159478976523) (lf 5570207763) (lf 5570207763)) (node (lf 169328347742228) (lf 1080969471201902650) (lf 169328347742228) (lf 169328347742228)) (node (lf 123710025195727) (lf 7674566187574735667212) (lf 123710025195727) (lf 123710025195727)) (lf 3391803)) (node (node (lf 12684894357) (lf 1080983764853276696) (lf 12684894357) (lf 12684894357)) (node (lf 106115557171377) (lf 981894675970048072) (lf 106115557171377) (lf 106115557171377)) (node (lf 16711999717) (lf 8191246162823429537812) (lf 16711999717) (lf 16711999717)) (lf 3359091))) (node (node (node (lf 1335431) (lf 900818890849321012) (lf 1335431) (lf 1335431)) (node (lf 30239724199971) (lf 8855464070661142249516) (lf 30239724199971) (lf 30239724199971)) (node (lf 12175256455500754599946) (lf 6051162634893771505672) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16712130743) (lf 8191237162221244547104) (lf 16712130743) (lf 16712130743))) (node (node (lf 1417357) (lf 981894678989979720) (lf 1417357) (lf 1417357)) (node (lf 11745452199) (lf 9150666023434607001652) (lf 11745452199) (lf 11745452199)) (node (lf 1728707) (lf 828755799051681800) (lf 1728707) (lf 1728707)) (node (lf 3211543) (lf 999907981276201030) (lf 3211543) (lf 3211543))) (node (node (lf 29138736029715) (lf 98959939239960) (lf 29138736029715) (lf 29138736029715)) (node (lf 105015642742935) (lf 1026940568519524410) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101321377) (lf 999903580276899852) (lf 15101321377) (lf 15101321377)) (lf 3211591)) (node (node (lf 12819112095) (lf 131949851967512) (lf 12819112095) (lf 12819112095)) (node (lf 6644342851) (lf 1008916276150272072) (lf 6644342851) (lf 6644342851)) (node (lf 2040009) (lf 6493992586751244533782) (lf 2040009) (lf 2040009)) (lf 3383707))) (node (node (node (lf 4630814725) (lf 900819990360948790) (lf 4630814725) (lf 4630814725)) (node (lf 12416589989) (lf 900818886352912436) (lf 12416589989) (lf 12416589989)) (node (lf 13960249484) (lf 7305577260705321746440) (lf 13960249484) (lf 13960249484)) (node (lf 210015244697710) (lf 8191291207615796346916) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 1433735) (lf 126452897726550) (lf 1433735) (lf 1433735)) (node (lf 11879702701) (lf 8043681236124437119030) (lf 11879702701) (lf 11879702701)) (node (lf 12618104422856248672326) (lf 1071957875511640072) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3326241)) (node (node (lf 84022336846697872777953286) (lf 1080963973643681816) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16711622837) (lf 136347898544186) (lf 16711622837) (lf 16711622837)) (node (lf 15504007363) (lf 7305631310497920057364) (lf 15504007363) (lf 15504007363)) (lf 3260753)) (node (node (lf 87046201075363972919787536) (lf 8855256905078282829868) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1614019) (lf 1026943867054456918) (lf 1614019) (lf 1614019)) (node (lf 69826438291503) (lf 7231916392896497319958) (lf 69826438291503) (lf 69826438291503)) (lf 94560952975371))) (node (node (node (lf 1237127) (lf 9060401210) (lf 1237127) (lf 1237127)) (node (lf 783720904639398026) (lf 900818887292551220) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13893198023) (lf 7674521149379438624776) (lf 13893198023) (lf 13893198023)) (node (lf 3285391) (lf 7674737338654227218470) (lf 3285391) (lf 3285391))) (node (node (lf 5436219409) (lf 1035951066443415563) (lf 5436219409) (lf 5436219409)) (node (lf 3959857203) (lf 981884782781349942) (lf 3959857203) (lf 3959857203)) (node (lf 122060489244874) (lf 7453151215494289850380) (lf 122060489244874) (lf 122060489244874)) (lf 3522861)) (node (node (lf 1269787) (lf 1116998268757737496) (lf 1269787) (lf 1269787)) (node (lf 105565935550638) (lf 8265123235300205346880) (lf 105565935550638) (lf 105565935550638)) (node (lf 61029808365607) (lf 7231916391796985692180) (lf 61029808365607) (lf 61029808365607)) (lf 3424613)) (node (node (lf 6644097059) (lf 8265006130714777223212) (lf 6644097059) (lf 6644097059)) (node (lf 98531217821735768159698950) (lf 8855446081551400173658) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 141303419363537) (lf 8191246163922941165590) (lf 141303419363537) (lf 141303419363537)) (lf 126452897726488)))) (node (node (node (node (lf 548871) (lf 1035922479140667403) (lf 548871) (lf 548871)) (node (lf 15369281699) (lf 94566456410156) (lf 15369281699) (lf 15369281699)) (node (lf 114912455614601) (lf 9150621013826612281444) (lf 114912455614601) (lf 114912455614601)) (node (lf 2023543) (lf 7305703374689027883040) (lf 2023543) (lf 2023543))) (node (node (lf 1400971) (lf 1008911878707740736) (lf 1400971) (lf 1400971)) (node (lf 846771849111306380) (lf 981883683269722164) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027399313) (lf 6493992579054663139336) (lf 14027399313) (lf 14027399313)) (node (lf 3326221) (lf 107764891713604) (lf 3326221) (lf 3326221))) (node (node (lf 5570256915) (lf 1117024657037197323) (lf 5570256915) (lf 5570256915)) (node (lf 846777897163571348) (lf 981894675969933370) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 123160269373598) (lf 7305658327697637818380) (lf 123160269373598) (lf 123160269373598)) (lf 3522875)) (node (node (lf 103364831690900) (lf 1035951066443415576) (lf 103364831690900) (lf 103364831690900)) (node (lf 141300197695665) (lf 1080973869248593992) (lf 141300197695665) (lf 141300197695665)) (node (lf 1974503) (lf 828747003898052630) (lf 1974503) (lf 1974503)) (lf 3252619))) (node (node (node (lf 1597587) (lf 1008905281637974068) (lf 1597587) (lf 1597587)) (node (lf 10847144907794593103878) (lf 9150620983040286703660) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663171) (lf 828739306377019400) (lf 1663171) (lf 1663171)) (node (lf 25233924214) (lf 828753601907441700) (lf 25233924214) (lf 25233924214))) (node (node (lf 385055) (lf 1026930675532202056) (lf 385055) (lf 385055)) (node (lf 16040583343) (lf 981884780365168694) (lf 16040583343) (lf 16040583343)) (node (lf 1728709) (lf 8191120055436793167880) (lf 1728709) (lf 1728709)) (node (lf 3326231) (lf 1071971072872398928) (lf 3326231) (lf 3326231))) (node (node (lf 12147925139) (lf 981883680853491736) (lf 12147925139) (lf 12147925139)) (node (lf 9076653869361651925158) (lf 1026943867054456890) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17248821409) (lf 6493929535256949604372) (lf 17248821409) (lf 17248821409)) (lf 3342663)) (node (node (lf 14966579355) (lf 7379508371979579588652) (lf 14966579355) (lf 14966579355)) (node (lf 13356277955) (lf 1026930674659786824) (lf 13356277955) (lf 13356277955)) (node (lf 15235375275) (lf 7674584207470803320854) (lf 15235375275) (lf 15235375275)) (lf 3506559))) (node (node (node (lf 13221568645) (lf 1008906381418037302) (lf 13221568645) (lf 13221568645)) (node (lf 1351817) (lf 1026919677798334516) (lf 1351817) (lf 1351817)) (node (lf 6376005711) (lf 8781316786604770230280) (lf 6376005711) (lf 6376005711)) (node (lf 17249018081) (lf 104465954029606) (lf 17249018081) (lf 17249018081))) (node (node (lf 1695919) (lf 136348502523990) (lf 1695919) (lf 1695919)) (node (lf 12953460909) (lf 8855337975369133785142) (lf 12953460909) (lf 12953460909)) (node (lf 2040033) (lf 7674728314962298044424) (lf 2040033) (lf 2040033)) (lf 3227943)) (node (node (lf 819742003734659206) (lf 5771837464) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 172627285393434) (lf 8412616123096857378880) (lf 172627285393434) (lf 172627285393434)) (node (lf 1876069) (lf 6493992585651732906004) (lf 1876069) (lf 1876069)) (lf 3359063)) (node (node (lf 123708011454623) (lf 900814488306401324) (lf 123708011454623) (lf 123708011454623)) (node (lf 1613957) (lf 1035953265466703958) (lf 1613957) (lf 1613957)) (node (lf 16175194319) (lf 882806692101259286) (lf 16175194319) (lf 16175194319)) (lf 9060171800))) (node (node (node (lf 40133852209157) (lf 123154362794042) (lf 40133852209157) (lf 40133852209157)) (node (lf 24741897609229) (lf 8486403092794760036404) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714439) (lf 828747002958528520) (lf 16040714439) (lf 16040714439)) (node (lf 3449251) (lf 828759099868315690) (lf 3449251) (lf 3449251))) (node (node (lf 14026940557) (lf 1117015862219309152) (lf 14026940557) (lf 14026940557)) (node (lf 3959840803) (lf 1026920779055136822) (lf 3959840803) (lf 3959840803)) (node (lf 794715) (lf 6051207673089068548108) (lf 794715) (lf 794715)) (lf 3309873)) (node (node (lf 10671579283) (lf 1080973869248479256) (lf 10671579283) (lf 10671579283)) (node (lf 105015575691422) (lf 9150566950839874437184) (lf 105015575691422) (lf 105015575691422)) (node (lf 13208400242012121219142) (lf 104465953882132) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3359079)) (node (node (lf 15235063971) (lf 9150449846254446313516) (lf 15235063971) (lf 15235063971)) (node (lf 1035941177416278150) (lf 8855464095949909688410) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16174948529) (lf 7305649328194964455450) (lf 16174948529) (lf 16174948529)) (lf 136348502523928)))) (node (node (node (node (lf 548883) (lf 1116987273641295883) (lf 548883) (lf 548883)) (node (lf 11611185285) (lf 8855419034664868462636) (lf 11611185285) (lf 11611185285)) (node (lf 1646789) (lf 1117018060370149476) (lf 1646789) (lf 1646789)) (node (lf 8121147447) (lf 882806692772347936) (lf 8121147447) (lf 8121147447))) (node (node (lf 1206973497100812292) (lf 1035933474257109003) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3288719399) (lf 9150593965840568942644) (lf 3288719399) (lf 3288719399)) (node (lf 132506252353681) (lf 6494001586253917896712) (lf 132506252353681) (lf 132506252353681)) (node (lf 3260687) (lf 122058542874718) (lf 3260687) (lf 3260687))) (node (node (lf 14161191059) (lf 900814488306286616) (lf 14161191059) (lf 14161191059)) (node (lf 30239992635415) (lf 1080973869248479290) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843297) (lf 7305703363693911605260) (lf 1843297) (lf 1843297)) (lf 3440961)) (node (node (lf 2214846491) (lf 1035953265466703896) (lf 2214846491) (lf 2214846491)) (node (lf 9445602264933595545776) (lf 8412697192288196706376) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16712081637) (lf 6125039690877872898070) (lf 16712081637) (lf 16712081637)) (lf 3449251))) (node (node (node (lf 1409359877) (lf 1080962875944468532) (lf 1409359877) (lf 1409359877)) (node (lf 12282290339) (lf 1116987274044571692) (lf 12282290339) (lf 12282290339)) (node (lf 14027415749) (lf 5534689829625983565832) (lf 14027415749) (lf 14027415749)) (node (lf 2040055) (lf 7305703376888051138596) (lf 2040055) (lf 2040055))) (node (node (lf 1187975) (lf 1117002667811340360) (lf 1187975) (lf 1187975)) (node (lf 62126769446959) (lf 1116992771199549494) (lf 62126769446959) (lf 62126769446959)) (node (lf 14094467220) (lf 7674638242969750470664) (lf 14094467220) (lf 14094467220)) (node (lf 3195163) (lf 999913479236993104) (lf 3195163) (lf 3195163))) (node (node (lf 1220741) (lf 1080962874132037656) (lf 1220741) (lf 1220741)) (node (lf 9076653868811560468630) (lf 123153758814266) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6913040483) (lf 7305586274501646270484) (lf 6913040483) (lf 6913040483)) (lf 3162443)) (node (node (lf 8191210140627843104918) (lf 8486313016404165951532) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13624729795) (lf 1080973870188331080) (lf 13624729795) (lf 13624729795)) (node (lf 15168258218) (lf 7231871356900223533078) (lf 15168258218) (lf 15168258218)) (lf 109960223064075))) (node (node (node (lf 13221666949) (lf 1116992772206690358) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 7379562419573154644020) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 6124994647185017716744) (lf 7449731147) (lf 7449731147)) (node (lf 17248821441) (lf 936849888703545382) (lf 17248821441) (lf 17248821441))) (node (node (lf 2214731789) (lf 1026940571136852058) (lf 2214731789) (lf 2214731789)) (node (lf 132504104607917) (lf 1035927976699150390) (lf 132504104607917) (lf 132504104607917)) (node (lf 1794139) (lf 8191246156226359771144) (lf 1794139) (lf 1794139)) (lf 3162411)) (node (node (lf 819742003734659206) (lf 126450682773528) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559221) (lf 900825487046672448) (lf 12953559221) (lf 12953559221)) (node (lf 1603336999258325028) (lf 6494001592850987663380) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3178845)) (node (node (lf 123708011454609) (lf 1026915279751823404) (lf 123708011454609) (lf 123708011454609)) (node (lf 56629748359235) (lf 1080990361923141718) (lf 56629748359235) (lf 56629748359235)) (node (lf 1080995317645164718) (lf 1071957876451164182) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 105557411430411))) (node (node (node (lf 9740205138888510980100) (lf 125353654517818) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1351104630041640972) (lf 981883680853770292) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 62128917192777) (lf 6051252706886319079432) (lf 62128917192777) (lf 62128917192777)) (node (lf 3383707) (lf 882806693846089776) (lf 3383707) (lf 3383707))) (node (node (lf 11879587985) (lf 1035953265466703883) (lf 11879587985) (lf 11879587985)) (node (lf 12148170899) (lf 1080963974583681078) (lf 12148170899) (lf 12148170899)) (node (lf 53332690034767) (lf 7231799293808627335180) (lf 53332690034767) (lf 53332690034767)) (lf 3473717)) (node (node (lf 981871590588432522) (lf 123151745466392) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 175926222913568) (lf 8486529200181396406336) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007367) (lf 891817189756682260) (lf 15504007367) (lf 15504007367)) (lf 3285391)) (node (node (lf 8338730055520019054755) (lf 8265042159511796252716) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 40136939708425) (lf 1035947769519194202) (lf 40136939708425) (lf 40136939708425)) (node (lf 974899) (lf 936849887898239002) (lf 974899) (lf 974899)) (lf 94561892663307)))) (node (node (node (node (lf 1138821) (lf 864790088797028363) (lf 1138821) (lf 1138821)) (node (lf 99517413499013) (lf 8486511174787770613804) (lf 99517413499013) (lf 99517413499013)) (node (lf 1646729) (lf 5460866824533992112136) (lf 1646729) (lf 1646729)) (node (lf 7986798679) (lf 1071957877122252832) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187981) (lf 105562176995392) (lf 1187981) (lf 1187981)) (node (lf 7449468967) (lf 1026919679543509044) (lf 7449468967) (lf 7449468967)) (node (lf 5839151171) (lf 7305658325498614562824) (lf 5839151171) (lf 5839151171)) (node (lf 3195157) (lf 999906881764573252) (lf 3195157) (lf 3195157))) (node (node (lf 12013756563) (lf 1035922479140667416) (lf 12013756563) (lf 12013756563)) (node (lf 11437512780695877238806) (lf 125351037157434) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510223393) (lf 936849886958714892) (lf 6510223393) (lf 6510223393)) (lf 3178821)) (node (node (lf 6375596059) (lf 1080990361923141656) (lf 6375596059) (lf 6375596059)) (node (lf 1597507) (lf 8412724213885960978504) (lf 1597507) (lf 1597507)) (node (lf 1876169) (lf 7305631311597431685142) (lf 1876169) (lf 1876169)) (lf 3187075))) (node (node (node (lf 2483134469) (lf 1116991672963498036) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 8412535051706494795828) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13960298692) (lf 6272559592575707807752) (lf 13960298692) (lf 13960298692)) (node (lf 2039993) (lf 936849888569327652) (lf 2039993) (lf 2039993))) (node (node (lf 1302667) (lf 119852807929867) (lf 1302667) (lf 1302667)) (node (lf 62126769446929) (lf 8855301946572114755638) (lf 62126769446929) (lf 62126769446929)) (node (lf 65427317907527) (lf 891813890416492552) (lf 65427317907527) (lf 65427317907527)) (node (lf 3178785) (lf 8191291226307494019142) (lf 3178785) (lf 3178785))) (node (node (lf 47830433718291) (lf 100061329932312) (lf 47830433718291) (lf 47830433718291)) (node (lf 12953526455) (lf 125352782102586) (lf 12953526455) (lf 12953526455)) (node (lf 1876195) (lf 6125039689778361270292) (lf 1876195) (lf 1876195)) (lf 3293515)) (node (node (lf 53330676293657) (lf 7379517379178834346028) (lf 53330676293657) (lf 53330676293657)) (node (lf 1613893) (lf 1035947767908483158) (lf 1613893) (lf 1613893)) (node (lf 62129856897071) (lf 828755799991205910) (lf 62129856897071) (lf 62129856897071)) (lf 131950455947275))) (node (node (node (lf 188423) (lf 105557411708939) (lf 188423) (lf 188423)) (node (lf 10994520702000933650442) (lf 8412580087702768582708) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14027448523) (lf 855766401699463176) (lf 14027448523) (lf 14027448523)) (node (lf 3195139) (lf 7305793449980110340134) (lf 3195139) (lf 3195139))) (node (node (lf 3288473609) (lf 119855828156506) (lf 3288473609) (lf 3288473609)) (node (lf 16174686353) (lf 8412697182392592056374) (lf 16174686353) (lf 16174686353)) (node (lf 12765570287405265141786) (lf 6124985642184786214924) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3309867)) (node (node (lf 18143619751945) (lf 900825483422728216) (lf 18143619751945) (lf 18143619751945)) (node (lf 1548461) (lf 1035933474257289280) (lf 1548461) (lf 1548461)) (node (lf 15369543845) (lf 7674593213570546450452) (lf 15369543845) (lf 15369543845)) (lf 3440993)) (node (node (lf 2885984291) (lf 94566456180780) (lf 2885984291) (lf 2885984291)) (node (lf 56630687883331) (lf 131949851967574) (lf 56630687883331) (lf 56630687883331)) (node (lf 202317723713584) (lf 7674728322658879438870) (lf 202317723713584) (lf 202317723713584)) (lf 119855827861528))) (node (node (node (lf 900799099506311300) (lf 136347495383051) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 103915460059301) (lf 1080962874132316212) (lf 103915460059301) (lf 103915460059301)) (node (lf 12396716473473078771728) (lf 855771899257683976) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 3260681) (lf 891817191635730480) (lf 3260681) (lf 3260681))) (node (node (lf 1204243) (lf 1117018059967332363) (lf 1204243) (lf 1204243)) (node (lf 29140480991253) (lf 981890277923356730) (lf 29140480991253) (lf 29140480991253)) (node (lf 69825364451415) (lf 6272586616372495335436) (lf 69825364451415) (lf 69825364451415)) (lf 3424567)) (node (node (lf 10403094669) (lf 8456421400) (lf 10403094669) (lf 10403094669)) (node (lf 106115691389089) (lf 9150620994035402981440) (lf 106115691389089) (lf 106115691389089)) (node (lf 16040911015) (lf 8191237155624174780436) (lf 16040911015) (lf 16040911015)) (lf 3441009)) (node (node (lf 55528894341157) (lf 9150485875051465343020) (lf 55528894341157) (lf 55528894341157)) (node (lf 1477220814650114056) (lf 8486529217773582450784) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1666396739890462770) (lf 828753601639006240) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 900814488306286599))))) (node (node (node (node (node (lf 155653) (lf 1008900883591462956) (lf 155653) (lf 155653)) (node (lf 10773348927598900822020) (lf 1035922479141011500) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13490512069) (lf 1035951068054077536) (lf 13490512069) (lf 13490512069)) (node (lf 1859763) (lf 7305676353091263610912) (lf 1859763) (lf 1859763))) (node (node (lf 614411) (lf 105562176667712) (lf 614411) (lf 614411)) (node (lf 846773498580123812) (lf 8486484157588052852788) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 132506252353743) (lf 8191075019440519381000) (lf 132506252353743) (lf 132506252353743)) (node (lf 3244301) (lf 7674737344151785357360) (lf 3244301) (lf 3244301))) (node (node (lf 1812127763) (lf 126452897923174) (lf 1812127763) (lf 1812127763)) (node (lf 103916265447573) (lf 1116998268757737530) (lf 103916265447573) (lf 103916265447573)) (node (lf 123710025195679) (lf 8191075021639542636556) (lf 123710025195679) (lf 123710025195679)) (lf 3440955)) (node (node (lf 12684894349) (lf 1117012562409111576) (lf 12684894349) (lf 12684894349)) (node (lf 106115557171361) (lf 1008916274136924232) (lf 106115557171361) (lf 106115557171361)) (node (lf 15504023753) (lf 7674755343157132083220) (lf 15504023753) (lf 15504023753)) (lf 3391859))) (node (node (node (lf 1204363) (lf 98965106901044) (lf 1204363) (lf 1204363)) (node (lf 56628540137507) (lf 9150611975841031946284) (lf 56628540137507) (lf 56628540137507)) (node (lf 14698537163) (lf 6124949611188743929864) (lf 14698537163) (lf 14698537163)) (node (lf 16577781943) (lf 7674737335355692335136) (lf 16577781943) (lf 16577781943))) (node (node (lf 253969) (lf 1008916276754251848) (lf 253969) (lf 253969)) (node (lf 12819226795) (lf 1080962875072053300) (lf 12819226795) (lf 12819226795)) (node (lf 1728659) (lf 7231889363602151653384) (lf 1728659) (lf 1728659)) (node (lf 3227927) (lf 1071965575314260038) (lf 3227927) (lf 3227927))) (node (node (lf 29138736029701) (lf 864790088797028376) (lf 29138736029701) (lf 29138736029701)) (node (lf 135802505322663) (lf 1080983764853276730) (lf 135802505322663) (lf 135802505322663)) (node (lf 123710025113761) (lf 5903633724897170210836) (lf 123710025113761) (lf 123710025113761)) (lf 3227975)) (node (node (lf 14966595743) (lf 136347898544152) (lf 14966595743) (lf 14966595743)) (node (lf 5033746499) (lf 8486529204579442917448) (lf 5033746499) (lf 5033746499)) (node (lf 1117024664420122824) (lf 828752501456273430) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3408255))) (node (node (node (lf 9463472261) (lf 100064618528822) (lf 9463472261) (lf 9463472261)) (node (lf 11879620745) (lf 98961818337332) (lf 11879620745) (lf 11879620745)) (node (lf 1695823) (lf 7453151213295266594824) (lf 1695823) (lf 1695823)) (node (lf 210015244697694) (lf 828755801064947750) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 1695879) (lf 126450683002891) (lf 1695879) (lf 1695879)) (node (lf 106114751783085) (lf 8265042165009354391606) (lf 106114751783085) (lf 106114751783085)) (node (lf 12618104422856248672278) (lf 891817188951375880) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3227941)) (node (node (lf 84023517438318590189256710) (lf 1116992771199516696) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16711688377) (lf 900825484362317888) (lf 16711688377) (lf 16711688377)) (node (lf 15504007331) (lf 7674566191972782178324) (lf 15504007331) (lf 15504007331)) (lf 3293521)) (node (node (lf 10625756967207516176400) (lf 9150404810258172526636) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 15369543875) (lf 1035951066443415638) (lf 15369543875) (lf 15369543875)) (node (lf 13503521126143398363182) (lf 7305703369191469744150) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 98965106622488))) (node (node (node (lf 1368199) (lf 5771837451) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 8043681235024925491252) (lf 1417261) (lf 1417261)) (node (lf 14966972619) (lf 8191029983444245594120) (lf 14966972619) (lf 14966972619)) (node (lf 3293443) (lf 8191246172719034187814) (lf 3293443) (lf 3293443))) (node (node (lf 9731940489) (lf 1080987064931844192) (lf 9731940489) (lf 9731940489)) (node (lf 3557187619) (lf 8412724203990356328502) (lf 3557187619) (lf 3557187619)) (node (lf 122060489244826) (lf 7674512144379207122956) (lf 122060489244826) (lf 122060489244826)) (lf 3178801)) (node (node (lf 50031738740763) (lf 105561572507672) (lf 50031738740763) (lf 50031738740763)) (node (lf 105565935550622) (lf 8412697187890150195264) (lf 105565935550622) (lf 105565935550622)) (node (lf 56631493189671) (lf 7305703368091958116372) (lf 56631493189671) (lf 56631493189671)) (lf 3457381)) (node (node (lf 11208532131) (lf 8412580083304722071596) (lf 11208532131) (lf 11208532131)) (node (lf 927851487757353094) (lf 9150593986731289870426) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 132507191877809) (lf 7674755344256643710998) (lf 132507191877809) (lf 132507191877809)) (lf 131950455947288)))) (node (node (node (node (lf 286731) (lf 1035922481624170540) (lf 286731) (lf 286731)) (node (lf 99517413499043) (lf 8265123224305089069100) (lf 99517413499043) (lf 99517413499043)) (node (lf 1646791) (lf 1035953267077333092) (lf 1646791) (lf 1646791)) (node (lf 8523817079) (lf 7674638256163890004000) (lf 8523817079) (lf 8523817079))) (node (node (lf 1663115) (lf 1008911876090232843) (lf 1663115) (lf 1663115)) (node (lf 846773498580074636) (lf 8412724202890844700724) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16175079633) (lf 828752500516749320) (lf 16175079633) (lf 16175079633)) (node (lf 3162383) (lf 108864403341382) (lf 3162383) (lf 3162383))) (node (node (lf 10134659219) (lf 136348502573176) (lf 10134659219) (lf 10134659219)) (node (lf 846776247694688404) (lf 1008916274136809530) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1008928926708908190) (lf 828755799320117260) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3350935)) (node (node (lf 103364831690892) (lf 1080987063388209176) (lf 103364831690892) (lf 103364831690892)) (node (lf 141300197695649) (lf 1117002666804428872) (lf 141300197695649) (lf 141300197695649)) (node (lf 16711999689) (lf 7231817313704694988822) (lf 16711999689) (lf 16711999689)) (lf 3375481))) (node (node (node (lf 1597603) (lf 1008905281906409524) (lf 1597603) (lf 1597603)) (node (lf 10847144912192639614982) (lf 1035922480751755308) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1794251) (lf 7305541231908302716936) (lf 1794251) (lf 1794251)) (node (lf 25233924214) (lf 7305658340891777351716) (lf 25233924214) (lf 25233924214))) (node (node (lf 647215) (lf 1035937874518523976) (lf 647215) (lf 647215)) (node (lf 1450033) (lf 1008906378532044854) (lf 1450033) (lf 1450033)) (node (lf 1728661) (lf 828759097586614280) (lf 1728661) (lf 1728661)) (node (lf 3490073) (lf 1071978769453793374) (lf 3490073) (lf 3490073))) (node (node (lf 1220755) (lf 1008905279020367896) (lf 1220755) (lf 1220755)) (node (lf 9076653869361651925142) (lf 1035951066443415610) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 141302345375905) (lf 828744804740546580) (lf 141302345375905) (lf 141302345375905)) (lf 3424585)) (node (node (lf 12819095703) (lf 8043591158634331406380) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 9150620998433449492552) (lf 13624713411) (lf 13624713411)) (node (lf 15973761226) (lf 8191093041535610290198) (lf 15973761226) (lf 15973761226)) (lf 3539327))) (node (node (node (lf 11074117765) (lf 1035927978913873974) (lf 11074117765) (lf 11074117765)) (node (lf 1515697) (lf 1035926877187293236) (lf 1515697) (lf 1515697)) (node (lf 7449747535) (lf 5682272789415183171592) (lf 7449747535) (lf 7449747535)) (node (lf 17249018049) (lf 882806693175001126) (lf 17249018049) (lf 17249018049))) (node (node (lf 7600842271574581133446) (lf 9060728918) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879686289) (lf 9150485880549023481910) (lf 11879686289) (lf 11879686289)) (node (lf 2040009) (lf 8191237149027105013768) (lf 2040009) (lf 2040009)) (lf 3260711)) (node (node (lf 86871553228934) (lf 119852807700504) (lf 86871553228934) (lf 86871553228934)) (node (lf 172627285327898) (lf 8486403099391829803072) (lf 172627285327898) (lf 172627285327898)) (node (lf 195719848542276) (lf 828752501322055700) (lf 195719848542276) (lf 195719848542276)) (lf 3490135)) (node (node (lf 12953329809) (lf 94563771826220) (lf 12953329809) (lf 12953329809)) (node (lf 15369543813) (lf 1080989262411497558) (lf 15369543813) (lf 15369543813)) (node (lf 16175194287) (lf 891813891356016662) (lf 16175194287) (lf 16175194287)) (lf 3892510731))) (node (node (node (lf 40133852274697) (lf 123154631229498) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941055082509) (lf 8855337974269622157364) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 7231817306008113594376) (lf 16040845519) (lf 16040845519)) (node (lf 3482023) (lf 104465954062378) (lf 3482023) (lf 3482023))) (node (node (lf 10805715081) (lf 123154363039840) (lf 10805715081) (lf 10805715081)) (node (lf 3959840787) (lf 9150620988537844842550) (lf 3959840787) (lf 3959840787)) (node (lf 23354671194) (lf 6124994649384040972300) (lf 23354671194) (lf 23354671194)) (lf 3375413)) (node (node (lf 14698143899) (lf 1117002666804314136) (lf 14698143899) (lf 14698143899)) (node (lf 1581121) (lf 981890280339488832) (lf 1581121) (lf 1581121)) (node (lf 13208400242012121219110) (lf 882806691967041556) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3424615)) (node (node (lf 11476983971) (lf 864785694911365164) (lf 11476983971) (lf 11476983971)) (node (lf 1035941177349128326) (lf 9150612001129799385178) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 141303419117745) (lf 828753601236353050) (lf 141303419117745) (lf 141303419117745)) (lf 9060728856)))) (node (node (node (node (lf 548899) (lf 94566456066055) (lf 548899) (lf 548899)) (node (lf 15369347237) (lf 9150566939844758159404) (lf 15369347237) (lf 15369347237)) (node (lf 13490495625) (lf 9150666050922397696102) (lf 13490495625) (lf 13490495625)) (node (lf 8523800679) (lf 891813892027105312) (lf 8523800679) (lf 8523800679))) (node (node (lf 9887652990688889487364) (lf 1116998269764829248) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7449485359) (lf 1008905281033994292) (lf 7449485359) (lf 7449485359)) (node (lf 8855446076609906933904) (lf 828753600028393480) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3293455) (lf 130854635896942) (lf 3293455) (lf 3293455))) (node (node (lf 10403111059) (lf 981879282806915096) (lf 10403111059) (lf 10403111059)) (node (lf 65424633159703) (lf 1117002666804314170) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510338129) (lf 104465953816588) (lf 6510338129) (lf 6510338129)) (lf 3473729)) (node (node (lf 2214846487) (lf 1080989262411497496) (lf 2214846487) (lf 2214846487)) (node (lf 9445602264933595545760) (lf 8486484168583169130568) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16175112393) (lf 6493974572352735019030) (lf 16175112393) (lf 16175112393)) (lf 3473785))) (node (node (node (lf 2483101701) (lf 1116991671687872519) (lf 2483101701) (lf 2483101701)) (node (lf 12282355879) (lf 7379517383576880857140) (lf 12282355879) (lf 12282355879)) (node (lf 14027415693) (lf 5903624711100845686792) (lf 14027415693) (lf 14027415693)) (node (lf 16712130745) (lf 104465954013220) (lf 16712130745) (lf 16712130745))) (node (node (lf 1302673) (lf 1117002668079775816) (lf 1302673) (lf 1302673)) (node (lf 35737416605713) (lf 7379562420672666271798) (lf 35737416605713) (lf 35737416605713)) (node (lf 52232641470535) (lf 8191147077034557440008) (lf 52232641470535) (lf 52232641470535)) (node (lf 3244315) (lf 7674737355146901635140) (lf 3244315) (lf 3244315))) (node (node (lf 1482901) (lf 1116991671687872536) (lf 1482901) (lf 1482901)) (node (lf 106115288719541) (lf 1035953265466703930) (lf 106115288719541) (lf 106115288719541)) (node (lf 6778806339) (lf 7674521155976508391444) (lf 6778806339) (lf 6778806339)) (lf 3195211)) (node (node (lf 1318945) (lf 8855247897879028072492) (lf 1318945) (lf 1318945)) (node (lf 14161600707) (lf 1117002667207360584) (lf 14161600707) (lf 14161600707)) (node (lf 130857051963562) (lf 7305658333195195957270) (lf 130857051963562) (lf 130857051963562)) (lf 9060401163))) (node (node (node (lf 13221798021) (lf 1116992771199516683) (lf 13221798021) (lf 13221798021)) (node (lf 32438747504683) (lf 864790090273521716) (lf 32438747504683) (lf 32438747504683)) (node (lf 6375989319) (lf 6272568599774962565128) (lf 6375989319) (lf 6375989319)) (node (lf 1157561459784024256) (lf 999900283486847014) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 3288473613) (lf 1117012563415990362) (lf 3288473613) (lf 3288473613)) (node (lf 132503030833297) (lf 1116992771199778870) (lf 132503030833297) (lf 132503030833297)) (node (lf 6376087579) (lf 8191291192222633558024) (lf 6376087579) (lf 6376087579)) (lf 3195179)) (node (node (lf 18143619768341) (lf 131948912001048) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953559213) (lf 981890277923536960) (lf 12953559213) (lf 12953559213)) (node (lf 195719848296484) (lf 828753600833699860) (lf 195719848296484) (lf 195719848296484)) (lf 3277151)) (node (node (lf 1008911880453079184) (lf 1035922479140782124) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 47834058006599) (lf 1117019159478976598) (lf 47834058006599) (lf 47834058006599)) (node (lf 1974385) (lf 891817189890899990) (lf 1974385) (lf 1974385)) (lf 109960223064088))) (node (node (node (lf 9740205143286557491204) (lf 126450682773515) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1351106279510409228) (lf 1008905279020646452) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 62127843385361) (lf 6125039683181291503624) (lf 62127843385361) (lf 62127843385361)) (node (lf 3178761) (lf 891813893100847152) (lf 3178761) (lf 3178761))) (node (node (lf 14027071633) (lf 1080989264223535204) (lf 14027071633) (lf 14027071633)) (node (lf 12282388643) (lf 1116992771602710582) (lf 12282388643) (lf 12282388643)) (node (lf 69825498701915) (lf 7305586270103599759372) (lf 69825498701915) (lf 69825498701915)) (lf 3522869)) (node (node (lf 10805797013) (lf 125351037157400) (lf 10805797013) (lf 10805797013)) (node (lf 106115691421881) (lf 8855464081656258527296) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504007335) (lf 936853186030469140) (lf 15504007335) (lf 15504007335)) (lf 3309935)) (node (node (lf 1351717) (lf 8412616112101741101100) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 9150666044325327929434) (lf 44535120453641) (lf 44535120453641)) (node (lf 811091) (lf 999900282681540634) (lf 811091) (lf 811091)) (lf 94567328596012)))) (node (node (node (node (lf 1204357) (lf 864790093830291508) (lf 1204357) (lf 1204357)) (node (lf 125905692565637) (lf 8855446056262632734764) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 5534653800828964536328) (lf 1663051) (lf 1663051)) (node (lf 7986798647) (lf 999903581619077152) (lf 7986798647) (lf 7986798647))) (node (node (lf 11611021453) (lf 109956934729735) (lf 11611021453) (lf 11611021453)) (node (lf 11879702699) (lf 8855473082258443518004) (lf 11879702699) (lf 11879702699)) (node (lf 5839151123) (lf 7674593206973476683784) (lf 5839151123) (lf 5839151123)) (node (lf 3227925) (lf 1071964475802632260) (lf 3227925) (lf 3227925))) (node (node (lf 14161240211) (lf 1080958476085461016) (lf 14161240211) (lf 14161240211)) (node (lf 135802505339063) (lf 126450683002938) (lf 135802505339063) (lf 135802505339063)) (node (lf 1585320401457250336) (lf 999900281742016524) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3195205)) (node (node (lf 6375596055) (lf 1117019159478976536) (lf 6375596055) (lf 6375596055)) (node (lf 4765294659) (lf 8486511190180933402696) (lf 4765294659) (lf 4765294659)) (node (lf 16712081609) (lf 7674566193072293806102) (lf 16712081609) (lf 16712081609)) (lf 3219847))) (node (node (node (lf 4630618117) (lf 98965107228724) (lf 4630618117) (lf 4630618117)) (node (lf 1368229) (lf 8855256909476329340980) (lf 1368229) (lf 1368229)) (node (lf 114362766885004) (lf 6493920521460625080328) (lf 114362766885004) (lf 114362766885004)) (node (lf 2105533) (lf 891817190830424100) (lf 2105533) (lf 2105533))) (node (node (lf 1433739) (lf 123154362794070) (lf 1433739) (lf 1433739)) (node (lf 11215908654132681342992) (lf 9150449851752004452406) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232641372183) (lf 909828288926007304) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211553) (lf 8781650092559614853200) (lf 3211553) (lf 3211553))) (node (node (lf 30238650343447) (lf 1008906378532012056) (lf 30238650343447) (lf 30238650343447)) (node (lf 136902151184567) (lf 1117019159478976570) (lf 136902151184567) (lf 136902151184567)) (node (lf 15369789635) (lf 6493974571253223391252) (lf 15369789635) (lf 15369789635)) (lf 3178833)) (node (node (lf 10625612834976808763408) (lf 8043600165833586163756) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 55530236715075) (lf 1080983764853276758) (lf 55530236715075) (lf 55530236715075)) (node (lf 69826572574799) (lf 7231889371298733047830) (lf 69826572574799) (lf 69826572574799)) (lf 136348502523915))) (node (node (node (lf 319495) (lf 109960223064122) (lf 319495) (lf 319495)) (node (lf 11745468587) (lf 8486367063997741006900) (lf 11745468587) (lf 11745468587)) (node (lf 14027448519) (lf 7231799291609604079624) (lf 14027448519) (lf 14027448519)) (node (lf 3219847) (lf 7674728331454972461094) (lf 3219847) (lf 3219847))) (node (node (lf 5435957257) (lf 119856096591962) (lf 5435957257) (lf 5435957257)) (node (lf 8855301943827497320592) (lf 8486484158687564480566) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122610245066907) (lf 6493920523659648335884) (lf 122610245066907) (lf 122610245066907)) (lf 3391789)) (node (node (lf 1261025489527685140) (lf 1008911876090232856) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 106115691372719) (lf 1080969471202082880) (lf 106115691372719) (lf 106115691372719)) (node (lf 125909249589412) (lf 8191102047635353419796) (lf 125909249589412) (lf 125909249589412)) (lf 3514795)) (node (node (lf 3422855203) (lf 7379562415175108132908) (lf 3422855203) (lf 3422855203)) (node (lf 98530627489893313900199942) (lf 136347898544214) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 202317723467824) (lf 8191237156723686408214) (lf 202317723467824) (lf 202317723467824)) (lf 123154362794008))) (node (node (node (lf 1138699) (lf 136348770959418) (lf 1138699) (lf 1138699)) (node (lf 95119232770189) (lf 1116991671688151092) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553901350691461298454544) (lf 7231844327605877866504) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3293449) (lf 7305793455477668479024) (lf 3293449) (lf 3293449))) (node (node (lf 1543675923) (lf 125353654730852) (lf 1543675923) (lf 1543675923)) (node (lf 169328347856932) (lf 1008911876090232890) (lf 169328347856932) (lf 169328347856932)) (node (lf 69825364418591) (lf 855768600991186956) (lf 69825364418591) (lf 69825364418591)) (lf 3506487)) (node (node (lf 12684845205) (lf 1008926169741606936) (lf 12684845205) (lf 12684845205)) (node (lf 141300197744825) (lf 1035933475868033088) (lf 141300197744825) (lf 141300197744825)) (node (lf 16577781959) (lf 8781532965983954173972) (lf 16577781959) (lf 16577781959)) (lf 3457393)) (node (node (lf 55528357404677) (lf 900814491930394668) (lf 55528357404677) (lf 55528357404677)) (node (lf 1477224663142154248) (lf 8855464099248444571744) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 2023651) (lf 7231871362397781671968) (lf 2023651) (lf 2023651)) (lf 94567060389932))))) (node (node (node (node (node (lf 286725) (lf 1008900880973791243) (lf 286725) (lf 286725)) (node (lf 11611185315) (lf 1080958476085805100) (lf 11611185315) (lf 11611185315)) (node (lf 110514274869385) (lf 1080987064327864416) (lf 110514274869385) (lf 110514274869385)) (node (lf 1728691) (lf 828759099197227040) (lf 1728691) (lf 1728691))) (node (node (lf 1155211) (lf 105562445103168) (lf 1155211) (lf 1155211)) (node (lf 792728653582860428) (lf 8855419039062914973748) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15101206729) (lf 6125057697579801018376) (lf 15101206729) (lf 15101206729)) (node (lf 3260685) (lf 8191246178216592326704) (lf 3260685) (lf 3260685))) (node (node (lf 3422740499) (lf 126452293746699) (lf 3422740499) (lf 3422740499)) (node (lf 101716973625493) (lf 105561572507706) (lf 101716973625493) (lf 101716973625493)) (node (lf 123160269373646) (lf 828752500785184780) (lf 123160269373646) (lf 123160269373646)) (lf 3473723)) (node (node (lf 12684796045) (lf 119855223881752) (lf 12684796045) (lf 12684796045)) (node (lf 106115557105825) (lf 1026930672914841672) (lf 106115557105825) (lf 106115557105825)) (node (lf 1892581) (lf 8191291198819703324692) (lf 1892581) (lf 1892581)) (lf 3424627))) (node (node (node (lf 1597579) (lf 98961818288139) (lf 1597579) (lf 1597579)) (node (lf 56628540203047) (lf 1026915281496997932) (lf 56628540203047) (lf 56628540203047)) (node (lf 1695947) (lf 6272523563778688778248) (lf 1695947) (lf 1695947)) (node (lf 136356019617974) (lf 8191246169420499304480) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 385041) (lf 1008916277022687304) (lf 385041) (lf 385041)) (node (lf 16040452267) (lf 1116991672091082804) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 7305676339897124077576) (lf 14698569923) (lf 14698569923)) (node (lf 3277079) (lf 936859785516154954) (lf 3277079) (lf 3277079))) (node (node (lf 1243006692703223812) (lf 900818886352863256) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 135802505322647) (lf 1117012562409111610) (lf 135802505322647) (lf 135802505322647)) (node (lf 17248821457) (lf 6051207677487115059220) (lf 17248821457) (lf 17248821457)) (lf 3260743)) (node (node (lf 10671579287) (lf 810742494819418156) (lf 10671579287) (lf 10671579287)) (node (lf 5570617411) (lf 8855464086054305038408) (lf 5570617411) (lf 5570617411)) (node (lf 16040878251) (lf 7231862349700968775702) (lf 16040878251) (lf 16040878251)) (lf 3441023))) (node (node (node (lf 10000343173) (lf 981884783653765174) (lf 10000343173) (lf 10000343173)) (node (lf 1450149) (lf 981883680853540916) (lf 1450149) (lf 1450149)) (node (lf 5436465227) (lf 7674512142180183867400) (lf 5436465227) (lf 5436465227)) (node (lf 210015244632158) (lf 828759099599880230) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 1433759) (lf 126453166162006) (lf 1433759) (lf 1433759)) (node (lf 132503030849709) (lf 8412616117599299239990) (lf 132503030849709) (lf 132503030849709)) (node (lf 12618104419007622332438) (lf 999903580008464392) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3162407)) (node (node (lf 84023517546408279848181766) (lf 100064014286872) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1116998273120780468) (lf 8043681241621995257920) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1859779) (lf 8191075026037589147668) (lf 1859779) (lf 1859779)) (lf 3342673)) (node (node (lf 12953329823) (lf 819749698637578284) (lf 12953329823) (lf 12953329823)) (node (lf 1646789) (lf 1080987063388209238) (lf 1646789) (lf 1646789)) (node (lf 13503584177088541343790) (lf 7674638250666331865110) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 98965375057944))) (node (node (node (lf 1630343) (lf 119852807700491) (lf 1630343) (lf 1630343)) (node (lf 26941055131685) (lf 8265042163909842763828) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714443) (lf 8781325793804024987656) (lf 16040714443) (lf 16040714443)) (node (lf 3318163) (lf 8781541983078813581350) (lf 3318163) (lf 3318163))) (node (node (lf 10805715085) (lf 1080987063388209163) (lf 10805715085) (lf 10805715085)) (node (lf 3557187603) (lf 9150593966940080570422) (lf 3557187603) (lf 3557187603)) (node (lf 122060489179290) (lf 8191020978444014092300) (lf 122060489179290) (lf 122060489179290)) (lf 3211569)) (node (node (lf 50031738707987) (lf 1026930672914726936) (lf 50031738707987) (lf 50031738707987)) (node (lf 105565935485086) (lf 8486484164185122619456) (lf 105565935485086) (lf 105565935485086)) (node (lf 61029808136231) (lf 7453277320681902964756) (lf 61029808136231) (lf 61029808136231)) (lf 3506533)) (node (node (lf 11476967587) (lf 8486367059599694495788) (lf 11476967587) (lf 11476967587)) (node (lf 8486430125394151096454) (lf 1008926171754922074) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 17248952529) (lf 8191291199919214952470) (lf 17248952529) (lf 17248952529)) (lf 131948911722507)))) (node (node (node (node (lf 548875) (lf 1116987273641295879) (lf 548875) (lf 548875)) (node (lf 125905692565667) (lf 8412697176895033917484) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490512009) (lf 9150666049822886068324) (lf 13490512009) (lf 13490512009)) (node (lf 8121147495) (lf 8191147090228696973344) (lf 8121147495) (lf 8121147495))) (node (node (lf 1155085) (lf 1026926274868150283) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 8486511179185817124916) (lf 1433647) (lf 1433647)) (node (lf 15101206673) (lf 8191093033839028895752) (lf 15101206673) (lf 15101206673)) (node (lf 3211535) (lf 111063426596938) (lf 3211535) (lf 3211535))) (node (node (lf 10403094675) (lf 136347898544139) (lf 10403094675) (lf 10403094675)) (node (lf 846777897163456660) (lf 1026930672914726970) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 123160269275294) (lf 7453250294686092181516) (lf 123160269275294) (lf 123160269275294)) (lf 3375425)) (node (node (lf 103364428988556) (lf 1117015860944044056) (lf 103364428988556) (lf 103364428988556)) (node (lf 141300197630113) (lf 109959619199048) (lf 141300197630113) (lf 141300197630113)) (node (lf 2040039) (lf 7674539171474529533974) (lf 2040039) (lf 2040039)) (lf 3408249))) (node (node (node (lf 7158066364012550996100) (lf 1026919677798285323) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144912193109417990) (lf 9150666019036560490540) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14698537163) (lf 7674476113383164837896) (lf 14698537163) (lf 14698537163)) (node (lf 25233924214) (lf 828755800930730020) (lf 25233924214) (lf 25233924214))) (node (node (lf 81605370723245044590002182) (lf 1035937874786959432) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35737416622125) (lf 1026920777309962294) (lf 35737416622125) (lf 35737416622125)) (node (lf 14161584277) (lf 7231916385199915925512) (lf 14161584277) (lf 14161584277)) (node (lf 3522841) (lf 936857586895552582) (lf 3522841) (lf 3522841))) (node (node (lf 12147925139) (lf 1026919677798285336) (lf 12147925139) (lf 12147925139)) (node (lf 9076626847213796245654) (lf 1080987063388209210) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1153045214564843680) (lf 855766402504769556) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3457353)) (node (node (lf 14966579351) (lf 8264952087519248678956) (lf 14966579351) (lf 14966579351)) (node (lf 14161584323) (lf 1035937873914544200) (lf 14161584323) (lf 14161584323)) (node (lf 15973761194) (lf 828753600967917590) (lf 15973761194) (lf 15973761194)) (lf 9059893259))) (node (node (node (lf 13221601413) (lf 1080963975187660854) (lf 13221601413) (lf 13221601413)) (node (lf 1450121) (lf 1116991671687921716) (lf 1450121) (lf 1450121)) (node (lf 5302214727) (lf 5903633718300100444168) (lf 5302214727) (lf 5302214727)) (node (lf 17248952545) (lf 891813892429758502) (lf 17248952545) (lf 17248952545))) (node (node (lf 1187857) (lf 8456421387) (lf 1187857) (lf 1187857)) (node (lf 16174686381) (lf 900819989488533558) (lf 16174686381) (lf 16174686381)) (node (lf 16711950537) (lf 7453376393276635529224) (lf 16711950537) (lf 16711950537)) (lf 3309863)) (node (node (lf 100065692762246) (lf 123151745237016) (lf 100065692762246) (lf 100065692762246)) (node (lf 1414162721943142426) (lf 8855337980866691924032) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 195719848542244) (lf 7305649324896429572116) (lf 195719848542244) (lf 195719848542244)) (lf 3391835)) (node (node (lf 15100813457) (lf 981879282807029804) (lf 15100813457) (lf 15100813457)) (node (lf 1630279) (lf 1117018059967332438) (lf 1630279) (lf 1630279)) (node (lf 16040911055) (lf 936849887629803542) (lf 16040911055) (lf 16040911055)) (lf 9328607256))) (node (node (node (lf 9739988966106397196292) (lf 125351036928007) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1351106279510458404) (lf 9150485879449511854132) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1712209) (lf 7453178234893030866952) (lf 1712209) (lf 1712209)) (node (lf 3514795) (lf 891817191233077290) (lf 3514795) (lf 3514795))) (node (node (lf 11879456905) (lf 123153758814219) (lf 11879456905) (lf 11879456905)) (node (lf 12282405043) (lf 1035927978309894198) (lf 12282405043) (lf 12282405043)) (node (lf 1826911) (lf 828744804203675660) (lf 1826911) (lf 1826911)) (lf 3391797)) (node (node (lf 14698111123) (lf 109959619084312) (lf 14698111123) (lf 14698111123)) (node (lf 21475369008) (lf 8412724209487914467392) (lf 21475369008) (lf 21475369008)) (node (lf 13208400238163494748198) (lf 891813891221798932) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3457383)) (node (node (lf 12013887651) (lf 900814489246040108) (lf 12013887651) (lf 12013887651)) (node (lf 1646665) (lf 1026940570264436826) (lf 1646665) (lf 1646665)) (node (lf 1153054011731607728) (lf 7305703371390492999706) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 810742494416699403)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94567329153068) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148056197) (lf 981879285223211052) (lf 12148056197) (lf 12148056197)) (node (lf 1712329) (lf 1117019159881777254) (lf 1712329) (lf 1712329)) (node (lf 8523800663) (lf 936849888300892192) (lf 8523800663) (lf 8523800663))) (node (node (lf 1206988890464952330) (lf 1116998268757737483) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 3154468903) (lf 8486529193584326639668) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 855775197792616456) (lf 1728595) (lf 1728595)) (node (lf 3326223) (lf 891820490707484740) (lf 3326223) (lf 3326223))) (node (node (lf 12013723795) (lf 1008900880973791256) (lf 12013723795) (lf 12013723795)) (node (lf 1396180759362289702) (lf 109959619084346) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 6510338081) (lf 882806691430170636) (lf 6510338081) (lf 6510338081)) (lf 3522881)) (node (node (lf 6375612447) (lf 1117018059967332376) (lf 6375612447) (lf 6375612447)) (node (lf 9445602264933327044768) (lf 9150566955237920948296) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1974501) (lf 828750302432985110) (lf 1974501) (lf 1974501)) (lf 3506553))) (node (node (node (lf 4630585349) (lf 1116991672695062580) (lf 4630585349) (lf 4630585349)) (node (lf 15503646887) (lf 8043600170231632674868) (lf 15503646887) (lf 15503646887)) (node (lf 13624713357) (lf 6051198663690790535176) (lf 13624713357) (lf 13624713357)) (node (lf 2105593) (lf 882806693040783396) (lf 2105593) (lf 2105593))) (node (node (lf 1433745) (lf 109960223506504) (lf 1433745) (lf 1433745)) (node (lf 62126769446957) (lf 8043645207327418089526) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232641470487) (lf 104465953783816) (lf 52232641470487) (lf 52232641470487)) (node (lf 3277083) (lf 8191246189211708604484) (lf 3277083) (lf 3277083))) (node (node (lf 1237015) (lf 98964502642712) (lf 1237015) (lf 1237015)) (node (lf 12416639157) (lf 1080989262411497530) (lf 12416639157) (lf 12416639157)) (node (lf 6778806307) (lf 8191029990041315360788) (lf 6778806307) (lf 6778806307)) (lf 3244363)) (node (node (lf 35736342749209) (lf 9150395803058917769260) (lf 35736342749209) (lf 35736342749209)) (node (lf 15235342531) (lf 1008926169741606998) (lf 15235342531) (lf 15235342531)) (node (lf 1957999) (lf 7674593214670058078230) (lf 1957999) (lf 1957999)) (lf 123154362793995))) (node (node (node (lf 1105927) (lf 1116992772475125814) (lf 1105927) (lf 1105927)) (node (lf 90067113590792198824411146) (lf 8043645206227906461748) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 6493929528659879837704) (lf 7449731143) (lf 7449731143)) (node (lf 3162371) (lf 1071957877524906022) (lf 3162371) (lf 3162371))) (node (node (lf 5435957261) (lf 1117012562409111563) (lf 5435957261) (lf 5435957261)) (node (lf 12953460881) (lf 100064014549046) (lf 12953460881) (lf 12953460881)) (node (lf 6107586587) (lf 5534689831825006821388) (lf 6107586587) (lf 6107586587)) (lf 3244331)) (node (node (lf 13745439023113) (lf 136347495383064) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581245) (lf 1008911876090413120) (lf 1581245) (lf 1581245)) (node (lf 15369789637) (lf 7231871355800711905300) (lf 15369789637) (lf 15369789637)) (lf 3318163)) (node (node (lf 1335331) (lf 1080958476085575724) (lf 1335331) (lf 1335331)) (node (lf 56630151028807) (lf 126452293746774) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129856716849) (lf 999903580947988502) (lf 62129856716849) (lf 62129856716849)) (lf 109960491499544))) (node (node (node (lf 9740205143287027277830) (lf 131948912001035) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 103915728511147) (lf 1026919677798563892) (lf 103915728511147) (lf 103915728511147)) (node (lf 12396644407632502259728) (lf 6493974564656153624584) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3211529) (lf 936849889374634032) (lf 3211529) (lf 3211529))) (node (node (lf 14027202705) (lf 1117018059967332359) (lf 14027202705) (lf 14027202705)) (node (lf 12282388627) (lf 900825483422728250) (lf 12282388627) (lf 12282388627)) (node (lf 69825498701911) (lf 7674521151578461880332) (lf 69825498701911) (lf 69825498701911)) (lf 3359031)) (node (node (lf 10805797005) (lf 126450683002904) (lf 10805797005) (lf 10805797005)) (node (lf 106115691421873) (lf 9150611986836148224064) (lf 106115691421873) (lf 106115691421873)) (node (lf 16577847527) (lf 7305793440084505690132) (lf 16577847527) (lf 16577847527)) (lf 3375473)) (node (node (lf 55528357404707) (lf 8486403088396713525292) (lf 55528357404707) (lf 55528357404707)) (node (lf 44535120437257) (lf 1080983765792981082) (lf 44535120437257) (lf 44535120437257)) (node (lf 811059) (lf 828752502127362080) (lf 811059) (lf 811059)) (lf 864785690750451723)))) (node (node (node (node (lf 1597573) (lf 900818886352863239) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 1008900882987483180) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12175256455500754599946) (lf 5682227753418909384712) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7986667575) (lf 7305793446681575456800) (lf 7986667575) (lf 7986667575))) (node (node (lf 11610988677) (lf 109960223178824) (lf 11610988677) (lf 11610988677)) (node (lf 12819243183) (lf 9150620987438333214772) (lf 12819243183) (lf 12819243183)) (node (lf 12470404365078690807826) (lf 8191102041038283653128) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3277077) (lf 909835988728627270) (lf 3277077) (lf 3277077))) (node (node (lf 7748434236364146507923) (lf 1116987273641295896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841255) (lf 136347495612474) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101321425) (lf 891817189219811340) (lf 15101321425) (lf 15101321425)) (lf 3227973)) (node (node (lf 10805829787) (lf 126452293746712) (lf 10805829787) (lf 10805829787)) (node (lf 5033730115) (lf 8855446071655795523656) (lf 5033730115) (lf 5033730115)) (node (lf 2040049) (lf 8191075027137100775446) (lf 2040049) (lf 2040049)) (lf 3416479))) (node (node (node (lf 2483200005) (lf 98964502642699) (lf 2483200005) (lf 2483200005)) (node (lf 1450151) (lf 9150404814656219037748) (lf 1450151) (lf 1450151)) (node (lf 13960298636) (lf 828743704423596040) (lf 13960298636) (lf 13960298636)) (node (lf 2097340) (lf 7674728330355460833316) (lf 2097340) (lf 2097340))) (node (node (lf 1695883) (lf 123151745466379) (lf 1695883) (lf 1695883)) (node (lf 11216124826914795126800) (lf 864791192469504054) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 65427317907479) (lf 936849886690279432) (lf 65427317907479) (lf 65427317907479)) (lf 3244321)) (node (node (lf 47830836387863) (lf 1026920777309929496) (lf 47830836387863) (lf 47830836387863)) (node (lf 16711622839) (lf 126452293746746) (lf 16711622839) (lf 16711622839)) (node (lf 15369789603) (lf 828750302298767380) (lf 15369789603) (lf 15369789603)) (lf 3211601)) (node (node (lf 10625756950164884619280) (lf 8264961094718503436332) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 55530236715013) (lf 1117012562409111638) (lf 55530236715013) (lf 55530236715013)) (node (lf 69826572574767) (lf 7305676347593705472022) (lf 69826572574767) (lf 69826572574767)) (lf 9060728843))) (node (node (node (lf 581639) (lf 109955995090955) (lf 581639) (lf 581639)) (node (lf 11611234467) (lf 9150449850652492824628) (lf 11611234467) (lf 11611234467)) (node (lf 14966989007) (lf 7305586267904576503816) (lf 14966989007) (lf 14966989007)) (node (lf 3227907) (lf 8191237165519779430438) (lf 3227907) (lf 3227907))) (node (node (lf 3288604689) (lf 1026943869403299936) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 8855419040162426601526) (lf 1466419) (lf 1466419)) (node (lf 122610245001371) (lf 7231790286609372577804) (lf 122610245001371) (lf 122610245001371)) (lf 3440941)) (node (node (lf 1261025489527685128) (lf 1035933474257109016) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 106115691372703) (lf 1116998268757917760) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892455) (lf 7231889370199221420052) (lf 1892455) (lf 1892455)) (lf 3375461)) (node (node (lf 2886000675) (lf 864785692227010604) (lf 2886000675) (lf 2886000675)) (node (lf 98531217785703672605851654) (lf 8412724223781565628506) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175194321) (lf 8781532967083465801750) (lf 16175194321) (lf 16175194321)) (lf 125353386082328))) (node (node (node (lf 106507) (lf 9060728890) (lf 106507) (lf 106507)) (node (lf 103915460059277) (lf 98964502921268) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027448521) (lf 7305631303900850290696) (lf 14027448521) (lf 14027448521)) (node (lf 3326217) (lf 7674728336952530599984) (lf 3326217) (lf 3326217))) (node (node (lf 1812111379) (lf 1080990361923141643) (lf 1812111379) (lf 1812111379)) (node (lf 169328347856916) (lf 1026926274868150330) (lf 169328347856916) (lf 169328347856916)) (node (lf 105784551419033653416149022) (lf 828750301761896460) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3522871)) (node (node (lf 12684845197) (lf 1026940568519524376) (lf 12684845197) (lf 12684845197)) (node (lf 141300197744817) (lf 9150666030031676768320) (lf 141300197744817) (lf 141300197744817)) (node (lf 16577781927) (lf 7453376399873705295892) (lf 16577781927) (lf 16577781927)) (lf 3482023)) (node (node (lf 55528894275589) (lf 981879282807259180) (lf 55528894275589) (lf 55528894275589)) (node (lf 1477224663142137864) (lf 9150612004428334268512) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 2023635) (lf 7305658338692754096160) (lf 2023635) (lf 2023635)) (lf 981879282806915079))))))
set_option maxRecDepth 524288 in
private def p26737 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3bbe1d98eee9dd3012c7744f8b85563e2a7bcc0df01fe056c0198f788297018c0a54ff78a8e00ba7fac10d029f018c0a74ff380663fc606d8f799ef21a6e33b879d0d36049a7f7c6f30dc31dfc3704fed81b63de27f5c38d0c7d3fa61aa82849fcf06840a8c06302a13f063298ef687db019c1f646d98a46069428746b78172143a1cbc6d90d6d0e461cb863d07213e9627b89fe8d631e6c3584f3d8526035479e82691f811b3e00b8fa50d9d3f9607e815502853f8e04481ab1fc51a4e0d080cc8823012c208422b80ba08aa057c693015d3dc60698f709fc703dc22f80cc812b19a404a42c98592033234fc7730d3d3f1e1fa8fd08d431a843cd8699024d1a360578fc70d193f8633186749fbf016404286671f991e063c087190e2e0dca7eec087011a10fa7edc3a508453f6614b8f3c8e6b1e7439a4fd780b202bc346879b0cea01cc0038f3e9eb702bc7ad81449fab1cf423b4fd387ee11da7e8c5d708f13f3e01880949f9b111c02c83a507ea0f7a7acc2971eb11a5e34b80ae9f9702bc346879b0cea01ca7e4c05902b20512770c5191dc13f1e3cd873d08f13f1633c87409f871a340574f3f9e7e08aa3c2c79f0f0a17ea7e0c0911f533ea43674f6580b23d927dfc0d900ef016403b4f65806a01ba354c15901b20a4c3544f4b8a3211f2354c0590d521d5c36782290022001c7a546a980b219f43548f649f7b1a9435a465d802e02bc32e865a8db71d5c36d4fbb821a3ee603181af02991c7e3c5871e9f6f079c144472b8e1a1caa334c669015d1a3e34780ae9dc302bc23e8ee10d193ed67d383729f6719e43424fb1853e0d9a12bc08304ad3ebe3d287038f3e1c0a36cc7730db13eb63a3870d0d153eae36d8fa98eae1a227d3c7910e25196632c87469f4b1d5c3324f1d8f4a1d3e3cf874e8e033c7438047918f261e4234ac695015d1eae3a6875d0f553e8e0aa82fe9f430b8c17f4f9f86de3c8e79187009f3b117c232843e9f373cb417e4f99891a17ba7cbc61709ee19127cac2e305f93e4e0d4836a9f231bd438c87991d953e3e3068f7c9f1b0ba41a5467385c60d2c33987009f1711840664f8585c63e12366c05d0d261b3405785c104611b5612c80af0cba1b52369c79b0da53d660578f591e791b2e3c586ca9f131afc33cc78b0cf13de602e8f789f0f016c0578f5b02913e1617e8f1506953e0e3d187009f0301fc13680949eff03241b54f7d9e5a18b2373c6d50dce0afa7bdc0471de93de6019806e8d071e7434146e58dca0afa7bbcecf0ebd3dd6364879d0da93d667ac86ca9ee707441cc4f6b80ba3daa7b8c1930d8f02bc04986698d1a1e6c34046678e56196605786690d2d002636386cf0cb2199c33a872900111a4634880ae8013002403947258f161c927b7c6cf0eae1ca27b6c4650a213dae0ef822a9ed30e9425e83e29ecf03d429481d49ecb01bc00281429ec7024415e8f618d061b9e3ce86e69ebf02347aec45b01993d5e7ab80ae8d4b1e2c3524f5b8d4a3d663c586909eaf1a4c35381428dd7199c375400980120f7a7aac79b0d41198602d86609da3016c01a80d902b201bc0578ed10ce93d4e3b986b69e8f3d1c36347398332050a390c79b0d8d1ace3ce86b28cc71e6c390465d8f3a1a3a20fc1690d661adc32e86630d1e1ce4057800b083d3d4635b87730e713d3e35d81be9e9b0dac14f83988cc30414057868d0d1e1a4432c865d0cc21aec35986a5037e05a42788144829704340a54f4b828601bc7a4c6a11e8f1e6c33a4f458f3a1a6a7a1c6670d9d3d060e8852e9e7f1b3c05786670d2905ce04481729e7b077c1144173822a05ca372c0af0dca3b463cd868c8efb02d405b836a8cdb19b43be46ff811205ca1b2c60d1da10d8e1b280c706c519c633886fe9e2b3c543804f0986ae3c2279dc7a11e413ce63068f330f4319cc3d04f378136110a79ac60f0c553cce30686449e233c443804f3185c63cbe31782ff1e5b1e3c377c79f0ddd19ae3c8866b0e260dba3a5c74b0ce719cc3c6862e9e570d6431f4f298c360f642614f1983623c641b34f2782420bfa792c60d0c5d3c8e339870e9e4318643224f1f83760dc278ec6730e1e0dc278dc70f0def1e8c37b4f198196143a378c6f106e219ac3894f178f423c563d186ec9e270b8417f478782820c62356c7870bf519be33786ac9e231e8c3c64f0f8cd61bec18c4f0d8f461d2a785c7930de13c260e6809b03193c1e0a084c49e0b0a941314f03879210ea38dc3c1002e1c6c3cd86569e0310b421d4eff8c8217643d087a30eed1d6e3c887930eb53bf630c83169df7079c13d82629df30d041a983089def0d5431f43e580ce0f9277ac06101da01ea353c7730d4d15ce2b9857d0c113bce05f80c5005d3bc60f481eb0c113bbe033846307c93bb603080f5083201ea775c46d01993ba60768ee780c2105403d45258a4a3b9622f84949dc711dc3908ee18f361cf276fc2a10ba514b6296863e8a17194c31f45078a1603242834edd834a149422f850c88230184078841100f5102e22e840b07c93b6e1ad863e9db30d5c31f41ed83da098a76bc62d0a9e3b563c787618f3e1d82769c6070bfe069c0d4832c9da318b4321878d1d9f1e8c3d04ecd8c2218ba765c6130c5d3b2625184a5005d3b1e31785f305f93b1615b85dc9d870ba41a44ec1856e09ba75fc3d907f1) (q (ReplayFast.packedGroup 6 0x436624a843ea1af021c044818ca1ab1ab43d3487586aa21d2869c5f10bea130a868c1ef03e21822867c5230a1d433602e81d90cad114e22983a50ace0f8a865c56707c143260828f5aa18f0214228875ca18b035406f8c208403076410050c38c2a190a860c0f3217f069406650bd88d60faa85dc1e704c50e261c4837b1cf508c6082819900b61a3c3488f870cb61b2c1ed8230a1730dc438887130dde3b1e3c88ec6a16f012403d50b58b722ec276ac5551daa18b2859c5db216319b43ca50afa0c63b2a7d5c4d90845095e13480911f56095a856c7a300e542ae7a986870125425e01d9096a1533d8c34250a78062024a852c08b054a0332851c11b0dfd428632d8676a13f01bc33b86830ed53d6e02d8f5aa13b0154017509b873e0e7474141db8522076c1338258a12f09b40488f619ec20afa83ac5d70581241e0d3811502a5240e23483ea91ff118c84b48f385de0d6418548e39e161c4a462c0a303210a7e14f836a912714cc2a747558eaa1d7a43ac2cb073120c6326863e901741d4481880b0c7e192c4718875120e0204041834d0e161eb47cb88c4901741d4481808100fe020c1ad8359101620c443a82e3069e1c1c370889304e623fc0fd859311e5426623685d2a12f0ecc1f350958c9218fa849c6f505f942462fb854ca0f713ec26d5075a0ea1e3c381907aa11f0eec780508d894212ca83dd07b10e9421e306853b085a138c84385aca1170f2425950898c9e18fa843c5b709de1902842c2e10631420e1a9863ea10310b4274507f8792157283ec7051e163e8283dc08101060d3283cc1d1072941de21684e2a0eb3c944835073854a0d9a838c71d0e7d41be328863ea0db0eec2a6506b826612ca29ec53f0a7a00ba834c4a109c5419e830852ea0cb18bc831cfa706e141860e781c90199417e09a830c912701fc041835706b6224c4058271856e09c282ec6e10e0d416e171834ea0b30b2c1c950578f2218ba7c9c2a51f251ca602e87290e4a3d0c82ac691001a08aa829c08508a61d72828c08701ce0332827cf0906ae0334043818ca09b0eac20183e4a0970f7c7f08072a0933d5434050478a8216b2822c03707e60f7c7f080709ed30a5c0ef8f68a0871a0c04846e784ce076c37350418cea01ca367c6cf045540fe0d181d4a07b06b40a6503b8362143a81cc0a303193fde2a48ff6a06f117c2874f47894213a21dbc3b7076a1822184c35906110e3e7a3822a870f0e3c1c3863ea06b10241f54f6f83b23d947a38228845b3dbc1165033881e01ea818c44b0eb940be03181ad01990e0e1c1863ea05b00c41fb87a300e140ae78d836e8d27018c34950298062405a2f6c5ed0c7d3bae068803100dd3b460d88eea8407076c12c8ed10405409e2e990258a8216ca811c39d07b9172e2e580cc9f1706b40318f8aa04306fc35ec0930d061af280fc46d1fb53bae1558eeaa03b14ec2d94f6f9ede0f8280dc10d02993e267c481bea033106c03d50178f4601ba80ac2e30691404e22e83e4a0230bf4807c6ef201b1c441b7452da016039c296500b8bce18fa804c4e90a21401e05b80b506cd4016141863e9e9f1d747a75003837e3d8c35f4fbd828a3ef40b445c78ea6171a800c3ab07d93ffe18883609ffb13ac0b44ffb835a05427fccef1043d3fae0c28fde9fcb19e40394fdf8a5618fa7edc2ab0ba53f4e1ce83de8dcf0a4437382588bf71d342fd4fcf86da0d827e4c67900ed3f1e33c806e9f8700cc34dc69b00dd3da60488fab04b13d8e34e812687631c5c1b843af87620ebc3044f4b83361d7239cc06f1e921ce279fc2ab06d13cf637b86ec9da31b1436b479d81aa00ec136879c8f4719dc34180928a5b14b424a479f9fd60752198c6cb04510ca61948601066119860cd8660883f021420f479d80fe3d8a3cdc07f1e79025603f80948f27017479f46738c2619ca366c29b0d991e2e0718fc68f13113c7ef400980be00223c1c1951da11dfe06e8fd28eeb112c7a54773810a3f6a3b8c4511ed11dbe0ca8fe48edb06547e446a9832a1aa23b5c07f1f9d01ce02c807280df0164037407580b201d2038c05900e108a602e822884b3020c12c4169810205a21efc05f07bd024603f80908843021421043dd80be0f721f1c05f07c50f8602f83e0845b0174116423180ba08c2117c05d045d052602d8148828b016c0a2414780b6051a0a1c05b0285024e03f8092812f01fc04b425b8106096a211c08508451ab63c986ac8ecb1e4c3b6472d8f261cb237dc7930df51d8e3c987628dbb1e7c36e465f8f16197a362c78b0d891a763c5869c893f1e6c24f475d8f363f0a32bc79b0cad1cce3cd87708e331e6c39947178e321c5a385c7190e151bd638c86f48dc71c6437146af8e321aba3a8c75d0ea11d363ae874c8e631d7439847598efe1dba397c77f0e5d1d5e3bf87648ccb1e8c33247558f461daa386c70d0eb11d1e38687468ea71d5c3ba47498ee61d52360c7730d81196e3ce865a8e3b1e7438e45fb8f1217ea332c7830bf513b63a984ec893f1d2424f40178cca005a32fc65f002d196e32d80168caf195c00b4fd980ba3f6239cc10500b61ce2782c08b1e093bee0458efa8817019c205452581ea149211dc0650475098e045826283db022c0f643e780ce0f9a0a9c06302a501ee030807a829b018c0a643e980ce0fa21f5c06707d5) (ReplayFast.packedGroup 6 0x23e6030806518720a4c1268c3c83c7018461f863b00ca30e40ec81e303c230dc3af878d0ab6154431588f8875306543c941e183c6078433243a780c2019461c80631866015c3da88cb22e20c562b3829b0d221c941f1801307520e9c7c38315062645ce31586650f1945c61b288cca2df144c8914fa987de13427a1c4b1197137be31887ea9b7f019403084b119311a5631883ff0ad31cc43cb41078526015c34786952236196c7a185690aca041c08482290cca04e43c6862b0fd51ce6033806300ae1ce467a8dc50f3636fa39cc0d902b21aa439c8dee9afb162c24a4d7986ca1fb26b1cd57226a41ba6afc6ef060535461248d509aaf030405981d499bf09346b4473b818a02cc24a884b22de01946ab8d7d0ace0a6c22b85d519be1cec6bc4cdf80ca355c2f58d6301b635f414d80c3004610d48058cdf06b6098c6af82691ed63ea43b5516f8866402c1ad916e9bd306546f4516f8186008c13185b08e770e9439d516d9b9645ae0ac8e129d3f019c032806300ae0fcc01b8e4f1b9a385414d80d9032a01bc33a867720a61a0c74f8435012634628b4cea122cf0fcc74c51658bf217cc261516382b2387a8b0c06700c6366c8afc1571a85457606080b30f3d456e3068640a2b310b42d6515789be14328aac0a30885454e0ec911aa2a307541c68ed88f3f44d43cf514f86ea0d9a864c1992191008606080210dfd453606180c12291452e12685eea2930dd41b45147860a0d5c1a351458dde0bf28a1c5330a9943be8778630a27307ec2aa512387de432e19c84d0a153030405981d51099412e85480929e7f018403f8085185610dc65e45e180c2018c62c8199032a31ac0bc8c78868b0a6c1498cc30bc232b219cc0c1016601842c683450c760ce41f781d51e7e0fd41f88cb90962213488e8589223d3cfe31d91212271199e8a08cba86730ce42d187d4867318ec1a280c10166075442681210cce0ce4266885d1106448c41087b38de23e82333c5a301820d1405981d50c761634033806500c6018402b87b32246210470a8dfb18f2365c22480dd027a05047088f3f1c360a6c33390ca802b0054003904a868b0d142c691398b46167c88e87d4a257018465c484f80ce213c1fa83f71aed213e033806118860fc4620484d80c6018489c434580c618ec3198065068a0cbc16f86070b1a031406084cd0a1e2134452889f10ba22dc7cb87a50e060d2c0b184e509d6228a426d12b00c20fd466043458c761634426834507ea0fdc03380631b9a3a5c0ab84b11add0d162668344909b13344268841228a227a426c63b0b1a019c030914308e6451c8a2884f0b1221341ec8cbaa28b05048a251478b3e23228a2c63b00c6018462c5143909222f403180610282316209cc13d027219728a0c3f507ee3a5a1a2c8412286018c1a291411ba1450e0a0889ea23b1f7423987e4844f3d9433a82270eb90ce63118339223940461709010a08b0e7482248eb91d6224a8a0c0c50182143a89fc615227b16e477f458d818a0304287858ca27344bc89c8c3f00c6018489dc15518b144e6031912f00c231e2897d12f02b2056c696512f9a7e055c6cb50aba15605a2324c1571b9d163631d84cd0b1a031405980631d521254324863f226a44bc6e8913782b2386289ac0c101660d5c0ea5133818202cc0ea8357018a44c68058494a25f0184660512d82ae05646a3459d80c60184632859d19093af61a281d48b3b0554624458d818a030c060858d0abe44b42ce84170ba61f9428787ed0b723af2896c63b018a0304032850f1caa163406080c50a1e18ec0338ea910963a8c2b38eac8b1b18ec06280c101661f8c2c4858d092a143c754512b80ce3a8a894cf21224f0dbc892c7170f5923161ad88c4a24722943ea81bb11051d360ac815b1a691bf63a686fca243019c03180611b9a32ec0ac8e14a23f1f8c3ea83d90fb14476032806305de0cba7a4c61b0bf63ca2425c0c50166212a0a3cf49028d446e1498792801300241154f1b9e360dc288cc1a70299445e0ec9115853608aa7f2c4771fca1d02022c04501ca01ea889cef307cd11ae23583e6a22315042da510f852a0354348473b884217143a9873a84af0a4412b510d833204140a44fbd833204140aa8fbca21706ec831d0630c614426031814d004a0332883c78f0ec21532882c5f70601440e2168440a123424417f5101884e10fa186c527088504be179812f061943fe1ad80a305114096046808b204943f674e8cc307e63a9287dcc951c9a0fcc72750938ec61dea475d0930ed10a1e043808b050d211e42388eb21c621b21c7c38f00e523ae2758f4710d1211e871884721f223ac7a384eb11b134361368d0ca1f30d5c41850f7811a022427350f5852e1d72879c1411ba1212e2ef8494908f211c4254f919d9e190a425d0e31096184c8718357010e02240c78121026a3cc44164847908e3d1c043808906ae063c090813509d63e444145027a04e16c2878c5b70c8543be3c786ef1f4143b62a790eb8eae1bca874c0870112063a871c357010e022487148479e8e13ac4234f919f223e82873c78f0dde3e52872c08d010e123421f50e383a206323c3c61f0f0d3d1e04680891e8d0a1e16582868ae315c430450e186aa021c04582cb0511437e30990de9e1f3c3c3d350dba1b60c6286fc31921bb18bc86dc6710f31))) (q (q (ReplayFast.packedGroup 6 0x5647b28227028d1cee068803100fe019402b873b02b232bc0378d490ee319dc13690428e77019402b8d3b192234e2394c0571a7a359c6a581590ee23f847b2470d8e1a35a2229c0631a6a10e42948cd71a4a065c229824d1a55114e03180611866034401880651a52015c64882491a4d0e2e0078061040a0fbc1dd800700c60e2c25e8c330e7634d21c5c00f000e081422a8cb307de0eec032806308a618ec39d8d351ab606741c58ce5086e36141d2824d1ad20214083c29301b6015c657869100d61c9408383e3002208947c3438b87de0eec39d870d19bd0e0e1c583828e1b034401880651ab6015c6488d508cb31cd4210445380c211540318c47186645c42198439033a311460d80c50166125403080651872015c42585eb189630f42298725221d003e1e4800e8a03196423d416180c2019461c81d911f2018c619819d00ae1a5c38685010f26175406280c300c2157c2dc85d31895003e10283f51966018447c863b000e018c61984bd033a019461c845507de1e0c0b085d508ea16942af82490e5230dc1f181d9001e1e4a0b0c06111f218ec0318c33033a015c0b08c3501c211ec39e90c70eba311403f8437183505860da87d91196058435787990c611e0e659820500c20fd400380c10166144c28c9151186908166598007018202cc0338ccb0962360410285130a321e7a102c06700c2310c6bf863b00c634cc0ce844b01ba01946ac83ef00ae338434886970d8a1b2c3a3820508f617542d2855f049208ac0ec8d4e840b152c2ad8d4f006a0764102878304520be46a18311068e0dec6b94dbf83b208a26bfc06500ce3564149824d1ac93386033807f010a338421b8d7e9af316e42b54d458b72430a665c007199612c403385291a8601840338c4300c634cc0ac80d9033a144c21c8ce100624082665c3ef000e13bc06280b3092a10cc25884ab09c6332a69fc4f11199332e03380631a6601846218d631a8605643ed87dd09ea1fb2659ccb307de001c0338063096235bc69684bd199634fc666c5292265332e0318d2d00c230fc0ac87d89967019c03084b1187e35bc1fa8d70995f036c149875d1eb619d4002806e9957159c88b4ca983f60c0c652d0eb0aa9328606d806700ca38b4685803504da427a648c29303b209b404a809107ae1a14365822a99130d846624c6d80ca01841498291192130be0618061004609941318c2f1846099c6134c318c263df47894c2f84d209b464443059192221415b87fc83c709ac6504007a246078c0308d45000e147c2938cc100c20c141268cb4860b3b6431d806100ca327c0618057004612c4666863f060a0d1c1ad8187062230c4131803d0f3632aa003cd4503c601846bc800719aa0fc42588ccc800f078c8918d451af2148c2908c2f07e201846df8f43089231b400180070962018c030805718ba31f431f863b032a03846528297228e1a44188833098db18fc31d8c6d194b030c030802309620d6c1318ca498db31b41268ca898db112407181df052e020c0318061096218fc62e817d228e31b41888230995301842588cae985f448c29081e31a8a030c032806100ae008c64e8cbf0c7612c4665863f06b6451c0c38263062230bc654803d049a1e6c6594d799a8a01840338cbb0c7635e44658f39119935e60308d4500ce018c62f8cbb0c76377406180c1028235e44298e211d030d9c6624e2180c2019c19d8cba9af301846a280671976448c669852318fe18ec6ee86110c561e3c3c686ef1d9e3c348b2806100ce018c62f81e30c8a04d47d1883c9a8b448c0f1806700c635141fb83f3099635e475d8de10a4638940ac8ddd8fd61f64308862b0f1a3b3c32287ec9af3019c031851f0a52149c7518de31c4e05643f587d90c2218ac3c7878d0dde3c348b2863f060a0bfc3e24d45a246078c6bc851f00ce351425891411d3135160f191231af214846a284cb0fb21fac308863f060a1f1479887ca9b0f385c1fa8e149af7387c1fa8e209af335e46bd83f5096235f675c85291c4535ee0338d7a9af3019c6bc8d7b89623ada6bcc0d91a8a019403184cb09621f643d787eb1bba3a6c72f83d907aa184425c862b0f1a07841d482931aeb09347404d458962019c0318d4507ea3adc6ec852322c535166a28eb91bb6148c0ac8e209a8b147c2948ddd02b2388a673ce990a3e3a6a624c0c5016635f21d3c35b1009078e1d381e300ce01846218d6f00c634cc8b780c101661f740ac879f8f3e350a1d3c1e300ce018462183a71b020fdc06e884f00c2019c62180631a66360c2918d4302b235bc31d80651ab21fac3d7805707921f643ef86110c561e3c3c687611e1a434c26185510936127401a81d921423d921d3c06703c6360c28f916f03c611bc1f780c5016612542c588e1067223a4307862b0f2a1e343978f0d07f20eec25984971e5222f20f1c1e307e645bc1f783a70e760fd406080b300c634d46b887dd02b235140ea837b1ae90e9e0f183f307ea018c1d3851f1ae218ec2918d4501b21d340328d5b00c634d43ec87af0fd60f6425c84c107aa18ac3c681e107520a6c6bc43a780c6361c69b8d7b0a52351c89680d9087240a467341e380c231241f790cb00c2019461c8063186630fc2918c35032a147c623884f08920fc4070863b074e0f6425c84c103c623e41d4917180fe021460d84371889) (ReplayFast.packedGroup 6 0x3c003806318be01ac0a08155027e31fc295852319a6112c1d1863e896f098c65343a380ca019c0308c9b0186015c011818506b630b4131807f01ae3d646534313a1ea1a02035c06100ce1a5c668800f00c6317c3cd852319a6067425f84b70896132c3f587af00d601840338cd1000e018c62f80fd00ca326c65d8057008218ac126878d1962078414980e30d223d5c32f8313074619923cdc00f099601840338c7f0fd61844035800700820184033869719a203840318c5f032a003c28980fd20050fee030806700c6317c0ca80c30182015c0df86bf0d4a1dbc18883fa8d2f0184033800f0a521a5c63f47398072034c8254697800e0184033806318be05542378cbb0c76114c1fe400f800e0184033800f19750fee8a48cc482c3180c259406b8c5615a41fd400f80c2019c0318c5f07de030405984d10672003c668806b1d7a31fa035c1550a321f72007c06700c2134419c84ef00c6317c09080c5016612546b18c7f02aa1f7427887db0942138c21984b2800f0fbc0b0873b018a058405983ef0e721254035800f000e019c032806300c2015c61f8cbb192a316465c8455033a12f41ce884b0bd643f4656856707c61cac34b8c2b030e402a39cc06b001e019c0308739197632e41f88cbe8e73058439444b580ce018463e8c8307e231fa0b0c06b001e001c033806102c212d439c8c7f0f3e310a39cc0610e7231043cf8c7c8e7301843cd85290e72093463b473980c2018c3cd8529189e12f461a85270c7e09240c387388f370fc403087e50f3e320a34bc07f0526035434b44b582c201ac007806700c232ec65c8c7907e214a465f4161896a01ac007800700ce01840b08c3f197632e41f8839d197e078c3cd8c2b109f061c18a479b8d16034c01e809283c701840338cbb00c6316425e8455018a030c39583e30abe159c0f18cc282c312d4035800f000e030c033806100ae008c0b08cc9188618ec4278c2d007a23e41ad824d228e32c413183110f36329a47cc84f062a110a427c06100ce06d427780c30182061c18a852f0ca63a0218ac5270c7d0586003800f00d612d40b0863f0a4e18e425e83148c73018c0308c5d07e2318a18ac00f00d6001c25a81610c7e194c31c8455032e233418a88ca8fcb01844278c46862b22143da80570fb206e418a836483c7177c2e941618186018c03080570046058462e8c330c7609241ad8187228e31441268263183a0c440218c570f3631520b0c249097a13bc0da863d0a5e115428981e3049a10d43f28187032e018402b8c3711f230f462280df010a058437247e5818601840118265030e30dc61e826304ce30ea0f1c739049a030c0308023191630a41ad87fd04c6078a39ccc2f06b61ff225ac06b001e001c033806500c6018464d8c9518a630e464c84bd07e23274293863f06b609240c3824d0ffa30bc649406b87de019c032806300d612d41fb87391c9e35646da8e630e7614a42938dff02b218fc032806706b609240c3824d0f8238b4685826d1c911ce625a803700d6001c3f28c1b0a2614a42938c49032e1ce403180671b9a312e06c87b88e73149c06180c100ce018c39c8d330c7e312c1ba8d72989709346b286a906220d846b947398c76030c011863f06b6061c126817d228e098c18887389893030c03380570046350c70a863b0c7e0d6c0c3824d228e3404705826306221e6c7024c1b8fca0fbc60d873b00d60fbc03391331c29306e3f283ef096a01ac03381b50e7644844258e9f1d4923260be84e48fcb12d41fb806b000e13bc1f780671d42360431d824d1d0a134403180671bc2030c060879f1c4a14bc354865306220da475747b982b21e4e7c4806e896b01ac007800700ce3a5c6bb84b50e521e4c70f879f83063f7a3c9c0671d2e18ec75a80631bb213bc0da81590fd614bc327824d0fda1f9473e87838bae0d92394c63b1f5112d6033800f00d63a5c1f7873b001e01ac03380631bb214a470f815908de3a5c1fc863b08a71cbc3f581078f2a18c2035c00f00ce018c1f983f5096a1ca4035916908a6372a035c4b500da0fd41f9800708aa003c032806300d6376c72e819d097a18ec3da8249049a041a035c729096a0fcc00780630a5201ac69881591a8101ae39485270a52123425a806b07e6003c0038783097a056431f835b119209343fe83571c120adc442478388aa018c6cc806300ca36cc02b863f030e09340be8cf31b86363403f82931ee11ca625a83f507e6003c1f787290e7718ec268472987de019c03191691b9644cc8b544b5800e0fbc00783f307ea12d4386c4bd0fb112ee1268e7e896b115406280b300ca018c6e58ddb1b6618ec3d787eb0e1a12543f286310a521e543c68d990cda03640cb911f0abe1f6425d84b503c2446c2ee470d80c601946d9848d0bbe377c2b38c490fc5041e71f8e7f03b2041a229c159071714a47094107820e0f4c88d42058526159c3dc8792801f12c4007414780c601840cb819d189d003e00382051966003c1c58453097a0eec31d814707fe1cbc3ca82278c62232a0a3ccb30c76001c102800f0716114c25e819d08aa01941268147044e10e421b8d5b1ad2361404283a5020d089e032805719ca336c66e84330a52338c66c808502b232ba0a3c45508a6067412684bd00ca015c03f80d10e1a10cc29482490e76354c69e8d4b0e52)) (q (ReplayFast.packedGroup 6 0x30ac03f80d520161784363438b80c20064007800700c6316407e83ef18f206540a284bd0716432a296c0c5030a14b20a1c00700c2018c00c8c5900ca325400783ef018a02cc02b8439185610cc65e844f074a0e2c24a814318f21964351858d033231ac0bc900a8b1b00640308057000e019464a806318b210e4615800f086632f422783a5028631e407e80c50182051429cc4bd219e33020a1c03900fe03f40ca84bf01a61a1434086a50cbe1d74111814287170184031801918b2003c3ec84bd0a3e330200cc01901b6034400783f507e60e2c73b8e73087234421c5c01901b2034400783f307de031405985390bd612542c68439071516362948cfe8a73006406c80d1001e0fd40338d1b1b0e14e42f486b48a73019c00783f50032034468d80d91b0e030c059838701460b7200cc00700660064037406d874a108200cc019000e003c1fa80631b9e03f433b8f450b19006603685390cea1ccc00783ef018a02cc03280630cfa36bc2948495109617542f58dd30032370233ec6771e8a001c07e858d8066049a29cc58d000e018c3d786751eaa19dc00783f50066019402b8e171b9e394c3b7819501fa05141e883d50a72196a2c6c00700c60fbc33b8683001e0fd4019879b08721e7433e84ef0b1a13423cecd97097e33ba3cdc67b0d82018c289851f0cfa365c6e88197037d19f600387af0cea3d5400780fd0cfa3864362c19d097a051233ec00701fa19d47aa86770066003c03280570eda1dbc0ca83d1097a0f5432d8e550a73088c3ae406d8cea3d5400783f507e6001c0318e991b9603f4036852919ce384c25e876c80db003c1f980651c9a0fd474c86750e660fbc06280b300ce018424a884b0baa17ac87e8e730033115c2b382950b89003e00383ef018a02cc033806500c6003c019801900da393c6e681570a7245047508529092a17ac73a80db1fda19dc341900b0126061468c453980da003c003806300ce37340ab80fd006614e475080dd0d3514e603384391a32034480b438989aa05a2036c007001e0064126803300ce018c1c4815700da371429c8dd4840309b40ec82930f3a3e041b686850d8a1b2c100822905f20c441a3453980c6019c0328db5049236a40ec829306f61f1418882290d921a0c7c0874b19e90e26007800700320934033863b0066018c3cd80dd00de19d47aa867d0a72371407e83891cf6355c3e2852306223a1c0ce81428cfb019c019806500c636d407e806700ca037403786751eaa3964031806700ca36d41bd87c51aae0c442918143033a399229cc0dd0fd61ebc0da803300ce018c1498fed0cea19f439086eb04921ee418886130c561e543cc87590e2e1f143e881d90456375407e90cd0a7215ac1b890748fa3019c71e47c5818603041bd83608f731f247b7833b066e1f4485c87c48f37003c00c83ef00ce1e6c666863b0fd60eec12680651cc63a141fc829301b61cbc3ca82490c5639043098f6e8f370fbc31d84d100321e6c3dac52b0c7e0e143a584428f3f0adc1b9479b87de33323a5cfeb1aad1ad60c2863e8033019c00c8e150d6a093470546b5800e0064007806700c6366c07e812122c201947f98dfe8033001c007803300ce0194031815b00321ad43a580ab032a37346da8dc51fda19d433b863b0e423d140938011020208a486f87ea8e97003c003815b0066019c03280630e96398c6f08e8501fa3fc23a5c00f000e056c06c80330d3a1e4a35ac00f01b2001c019806700c61d2c34e824d0d6a373234ec5130d391d2e00c800f000e018c0338de101fa056c06c8fc28d6b06543dc44b78c221d2c26143fb832a312a00cc0c30182019c0318019032a37346ea914f003206540318067032e378c28f81bc87070314059913080330e0c00c81bc858312fc141cfb31fd906f606280b307de44c200cc3ef018a02cc1c18495001e001c0ad806700ca00642f581bd1c9e39241248ca0837b17ac2ea815b01b200cc06180c100ce018c02b806f0cea19dc33e8f550d061bac25f8cf51a261dbc14982c106223f3c68f4019818a02cc1f78383092a003c003815b01b200cc00c8023087210d403786750cf619f436086eb037a0fec14183590b2e087a1fdc5eb0baa0364019806700ca015c2ef83fb096e3984733829520a512de06c80c300460a4c15f826502fe098c25b43fb80ce3a0c04283fa896f0db40ad80d900ce0a4c15f84b71ef237aa25bc2930186030403382671ede3ffc73743fb80ce01940318e491b8a39f471980fd213643321c1c00f000e056c06c803307060e8e7e386be8707144c007800702b603640df400f80ce018400380c3016632ec00783a318fe12dc35a8cd107f6034c06f8c2d19620c541c18281091a0b721fdc51300c2019c0318c5f02aa0fec18a46b58a260184033806318be065407e8155028a1a9435f80e1037d12de030806700c6317c0038cbb001e0e8c63f819501fa05540a286a50d7e1a8c25b8cd101c206fc34ec519224512de341806100ce018c62f8c7f01fa019464d81210186015c01188c50d2e30b421c84351992333c020839f096e020c0ef865a8d2f00e425fc0d301250e8e8ae806100ce018c62f80fd03a214a42918cd119a61ed41d1824d19610e8e030806700c6317c0ce844b00ca326c06180c10526038c7c38311191101ae34e86b4801f0184033869719a2) (ReplayFast.packedGroup 6 0x50e031863907e60fd46ed413d801e019c09e814307e60fd41138223060a35ec29182471af90c1600c800f02860fcc1fa813d044e019472e800702ae015c18984ba8447003c0a1800702ae0fbc111422787de3334003814302ae003c1f78223000e050c0ab87af001e0fcc09e801900ca015c289851f044e03641238e5f06260d12123c0070286055c386800e844f019402b8e231bfa067422a84bd049a32bc7044143800e003c00c813d0286048407e81550e5212cc25082270f6a12d2113c0610a52147c642824d097a31dc45c802118d213646408435184243141f14223875213420a1c019028618ec3f54143827a003c003812107de019c03287d9223e12f426084b30c5617fc301878d0b023b3c2db8304827b006400383bb028618ec09e81550fd61a5409e80d9000e00cc00c863b02aa1fac3d783bb01fa003c1f780570fb2447c1e884c10c561e3c3b0806f0b0e19d43ef86570a6e153209ec0190c76001c0078143044e04f41dd822308a60ffa111c007001e00640a18227027a019401982470872093411187d90a3e12f47018e0f1a0a036c1c54223800e003c00c8143044e04f431d8222844f006431d814307de003c0038ccd0492089c01981570972088e111875b1bdd12e60ab87af006603f403285230fb20f4425e8e691c86433433a8fed049a3a22113c3ef0032333431d81430776003c03083ff0e5e1e548ae852319aa12f4113422381fa088c3ee413d80ca018402b815718ea320c21c824d184231dc01c90c502790f8e030806518ea0a4c03f83150a3e16740ce8455097a3e1c188914d18f50ea63868338860b19043f641c38f4219020a1c0070286055434e80e1032a070c0f0c0392041070e003814302aa006431d87eb0d3a1f743d780e1032a003c22483f501fa1f641ec83d1097a130425c862b0f1a1e6438b824903c200fc0e18305219a1aec324430580ca01841f141c3832a0554061806500c2008c8a98c25193e070c290863f18da08c613f826283c301940308c87049a078464582930751050e1f780190e76050c00783f50032001c182852b049218ec224806500c218fc12683850e960d6c1ac8179184a308c6148347185e307c01f81d901c60a4c18887b104610c161fa8061060a00fc29c430580c20fd4610843719020e941f7863b089211bc07e8f0306090cc63648228860b0214030806518ea093463b829301c6144c18285d508f6196439f430580c2019463a80570b4a157c12485e918e5050e0a183048293052431f4305811e11bc21f4143800e003c00c80d700720fd4032806102860c1489a8c75049a092463b8c7305260cc41368f810baa3d82182c0d707ea18fc0a4824d0492018463b806518ea023c02b8c73051a0c12198c3f500c2019463a80d700ae447409ec13d0a7105261c68d568287001c00780190996035c01c83f501fa019403080570286092429585230c7e052412684bd196a327c647835b060b09b409e87c08287001c007801907ea023c23783050a5e16340a1413d83b20a4c7c08c910d0a04f4198430580c218f432985210c9e09346428249051a31dc25e83048293018429585230c7e0e140bc8f2b01260d1c34283110d4a44340a4819d18e10f8e1268c928387065407e80c301820194030805707c63d5c0e1831106da0da464b464986de070a2f4c1d90d9d178626985088b1b137c0104539849231ca296c19501be3d6a28ec07f0106030c03080230a3a309c1ad82628a3b0204042806102fe10d463743e38d7e1aec352875d07aa05121c5cfed0cee1a0c0198092868b065407e83450d4a078a1a2c6c51ae90c4e0ca80d901fa3fb414986750cf23d54390876d07b20f5482a424787e60fd401980fd00ce019402b8d7b1c020c4c681807f01a209246fc81d9048e3d941e890a086270c4c1248df886270194700803300ae076421b824d1c52383404283a521423fb2123c1d900fe03447b286751eaa1c84866814507a602ac11542238a3a1a8436241438242062200cc007024200644268061001e0fbc031814318b20fd466686488287001c00c81570286018400381210032213400783ef22560fc46668cbe8287088c0308019000e055c090884d001e0fbc6668cbf0892050c854852b0a4633040ce8f3f0c7e01940308c950186015c011818506b630ac13180d701260c4c651414382860064003812103a221320a1c0610032001c0ab8121109a44d40a1863e8447018400c800702ae048442680c1016600e461581850c7e14ac0ea8143870232da00cc0610032018c62c800f0e1a050c00c80611982148c8914143803201840a18cbf001e1124003806318b203f406180c100ae31e43d7819501c21a741a286a50ede051465b831107a2088c05786c11f9e070a111c7af00c2018c62c80fd00ca325402b8293044632b432f803f048e32321a2c06100c631640ca81e38d7e06fa0a1c0610032019464a800f028632e41ce838b0d561a9c39583e318f21ebc1a2851f03c633021a2c06100c631640ca800f00ca32541f780c50166019c02b849510960d142f590fd195a115c06f80ae87c7003c0308cb9073a018c62c8065192a0fbc06280c100ce14a442590fd08ae159c29c83e28717003c0308067028600641f7838b0a52212c87e8457018a02cc24a85eb195a019464a8345000e32e402080570a5a)))) (q (q (q (ReplayFast.packedGroup 6 0x210260fc2370b011b9622c86e496c318445b04c1d88b6119c2f74c1b87621eb247cc60d0c2a302a441c007114921c61708f9a9097116c24a48218c421602408c4eb12fd1a861aa86a0900b1d3431747fd9e5a18c23f2c0c906d11f7e27b8bb88fb70f2c83547d18c1a415a3e2c35510611f0600388b68f7b001c45947bb800e220a3dcc1a906cd1ed60b1905a8f633ebc32247af891603323d0c64b0c7d1e767da862e8f370eec23791548f271864321478b8242058c0c7475b891a193c3ad47899e2a40523c1cf251e2240523bacf8f1f411dce78b86428edf03d424a476d9f3618c23b5c6150b7219023adc2cf0bdd1d366af878e8e9713ec5e2473b89f63ce2399c4f51e711ca647183728d1b038c346470d8c9e14ba367c0c703a91b1e82d8f151f291a86165828c8d3b067c06646958b72070a33ec00710411926166828c8c733e347d786428bd316e41b2458d8c1a184c520453981ba3f92290c6191e75147606f8f8083c3034c0f044e18c2a35e212bc0d504ad1306226878a897f03743c444bb80763e0225cc0d7012512d624c907a88a7035c816441f81c21dd21ffc44f0ee508062238200828f06ac0a343e3834205321d4c11522310e9e02d876e854b03443b542a3854a3bea0f6c2a303d90e2e026821e870b0e0c43840098ace00221c1c0810106416a1bec46d054e03321bac46920990d860fd8272868b185c32043138bba42c4318430581b6002200ac607065d002600a80088583186c3088617182d0a0e20c8044848f128427242318a8a00ba0e1c60d0385088e1d59012840b19442f74201873e108a0dec57908d5052608e84e10dfd051e23291568287151c21585ac827b0d6c84440ab8b72190c3d386fb0eca0c5c2fb856c80470f0483884768043012c77340198c1e14cc883862c801f159c88a400780c6018409e8019001e02ac010800700460524627402387de0314059913107ea018c0a48d9c800f00840558063027a0064007800707de0194011803307ea056c0a183831b6e33dc12684bf0506371a0a1c3ef018a02cc898815b01b20fd403180c50182019402b81431b6e10dc1268de51b8e021422783a505263fb433a87190eba108c0cb84d30a1a379a011c007004606d401081210321008e030813d00c601946298019001e02ac01081bd18c618ec1268c5705261a744748449014618fc402802311ca0adc445837d18b5008e3db80e1036a015c2ea850111da051c79c4021815604f400c800f000e0fbc06280c100ca018c030913504020eec1f980410c72314c627824d1096315c63380df0526115c010817f086a313463080ff0326107c26c84d30a1a3192010c06100c60194629824d18ae0a4c62780df0046015c60e84411ee2088c62681470042137c6324201803202ac89a806300c204f400780070402313c62e820518c610e42198c1d18c200e422783a5097e1a04113c71908410816030813d00c601946298019001e001c22480e10492314401f81d9049a315c149820504623072102c69d04da0e9a100d13500c6048401983f5040209246d58d9d0e9a03647b286750cee1a0c123872100c601946db81d9052608ac1e98f8119ee05fc6c7808101fe4332100c03300c60fbc06280b300ca125466685d5040210e41028d9319d2093412480d11b2a364413682931ec23e02102c3ef08720934124884b040a056c06c803300ca018c03786750cee1c8434184bf19da32ac67c420582b600cc032806319d636841608da28403018c66680c300ca36646d9815b049a212c6e18ddf05263fb42b386750e423dac88b8dbd1df6369a055c13d0032003c0038205044e0c541f980330a3e14a406180c100ca018c18280ab014a08040ad81971bae36e4124837506c236b41888f6e8403029403180651b32364c21c863b049a09246748d9504023642182c3f30066147c294806300ca015c1828d991b26367c21c824d08aa33a46ca807f01a20a4c347868304923e046c8430582b6036401985130f25089e102851f0a52018c030813d001e001c6328147062a0c1428e822718390c1622a806300c210e40bf8c5d086a31341ce8c6101fe13642118f5102d1089e0318061027a081400780190a52147c632814708aa313c003803901a6088e030806300ca314c02b824d18ae0a4c34786831f020924628420580c604f4030822318c60064007863b049a315c0328c53049231440ec82050c7e0d6c09e8223001e050c031806118c6006431d8007049a315c0328c53049231440ec82050c7e008c01f80e30526112402b8231183a09b440887c1044e1ff2118c02300c6018402b817f189a10dc0c280ff18c2313c1d281930cb9008e061806300c2008c041807f18aa08c460e420581c61124030806300ca314c295864f0a4231940a382050abe446c3de87bb0f061efa102c06100c6019462980c50186174c1028c66844f0a4c1ec83d10c22446c115862b0d921e343cb865b1e1a19bc081815f032e1312111c00f027a018c00c8007024200cc1fa863b044636743a680d9027a003c03183f500321fac1138247849a371a113c7af027a018c00783f500ca36dc00380330032015c1498fed0cea09243908dab03b23dbc115861307a6159431586570f1e040c0808784844718ec03182490a5636ac1268dc701b6018c0328db70c7e0e143a5820119ed) (ReplayFast.packedGroup 6 0x1684484850f121a21ac6e887eb0282214c31289010ba616e4756486b921a13dc4654849908a13dc42c482b89de3ce202bc05711791f762ed90b10c59015e02b888b11c10bbe30285fd065d015e02b8849110623a430880070c5a22943c7859b0ec2237c44981f505de1f74415436785c61992177c0c301820194031833705de0ca477c83668fbb220c474862d0f1e1d84299854d07761e3443587b78dde0b8c633866480af015c0a087dc83bb32542b38cba80af220c4748057111623840ee87b691db00d4866904091cb104c259488b800e16444524805889214e23dbc88311d21844315878d1e1a1e543ac8007114a019c0318dcd098e093420b85a10bea37146f088e50bae15aa0eec8ed0ace0d9202bc06300ca36bc0318065110623a43ee84d107de0184629861100ae056c6c98d5706f636c202bc06500c6019c6da806118a634a42588db3073a00dc02b81351055015e3ee806300c20194629888311d21edc06080b300ae37e4424833b111607546c988051e5e06e40ee82e7214201ca6fcc2e121ba0c6a441c4cd110537be174831682c305842ae451d807214726efc1551bbd37ae05184409bcf194c7a044bb81aa12ea6f2c10d07c504e602d81388cc302043304ddf832a35e26eec3f7006e01c2394c08121910b463948fa0858b0b4416280cc9bb7011c03d4dd98b5e07b42c04dd7810e02342204dd589d62e82695c089010e02c405d8d2a9b8f02ec28790f69b870b8c3784dbd8ca23b626dcc6050bfa0cb26d6c23303e536ae35986769a0718346814da986ae07440c84da783620d9a6d1c4a1094a1bfa6d0d073034606a40c646cf816e1b3a6c2c19f0dfd34fe17b86fe98b3316469f8be49a0b022437f80c1005d0b061608d0498f30d640c8818d025636123b9c7731f2930fe8978c79227630fa0bec4a109d205f42594d9987b22f726c7c26706dd0f161e284a3096536362e485ae9b0f099c80a4d85811200ba6c0c63d032134367358d0d1c5d35ee0468d7a9a17094c1a642a182de342a14ec29d054216ba6bfce711a2a09b471a4d7d807a12e26bdc3ad005d35e607e814483cb12cc2ff8607094a3b240f28d77865e40f419546f18de20bf2674c0b519d1340e1608d02993f327c2744d7582d6062c0d0811e9ae7361c63c4d69984a3cf48424d6782da13926b2c60d21b63c926b1c6251a9e18226afc03300e1356e1978d59823218226a9c5b30b9a098a6a8c12b005d0bce17882f3005d353e17a8d4e9a2701940618d129a9f0bdc01746a99caa330473c8dd10d52386269fc4f7177d236e4768d3f11b5352e24c84fb1e51352627781c29a87028c21f4d418c0e0caa69ec92b09f624a2667cccf12fa13ec4b94d3b930e34e6278897a9a6b05b42744d3186923ebc32341138c4634c2088c11102261822699c0b901920752698c2f706551e263c48f949a5707540c44d2790d613dc4314d25a1ce3c92689c06301820d9c1944d0b89521392682c60f17ad329665282fc9a0718545ea4369816e02d41b44d01945607ec54f4cf987560fa2673c61719cd33de27d8cf6820f1db42fb810699ef12647834cf59f5a11ea679c7a70c8931ce15b8c7299db44943214ceb8e6a1cfa674c0b90a21308e2778c228a87123c24080cc8463150c11842178946085a673cecf09f61912672c7470d85041e083854e8fa33e5c3e887a686e70adc762851b06e5154e3b18f0b06060bf409085f70aa612ca671cec9042f0f0c25942098412085c01746ad85c218643564ce19f5a11da66fc7190d01041e3ab81069877184c61d4cdd86e23e9c76647499f221dda27fc0af0e9213fa66dc0a1032133260fd8cc88ecf058c0c547318e621d9a2a9c3bb0aa5336627a84f71779335e239878099ab13d47d24cd19e423c5c6124ccf89ea13dc4b846e38dc61da2666c4eb13591e063c085dc99970adc76288e3998a0dba3d7cf1f11c60bfa23fc47f0f5d332617088ea84af077c12b4cc58cda1c5265ec1bb122932d608c814e996713dc3b54cb18c2a2e22657c2b70bb532b60cb8c4299571e543ac856c994f06ec1b940ab8c3202aa651c2e10c260c5a650c45f084a10ea64fc4650a1d325e043808d016202fc86c47d5800e1f52649c4eb1309324630686130c1e2bba647c14d0651323629f820b0ab9322e6448a8b09e229fa644c4f709ea29ca643c1a30315320e05880bb03aa435a640c18b031e039c0ea4c7d856e0dba63dc3b9005d31de78b82fe98eb18347974c67892e17e46334c73a24e190a1a2c4fb068931c627d915a98df42cc7924c6d8b721762635c4eb142d31a627b81c298cf3c9c2594c65a28a1e92631c4730c2a16e427b8efe98c307ec3068c608ffb1ff41814c619e4a3b5c3c785f72289317e78e86448fbf13d43ef4c5d8c4a15143044bff97da13ac5ff4c5989f613d45e44c57951613ac54a4c5581420f2c2214c5195ca13ac56d4c4f93c613ac4f04c4d937e13ac4de4c4b89f62f0a624cf0b0ec60c046228552988f1d942b54c45877604842594c4381be454a620c051096530f6335862c85b70ab416d4c3b85c245ca61cc3d90c5e1e543ac856a986f14cc3078ed6986b0b8430e8664986743ac1814c2f8c4a0cba616c1fb10e321c47654c2b85b20812614c48d0a5d0b6e0da837285930b6c1644c2783f6309617082fc984706d43864c21800e)) (q (ReplayFast.packedGroup 6 0x3c3e17481411ac91b6623286d89e07028c3504ef9885a16ca671cce3005d3b9e05083cb08813b8662c86409d13037c7444ebd808e40ca75dc0e120613ae60278d7a9d6f174c23385b29d6b109c823409981323c12757c74108ed3a7e01b83f7071d3a6e2bc90bc9d2b0fd41c74227844e19d2744c2950d213a1e22483f11fa53a1629d855c880b0eac2024e838a3e051a740c4df0a2100360068fd69ccb065c7324e7f806e14e273ec40f1ddd39ee00f807a9ce3179424a4e6f88123bba1f0c4bd07c139ae06e885282a706b40a94e6981e61a4a733c447073e1082346c5d70d19356608b8d589ccb112c7704e61836216a480442bf8bae0afa205c3b30815397e1d7909c871f0374039400d800600341c74577a0fa349a2b8c5770ae1101620281bc81330d6c04c81909cb33b2c5754e49a2da32e2721c0df0dcd004e00983dc904315044104e4181e2376a71fca671f422c32658c617196138f638b836e9c673b2c7888ec29a6f021c0448d369c5f0d6409a90e89c5b306c7904dc7817e371a714c08d01164442712c08701160a22711ce1102b23722710c1571ad530d624c8c349c3f0234043843c9c3b023404585b29c1f0d5482c416187920582706c3c30852110229fc08b011a4072107c53f041e41fa705c21520fd33b66768370867b0cf41b84e09884e10ea702c8930ada07d411082509c0717dc17e4e019fc220926ffc293045537f622484769bf3112c29c4ddd81ba377269dc93503f6265a667cccf1a7626426e2c5410b5d36ce37783bb18cd0cae195832f035a356c0a64db183f6041a6cfc0db1ec936360188852838314640e04d838a82363242cc44d10b11b263648683097535a6246843a8b9317248234d41912a269222bc5ff1a81002622b80089abb03440394d5788ba0faa0a2c1050289351e2e882610b5d34de1ab818c8747434413141c587460712694c55b11bd33ee8688f04880310041114cbb806201c216fc2df069532160d7815098ef020c0408cfa8ab3156446f47a186b61e82623c92d125213dc49b490d81da06840ea4909990206840c5490581da0752480c151029e02d400e807a87db118c1d983ec8637016c02e831a91db011412848e98d4a197c24d8d7891c3111c23c48df80aa087a46dc13511e5233686a864491971764849854c917b094c80a48b98eb21ea2218c43109c52296129834891373b3c6a248959a8a3ddc449488b988e1e9a43fc0551af521e630c8d68860b0a4c182486b8c323c3c7904863833e022407a8f5c90b3038c7e8485380b23f2a424cac309d62b1241ec03301fe036441bc1691b5601c2412c44f074a0f723dfc0ff032605a20f8c26303e216b21c0c38106f218fa1d3c69720920e9a262c53b0b5d0cf669487108277184479840c380ae04ec19e8ecd0f1a3b3c0618f971079030e09d833d01861efc26280570fa23b343cc871710b21fb419d8f1f11351316262813b00ae1f4419e44c582760cf43f68007116e3b343c68f0d0c2205046ab84970942236c26247bf80ae3b343c68ecf000e0314060850f00c61efc7cb88b70fda05046e888db0942355a3dfc057000e184403280630fa2216445b832f10fe181c65d437b91c21e3219ec13b104a0cf409088cd0c1a3cc4431433d800e227c02b84eb11720ce625088e4827704ec465831d86721efc02b413b80ae04ec46f88368277015c00388a502760c7402b888b12190c7643c813b018a030428780c300ae018c19e886b10a6212418e837b067637421bdc06102ae0cec660431d8b3a243430b806700ca018c6c18d5d063a0dec45e83328b3b018c2ce88951a8e056469b489582ae056c6cf484980ae0304059806303aa22542ce81bb1a8e055c6cf433d80ae0ce4424833d067e42a219ec33d109a44d4418487980ae21e43df886a90f3048402b8339121a20dc43c8fa10dda23867678f96917b019c032860510f23e843768ecf0c8216dc2b385811201222e41b888585c218d60a0860b8c2e3c3c7cb431d80c60c748798852863b20dc486806500c60cbc16f8c771f2d04ee02b87eb117a0ce2061c0c3027618d406280c10a1e0ce4305805701661fac0ea81bb1c320d1c18e8e1c8c6b04ec02b863511961efe003888a8c6b04ec02b886b018604ec305862300ae13dc42c80c10166018c0ea88bd0376050431a8d968c17015c44a88e1067104ee061860b110a030c305813b0f7e015a470c8850f7f13dc44d460b80ae04ec28b860b20c91e7607e849d09890f6e6e89137198104ee79c88cd018602cc06081d500ae182c062806700ca018c03088e10c4a241444d850f107a1efc3f681bb000e367c7018e27190a1e7409d83db02ae036c47687fc91c3030c05980c103aa18a402b80c5068e226c28787ed03763862441ce950ace3a32061c8e9018617fc44188cd1d9a001c3c78909116d220e44188e09a531c0c693c2e30695220e47480570186182c2ff8d29119a001c4418d2719770b8c65d8f2e9a53015c27b80c311d217fc0038ecd1a52220a6abcecd1a531e3c484c6ef121232ee09088e492133e8443f48e980ae209441e84f711c33ce406148df867213dc41e48db80ae236c27b84f5117122f63f684f70fb1030e02b80070186229619c888b899a220e44f84f7116d030e061833b000e22cc2c886268187001c45988cb00ae031406180c100c6) (ReplayFast.packedGroup 6 0x133c19c87c1000e0304059806700c6003433581d51b360c146ca82431b22076433e8ecd1d9608b233ecfb50f7519ae2648342801b1eec19c87bd000e06e40db800d0526230c3358ecc82bf133c3dd83430aca0ce43de815f0d5e1e64332cecd1185133e1a187bb099e15960dd9096899f0ce4307862f0f2e19bc00380c10166019c031815d02be00cc2678d9b03aa3d9c29185130cf9133e19c860f0c5e1e5c337815d02be15940198121067218bc3c68343000e030405980630992424c0ea82f9082e104c6ce84b3071e125c33b86651e8a040409443398686133c2649093026a015c275833911a919f66f08df91bc5133e1a184cf0f810d0e3e0867d0686213400387bd115a19f43e08007066e21041a188b31d961e3476788b11a8a22da426c35910434224268467d8f7a001c456867d2136208409080071166183c317878d0f1e1bbc3b0885d1f2a0b8c0fa81610c1e001c45485330cca41b46334821800e1ef4456909b1166183c317878f0dde19f47d0885c8f7b1f0441085910f7a0d0c84d44cf8686133a108c2111e2d208600388210b2221343148fa8909b001c2db884d1e7213ec2a09159114521362c888b69043164444f47ed9b1e3b0a3f5c35b05091f6609081608fab0ab43e8c35b01460a32052c0a500e11f063ea84c900ae20843e087d10fd51f2e0b18f8d0f951f463ec87d10fd9208641090930fa920863ea80c10166208426481d4904304d442647d58faa0eec66e867d18421f043de88210242001c44f813b10b930863e087bd0f7606d46104cdd826a0d64259860706151f563dd87c10faa06d43de8c21800e337444f47d590421f54258806300c23922410c06300c230fc3ea47c19a26167c2cc8c210b4601843e08619000e22c445488210f261ea433685db055a163c70288ac9043019c03285b70b72208445647c18b461f02610c5a31841427629983d90a9a1d54270509b8996030a267c4cf018532ae2998caaa12f132402b4889a2b2180c83b47bba12e015c3dd80c3026a13ac19c8888a12f13243dd50938992030a841c5ad0b660a9c1d15059828221e234ec0890d39322e64590591501035606a8d1b01c6344206ac0d501ae39da683c2671a0d3fa63088fe8a0f73b2425944a78952129c0175079889a175c23e507597622ecc5368783162541c601f82029bd3077c14b82589b571efc6d5806e9b1336240c981991b2536266f48d88a0d7152412f85ae9c43388465b437d81160df27a5c0811e95417e05a80c90929416654a84fb14e9312e6258c00a0af13d42788b8ea0ab439c315468d889a1a32037c03301b2056c03744a381060a4434842098c0e128c25282091e2d414e60d8d449b5b097c2a48daca09310b48235043876e16027dec3c9042a3a127a4c16306791c0624c84f11e9107ce2a481f28a5b1c047c644f385d23b2c85790df0f1e1e640aa819701fa377c38187170d4a3b0c7c6836f0d7e020c1488fbd01be14b427981be9f4f3e9c1b850418ba2411a819c207042600ba818c5ab0c1140b60fa8f8482a7045c0a944c3893213ec2614fe98c26183456b4ef798b22fe2738c193205920f60c9883c87c311541f0438983360e2207bc0f71ce1351e3288ef68ab306847b345458a8a351a0f5c1eb0ab132ee0688cba85a70b4c7f44d5d80623572160c6290581356e20c8e4098ef01fc63b4cf785ee356a61cc6111871317606a90969733185c67b42c18c1a0b025c8c2f518b92e0e5c18b9909ee2e42111ceef044610fa816c0d3037d05160cc814499d7114428c820119d61dfa1bfc1a921490dde1bb837f0c7d00562ff80148ccf199c7504f898bfa18147c45029826604b41184fa79f4e3c9280bc2ad08de1772804c4e902fe10fa305c14105d2182a801c35b21293ffe17487869fe7185c1b791250c893fc6298854c9fdf04843b34fed9dde10ea7f5c5b90c2a1d227f2c5b90e9130a63278c288f6f183c00c83bb1e6a1e3c3db878c9fc307ec4754e239c4632da738c4611ce122e6299876b117213827efc5b30b5a0a9c2e94fd78ca6420a3a4c7490bb1232e2dc88ca8dab020c36a4fd381e60752180c2e3060130ce61988929fa337ec6d7815919293f3e0a08dc89f970ba43c24e058a661e943d387610eca38127e3c44908f13dbe0fd8f6e9c0707ec3b086ef1c06153a7e1c5310be243c42d74fad9df2180c84043b19e4a3ce43cc851707613eae6d181889b4f3fdc2d942ab85560d5c236850b207531ee09984b118f50aae1558da69f53001c3de8365116d3e960ca81be907b056c41e4ca585c632927cdc08f04d234321dbc3b707c93e4658681bb15ed3e3e2288faa9f130edc1f44f8789d62a2a7c0cc59181114162828d669efb00b413182a702853de62a48ef89ee300f406990aa9edf1d8437791050a9d172e2e685ca9ed70f2c2594f6586b6062a7b0c63102ba19bc3cb4f5d8c1a18445e048e391c6176a7acc08d08ca42fa7abcdcf1ae2055c65f4f5189e22f6a5ddcbbb09ee2f825fbcbe319b22fda7a1c3c709a125c64b884eb12e53d0647284d09e7f0d5c0c84f3d878e110a79dc5ff0c0e0cb2798c65306ae41e24f9c3a909a2188c1964173834e05ca4f8c9f309d627c2465c53311953cb607b8ee49e4f3fbc17e4f1d8b6e131278bc35920bd3c561298788872f3b0c7c68259072e05a2788c4ef10d5))) (q (q (ReplayFast.packedGroup 6 0x6d483484330e1914b62778c2884232e5c4b68b8d02820ba44518786820b04145d48acd176a14b437e8a6f162a08445cb889f0dda3e540fa8f031151227e7678f83113e3c82451c6f910d61c0c44fc4ef062e3e32108c21116291ec62778cf28dfb04145da8acd162a2d4429686fd172e0d0c2508363068e25b40dd8ba10a0a05447e78b8c8dfb041458a8acd05d22ed437e896c8a5b041458a8acd0a5a25b41748bb50dfa2e5c2688135094212cc4b68bb51b522e3421b81411e2241a237ecb8d0ce7050427d886a8a5b04141eecb51026a0d6458a8acd176a186416f84a109660d0c0da8191031610dc0b190691f1a13bc3d843439c5a14b418cc4ef062f058c123430592da04d425084b306b22b3428288a3171a05447ff81410df634bc62d871302b60dc216fcb15176a2e5c566821192da2e340efcb990dfa3ffa082c21105be0d5c1a1889f11860f740828a6d0ce61dd4630816302420c144fc410585d2184c56183651e721e3c3c685bf09de1c0c37b8ec31f1a0c6418b8163033604140ef8ac087bb29c46d8810707ba27f2461cacf146a318408383dd1375227e1ab8bab158e29a433987751e72058c09084ef0316091c0e8889e86872c3c5218b1718c2041c1ee89ca85bf08441a18ac30f1e1e3438186f705be230c30982e91f1a0d2418c831702c60a5c0cc810503be2aa479c84ef1583091c560466181be1982560cf391f1a13545328c61072d2aa63098a7116a63cbc6d890af024227f40da8f6491872b0c3c78703159e28d45608c610eea349c0da89bb024221260b18f6485bf2b0c3c686f71d9e2c4c42f8aa914862c5c57b83650c26041c6518f391a8a42bc61e85bd195908461088b0b05be21245d9896b1e1e2e2a424c613026a0d64315878f0f1a1c0c37b88490bd20d9479c8f8d1d8616dc277816304a6062c12381d11b8a230a424c96f1ffe2e3a16fc211161604d41ac86130c561e3c3818f8d02c6062c0da90af16a63ce4277824709aa2d1a108cb0b159608445658acf1e7213bc16f8ce310910b7e09a8da91bce31e439d4211959e3c943cc87170f1e1c0c55a813506b22b041b781b5056e062c4dd816305be0842585cb13162e353c6438b0a91db0b2c47686a09a9f3ce427d8b0899c717a41b285b719c5344e2db904899c741245644cc5856e38f2643c3650bd216dc8248b1098ff13542904ac38c5a3c943098ace95832b3c5668fa7156917462e785d101990fee01a83fa8e772b3c5668ac30e762b0226ec4dd208d1ede29987b698f728d44dd8aa918f607ec8734c7b959a3b34560432ba0563ffa166c6070655047e08f8f6b005d0b0e16182cd01990316062818e98f310d48344c5383ea0b6a610d01722a92e566128f1303ea048416d4b938f3207d4090871705b524260fd8ca491ab06ec78d8ffe8f7b1f6c3de42db918a0b6c3e848c3973a13ac5ca48a9915229ba18ec35b06390d0e5878ba9174e2d2c563834314d122de077807a91670ea448448b1986e29aa456c6030c0e410a454c1fb13f5228e7748045032106a60d48c86913f2e6c2758b92800f001c83d437d800e0df234ec0070d39129e00384a68413001c104487f800e40ca431c00720510dfe003837e8593001c164485d800e369a426c00718f521160038f589083001c8334231800e08c22e5c0070b951f8e0038f5e8f97001c75c47c9800e397a3e0c00710fd1ef60038ce28f77001c6b1453d800e14f2162c00705891e5e0038d7a83cb001c0f24721800e31e2179c00705e5150e00385428d5f001c6a7447f800e11fa33ec007218119be00390508cd7001c8304665800e413a2cec0071da115960038fe2819b001c066402f800e00ba284c0071d9113767778580899f001c05188c522aa37ac431818e88630dbc12982ad21fd0f760fa8f028687184c1718f2f0ce630f4857812102c60adc0da8f6513e90d062a08dd88673094c2d743378dc21d5c760854f04a614c42d7431d81460a2a182c0a3031d059e0b281670cb90b5614e80e905b90b1e3bc8cae8487001c2538431005d08b6304822b800e3fda0afc79f198a32ba0aec2531e3904a61ad89ca818b36140c840c3800e04c46a840c1800e028c3e882c705aa23140c7869d0906109c6a140b39ab20532003c00709960c72056c3f31cb9001e05680b3000e33748494007815a001c1a0909281670f1c056c00701530d5c28584d080cf0e741e04065802a12ca030c2e10f0d015e84485a48023194c1ab8f72800f1f0419c87bd000e1f8c307862f0f1e1c0c1a180c100220d6419b87c9099204d43e58c808023424c1a14007868613243dd80570376030405981d5000e0044032806700c2457c63f406580ae1eec0dd80c30022019400383590182320405981d50686031425e859d0a121374472406586721f043dd8337215e2112031c44907b9004609a80c2801b00c429c40078f76004419c80a90c1e18bc3cb866f00ca018c030800d18a6019c6da8007018202cc6c9815d03aa3d9c0198513100a36da054c06500c601840068c5300ce36d400380c1016602a41168d930f2e07547b3866f0a2636dc0ae8449006614e2054c7bb002315941a1400d8f760d0c2b2800d015202b40af84cf000e08b43c787970dde19bc0ae803300e619d433b87211e8a08bc115801103b23094094422d8f7a199419c400d82be) (ReplayFast.packedGroup 6 0x1234327842d0c7e3c0421f804f013a0a0413f85ef1f5a21740b885ca9057128441590768b1b183430989c70b19280661289aa937f286c4df8a01186a28324e3cdb1138d30ae2db8c2a892310b425083c720d242040d584909a93150419cc4a122b241dc2db8d4883a73c943c7870306ca3b0c2db83388397072c0e94e3d84a616dc6e24e2f8a821eea61ac533186938b648887b7123538866d88a1e985b28c46168af2947b29ec51e8f071265133e1ad84ce82cf02040b3411f842e047a426c12d1099042602d81089c0b04bc7fc4dff81c23992121d0f7048533360c98f70935f33344d74df98e064052281cf4709421eea217c503085e41a26fac49906cd37a6250908d02ea139229ec6030a7a12ca69ac01d0266031255dc1af048d2ac651e89c315622bcc55a8aba83a7074c2e54297852e080a007c1d90d92003a5eacdd704550cce7dc833289bb3f647ba8de8887b150426e4425887a1094066461f8c3e2b5430d8aec8c3f187430f8bd4894f129c21484e909c634d40bd9037087d36666cc8bb49be30f342ae4de7816201ea01ac0351d293786298906c8bc7178c21f4c9f8456327a6ecc5d10b5d36de2368fde9b6b3e346d38ec29b5712348a5452d8a5a3e9a6d3c2531b3b058c7d64c9b89123cf2179cf89193504be1ac82f3049204ba679c5cb19e5331e47f83e7005a331a6cdd069199d36562d08d878b3e1342025c04b00f51f962a487e49a830a7416e4c9f993e00ba66ec541208242ec2d9446b88d612ca425c84b08810bce1ac82f28fcb08ac6a0808b0af90fee1fd8cb68197032c3f247558a6615ac3aa854e97ef181c5fb45478a8e327e7be8c9e85e70bcc66e4d53816e02e42e94d418456169c05e8d86998f151c6a94b8599223b52187c30f170926766638eb107ea3aca153c5b3054e16b24cbc9a1133a35044cb446b8c06387428443e787ce11ac47f80cb03e1354e6a985ac9b27031c05a82dc8af709442bd85d28ec71d8c2fb854e9b23151c64f45b584c62e0a231c4630b69363e0ce8df49b0f151c2be8ef30ba5327e21585b298b307b411a8b8297e7060422044e5993e1392187c30f17e613c45eb4b85861e301210dcc591f023bdc2788bdc841b105c22141318262083410d8b849b0b38846e44831992e08aa102c59d04090bce717813505e50d4e1a988309af715ec12848319fae13421a9c3531061326e7778c9a9933326464a48539cd6214c0688d1a9aeb19844b64c9d9dde199a64dd0bd0b69326672783f51ca52e0e75b85ae854f0a9c131457d8b5e16c4046822a815b02b45c143b78afa0eda5c1cc9919391d9e3b38b8320ae2e8a64ccc9907e2326a056c0ad07ee0fd472d40ad815a398a65ccbcf17da13ec60946678cce32e48b38cbe85e70f0c1794cd983b21b246ff4bc799b22f1a5fbc60507712f1e5e38c0709f62fda66cccd91ea22fda65cd14107e232e26b1c0cb1efd0dae0d8903b01960daa6accf43211935460fa827295573e54555421d83ea041a107c1610792083c10e80069a9f022c043828a9a5f038423b4cf3859217ba643c62b0f1e1bbc643430b89be06ac7b642f385e60c2a671c907187d32b60b0907f0a7b04cc096853c9947058483f8133025a14fc29e4797a2aa1e5c6a14c2198421f42650c3bb02424242643cc2511d23c4a63dc14f02a2045c6ba4c7990e230c4474c1f50fb10bce30382f281830d6c06040e381c641e2261c6170985070607081c08643123422141538642054a426c4ad1099042608488e898b711b4730468d852a1a320e2c0d9038926361568f9a915b065c75d4009853600220e0c19703811ef61de85350a9919262ff88ac85e302743244209930613ac4c6412f9c5e04d478b8209025e0bc43de4c4b965613ac59142f385e2030c7b582f29777112474380d71dc526ee24d87848fbf1f7c4dd48419be23a3c65b8e931c2235ac3a5c4d91b550c3e5dd84f50e950c26277884082630d64184830f02620bca5c2c35901860bcc18546618c5219825a4c60d0c850136026805103212d1e1b28aa49617194c76c4acb85960042562c219041600ba561c35d06512b061ac90888923328428744838922120c0664ab59e4a1e6438b878f0e0634946c3836e955313ac4c049bb98962f7a46dc1c7072907c60f885b08d6f02d435b48c389421822454c5090f75228e1d581bc9087143c0d584e88fab373c0ac8cbe8e7706c406643dd89f63cca19ac33511b50d0e8078f94860b04b400342df83ea1f52082c73b0cc204145d08bb516a22c545668ba905be29bc2758b970686145c8948cd1055a07d43e888a885bf19841ee4105820a19845da8ba9159a0b7c537864f12da3b6c454905917190b7e3308b51162a0d8c18282de8cc3198439dcdbd02091bf61ab90888cc31bf442188a30e7619845a48f250a421e3427a889f168d1d9e5c184f509f62e12330c2e91d96418c33090df0f1e06d40aa910b0dde1c0c71f834b06b204d43b3473b8dfa228c08288430e76256c7878b449147041437e884315ee228c4a48f91215d228e39d8af690872c5c4b782e921be05045c7466185d23b2c290836520c6437c3c7879908b21c0c38b8ec306960dbc14886608e7742bc296cf39036a14b237ec105158e2ad437e8ac5221624e237ec6fd027a31ea37ecab510862b3c09a820909663ce4831873b09de)) (q (ReplayFast.packedGroup 6 0xf24646853b1d0a16d452c8219018e406c0f24a9d98da14543b54a5998b22b0c2da49c38c22183c5e243cd8a8e00bc56283cd1d09237e29d91588aaf155c29e48db89de0a8464545d194b606ec49745cb9f5612ca2b8c623039e28f410f88df1881139e3128570894f3b4c6d1439389ce32ba0f8c8db06ae0e641c981cd06ba07c2231c5410ba20334231858089172e0c62c90bb04a107c606685cb183a07c223fc2f51385044e0898c8e884b0f1c25084a704660ca41ae835f08fe13946f4817b091610923f2c7e506f9236e1ab835f11b507ce17a82331de243440f947e5a10205bc3f2456b8b6e15aa51ec623059b180c1664a3987522aec4da44a7a11a12843ed812d094e00ba196c4a106fa41dc840860507523c641964a3793fa07ec5384a0789ee22e2111ceef044611024e3cf772285270e1038dac86fb41dc8ac8ef921021adc0d5837c937f366460b49b5894213924d7c5b70c8d218e83b842d070d1e5e41684eb1051189e4c384eb132115ee028821e8ae330bc0868d768a431d847b78c452271139e2db8336894b18345b043fb84be090a1f3c09f1a6904ae0958796872b36441e1842b04fa11020e7c02905ea08cc6bb417d839e0d6c0be900b039e05f416787d103ea45541dd858b1709073e0be81cf091a122410641cf82fa129409780c50c52152c1a384c92112136c2c5866107ce07241fd842d094240220e4c1c9039e0e521fdc62706c631542898c29190a33a403d85451ae612ac7028e3507f6372226dc3c3085610ea252c4a5041901de7e28076894b16840be44818dde1c0c61c43958c7a061421f808d084e33ca16ac25f063905f616a80a306b605f476d83150a56136a16ac17d018a18a4252854b0cc214842a09025025e0d1c2408c5505aa15c477a8443044607240e785d11a820e52240c0c50c5205f4252854b0a4240942a38541025e0d1c2378481091e404c28f8d4109ce15ec2db8341072a17fc2c6c7db00f515ee2c6862b0f1a3c343ca866d0f1e1bbc06285d915622d1c61389c318590e562a0812f0b5e0d040f685ff04a21f6c1ca457185aa10fc22184db084e10b4258863d031214bc0d5851085ab150402282d50a8a10dc66e8d7b208d151664e843a8a43152c2d244db888612be2588190894b13240be4491887e16b42d9809b06f911ae642852e872b079c10f438d8c0608ac0b79080870f36dc2d6417d825e05f2162c42b005d05f6062817d0c52195476d42a7840e084c182887e84c33ecc6ae417d818a18a41a382a71e8e128421687db210241dc32a849102de18fc64f883102fa40247bc826122b2104422f8f2d1df615ea153c6290c6213442c887990e2e1e54336878d018a0a9c6d882c5186e2974547837315390b163cc87170f1e1c0c16284eb146e291c3f68a56858b1e6438b878f0e06296451c87ed14910a9e4d789bf09d628443db89ce8263375c6f5842b0261031609780c484870a8412141d3881a16020e3c42708c210ea0d9cf4d072903160628dbd1f82031405186310f1e1d840d981c7039a074c1dd83c7192e0e1c87f87d104ba07d406685512202109c29884610b59074e0d981cd038e03146f591551bae116c3f182c504ba43fa0d9c0c506ae34dc46284db025a06cc1e184af005e08ac12f906b21fe0c742d984671dbe07a42b841b3818a2314096835709b634dc6f5842b005e097c72d40c586ae41bc0d981d108d6211c0d981d10c5218c43c681cd038e0d5c0e984b31ab2180c2528507018a0284003863f054e10ec1c0838d084e033413085450afa16dc43181c30a4231846454863940e3a4428a8e9283a7211c0d981d10c621e3c0e681c7024204b409981810456327c220910308861f8c4e382610afa16dc0e941b3961606ca332ce4900f5136e0998cda836706cc235c3c7041b18a426841b3841a15040d986310f1e18a4259908d0bfe134423581d30b6e10341a041d38386322c7018c4d19aa074c4e8446b940e315c7018c6a841b0d5c0d9818b032218c43c7876120de18a4313820d077610dc7f890831fbe03246d1420d86ae06cc0c5816319b618c43c68f0d0f1e1d3c381906f08d63974259908d0a92031c064849717063f7c129841d041a136c70189bf20b613ac4e744db9fd2322c51e869509b62a12290c9b5189a38fc290420d8e06315c701905b1c4106ce25885471a6e04cc096802f19f615147fa88630c52134424885070cca06cc0bd820c8ccb1bfc23f8e090cc933ee2a38d37026604b4017822b024212b431486270c621e343c7908321a210b42be89c70b6e070c6458e031c7d218e67d8d3706ae18a46b1877d06d6397c090886320de139c318878f0dde1c0c4e38f391916380c61c8cd513a1271e4e38a0718623e1a72fc1a91e86397267dc6290c4e34dc1ab8d6320de3f6c72f8f9319f612b40c54e5f8b5e180c30287db045a04b47a04e5d9b1e062a245c0790915363e6d184b29b1739746c78d8a9cbb06640cd8dd09cb70b2c87f4e4981e23cda245c09b05ae122c07c4e3f99aa26fa4dac9b9136617a44da4e2193ae276c2f489d489cf10b48ac84e70ba23f7a273c42d02da139a153c4350b660a9c2d6826108c217442e94c399f423fbc6934a079c422a524e1c91d1386284c5cc8a06938f271c5204c358992124242ec78f0c6109fe2a081d282e314cc61c409da1ca) (ReplayFast.packedGroup 6 0x2ecc2658b9f065a43e45a7432d83760c4c194cc1b1f2d0c8e5d38bb314da31844fc832303ea349458943238c520c741299074863f42d45d64313863e0c8c1948b4521f22e2c5c78b8d062617a45c443238646165c5c34329971e2c241898cb105c60ca43b9864303ea1e943d687030e2e0d241b78253055a099c3f589ee86530c8c5c38313171216dc2dc8b8b098a094c2c9878317190c8e1898b89171e32c45848323065a0ca45c5432d85c614cc6a290531fd61e9428d87610dde1c0c3c2854d1f42349c08183a109ae127c2764329913a22841898b89171e32c45848323064a167c5c64325a0c61e0c6d883651e7230f406f8197053216e4372432396120b8c1898b8f19622e245a28323171a18b46928c610f1e07d44f787030bd22e2c45282d286472c241718313171223ac0fd87c513dd0b1e70182c68627163c189431f825e298a189cb8f062616dc1b28b8c8627161c2c78b8d0cc2189411b843c861f006c6f342f38c5a3c943078bae85df13dc7f942d780be02142278690843f0a4c6df41e78fb638ba0e8c1e7025e087a09fcab3085a04fc57885c915da2bd42cb861515d214cc0e889c5025e0a8c51f82e3094241a462487b0859b271c3b542c18bee22947e141d1825e0b3c51f87d121fe07d478a8ab2827f2bd455981d1027e2b9c27b8ad483a307440978a3f05c634c432382530f4a1c0c6ce8d26854707ec16641d18b6e16e48248aec827f0a8c0e8812f147e2af40da82c1128a144c62a813f0f662aca151c2a30582251428982d706b60d5c1ac844318aa271451f83bb079204fc6548ae885af0a8c1608443054612ba160c2a3128a0b0420885290a4e12c458581891e560d1c67142c18a4e0b0476d89c485830a8c4a282c10a520b5c09a8a3f156604842468af108de215c1778ae90a7a41fc0fa83010de619b47628b0b15790bbe160848d15e2251423782a30a52149c16b8135095a28fc29087791d8a3b6455e42d79b5212cc0978347196a30fa160c48d15e2121c23782a31c8236a455e8529118a332c4e242a38546121c02282c085470a8c4a242cd825e28fa151c2a309920112151c2a3025e2c2c1a342a381462c2c55e812f147e132415142c1928a2c2c0978347109e0b0209fc12f147e0d1c5738abd02420b3409f809b099201ec15182c1887212cc65a8529187d0a8e566808f138a15141dd83c915d207ec151908915e20adc13a86e322710a8e31e818508d60a8a09fc12f147e2af45738121059a271409f8189156614a422183bb07922424574413f957a2b9c0978347147e0484160890702f230fc09f8155099201ec1b48dc8827f048461f8ae715aa21544288d97027e1324566807b0446033c077848f1c2a381c70b83d5056e0abc28042c185820642166c12106b6028c46282c1831e06d40b1833d15650a8e0c38185187d0a2e223877e846b0fc47e342058e320802009cf550cc612f422a80130d89079612e828a833f06440cf818e835334cc3b7413787d60fa405c8e7a822700e47b440f981f2134451e8065026e13442c680b5200e044a09bc06501f2134409b81e50c6e3b6a09bc623039e28f4259813706b622cc19482ef065e06a467b8c811e323ec469f90690f82094209bc59f0ae204da0f2c623039e167c2bd813784a2364c7d8811281f3361c07c823f047a1f4207cc0f9046e180c11f8241046a122a08fc4610ba503e603282370b4a08cc31b87db046a098c311823d047e0904196863f18b2327c28385310c0a04b407c811f064604dc3b38e92826f141c09684b305e604dc21b8185108104de283812d09660eec0c48559036a04dc46d899c826f079462582e31afe04dc50c41e58a9a35fc3b4871706e2313a09bca2114061c0450740f98f7227ca032c0110b36004419d80651f82165c0f240658b321342008c00909920042004c011083600442c88065002203e419d822d11ca0ddc090833b05b20ab42d18329026e379480d8a39019206bc76f83ef081a002410d8ccf061e322c5e382c11ec243bc18987dd0a3216e459940099982386472a8ead1d46036400441cd9a76247a07cc23f00cb00442d1833b01f2168412881f500ca0d7c1ae83ef045a2394090901b039a10941888507040a1aa4160862d0e9a322a0e6d01b02ea07340c089b5019a141c2228d8b0546086c1878c8b058230dc3ef905516750a8e6608e551cf2347414980db00fe3632116c5ff059903e60328325063e08cc07c8133025a142411642058a0e086c1ed899681f3004419d80f906ae062c25388e481f30e04032c01106760e4407c845700ca0ca207cc011040a0cec07c8f3b072208f447281810d41081619d80f91b72168462c40f986760e440d0814d023201966f288e480230194127801114b1019607c8a5906f22b0c1af806515860d7c07c823706762964329837910ea0d7431281cf1e0a0b5c23140658676194c43a8625039e08dc128821f1a520074028814d00c903e65618a5921f20de407c824f002103e6285835f06ba0cec558865310ea0e6412882a30b4a0814249870d01f233a47bc838a8a1708fc008c33b00210de652c8ac306f2142a5a3c029003a087a561ca5906763cc255dce4f08aa3952558c2d90b49296687c84d0833f067c7e944858c4a307a102c0cd090a081438647ab8f561daa2dac3ed1aae33e421d41e58b0e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x393c2ea85d71cae392c80f855f1f9a10dc728406d81d2391c0728c9501d6394c72784490056033c01b904500e2157c33f86790e8e01b42ea85d71cae407c725406d81d6394c0738dfb01d2391c224805f0056033c470847d1ca2144c0a38ded0102064c74484a301e100d66fd857b1929002e05c8003081a0edc48140038172000c0058e4f081a3a6c1f586490ae5002e72a800b1ca202d405b80b901d6394c28c8dfb0cde342403f80ed192a01640798e47089600ac01a82691c8a16a472b82950bae1a3426084f90b8e1d1201ac0b5016e02e40758e530a3237ec3378d0901da3254006c02b04c20a92005c0eb1ca614646fd80b5016e02e43378d0901da325422583a5005610842858736800739540018e4f001634240068dfb01da01b2006c07f00be03ac729844b0056033c01a800d01d6394c225802b04fa32540778e470522391403c87410e7e1c9439a85a91ca20e944128f8f084612f46f684d302e636ba13ec0eb1ca6112c01580cf1d5e074603481b5005602d413e40e389623932006ce57001a391c0778c9501e637ec02f802b01d6394c05a80e303a2107c3a0827d8cf215c20e8c00d1c8e03cc6fd80ef192a03ac729844b0056033c2dd8eaf005602d4392867907c232ec2908dae81c737ec03f80eb1ca6112c01580cf006b22b47ea400d80fe017c0758e530056033c14a85d701c637fc39f8dfb0d0603b48538c948017000c727805f1caa00ac0758e5301d2039c7238dfb00163944042800d1cae0a542eb8dfe801b039464a80eb1ca639540158035001a393201ac44b1cfd0036728808501ce37ec0cb80e91c8e039464a805f01d6394c01580351c8a0a4425f800d1bfd00d60278e5101ca32540758e53080e00d413e855b03a100d664a80351c55101e0758e53089600ac06786750cfe198c3a38fcd08fa00362af85d51aa5002e005867f0e8e00ac0758e5308960032005c0e5192a03ac72984370015000e72a8407000503c60788e568a1719e46ae440781d6394c225802b016a01e43a0873f0cf21a0c2038e4701d203cc0778d091bf6325434b85271975101e01580eb1ca60a542858d091afa39346ae8c9501720eac20383e48a17039464a8e5701d6394c202800b9d3e3932001c0eb1ca63954225800b1a1203940738079192a01646fd80eb1ca6112c01580cf0e7a000c7a58fd1075237b203cc02b01d6394c006c0cf08ed000e02c87410e7a19e4456800300e1002e0758e531caa112c015800b1bf603b40068c9480db325401880eb1ca6112c0158538801701fc0758e531caa112c0368719115a002c03c844d8842394203cc059192a01e4777406d805603ac72980cf1fa900ae03683ef01d6394c05c802b080a15e4726850b11fe03bc0728e511c8e34242b2868100b71c64733402b80da02e472b802b209a3932015c02b1caa03ac729844d019e0fdc64a80ef01ca03b47238d091bf6175c2b2851919e900ae0758e53089a01b41f780cf017202d41ba8eef1c9a39441f283f7010a00ac00f8c951dea03bc072814d1bf6391c6848daf0aca0a5402d81950cd101b60758e53019e326472780ef01ca03b402f84491c8e34246fd807f0aca1a0c0368e57052a169e347858d832606542b3cded01eb0ea46d7406d81de391c0758e530892039468485650d021c6407a806d1ca103d60778e470b52391407a86d303b5159625d80f5849638aa078c5a91c8903ae07580f11a1232542b280f1192a03d46fd80b50acd15ee7e8815b1f7635522b2c5651dd515c665d85679fa214860ad85208acb19dc34180f1192a03ac68480310a93033c04945279fa2148680d8d548a1732547298c9907ee400472644d7885a135c2db88890b6213bc1298f211f5e3b0a280c6050bfa15242d387c90639124e0519103050a10b48ac906b0b62180c30285fd04ba420424987c9051913b646f85b709ad12a60c782530f690fee1ad8f2520c61e3c3cc81b50e061c5c81c836f055a058c68590fe869f0b8c31890ef17261db2168cfa10dda3e0c171835b063a1f4412982ad069e0b440b181b520710a160b784a92101027e1ad828d050a027c1fd44d78c32190c3d287031b6912be15b9010893f10dc27444939a861594271420f8a7e083a245c22b10c5115622a8b3c8863122c0908fa10dda1bbc7c1871108624052245c0a306b623140c781b51e91115622a8c1688d73e844748f9488ab11542308b7b08d60ab42458f950f121bcc37682530eae3b3c87f8a2b056e30547e185970a9e302a245c46b05f211845bd848b1456340415b8c0b0b2e3052245c2df08d70be42308b7b06de0d0c38886ef0e063e8480a812104a607d418e8d0102c2302a231c0a308c61c4437787031f421e2c693446386e20dbc0da82ad20721f440b1902c88c32c2c60184eb17e236f425087db0fc911560978a9e888b03647a74443873e3e3c66f8092884b117c39d43db8c1e32ac79a4399849e330c2b3823f19290e2e269850686f304bc29f806486bf04bc8718064865b04cc284432397660cb45d8835f169e0d4c191835f169e0d4c536832d17623c943c786ef071607d41bc438b86be2d3c1a98a6d065a2ec458987d90ee90d7e1968bb11e4a1e3c377812f14da0d7c1bccf9516250d7e1968bb11e4a1e6438b81f520ea0dbc1298267063a27e2196c32d12d50cbe17087ae865b) (ReplayFast.packedGroup 6 0x1a14343868300fe034c35286c1014237b420580968143002c6aa800301fe39c42758ccc812f3a0c727805f0016355400180011caa2aec0cb80970d1e35e41478daf034e1f8a04dc00b1aaa10d404cc6971a11025e25e80f4812337747e2828a80cf11a4740401f89623fb2005c003096239340488e5300ce34240c08dfb02f637b40c9800b0a2603840df86bf0cf2377464a86c30e8e000475e801f1bfa393a048c0671a12061c18a800a800b10dc002847680cf019c07140779cae0a5472340678016019c06b80d101a6394c64a8dfb090e3dea033c00b0a26000403b8daf00ce356c75e8ddb1ca6393c1f784490131019e01e8513000632542298e530a52019a03bc03d0016144c0018001021a3ee472a8077192a114c72985291bf6065c81040778992376a033cdfb0d7a3e92024ccbb01a21e8a018c0e1000601da015cc9500063f22005c00b1ca612c4726802b006200de20d8c948063007c00180371bba19dc38e8067081a393a015c00b1ca612c4726801f000600046ed8c95006e377433b871d00ce0f04727839f1dde394200fc00107e20fdc7278ebd192900360018507199e3952005c00b096200340c1863e801b39346ad8c95000237ec06c801f001a43ec22e849509a216246ab400b801637ec0008d5b0962325472680d9001a007c87d845d0bce125200fc0d9001a00dc00180710cee1c7403383c11c9e0e6c809400d806e000c1f7840900e2393c00686768017105c258863d0016402c3b7400b88b62fca001c0031bf6007c7298529005634240488c95006203440248175030637b42588e4d2016002c1f790ac801700ac6848091192a00c4068801f1ca6000477284951caa116c0054049800637ec0488c951aaa055c6d7801f1ca600ac00084170ab20d5c29484d1009204540c740918056007c72980031bf6000420c8d5b0a523bb4039c01d09a20126294859f03523b9424a905f06ae116c0c790690dfd00ae00f8e53000637ec050802b1dda3252015c01f1ca6000c6fd81811aaa055c6d780730ab1007e00f80031bf600040c08d55009232540ab8daf034200ac0ea80738702392a015c01f000637ec0c08d55009232542898033005611bc64c88051c9d012600f803588360112015c01f0056103c022402b88de3254015840d1fd900ae0018dfb096235540ab8daf0342026c2018151045a15cc67c401f803e39340018dfb1dd2007c7268c9500563424018838f0cee1a0c25c402b88de000c6fd800107de008464a8c99075612ac2588d5502ae36bc04d8034803f342406b800100560fbc1f883f71c9e3254125807b049e38ac00f8e4704da12ec0de86891cae1bac14a82be805734240158c951d3e19dc3418d7c806b15cc1f4402b9a1200ac00f8049006a38aa036c3e31b5d00d601e841b049e391c25d86850d161c7c3a388591cae06f40338e4e8007000c6d78155006a3552001c003192a00d401dc03b0232000401084b2807740f4725403580063254023802b80024062001c1b500d2056c7e88d55021a00d472a80030056053c0a683a909ce03246f6900107da0fac7268e51081213646758e528057056c6aa80690962393487d8e4f006e0364006867700e5003638e80668017110c728400380d206d47e8800d035a392a000c06d001639540018dfb01d6394c28c844b0056033c03f84770e7e1cf43a186830d8207040498001007600c44568e2b192a091472382af012d000e00180b9016a02dc33780f31a12391c07380e50d0a02d405b80b90cde34240768c950062033c04840e581ca355405a80b7017219bc68480ed192a000c01586791976055c04d8dae81cb002c72a81751bda066c00180e503d202d405b80b90cde342403f80ed192a00c40798e4701d6394c0058e55089600ac6ae88530cee0a443418e4504c6099415240e5816a02dc05c866f1a1203b464a803101e6391c01580cf1c561dc46ae409b822e0f8a04ccce11af900367e881170299002e0058e4d01d6394c0068c9501e2114c036c09b1a1100360058e4d005603ac72980ef01ca391c6848d7d0d161d1c42c8e570556392a005c003001a37ec03c80eb1ca6033c0058c9501de03947238d0900fe0dd4727805f089212c46aa803900da0244340875d1c960a541558e5680f3065472581531b5d002e0068dfb03a236bc0ca806901e2016400180eb1ca6033c1ba8e4f089201e40748e47001619e42518e4503de026404280811ca237b408d87ca8133000c034800d1bf60dd4727807901d2391c02c81d11b5e06540758e530892033c078800b0cf2128c72281ef0c0e392c7448e5718b605ec04c41d18006045c7dc40f1801a000c3028601016a02cc7e8400d816a02dc05c866f1a1203b464a80b10cfa391c001800d01cf099413682691c5639140f4826280db000c3008607016e099413483a31c89002e0158fbe800b111c728400381ce01b4684800b1c9e000c0768dfb01d6394c224802b019e1adc674851309a611dc39f86b30e6a1a0c2a483ff0d2e00147288d5509be3eec6f68d8902d1039e0368d09192a00ac0678d5d00621e8a03ccd09192a03ac72984490056033c0e8874108ee03ac28d8e5280db000c01580e501ce32546fd80351f7e03ac729800b1c9e112401580cf0cea19fc3a384790cc6000c00580e501ce00d40368e4d01d2391c64a80eb1ca6)) (q (ReplayFast.packedGroup 6 0x2e46848005004201640228c94804300840098e530a3203840188e5108a2065c04280031e9e004c0118e4d000a0084729851901c200c47288451032e000c01b803b1146395c14a8e470056175423d8ce5037d00ee002801301723424727803b008a326201dc0311ca20e9433c87250026394c070800b1aaa000c031803b1abe325201bc0130042394c28c80e1032e000c0f1402b851e004c05c8d0900020a647258e4504f20ddc16e4023802600c41dd843a800b00840098e530a3203840188e5108a2002c6aa83ef000a3934020839f004500161f78013017234240108e530a32038420a802b0e820012009c021032e00c4728800b1aaa000c01b8e4d0082004c02783ef0832102464a8e4f01b201c433c82d6809f002c6aa80371c9a010401080311ca2000c0348ded01fe1364027812680d3000c0058d550042065c034851303c234241418513002600c4728802108a2065c0428003192a01642224069802600c472880371c9a0e7c0058d55008200842288197010a0004034849508ba393c02f806b0d221a3c38f868307821a5c87d82831a1101ae06c80df01dd01a60058d55000601a40d38daf01fa1ce4684806b01be391c0bf85ec80d7002c6aa80fd002600c4728802108a2065c04280031eb612f40374069806e002c6c7404f80d61efa009c013192a013c20c80010076393c73d90128077008400584bd0075004e20b8069006e00c400990fb08ba0fac2bc9046802700dc0058e4d0042004c037ce4f042e404a009c0030016355402080a700e219d414780311ca2114482280130abe36bc0378e4700ee179408f40779cae16ec0248322809f029c0058d55006e393402080311ca2000c0278daf00ee325403c80871c9e43ec06b4087851e000422e9013004e40bc72540798016355401b8e4d008200c4728802108a2000c1f780710cea198c81184091c9d01de0278daf01da01be0008291052a392c7228e5701163e2a027c0311ca200dc726839f0016355401084511bbe1a8c39a8031089901262f585df00ed00de04d8411006e37b402484d302e501262008e4f082232540058d550062394403786750e320ffa01bcc95001635540188e510e96008672a8049006e008402780b919320114684404f9caa00dc0188e510092393c1d2844f00be0214000845f0a3e12542c685eb0bbe391c72b80df052a196434740219caa002c6aa8003012e008464a803301b201c433b8683009e10e404c404f8006002c6aa8e550042325401980d900e219fc3a386750092393c72980b91a12013c6d7819501c60282027ce55012e02e4684804f010e394c01b83130092393c0188e51089e0e94001800b1aaa008464a803301b201c433a866307be186c33f874700be021400081af0142064c03c8ded1c960454483859d064e395c1d78561005e075c32b8101020617ec3ce40a1810e00c4728844f074a198c1ef805f010a00043ae828f019a11b472b85bb08f100860008021012d026e21c809b1a11025e01b80311ca2012472783a5089e02841ef80e501d2025c06c80df1c8e03dc1cc409781d200c472880491c9e113c1d280e5012e017c04280010b1a1a3c14780f1010e109472540f180621102074c0311ca20124727844f074a039404b873f01420f7c02f80851ca6038447085a70baa157c14785bb2132395a072c0310a3e10ea050c0311ca2012472783a5089e1c8c3928741012e144c28f8d2f1ca5025e39a80311ca20e2c21140378826025c2098e4d0062394400185130a3e394c0488036812f105c72680311ca2000c729841b192a377433a871907160802024c40d0091019e4218506809311a41f283b500160dd425940318062342405c8e6f006234240508dfb0016355405c80e91c9a0104001809700923252018c4351ca602846fd80671caa146422580f31c9e03840788eef08ee103c0188c9480cf03cc72780a11bf6002c6aa8eef00ce0fbc2078ded192a20f426980e480cf06ac03340f3814237ec07d8ded0326020407980f5086a394c04680030002046c14780e30199046e224805f01c2146c7a740fb81ea03cc0d58e8081e710d472980a11bf6038400180f281eb10d472980a11bf60384001846501e7395407981970a3206fa079c0e91c9a000c35f86791bba32540798e7d1c9d03ce35d80f1000603a472686bf0cf2377464a8e550016004c01dc03b1b5d03c60748e4d07de0fc47778e4e8143028468484351ca603c4727840d1ddd03c600180e91c9a03c464a8ddd0cfe1d1c33a86630cf2037402c8e8701e636bc07381a11bda020407a819b0db2395207ac44901d2393404680010d220a3c06684671cae16ec11a40f3889201b400180e91c9a03c464a8ddd0cea3d5433c80dd00b200043628e550a46051c4228ded051e02040cc869080db002c6aa80fb01fa01b2078c0a1006a3422024d0fb0091028604780e90016000405c807301420fbc77790fa8143000400580e9011e355405c8073192a393402080a080e714a4776841900e503be64a80ed849e391a075c6c5097a1aac395902281d310dc68484330171039e08a83e281cb11a428880e38362392a06bce0100e102e60058d550172394c06b800b1aaa00e4001904a817303f407f85668143000c024409b8016355401c80031b5e03f47b1800b1aaa1a1434b4097886610d404d8e4d1a12) (ReplayFast.packedGroup 6 0x2d2c1a98a6905c22eac189863512cd026e587809b0141029e2658b9a814b04bc53440a1825e2e6c5348bab06462c3c21889f5056e0bbc189409b86462eac04d89f5056e0dbc47187130b721e445d28f250b1e2ea204dcbab064609943d08ba9025e0d9453485bf1a4a1e0c8388774809f094c02740999a8a14cc2dc87a50f4e1ea43b087650cda450c27083f10bb1025e30e85b918e501e604c8079152616645338097151e29d41ec8a8d01362a4454a909d11720eec0248c8a813701e42cf8a92813301e42668a92812f01e42c78a92812318b43c787950dba19b4043cec102ba32ba03cc079151e183c54a8087152218b43ca866d00e631b4546846f079220b429e907f0432082c003812d09b62b12043ca9500f22a3c307882d0c5a1e3478685a114ce008c5408d4b14e901e62c38073151901b6328806c80e718a4549854b00f201cc547854106722a52039ca8d00f201cc1dd804880f32a4c5408a951e4a1e346738a7480e70064549406d86760b640f8406980f201a42cd8b2b00e601b203dc121186501e603485a100e301c45988073899a01a2038cb2f025e2924034807115fa01cc1e38b190c2218b43c787950dde19b418181f50b362cac6d88c2113a101ce0908b190c2218b43cc871700f201cc59540798b3601a2039c12f149236c40838c5313a101c6097886d00c901a60388b3100d204bc524807318f22ab2039c0690b0e01a459680730b2e2cba039cb1900e22cc4307862b0f321c5c3c68f0d0f1e1bbc36e8311025e29240348b0d07b214ec1bc907f15fa07d410a82fd060627442fc82b70f3e131c1d3827480e31664034c12f165601a45988a4900e22bf46d8863113a21e3c3ca87990ec21bbc336871700e62cbc08381f500ef308465082da80e72cac0978a4900d22cc46d889d1059e01cc03ac1f50fa101ce318878f0ec236c44e8886d0eda1ff42fb81210aa2085c1dd82a7018101c6038812f165601a45988a4900e627446308b3280e72cac0348b3102fa0cec328886d10ea383c59981a306ba120c615836480e301a4598812f165605f45248db113a20cec08381f511da08dc2d24069825e01a4436833f01f101a60978a490c7601a2037d14311361d7a036c17d166101a64a7806916322ab40a0806d190a3722036cb19155a05045998b1900da2c8427d8e9280db28e46e44069929e2ab458c814110da3fec1b58dd116661df46b1836309f619341ab8b210942091c6b3806906fe033414f81b31a5a36ec1548dc102ee0494000825719dd01ae2dc8c6e80d30d5c0b681750365018e58f895702822aca01ac0351389016626684c9078e01644c78049192501660318059099230d410440638b2a01a44ba80630c621e347678f97133101a624483c70c621e3c2c5915500b6380c716405980b2018e264899112e63b343c68ecf07ba20ac4be4059825e018c02c84c9099a00344ac813b0c4e04846ac406380b225ea02dc12f0019016602c860d0c561e34767858500b614ec6348cb30b6e4564554405b899225dc61a8ccf0d2901662648059186a25c202ccc350c1a18ac3c68ecf18d216dc659805909d626047148541028605f431281d3047222a420b8c5480b330d4408400d801a01642c7893080b324dc30a8063124e0164499805b125a11cc623913c80b7132c006c063124e24d4006892f0b0e0f24498804900b5018e2668935001a166c497405b925201644998937125634f43d58d4a80b3167c49a8597125e0036314800d126d012688184a1211a05ec840400d8a9624d40068925018a1f1c008400d926a0db402489310a823c943c68ecf0f1e1c0c00685b70b5e4124491825312563ccc027c4d50699012649a8f250f321c5c3c68ecf124a00342dc89331e660dc42968517125901062ab855d191a0864003812d079900ee0978a6e806f185430d8bdc806b0a8c57440319fea32d463d402180422a92015c10f1a0900864198023150e3c943c68ecf0041008e250828506721f6c115402187ba29ea00ec4a1210d004e2478f36801b0d9449a400b89f62d92002cdeb085604c418382d50185000e1ad80a309520c72000c003081a0002001c00100060f941da8005001612ca001c0051c9a008464a800100623944001845d08d2394c72a83f71bba0244189867509e20812002c001080a0eac67c8eb507c900060028dfb002606840188e51001635540018001192a00cc1f1806d01ce04646f6800d0a4614a472a8e531932066c26c80dd106d0036272800c800300146fd80130342002c0008151029a23cc012801d00f60194264890c8027004c010c035000a37ec00580011a1201cc05c40139b5e393c0188e51001635540018c950066008c01080131049008601180210016355464a8daf01fa00c47288e4f074a113c00183ef193200ac72a86c50cb21a8a015c0051bf6000c29284392016012468480d10e5205e46f64023804232546d78e4f000a37ec25e8e55034a148c01190371931008e0058d55006600c47288e4f074a113c00180231ca6037411380708047393c0028dfb006239440018edd09a610e41ff8d090e6e19e465d40218016355464a80331b5e03f40188e511c9e113c0028dfb0006393487d80eb1caa00847298edd09a60ffc39b867900e900860188e510006377402d867480271c9c39586a70cfe02946bc40058026))) (q (q (ReplayFast.packedGroup 6 0x3340e6407f825e10c4006407d81da217403e87030102020c097834d103101f638186dd00fe020c17c838300fa1fcc1b081470a76058483f407d85f21c0c0b781f500fa328c0a3407d81da1d8403e817d08fe02141dd83cb07861424717914310150216381838310ca1d3c04080850092219c25a888082df1c0c07682f90dde0c0c17e81210bee17cc1078ed7028d05b621381c70b5905863f986dd00fe020c6a840f581ea30920a4c35f00e5051e1c2882e826b124c21685e281db03b443d816d01da225c0978839026a204c0408083070606043638703024207d438882da826b03b40b68897010201fc041812f107221ec1c186c70e0e07ec37088fb04e2165c48540ed82da132c0768081025e051c09a87f30fde052419e414781da1fdc42d881b0102020c0c086c703f604840fa8161111d04d607681470b3e04d20a3c0ed02de1c442cf814710ee0adc65387cc82df020403f80830dba1c0c138834d0b3e21da0a4c8070fee06ec3e141478102020c1a687030e220dc41b781bb0f861f4c15b87e6826b020403f8083111a01a440388e7069a417413840ed810a03b403f80a30106343c1ad8da11a4103b621380a301da31dc03e831d21fe0b0c0b5842b10fd03b60a38135014603b4311862106c60fb40bc817302dd03b609a80ed20e605e48518149206105e6051808100fe33f2076c5a901460d6c040807f1b4233f40a1906b026a01f40b580ed005d05be03f8d231a3e33c425e88bf119e13d445d414781460d6c0a381ab034a06320a3c13501463e742864135a006028c1ad807d099a383425081790fb605bc0178147055a067c090813502f605fc034885b10ee016c42f81838376335a0bfc18100f2206c177882682f722040c0883e82f3063412381a5136905b60bd84cb02f205fc409807f010621ec1c187070dc20d8447d816d1aa23a120bfcfc102f705fc0bd90f909d6235a0c0d07d070505fe0bd812f11a222fc040808500f201a41c187090ea212d4477417ba1f205ec47d812f10720d5c03f808310f60e0c38386e106c2204c03e84a100920a14249850106f905ee487837910aa13b443d4179825e20e20b6c07f01060d841e488fa813f04bc52a404da0d60d6c04f804d048501ce0b6817d02f60cd46d8807302f205f46d8826500322a842758a8b09421f6c318878f0ec2153429885470a0505ee6d8816d025e01e40068a61037618c43cc87170f3e2a942c58aa1003205e61dd84eb00922a2a0b6c17902da03146308265066a01cc1ab8f250f1a3b3c3ca866d09d61e5c2a3906f00422a74542862503ce125c6448a73038612dc2db83cf068105e66e3802282db05b4630812f00f22074275802314ad05b60978c61076201e20aec2d91b2a0d7c24688470ca217bc0e583910a5e1df42ce410f821e01e2046c08b011a02f405f902682af038453741538146212c8aa41479f6e0a3209dc08d0589047e08f85ac826304bc53c41258c4a10f208dc24d0ccd045609780e8821f3e8403441018942127c84640b99f2a01a202dc05b00d21f3c275894d09421f6c05c409d9c061c443bc837280b7132c00ec94b12b2016c4a684fb0039016e02d895512b202742dc8d1312a500764ab8959003a016c4aa809d0b72254c2a085b71296126431284b7079e307a00ec957003a05f44a840f3825e0d1a04ec95700b62554079878f0ec200744a889590f1a3b3c4a58c71129a1e5433685d908de02742988338813b423c2a6401d803a03cc3c68ecf00b625544a589590b0a254c65984c900d10076060895701e61e347678959013a00744a6409d929603cc3c68f0d12b2352c2c3895280b7165c02d806912b2252c1bd80f280b72544079878d1d9e252c4ac895700b6244404e894d18e216dc3ad405b9b62016a079c9591e4a255a068c33f025e133407c40c181a20c8c060859700d9030606080f312b6034419180fb86ae4252060c0c1122603cc4ad8353001a25bc630896c818303cc4ad8353001a25bc068832301f625b479280c1129103ce079896d01f7034407bc59f064503ce06880f300b625bc79287990e2e2524831836f1c861e0a079c12f020e0032068c05b01a225b4079806d12de3c943cc87170f1e1c0c63089131aea041c0fa89490eea048407b895b0bd20cec476823712d103de1b88d27036a2122079c53b01e603d60fa907e81e7152c068896d10e20382068c0d112de04bc006859900da163c4b48d450a661e943d386ad1b6601ba068c939025e00343eb80d1067e132c07c40f183760ca2077c613210903b61ad83e6806f183c01b40eb9922187a074c0211545039e2e78eb481cb193c6d5403180623722071c2531d81038603680d1014103765a882b713f5035e28483030242422a068c59901a214ec1bc907f042a18c42cb83230f1e1bbc2358b1715ee272c15b806b0b0e2c42068c597116a2ed458a83c90b0e155c2ae831f1a0607d43b940cd9d9e030e2c38d4508a902962cb8322814301b404dcacf0b2e16642c38323159a17a4564406d961e02945d5806d169602845d4860d1a4a1e0c61e81f504a60ab413387eb13e901b604d859f00da026c5d58ba90c1a18b4060cd250f1e07d438188bd05a501b60508105013622ac03640a18b3e026e0508ac701362d2c1a988ab002102e61c6837c814f3ffc18940a1862219845d480a70136) (ReplayFast.packedGroup 6 0x290c050c3131ffe030204dc58f0075020e2658ba2807700ec041806d013604bc05080dd020e07d40828655064604bc06e806d00e618c43cc87170f2a19b43c786ef0ec2325c31f80ad00460d6c4f840ad815a01b2082c661192e004206ec82314e201e4275802314c9028601d80830cc20d7c01d809b0c621e6438b8323025e02845388a53148631f41fd89aa814300ec041809b0c621e6438b87950cda01b4191878f0dde1d846d8810703ea0284056cb5300ee27f2050c03b010601b404d8db101ba02b405087831c7a0d9206ec06d020e07d4318878f0e061bbc06e8af701eb01fc7d040dd8646041c0fa86310f1e1e6438b87950cda1bbc3b08076814b418c0da8c388137020c036803b02fa00ec041809b09a10286097806d00761fec4d589fd13ee02b44ee860d00f9026e094806c810700ec09780830142029431887950cda1e3c36e80dd194607d4043809a81bb14ec049907e8143020c188854b01c204bc29d8e0b1355026e1bc8a528107165c29d803b0646028404d8613010641fc0fa8090814304bc29d853f0a9602840f780dd0f1e1bbc07a907f03ea082c612850900f213ac2c3886314c903d62a580a10a762c2c07a8a5281bb00ec2a58ecb0141020e01d854b0142184c316854b025e02843c786ef194607d410a8a00807700ec58a80831769030e83f83c90432082c1828ac48107020c0828b51064610c44fd80dd06de0d0c38781fb1d9e030c0364105962a0d4c5378b0b02ae04145d08379159a2ed42758210820b27ec1718ba1116a01b40828fe108aa13ac5cb84a10fb62e441428c9e82af2c2c1a988b51f7a0024082408381062e5c6ea8b15025e29bc0ab89fb03e210c45a841f182ae3f044fd415782ae020c5cb84eb0dfa2e820abc12f14de2c540418b9716a2055c0368bb503f63e141a18f95055a1bb427584d51d9e2e84323864f0b6e3e620abc1f1062204bc2a5815683e3165c0824083807607c44fd859700da07ec0418b1483e3351c5a88b15025e10c453741ef843237c20f4ce330fda0a5c6f741e381be070a0f0cb3903f6293a076cd0d01da341c688415999a6378c0ac8e26838302ec05f850e817302e403c41839f2a3e840fa816f824205ba03ac07516b604bc53c80eb08622c72098c7931e42116417087170dea19c41b78371184a3bf406f8197038103ae09880eb179628140fd807516b6060c5e982b706862c720c1c59f01d62f2c5028455025e36c453c40eb81d628142658597030501d687c813108aa03ac5e580c50c621e3c03a8bc51c06281419d8aca81d7115409781e114f101d622a80751796078c56980eb190e04c20f1c075179611540f0833514f101d622a81310a2601cc50282cb17ae2c742898073140a01d46924183830643e45ad418397a62f1415b84cd12ee060c18941e18c621e3c37781e11f2a2c720f0c8c703ea32b20ebc6150b7214cc3ab87591126087c2b641bd980201cc50f40ad939604bc58a806d162e3184521409383ea075c36f877b010e02b4129826f04e60ac415c81bd06f207d40eb87a7094a18b43c786ef05fa0c0c2fb82e50072024a0dec37903ea161c0eb877b094a18b43c786ef1f2a2c046368b0681270de4252862d0f2a1d6418885d701261a14365822903c102b60fa81d70dbe1dec04383791b620c44262901d0b6e176c2ec82b1057211bc0f484a50c5a1e3c37782fd06060b940de82730072024c34286cb0452156c05641bd83ea075c36f877b010e13142db85db0562078a056c59b01c206f4125823d015907a618883b3075a166c124824b0cce03820f1c37903ea075c3d38311094a18b43c787950dde1d647ca82fd0bee0b9412d86d70d963f640f0c56d1692161c5be41d79e163b1a0e9c1bf066101f603e832483a301f438d41cd80fa3d3a0e5c07d1885071e03e84fe821301f408441c380fa19720e0c07d22a504e603e8138837f01f432d40af80fa02ba0d9c07d0d1d06c603e8690802f01f400b41af80fa197a0d6c07d0d9904a60d6864f025e04a476d8a36825342240d681af03f6162c1af864f00fa183476d81290ff627dc19289dc835f162c179878d1d9e04bc535801907760c4c0d7804914c906be1ee8a70835b041c0979089035e162c0d641af825e0d6c4d541ad9b6222c20d3cc290b3a3e62005c00b16f106066e2845482ff278465e8a0c82f707ec8768c2482f32a1c5098db117d505ce6128aaa82df000c79182da82cb3c9c760414782ca2db40a38bf9025e2a2c0b781f519462fbc6d88f03142d05be0a38bf9025e2a2c318878f0dde05ba0b2c14717f204bc7ae862f0f1e1bbc545816517de328c0fa816f9f2a2ca20b2c14717f23d74317878f025e2a2c7018a17069e2ca20a3d0f911ba132c0a381618b3203420a3c4cb17ce2db44c38bc115c6235459440ed9a1a26341358e30802304bc00840858c3218e200ec085003a258c585898f09d62614066c42d186a0a142508ee710620df2042c01d1b7a258a040c46300b5007602d801d13422694097800d0862020200ec597134a01f402d812f001a0b8c00e89850fd210c448f81cd1f0a3e543c486f1068613540b286ed04a6095406f84eb1d9e360c7a786470b82115200ec01d134901fe0908002803b0074097800d00fe02044d08597039a020e7c28da70f11020648f812f001a0adc1b783430e1e)) (q (ReplayFast.packedGroup 6 0x1dc0bc812f00ee2a1c0018b69000a18c43c78b250dde060a03bc003000a02140498db100ee27840a38f250f1e1c0c0488afb00fe1dd203bc005010a024c6d8814701ae07e403b87ff139e03b679287990e2e1e34767878f0e06349c3c190631e660dbc1b2819b0532037c22c86d480ef0214002814701263c943cc87170f2a19b43c786ef0ec2024403b4093828e03b4097800314ae024c00240ed800604bc52b80051e4a1e6438b8c7d135902160a38051025e2a0c0018b65000a2c8c0428782812307d404880d7800a014408386310f1e1bbc7ca8b22812307d40028051025e000c5418a57105230dc5428541012218c43ca80d7040e084c1ca88a881af19b454183931359024e1fd8a46812300140be8adb10e22a0a028c12f000600147de805116d2295c4f08ca303ea024c4388ab680a3328c00280510c621e3c377812f150e14ec0f7853f01ad014665181f5000a01440a3860d012200147de8d25139d01467de812f135a18c43c787950dba19b405080868007051c097805101da2a0c59180f7000a3c943ba8d250f1e04840fa8703000503de585854701da01441ab906f17d62f7c0978a831646234c00281471e4a1dd43ca878d024219b47678a9d17d209fc56d833b002b039c1ab823703ce129c00a84571e12062c1ae869281db03b400280c500a20042076c005025e051c871882910d201cc692880103ea0a1a028c0ed000a165c02840ed86f2051c0028f250f1e1bbc050817281af07d410580d6814307d46514051825e2a1c0a385e90b0e2a12002c00517ea01442cb8bec80a300145fa8dbd164e00145fa814716d6014432780a1142a04bc54482e303f61bc41a18f95036a0ab43768c291f323b3c27789ae814302845934051964e2dac0288a15014310c407d405197ca03ec5938b6b05c607ec37881bb003900160028bed00a214ec0b688d90b0e14ec2ea80559fbe10ac0614051800a0f245f64005964e014438186ef0ec2001450a812f1c062a22002c00501f607d41718054800b028c1ad88d9000a153c2aa8a890a620eec180804301410156452831c800b028c1ad854f0aaa14c41dd8043000a133a028c779028e01540768deb1842455423785d90b6e0384835825d099e0144096813a81db2c9c3d28779028e28540978a8903f603b47ca86f30eae03842a785d9195e17c45b586410a2a2c2c5f240ed951228541298b2703f61e2202acb270776015450a890901f5015607682530ef203dc59381471a8616ac12f81050b72115402a87d1025e2a2416580dd16d501566a1842b01460d6c1dd88d903ea01543e085550ebe3e0c0858ae105d240541a88a8902c604ac0c7410b8c4a38bc088811d031d0416076814704ba097c3bc80f71a8610ac21380a307762c9c3d288d90bb60ab43e881f500aa32945448bbf0e42185c3358ee081db0eec07681f5164e04bc6528a8881db1e943bc8147063a285407081050f2632bc2ed843715c22dac156833b01d904163d28779028e03842d987930bb232bc2a08ae116d611841af876b0a2a2f9207dc12f151103de1dd814708de10cc2ec88cb0b6e411c22a40e18b6e16e40c040dd82de0b42060c7990e2e1e3c381837106de390c1a440ad95b6164c56f40ab8b3225fa053c4c90075026e5dc85931779021630683650eea349461e85bf007e099c1014083956a2cda037cbfb00e6286a036c6310ad20ff2021c25d053a0a2201dc03b099604bc021806d013629aa036c043013601bc0368b4d115e04bc032406d808601b4588806d007601bc041886101a101b601d858f00da01bc18880e103f6010c21889f680db3e543778711010a00ec0218b9d00da229c037803b0a960342050c121099d01be01d858f00dd021678f80c08107160c01d406d8b0601b2037c043173a2b245d783130182182c588406185c62332021c157008600ec030806f028e13ac041406f8076132c01d9003019901860308043162e010c4fe812f14e20b8c1888fe101c101860218acf13fa010c0978a7116a600ec030806d0b260c8c06082b706260cac58b4061984e1bb437b80c1014e2c5a021c0430142018401d812f1356167c07b832300da1f1407d8a528087010c050812f1485010e050803b0086164c1918d450f4e1bec0564043807601b42cf85330c2a0c8c2dc8d45112a02ac04287a500ba08947e5806f0742042c02181d08143018401d810501ba02842c9806d01820c4c29982e10c2a3ffc33981410df219c443586ef0e063f2c3d684fd184a405424e90c303f20a641cb40a1820a03741918d450f4e1bec05040dd80c2272c08280dd064604a40a98fbd00d9054e1ad82e111d601bc0fa83bb05e2054a094c7a10075041608280dd064504160308105025227740abd0f9007504a607d80e0820b3b6c01d864b1f7a04140368767227e1e6c16641058baa033207dc5330b72430c82988e31fd61e9c3d480df03ae146c3b286d109c21d1c6fe406181f60374191806101c207ec44a40fb825e037419185b900c2185451a8c7314a6208c03240f78b3200ea06ec59f0075018606e806100da14cc097861501ee0c8c2dc8cc9103e290c861889505d2021418987a503fa07dc3c2810b09361d840e8914281ef04bc01d80fb1992294a06ec03b012e03da030c03b0b260c8c03086710f5a3512030c0ad0182018418940ad825e) (ReplayFast.packedGroup 6 0xec246809b003202ac306809705c63e547d081ff018207242c58c29198e279c27786410b6e17bc11f80e5049e35cc0ee815b0389025e04b89a8815705f400c809b006e00ec56086310f2a1d643c6831110ba1bbc40a89b91f2a3e840ff81f90b1628b4307853306ce040c505817107b2126c2b7829b03a50066246803700762b04327885d1c06162c62a8cc701562a8453f801902e20eec2db8665023617ba055c48d21ca2b04318878d1e1a008c001809714ba352c026409b806e00ec42e809b1c062b048728a510c621e34786858b004629340018d4b1489026e872803b0c621e3478689db0b16008c4ea80031a96273204bcfa718463ce2049c1f901d9016e04b80ab0126016c6098b3905c62f3c65c86171fe6191415687a50dde1c0c7ca834903ea094c13387eb1449025e5ff805b98262f3c59c861700b62ddc0978a9905c6026c32287a50f5a1c0c38b834b06e206d404b409b825e2a6417184ef01361c0c18b834a813713bc02d8b77025e2a643888371036a0c642bb8121211a091c8348437013502ae5858b76814b14c4461409b9672058c79f819116ee0d641ad8a99144a026c60782b7013f3e7c693409b83220d6c79f83591b02304c5128a9916ee128425983bb1672058c26988f71a4e0cf4382870b0e061cb43d6871106de0ab415782b50b16115447c90c30b8219142db8517032e071c2f788e508de026675f803a812f2ce43778fa10242058c0808188812704bc54c4085806e134203ec5750afe1822026c05916ba167c026405980b22d5c2ea84eb019a000a02cc4cb009b2d7c02c8b590c520132030c03700750166318878f0dde221c0978a55195a07d418183c9024214f41e280c2809b027c5af8db10c62277c3c784a515f241540978a5503ea1c0c37780f4806f1334264859b00b200dc61a8003009a13ac0348ae71792077c604404d82fa01f43c68f0d09d62f0c5728b99180100de20b84c9025e0f1c6eb806522aa16442cd80370c621e3c377878d009a01e44e1806f00d2319c1b3853314322dbc55a81bc809b0f1c7808050809304840264037899204bc1e38dd700ca166c26684171e7a164422a85a1078e0124001821b006e195431f81870966125c2758bff00f23024034853300c10136275810e8017002c026858700ab0f2429f853d02da0152026c597001705f4042804d15722bfc5ac8b791d9a3ce43c6889f001501360978097009a2a6c309807d10e230c43c7878d0f3200fc38186f70e2e07a459d404d812e0214097804d01320b8403e90af1862437c3c6879902aa3b3c37b8092813301e42e890ae809b025c097804d01360264525800d1e1e29da04cc5131d962ad44378098813726c44e9891905c23c3c63a84f31e710266170878f0f1a1e643778ecf0dee1c5c09887931e4203bc1b783710b82170c7d1819d056a073204bc12f009a2bac4e08a3b156a2aba026c12f06b601f43c786ef0e06013451d80a5155d01367f4835b025e18b43c7878d0f323b3c38b9065036a0dbc1568097009a2a6c2408b3a809b3c841b284ef09f616dc0268002812f29dc2408b1a812730c4438803f05c2184c18d8717215e0d9479c8d6502620dbc77e8459052a065c2b1822501be06c40848c3a810b2c2c062805b18a2031402d800300fa1e3c2758703180201a463f8f8c80fb3c9472c405b961636f4066405189d6000a002c6670075000e00190f9000a2d54001859f16d201f45b380af0076132c5b18c63028d0016002812f00b60144541405b825e0014001805b000a000c2cf8a87028e02642d1803a80fb163c001405b8b1e2a12002c0030b1e021402d807d000a06ec0fd8dc3012e024c5924097800a021404e807d80b600140dd808504ca051c001807d05c20dc431a870f1d9e03ac6a2809a80fb016c03e8005037602140a38003015a2b742dc815e800b000c055807d000a132c56c4005815602140a38003000a132c0018bdf17c2164c04b8be2800b02ac00180050b062f7a055c005010a07ec0498be3095e0adc56c834300e1024e2cf8002810b00141b6809306b6320c042800301a202aa057c4cd000502ae02d80af0376051c05581f501ae0ca456840d785c21bc2055c005015e024c1ad805b06da035c568832f024202aa06bc0af00b606ec1948146815f024c002805b176e02bc56c82e10f0e1be437d86ef0e262e52057c003000a0db4049835b1906021406840ab8146067c3e84093800a051c1b68a0d02fe0ca44ff4085800a016c2a5807d028e3ef44de8a0d05c218d44ff405b800602ac0408915000607ec02d8343056e167c4c1408186b6020203ec00500a2234c068800280a3166400140058996000e0a38051000a000c2cb80ae800700140be80d701260144001800500fa278463080731582295a03ec051000a035c2c580930c1a000c04287ff139e2844831807d135a2b040bf408580a2001406b858b0c621e6438b878d1d9e1e543ac878f0e060c4430685d518c201cc5608a47150a0034831836f06ca3ccc2e08c3703721b9c0cb82af0109035e06b8005015f02bc31840d78b2e0142057c78f0dde01442ea800316ca04bc5918a831f2a0b8c060409380a202460518c9b06b62082042c349069a17dc17682eb02d21ae47a98753035a02bc2e2805f0add01fe38186ef00ef3e547d081f500fd0146002812f00a2)))) (q (q (q (ReplayFast.packedGroup 6 0x18f406380610a5e13bc28280030092002401b803b0c621e347868189086e0e1c03280430bea2f447948c0c80c310cc246811e802b005c2558014805712340e44015802e00dc314801509a2008676d84b10a56231200ac00b002e0f0c1e580490c621e34097800900d6018435782850c12000c298802b002a26c44e9809b140500560248015001218c43c6812f004201bc52d8aff01360132010c0490c621e34097800900422cdc04d8bcc8057002c00b83cb078601ac35786090a62018414280030056019602486310f1a0024844804300ca2cec04d8bd080d7012431887950cda0054004808b004a22444048fdd0afa11bc76285df11e901860f98c9e802f005c015402386b6028c3e8915505e20b3c425401780c200dc005803b00d6005c327848d064235a4844801318aa01140c381851dde001c08d84b3034e30a4014823305ea17fc19940178092002401180710092002400a89e5025e005c4d8407180920024318878d002a04bc0378a5b009a2de457f90ef02424234673800280df18c4662879880db1284001401793a6005c513402394460124011406b809218c43ca866d002a002470f8891101243942378ec511e9019602486310f1a3b3c097800914ee0f7454d406186b6015618a91548093161c2cb8054808700dc2c5803b06b618f4318878d1e1a1e543978065008601ac1ec8d4b000612847a38505085e018416483bb009211bc1fc40618c7a12847a38505085e0b24030804880d70054097800916e6005c54b4043802a04bc0048a770086280a032c0370b1600ec004863d0c621e3478687950e5e21cc58d8b351a96000c2508505085e0b24024846f1d7e0eec030d08d0a3e2322024c6310f1a3b3c2f785b70b9a0c243234023802a04bc004802116ea020c6084015825e0024030800b0c620cec3c786ef0e060194024835700da41bc04680b900f201c40878bfd143206f4090854700460054001806f0d2a01ac26a8076811b002c1ab906f00c201242758073000501de133905a80e712842a382850fb6079c245406d86f2002a024cf470006019409786310f1e1bbc1ab804921d101961af800a80c3002c09790e100c9014e3278f98802f18c43c786ef0f321c5c3c68ecf0e06005a021c00916b22ad458d402f81463b6c1ad81348033150470e80b7018e09746ec4017814a3e52008d08d0005002600c821d0012010c0088037003218c43cc87170f1e1c0c377835b014601dc18e8d4f0446097c00b8b0305b604b4099832d09622f5409d83b9005d010e00482cf0fa100ae01b820c803300240088629002e024408a4017801205f423f86310f2a19b43c787610baa002476d80a306b618a40468655002e07d43e88c2103ca0ab42ed85dd0b6e11bc2498143220219ac0c8818d00a600aa00bc0a306b6153c2aa85310776010c8aa8c21088205b43358543042604ec0b5818c802305f4004854b06aa0b2c71280108013002400b80c506760572004c019002e00245188629025e03a4062833b0c621e3c381835f143a275c030822103da08dc51483db0b6e16c42168733000501861888092809f138c001400980c2005c06280190c621e3c1af807300da0024027806880130cec38183110a96002450d82370127000426e9014801304bc27580031b8e0022039c0190bd21edc4ed406d802e031431887950cda17642db80190bba0a541af854b00da01bc516880d012d01b600b80c50676006431887950e5e0c441b68625046e150400085810b2208bc1e7803b0d961ba415e80db07f9018600b80c5067604bc00c86310f2a19b4188836d137217a44d98625046e00042a080610bb217742db85bf0b0208bc2c883cf0d9600ec37482bd01b601b2030c12f06be01e4027c47300c1006600b81490189005e097804f002e00643188db10f3233140104059848e000a027c12f00b2000c0278019004229842f48d4914b9016602786310f1a0064097802114c2339c02c404f9b62005e00b863100321e344f4804f0006016467389ec809f005c09789a9139205f4318878f0dde3e8409080190ec227a44f685e913ce18940494017825e0064318878f0f1a1c0c7678017134e26e401083651e6617a42db89b320921504001804f0b5d005e00c86310f1e1c0c3cc87170156276c03986ef1f4202b43b080a7020e07fc0fc8a31015e205417180170db609641a440af85660dba053c7bd014d02b609189208157183461e86310f1a3b3c799801900e6144c318878f0dde1c0c3c68ecf0f321c5c08380a513ae0acc15d81f90fe217a44ea860d03fe1d841b283710b7a065c0d981cd0b2202ac01d82ff0f7a0b9c0e140ab8fe207e40ff82fb024606fc29a89bb139902963ba87831a4e3ccc1b780ff07121ae436d81da813718446fa409389423d1c84682171ed60eec35780a50a9901ce03987f500d2025c4ed407382fa18c43c786ef0ec204bc0398a1f102e26e42758fa10f6e000c0908a2d0942085c84687db1bc21eea039c6310f1e1bbc09783b100f2200c04980b880330064039809b13b6152c00c8073013606f42758003085a1724516812f00e61edc4dc409b803201cc04d80690fea025a04dc12f003201cc04d8079076226a204dc01900e618c442e86ef0baa0b8c7ca80c113c61fe404bc02300a10066318878d1d9e217437785d50a26193c8448ac1006e) (ReplayFast.packedGroup 6 0x840978043012e029c049861700e6162c84480db0a6600ac61484ef1fe6191415687a700a61d942b540218032042a00ec0fd0d350066042801900120154017801d010603b47ca86f30eae00842c580ef00e1007600c802f00aa00c400b809f055a185c0058009003a162c02980db0b6e14cc4458642803b006401780550062005c04f8617016e0b8c004801d006e023415d82b3007e07e401a8ced0c861d240db87a5022a1b546fc40358b6e16e402d80db01f603d43398034807f1e240a48772806300240fd83431f0a3e5415b81630de61bb43ab8ecf0042037c2c580ac805f015417c803700de02ac03580eb0c2e00c4246802f18aa10ec3328eef000a03942db8128806301bc00c8009028e0192017c00900aa01ac055806f0c2e0be4075802f011e00c461484ab09de154c36f87a704ea04ac32040318c9e1ad2017c00900aa0be403580eb003200bc0da84ab0aa61c4c1b8402f891a10fc61484b10616062200cc08500aa02a405282e300ee0134057800b0012022c0fd801d05fa1bcc37687570dee3c347ff84c3012201b43ed8019077612cc09680211722327a010c0b90011006605480a51212022a005c03f003200bc054800b086201da005c00b003200fc01780a900fe10c43d2804d0c2e1912005c019007e02a401783cf09de00dc00e802100fe10c43ed86f9015e01347ff84fb0202024400580db0462035a010c0a900da13ec218804c8033008400c80ab01b600dc0804021815200fc1ad8363015203cc03180308033006411b81f50c4a02a401f83cf063a162c2a085810b523b6c6f580210ca90066004802f007e028c02b8edb01ce0064030866b118a048418186f30eae15541dd830c80c301a42758066807f00bc1e78009007e026c03780ab006e040406d80610c0601b40668e030f49018604d802f001200fc0fd806f00c202ac01b810101b6015c1e787db0aa603143d380cd01ad0186030806310f1035e31287bb0c120f0c07b8bf6819b02ac0fd84fb068a33442db848500c1031604d8037015604042a080da813700dc04d803f01ae03140548077005e00240fd8f950de619b43708071056e027413a85dd019a329206bc09b0b16035a04dc02f001200fc0fd8f950dde1c443768ecf0de61d5c04d8f8518fa058c06f80ad0b1602e644980da813700fc01b802f001207ec7ca86f30cda1d5c054805f009a040408f812501b6329408d81050a9e14dc2c5809b0bb216fc2ee805b0572107407d81670171037e30b864509de13ec02c403f815200bc004808b00d6005c041801d006e027c30b805f023e049401f86450c8613bc27d84fd052a01640b18f85067a15dc0fc81ff01be044204fcff3013e13bc27d816300b100fe3d287ad0dde1c0c38b8f951f424054693837103f200fc09182910326078a017c14b025e00bc00a414b825e002413280a7012600dc03981010b16036a094c0370b1604a2076c083001207ec076406781ce019a098c38b1d5104a6004812901b502a601b80a880cf01b407d806701f604c2094c1010ea9016e2db85b900b5044609181c2821f12b40ba813d009d042e097802e82133a2c0878e8c819332dc08881090216032474590011d1904467088cb71c46056c0a58d6a820f3a6465f810f1d4102e630b84fb18be12d2039c0e9006e00540398097056e010c05c836f11c6332c38887150e1e16dc09485bf0b7a038408887610e060cdc767825303fa07dc160834d02ce041c2a64073961601ca0a4c25301c101461248050828f0b1c07785b901b504f609e8ea6806b161c01a41439a3639dc1368e3a827f373c0aa8e16827b3aa426c8df2827701d46068bfb152e22144c9413591aa2cfa065c36901961252099c1a50bc104c6036804e825716dc15680528253010c07485b70b72036c07d904680770f4c01d412587a200ea08fc3d5007504761eb803a82370fc401d411588e200ea088c4750075043e1f9803a82170fd401d410987ee00ea083c3bd007504161df803a820711cc01d410187b200ea001c4e9000503ee216800281ef10a400140cd87e22eea060c45d206901462a2803a805f0334074802f027a01e2017c051019a03a4060802e819b033404980f70b6e010c7de8009014610b48818d43077611bc2ec87790eee1d843818ecf0582153207bc35b019a030424940cd80a201e402ac35b00420152039c09300f203042758003008601cc06640f5846e164409240ef83f60b1c2db8dc504a63b040b287630dbd03b60978042819b135c066405ba08e036a004c00900b5038600480e081d700240f0401d8012007201ac0090069018e004806281b7002422a40d7801226fa066c009027d03160048d988183002441d40b9801220d205bc009101d02be0048898815b00245ec40ab80122c7a053c00914f902960048b04813700245bf40978012297a049c009149d02460048abc811b0024517408b801227aa041c009146501de0048b8080e3002460c406f80122d0a035c00913b101960048b4080c300245594057801221f2021c009154d005e0048a08802b00244db400b8542000a004c0370c52134401b800b002a1894024862900ae005401b800b002e18940248629001214a40e485a4801317fc00586250bfa00240218049006e18a461485a4808717f428f8491085a3db2004c63d018e018429784b10356)) (q (ReplayFast.packedGroup 5 0x257a019c01916e500c631d8008805f006455f401f80322df200ec01916e1005e31b80088023006481f400380121334004801f099600440048019002a00c475084cb003e35c40018633002e32fc019801d1a661b3c01c8101131600bc6f980ff024e1a6434f86b10cf600d46e781991ff900d600c8d2b0d9e34cc001812f006900e600c8d2b0d9e34cc6b88033025e000c0178df301fe049c34c869f1eaa19ec0a28dcf006b068473488b3016639dc1ad81eb1b3e38ea017c003075205dc34e8dcf1a36033c07e904a803b005c65f8e1701b2007c6b88033000600746f980ff0d3500760018e17003e005c65f80d91ae200cc1d4801d1b9d005e004801500623a8402f84cb003e35c418780450496093c7748d1b0b32090471d8e771c2e00e406880010a3a24040ec8cd90d0a373c01d80fd035d00460088003002e04c200fc01f005d00c60048eef0996000c4818d9b1d5100be750805f09623a6400280451ef600c46ed824b049e346c1208e171b9e033c71d81431cee00f400081950526336408e8094800700bc01b803f1eae000c77784b1020d000e00484cb003200d470b803f005e3d5c69984ad021e05d40998002807f002401a8e17034205347f3802502320bdc31186090996155c0684035806e00bc65f815b0faa35c4258810d000a3ee477783a9027a0162017c009099a00240178035027e35c402388b71cee011468d8ddb019e373c2588e99007a163c120824b026e000471d8ea103b2336414986c9073a047409c8228806b002426584cd061e058448040318012133480d80b51bb500be00484cb003224140d18e90800f00242cf812f00f20124600800700320eec5b8802f03ea07ec50f80dd00d100be6528068800f0064603804918022dc403c8007143e0adc701900c800f002403c8049180223c42c78c05004607d4103821300f6001a016c4cb001100ae30a861700e9008674e8eab02363a9200cd0f90011005e00b8d391321005e27d84f512e500562c780088027167c004400b820213ec0ac400980163ef4004400b825e02a400580af00120f24020400b801600241e4853f0a7a030c004853f079214f4036908b006e00b407b85870b6a2132005c00b00de002404180430b2e328c03881f51f2a1bcc370866d010e0022005c0090016005c03580150c2e13ec651864505c607d4632400b89d6002400580ab00d213ec2cb80370792328c00981f5216e006423780508033019405586171d8a3bfc3bc80e10dba038a005c0090032028400540198012029c27d85971fe60adc074400b80123e541a18f850b2e1bb415b81631d9e037c0564009801600240548019010a) (ReplayFast.packedGroup 4 0x7400f80230042381c7098cff1bee012c0078d531c35008e01b80451b9633bc6e08da50096003c6a98dd28043000c2248037026e01140aa80231ce6345c6b68e37001e376c6a980208047065401b81370962012c6b08d4d1aa61df444181ca803f373474b8e15096205546b7401d80ba046c6e68e151a3239d471c8195007a0a4c1368c5d022a025200cc037002a30fc2588019000600141f58d63019100660098015018200dc61f84b1005a00640294007806e00bc00e8015005a001c00f81bb0046040401c8013000e2bcc08180030182014470a402397a200b401b8013005e007400f804f0a66001c0dd8ad717b60b840bd810311d6282c16f8780803f25ec027802d006e001c0178999128e14cc0bd82e11242004c4d1810311d6007c0fa83bb0045013e01b802f003a0054016812f14820034003812f037629fc01cc101028237346cb804707d500be01b802f002a267a017c01d002a00b45778075026a001a00ec043003a00e200fc0990e62450a00ec02f002a00b40a0801f003a13ac01b806d0202013c6e640559d16046c7464053821232da008c77d0021013e7778903009d006600c80ca80a300640d4404d8032364a023c0191a65002631180088087006402640418032075201fc01912c100ee00c895c807300644b240358032))) (q (q (ReplayFast.packedGroup 3 0x44a006c12f00922d1c1284007802e18fa002c003006e2402001c049000e0054016812f006e000c0068013002e0014007813b133600d44c5809d1db6246a007c005001e26544c481031fd5003e015800f0a6605ec0088081122d0046299817b002225e40818fe48023040427b8a072252334416f891c800b250c49d893f1282001449e400f808600d401f803b000b04045034003806e0054016800f008e00441f58019000612c47bd80048007000c01b804707d636147748054803300b401b801300a1003e01b8019001e356c0168411008a004c82f85ca801f000c00a8037003204dc02280130482093c125800101aa) (ReplayFast.packedGroup 2 0x2a003c001025e016404480f8800b000409781c101f1000e03a8bfb0066303407889928003004c0018cb502a2053c0638029022e000403e823a8003000c0a88ffb1fce3fd40028007001a0134140827704ca0002006c003029e3fec00b8fe71fea00341288265200a09ec000c0011a2a39b46b58e1101a6)) (q (ReplayFast.packedGroup 1 0xc3f08001025e03e2001c001025e000c47e80f88007000c0008009025e073c002800701f2006c0128027016202ec05e80bf061e230488991090082) (ReplayFast.packedGroup 0 0x31005a005401b80130006152c000812f192e03e2001c049006e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26737 : (runProg 6 (evenMask 217) (s26737,get4 s26737 0) p26737).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h52 h64 h76 h78 h84 h93 h102 h106 h107 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u118 := (R u126 (R u117 (R u102 Z2806 102) 117) 126)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s26737 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4224,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z885 u20 20),(R Z5278 u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1845,(R Z5842 u127 127),Z1845,Z1845⟩,⟨(R u121 Z2957 121),Z7418,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4419 u93 93) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1116,Z5390,Z1116,Z1116⟩,⟨(R u102 Z2058 102),Z6787,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z3372,Z7709,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z395 1),Z4702,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5516 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2426,Z6939,Z2426,Z2426⟩,Z3589⟩,⟨⟨(R u78 Z689 78),(R Z4878 u76 76),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1642,(R Z5652 u127 127),Z1642,Z1642⟩,⟨Z2665,Z7153,Z2665,Z2665⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4266,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z917,Z5298,Z917,Z917⟩,⟨(R (R Z1894 u38 38) u53 53),Z6716,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u121 Z3046 121),Z7463,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),(R Z4479 u107 107),(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R u71 Z1165 71),(R Z5411 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6818,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3422,(R Z7749 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z440,(R (R Z4783 u76 76) u127 127),Z440,Z440⟩,⟨Z1379,(R Z5559 u93 93),Z1379,Z1379⟩,⟨(R u108 Z2486 108),(R Z7003 u31 31),(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3642⟩,⟨⟨(R u71 Z736 71),(R Z4901 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1668 1),Z5691,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 (R u84 Z2711 84) 116),Z7202,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4322,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5326 u127 127),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z6740,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7547,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4600 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1207 u20 20),(R Z5445 u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2209,(R Z6845 u28 28),Z2209,Z2209⟩,Z3472⟩,⟨⟨Z503,(R Z4808 u76 76),Z503,Z503⟩,⟨(R u84 Z1431 84),(R Z5584 u93 93),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7074,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3691⟩,⟨⟨(R Z782 u14 14),Z5216,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z5795 u107 107) u127 127),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2842,(R Z7238 u28 28),Z2842,Z2842⟩,(R Z3982 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4376 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u117 Z1062 117),(R Z5351 u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u71 Z2013 71),Z6758,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3322,Z7612,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z343 7),Z4654,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1239 57),Z5486,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2339,Z6894,Z2339,Z2339⟩,Z3531⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4835 u76 76),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1600 u93 93),(R (R Z5624 u107 107) u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2625,(R Z7118 u28 28),Z2625,Z2625⟩,Z3776⟩,⟨⟨(R u1 Z825 1),Z5239,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1790,Z5818,Z1790,Z1790⟩,⟨(R u116 Z2911 116),Z7273,(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R Z4028 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4232,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z892 84),(R Z5283 u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u108 Z1849 108),(R Z5852 u127 127),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7436,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4438,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1126 u118 118),Z5395,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u102 Z2068 102),Z6794,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z3378,Z7724,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z402 1),Z4722,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1336 u122 122),(R (R Z5523 u93 93) u107 107),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R Z2449 u107 107),(R Z6961 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3595⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4883 u76 76),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1649,(R Z5675 u107 107),Z1649,Z1649⟩,⟨(R u116 Z2697 116),Z7175,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4284,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z938 u20 20),Z5304,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1902 102),Z6720,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z3071,Z7474,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z306 7),Z4490,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1172 71),(R Z5419 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),Z6824,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3428,(R Z7760 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R (R Z4790 u76 76) u107 107),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1388,(R (R Z5565 u93 93) u127 127),Z1388,Z1388⟩,⟨(R u108 Z2498 108),Z7040,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3649⟩,⟨⟨(R u71 Z745 71),Z5195,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1675 1),Z5696,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u117 Z2761 117),Z7208,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4342,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5333 u93 93),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u7 Z1984 7),Z6745,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3301 126),Z7581,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4610 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1215 84),Z5449,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u108 (R u106 Z2279 106) 108),Z6856,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,Z3500⟩,⟨⟨Z519,(R (R Z4814 u76 76) u93 93),Z519,Z519⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z5591,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7082,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3697⟩,⟨⟨(R u78 Z788 78),(R Z5222 u93 93),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5800 u107 107),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u117 Z2852 117),(R (R Z7248 u28 28) u31 31),(R u117 Z2852 117),(R u117 Z2852 117)⟩,(R Z3990 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z4392 u93 93),Z141,Z141⟩,⟨Z1079,Z5357,Z1079,Z1079⟩,⟨(R u71 Z2021 71),Z6764,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3328,Z7624,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z363 71),Z4666,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),Z5497,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6902,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3547⟩,⟨⟨(R Z621 u14 14),(R Z4844 u76 76),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1604 u127 127),Z5629,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2633,Z7123,Z2633,Z2633⟩,Z3783⟩,⟨⟨(R u65 Z845 65),Z5244,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1815 u107 107),Z5823,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u116 Z2922 116),Z7294,(R u116 Z2922 116),(R u116 Z2922 116)⟩,(R Z4041 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4246,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z901 84),Z5287,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1857,(R Z5861 u127 127),Z1857,Z1857⟩,⟨(R u57 Z3021 57),(R (R Z7444 u28 28) u31 31),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z268 u14 14),Z4448,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u7 Z1132 7),Z5400,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u102 Z2072 102),Z6806,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z3385,(R (R Z7736 u28 28) u31 31),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4770 u76 76) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1341,(R Z5527 u93 93),Z1341,Z1341⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6982 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3615⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z4888 u76 76) u127 127),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1653,Z5680,Z1653,Z1653⟩,⟨(R u116 (R u84 Z2702 84) 116),Z7188,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4295,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z943,(R Z5311 u127 127),Z943,Z943⟩,⟨(R u117 Z1914 117),Z6728,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7512 u28 28),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4502,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1186,(R Z5428 u93 93),Z1186,Z1186⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6832,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3441,(R Z7779 u31 31),Z3441,Z3441⟩⟩,⟨⟨(R u78 Z483 78),(R Z4794 u76 76),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1392,(R Z5570 u93 93),Z1392,Z1392⟩,⟨Z2507,Z7045,Z2507,Z2507⟩,Z3658⟩,⟨⟨(R u71 Z751 71),Z5202,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1695 65),Z5705,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7218 u31 31),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3907⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4361,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1017 84),(R (R Z5339 u93 93) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1992 7),Z6750,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3305 126),(R Z7591 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4623,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1222,(R Z5473 u107 107),Z1222,Z1222⟩,⟨(R u108 (R (R Z2293 u76 76) u107 107) 108),Z6864,(R u108 (R (R Z2293 u76 76) u107 107) 108),(R u108 (R (R Z2293 u76 76) u107 107) 108)⟩,Z3506⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4820 u76 76) u93 93),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R Z1473 u31 31) u61 61),Z5596,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7090,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3739⟩,⟨⟨(R u78 Z800 78),(R Z5228 u93 93),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1767,(R (R Z5806 u107 107) u127 127),Z1767,Z1767⟩,⟨(R u117 Z2864 117),(R Z7254 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩,(R Z3998 u76 76)⟩⟩,⟨⟨⟨Z163,(R Z4399 u93 93),Z163,Z163⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5362 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2036,Z6776,Z2036,Z2036⟩,⟨Z3339,(R (R Z7688 u28 28) u31 31),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z367 71),(R Z4672 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1270 121),Z5506,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2402,(R Z6908 u31 31),Z2402,Z2402⟩,Z3566⟩,⟨⟨Z638,(R (R Z4868 u76 76) u107 107),Z638,Z638⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R Z5637 u127 127),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u116 Z2640 116),(R Z7132 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3818⟩,⟨⟨(R u65 Z856 65),Z5250,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1819,Z5830,Z1819,Z1819⟩,⟨(R u57 Z2939 57),(R (R Z7353 u28 28) u31 31),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4197 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4259 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z906 84),Z5292,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u108 Z1862 108),(R Z5872 u127 127),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u57 Z3031 57),(R Z7450 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u78 Z287 78),Z4464,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u7 Z1145 7),Z5406,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2095 57),Z6810,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3412,(R Z7743 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z428 65),(R Z4778 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z5552 u93 93) u107 107),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2463,(R Z6994 u28 28),Z2463,Z2463⟩,Z3620⟩,⟨⟨(R u7 Z716 7),(R (R Z4893 u76 76) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1658,(R Z5686 u127 127),Z1658,Z1658⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7194,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4307,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z958,Z5320,Z958,Z958⟩,⟨(R u102 Z1963 102),Z6735,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u108 Z3116 108),(R Z7524 u28 28),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4590 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1198,Z5437,Z1198,Z1198⟩,⟨Z2204,(R Z6840 u28 28),Z2204,Z2204⟩,⟨Z3447,Z7809,Z3447,Z3447⟩⟩,⟨⟨Z496,(R Z4801 u76 76),Z496,Z496⟩,⟨Z1424,(R Z5575 u93 93),Z1424,Z1424⟩,⟨(R u57 Z2521 57),Z7068,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3666⟩,⟨⟨Z775,(R Z5207 u127 127),Z775,Z775⟩,⟨Z1706,(R Z5790 u107 107),Z1706,Z1706⟩,⟨Z2830,Z7224,Z2830,Z2830⟩,Z3955⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4366 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1046 u53 53),Z5345,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1997 7),(R Z6754 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3318,(R Z7598 u31 31),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z339 7),Z4644,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1226 84),Z5481,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2310,Z6886,Z2310,Z2310⟩,Z3522⟩,⟨⟨Z551,(R (R (R Z4825 u76 76) u93 93) u127 127),Z551,Z551⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z5619 u107 107),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2596,Z7100,Z2596,Z2596⟩,Z3757⟩,⟨⟨(R u1 Z814 1),(R Z5233 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1773,(R Z5814 u107 107),Z1773,Z1773⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7265,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4414 u93 93),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1105,(R Z5385 u107 107),Z1105,Z1105⟩,⟨(R Z2053 u38 38),(R Z6783 u28 28),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z3353,(R Z7694 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z386,Z4686,Z386,Z386⟩,⟨Z1288,(R (R Z5512 u93 93) u107 107),Z1288,Z1288⟩,⟨Z2411,Z6916,Z2411,Z2411⟩,Z3574⟩,⟨⟨(R u78 Z681 78),(R (R Z4873 u76 76) u107 107),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1635,(R Z5642 u127 127),Z1635,Z1635⟩,⟨(R u116 Z2645 116),Z7146,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3827⟩,⟨⟨Z873,Z5255,Z873,Z873⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5837 u127 127),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u57 Z2947 57),Z7406,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4204⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4225,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z887 u20 20),(R Z5279 u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u108 Z1846 108),Z5845,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u121 Z2961 121),Z7420,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4422,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1119,Z5391,Z1119,Z1119⟩,⟨(R u102 Z2059 102),Z6788,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z3373,Z7712,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z396 1),Z4703,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5518 u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2429,Z6941,Z2429,Z2429⟩,Z3591⟩,⟨⟨(R u78 Z690 78),(R Z4880 u76 76),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1643,(R Z5672 u107 107),Z1643,Z1643⟩,⟨(R u116 Z2694 116),Z7155,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4268,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z928,Z5300,Z928,Z928⟩,⟨(R Z1897 u53 53),Z6717,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z3048 121),Z7465,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z4482,(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R u71 Z1167 71),Z5415,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6819 u28 28),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3424,(R Z7751 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z443,(R (R Z4785 u76 76) u93 93),Z443,Z443⟩,⟨Z1384,(R Z5560 u93 93),Z1384,Z1384⟩,⟨(R u108 Z2487 108),(R Z7006 u31 31),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3644⟩,⟨⟨(R u71 Z739 71),(R (R Z4902 u76 76) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1669 1),(R Z5692 u127 127),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u116 (R u84 Z2712 84) 116),Z7204,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4324,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1007 84),(R Z5328 u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),Z6741,(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),Z7558,(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4602 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1209 84),Z5446,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2210 u44 44),(R Z6847 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3475⟩,⟨⟨Z514,(R Z4810 u76 76),Z514,Z514⟩,⟨(R u84 Z1435 84),(R (R Z5586 u93 93) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2547 121),Z7075,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3692⟩,⟨⟨Z783,Z5219,Z783,Z783⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z5796 u107 107),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2843,Z7240,Z2843,Z2843⟩,(R Z3983 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4386 u93 93) u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1070 u93 93),(R Z5354 u107 107),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2016 71),Z6759,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3324,Z7613,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z344 7),Z4655,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1242 57),(R Z5487 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6895,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3534⟩,⟨⟨Z599,(R Z4836 u76 76),Z599,Z599⟩,⟨(R (R Z1601 u93 93) u127 127),Z5625,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2626,Z7120,Z2626,Z2626⟩,Z3778⟩,⟨⟨(R u1 Z827 1),Z5240,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1791,Z5820,Z1791,Z1791⟩,⟨Z2912,Z7275,Z2912,Z2912⟩,(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4235,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z894 84),(R (R Z5284 u107 107) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1851,Z5855,Z1851,Z1851⟩,⟨Z3018,Z7437,Z3018,Z3018⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4442,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1127 u118 118),(R Z5396 u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u102 Z2069 102),Z6795,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z3380,(R (R Z7733 u28 28) u31 31),Z3380,Z3380⟩⟩,⟨⟨(R u1 Z405 1),Z4723,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1337 u122 122),(R Z5524 u93 93),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6964,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3596⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z4884 u76 76),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1650,(R Z5677 u107 107),Z1650,Z1650⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z7178 u28 28),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4286,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z940 u20 20),Z5305,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z6721 u28 28),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7491 u28 28),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),Z4492,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1175 71),(R Z5423 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6826,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3430,(R Z7762 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u78 Z472 78),(R Z4791 u76 76),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1389,(R Z5566 u93 93),Z1389,Z1389⟩,⟨(R u108 Z2499 108),Z7042,(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3651⟩,⟨⟨(R u71 Z746 71),Z5196,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1689 65),(R Z5697 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2764 117),Z7210,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4344,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5334 u93 93),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u7 Z1986 7),Z6747,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3302 126),(R (R Z7588 u28 28) u31 31),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4614 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1219 84),Z5451,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6858,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,Z3501⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4817 u76 76) u93 93) u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z5592,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2560,Z7084,Z2560,Z2560⟩,Z3716⟩,⟨⟨Z794,(R Z5223 u93 93),Z794,Z794⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5802 u107 107),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u117 Z2854 117),(R Z7249 u28 28),(R u117 Z2854 117),(R u117 Z2854 117)⟩,(R (R Z3994 u76 76) u93 93)⟩⟩,⟨⟨⟨Z156,(R Z4394 u93 93),Z156,Z156⟩,⟨Z1082,Z5358,Z1082,Z1082⟩,⟨(R u71 Z2022 71),(R Z6769 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3333,(R Z7633 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z364 71),Z4668,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1253 57),(R Z5498 u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6903,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3550⟩,⟨⟨(R u78 Z626 78),(R Z4846 u76 76),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5630,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2634 u52 52),(R (R Z7128 u28 28) u31 31),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3784⟩,⟨⟨(R u65 Z847 65),Z5245,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1816 u107 107),Z5825,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u116 Z2923 116),Z7313,(R u116 Z2923 116),(R u116 Z2923 116)⟩,(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4247,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z902 84),Z5289,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z5862 u127 127),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u57 Z3022 57),(R Z7445 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z4451,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u7 Z1135 7),Z5401,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2076,Z6807,Z2076,Z2076⟩,⟨Z3386,(R (R Z7738 u28 28) u31 31),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z422 65),(R Z4772 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1355,(R Z5529 u93 93),Z1355,Z1355⟩,⟨Z2454,Z6985,Z2454,Z2454⟩,Z3616⟩,⟨⟨(R u7 Z707 7),(R Z4889 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1654,Z5681,Z1654,Z1654⟩,⟨(R u116 Z2703 116),Z7189,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4304,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z945 84),(R Z5312 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u102 Z1951 102),Z6731,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u116 (R u108 Z3105 108) 116),Z7515,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4506,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1191,(R Z5429 u93 93),Z1191,Z1191⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6834,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3443,(R Z7788 u31 31),Z3443,Z3443⟩⟩,⟨⟨(R u106 (R u78 Z484 78) 106),(R Z4796 u76 76),(R u106 (R u78 Z484 78) 106),(R u106 (R u78 Z484 78) 106)⟩,⟨Z1393,(R (R Z5571 u93 93) u127 127),Z1393,Z1393⟩,⟨(R u57 Z2509 57),Z7046,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3661⟩,⟨⟨Z754,Z5203,Z754,Z754⟩,⟨(R u65 Z1698 65),(R Z5706 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7219,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z3927⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4362,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,Z5340,Z1023,Z1023⟩,⟨(R u7 Z1993 7),Z6751,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3306 126),(R Z7592 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4628,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1223,(R Z5476 u107 107),Z1223,Z1223⟩,⟨Z2295,Z6866,Z2295,Z2295⟩,Z3517⟩,⟨⟨(R Z545 u107 107),(R (R Z4821 u76 76) u93 93),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u126 Z1539 126),(R Z5597 u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7096,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3742⟩,⟨⟨Z804,(R Z5229 u93 93),Z804,Z804⟩,⟨Z1768,(R Z5808 u107 107),Z1768,Z1768⟩,⟨(R Z2876 u127 127),(R Z7256 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z3999 u76 76)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4400 u93 93),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5382 u107 107),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2047,Z6779,Z2047,Z2047⟩,⟨Z3341,(R Z7689 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z368 71),Z4675,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1271 121),(R Z5507 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2403,Z6909,Z2403,Z2403⟩,Z3568⟩,⟨⟨(R Z651 u93 93),(R (R Z4869 u76 76) u107 107),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5638,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2642 116),(R Z7138 u31 31),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3823⟩,⟨⟨Z859,Z5251,Z859,Z859⟩,⟨Z1822,(R Z5831 u127 127),Z1822,Z1822⟩,⟨(R u57 Z2941 57),(R Z7357 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4199 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4263,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z907,Z5293,Z907,Z907⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6713,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u57 Z3032 57),(R Z7452 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),(R Z4466 u127 127),(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨(R u7 Z1148 7),(R Z5407 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2097 57),Z6811,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3413,(R Z7745 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z430 65),(R Z4779 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1365 u28 28),(R (R Z5553 u93 93) u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u46 Z2469 46),(R Z6996 u28 28),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3632⟩,⟨⟨(R u7 Z720 7),(R Z4895 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1659,Z5687,Z1659,Z1659⟩,⟨(R u116 (R u84 Z2708 84) 116),Z7195,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4308,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z969,Z5321,Z969,Z969⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),Z6736,(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z7526 u28 28),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4591 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1202,Z5440,Z1202,Z1202⟩,⟨Z2206,(R Z6841 u28 28),Z2206,Z2206⟩,⟨Z3469,Z7824,Z3469,Z3469⟩⟩,⟨⟨Z497,(R (R Z4804 u76 76) u107 107),Z497,Z497⟩,⟨(R u84 Z1425 84),(R (R Z5576 u93 93) u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7069,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3668⟩,⟨⟨Z777,Z5210,Z777,Z777⟩,⟨Z1712,(R Z5791 u107 107),Z1712,Z1712⟩,⟨Z2832,(R Z7228 u28 28),Z2832,Z2832⟩,Z3963⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4371 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1049 u53 53),Z5346,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2007 71),(R Z6755 u31 31),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3319,Z7605,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z340 7),(R Z4646 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1227 84),Z5482,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2321 u61 61),Z6888,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3524⟩,⟨⟨Z557,(R Z4826 u76 76),Z557,Z557⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5620 u107 107),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u116 Z2602 116),Z7102,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3760⟩,⟨⟨(R u1 Z817 1),(R (R Z5234 u93 93) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1779,(R (R Z5815 u107 107) u127 127),Z1779,Z1779⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7267,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4018 u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4415 u93 93),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1107,(R Z5387 u107 107),Z1107,Z1107⟩,⟨(R Z2054 u38 38),(R Z6784 u31 31),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z3355,(R Z7698 u31 31),Z3355,Z3355⟩⟩,⟨⟨Z387,Z4687,Z387,Z387⟩,⟨Z1296,(R Z5513 u93 93),Z1296,Z1296⟩,⟨Z2413,Z6920,Z2413,Z2413⟩,Z3575⟩,⟨⟨(R u78 Z683 78),(R (R (R Z4875 u76 76) u107 107) u127 127),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1638,Z5645,Z1638,Z1638⟩,⟨(R u116 Z2646 116),Z7149,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3828⟩,⟨⟨Z882,Z5256,Z882,Z882⟩,⟨(R (R Z1842 u44 44) u52 52),Z5838,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7413 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4205⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4226,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z888 u20 20),(R Z5280 u107 107),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u116 Z1847 116),(R Z5846 u127 127),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u121 Z2962 121),Z7427,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4434 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1124 u118 118),Z5392,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2064,Z6790,Z2064,Z2064⟩,⟨Z3375,Z7713,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z398 1),(R Z4706 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1326,(R Z5519 u93 93),Z1326,Z1326⟩,⟨Z2431,Z6943,Z2431,Z2431⟩,Z3593⟩,⟨⟨(R u78 Z692 78),(R Z4881 u76 76),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1644,(R Z5673 u107 107),Z1644,Z1644⟩,⟨(R u116 Z2695 116),Z7158,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4278 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z932,Z5301,Z932,Z932⟩,⟨(R u102 Z1899 102),Z6718,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u121 Z3059 121),Z7469,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4486,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),(R Z5416 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6821,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3425,(R Z7753 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z454,(R Z4786 u76 76),Z454,Z454⟩,⟨Z1385,(R Z5563 u93 93),Z1385,Z1385⟩,⟨Z2489,Z7038,Z2489,Z2489⟩,Z3645⟩,⟨⟨(R u71 Z740 71),(R (R Z4903 u76 76) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1672 1),Z5693,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2713 116),(R Z7205 u28 28),(R u116 Z2713 116),(R u116 Z2713 116)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4334 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1008 84),(R (R Z5331 u93 93) u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1977,Z6742,Z1977,Z1977⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),(R Z7568 u28 28),(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4603 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1210,Z5447,Z1210,Z1210⟩,⟨(R Z2212 u44 44),(R Z6849 u31 31),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3491⟩,⟨⟨Z515,(R Z4811 u76 76),Z515,Z515⟩,⟨(R u84 Z1438 84),(R Z5589 u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2548 121),Z7077,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3694⟩,⟨⟨(R Z784 u14 14),Z5220,(R Z784 u14 14),(R Z784 u14 14)⟩,⟨(R u106 Z1746 106),(R Z5797 u107 107),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2848 u53 53),Z7241,(R Z2848 u53 53),(R Z2848 u53 53)⟩,(R Z3986 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4387 u93 93) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,Z5355,Z1076,Z1076⟩,⟨(R u71 Z2018 71),Z6761,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3325,Z7615,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z361 71),Z4662,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1244 57),Z5488,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6896,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3545⟩,⟨⟨Z615,(R (R Z4837 u76 76) u127 127),Z615,Z615⟩,⟨(R (R Z1602 u93 93) u127 127),Z5626,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2629,Z7121,Z2629,Z2629⟩,Z3780⟩,⟨⟨(R u65 Z840 65),Z5241,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1813 u107 107),Z5821,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2914,Z7278,Z2914,Z2914⟩,(R Z4038 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4236,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z895,Z5285,Z895,Z895⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z5856 u127 127),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u57 Z3019 57),Z7439,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4443,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1128 u118 118),Z5397,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u102 Z2070 102),(R Z6796 u28 28),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z3382,(R (R Z7734 u28 28) u31 31),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z415 65),(R Z4730 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1339 u122 122),(R Z5525 u93 93),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2451 u127 127),(R Z6972 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3613⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4886 u76 76),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1651,(R Z5678 u107 107),Z1651,Z1651⟩,⟨(R u116 Z2700 116),Z7180,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4288,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z941 u20 20),(R Z5306 u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z6724,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7494,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z4494,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1182,(R Z5424 u93 93),Z1182,Z1182⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z6829 u28 28),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3437,(R Z7767 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4792 u76 76),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1390,(R Z5567 u93 93),Z1390,Z1390⟩,⟨Z2500,(R Z7043 u28 28),Z2500,Z2500⟩,Z3654⟩,⟨⟨(R u71 Z748 71),Z5200,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),Z5700,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7212,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4350,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5335 u93 93),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u7 Z1987 7),Z6748,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3303 126),(R Z7589 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4618 u107 107) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1220 84),Z5452,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6860,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,Z3503⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4818 u76 76) u93 93),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z5593,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7085 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3722⟩,⟨⟨(R u78 Z798 78),(R (R Z5226 u93 93) u107 107),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u102 Z1757 102),(R Z5804 u107 107),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u117 Z2855 117),(R Z7250 u28 28),(R u117 Z2855 117),(R u117 Z2855 117)⟩,(R (R Z3995 u76 76) u93 93)⟩⟩,⟨⟨⟨Z159,(R Z4396 u93 93),Z159,Z159⟩,⟨Z1088,Z5360,Z1088,Z1088⟩,⟨(R u71 Z2023 71),Z6771,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3335,(R (R Z7643 u28 28) u31 31),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z365 71),(R Z4670 u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1254 57),Z5501,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u46 (R (R (R Z2370 u14 14) u38 38) u42 42) 46),Z6904,(R u46 (R (R (R Z2370 u14 14) u38 38) u42 42) 46),(R u46 (R (R (R Z2370 u14 14) u38 38) u42 42) 46)⟩,Z3563⟩,⟨⟨(R u78 Z629 78),(R Z4847 u76 76),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1606,(R Z5631 u127 127),Z1606,Z1606⟩,⟨(R Z2635 u52 52),(R Z7129 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3787⟩,⟨⟨(R u65 Z849 65),(R Z5246 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1817 u107 107),Z5826,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2924,(R Z7322 u28 28),Z2924,Z2924⟩,(R (R Z4046 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4249 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z903 84),Z5290,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u108 Z1859 108),Z5866,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z3029 57),(R Z7446 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z270 u38 38),Z4462,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u7 Z1139 7),(R Z5402 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2081,(R Z6808 u28 28),Z2081,Z2081⟩,⟨Z3388,(R (R Z7740 u28 28) u31 31),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z424 65),(R Z4776 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1361,(R Z5530 u93 93),Z1361,Z1361⟩,⟨(R u46 Z2456 46),(R (R Z6992 u28 28) u31 31),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3617⟩,⟨⟨(R u7 Z710 7),(R Z4891 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1655,Z5682,Z1655,Z1655⟩,⟨(R u116 Z2704 116),Z7191,(R u116 Z2704 116),(R u116 Z2704 116)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4305,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z948 84),Z5315,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u102 Z1954 102),Z6733,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u108 Z3107 108),(R (R Z7522 u28 28) u31 31),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u71 Z320 71),Z4508,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1196,Z5431,Z1196,Z1196⟩,⟨Z2200,Z6836,Z2200,Z2200⟩,⟨Z3445,Z7798,Z3445,Z3445⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R Z4797 u76 76),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨Z1421,(R Z5572 u93 93),Z1421,Z1421⟩,⟨(R u57 Z2515 57),Z7048,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3663⟩,⟨⟨Z758,Z5205,Z758,Z758⟩,⟨(R u65 Z1700 65),(R Z5707 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7220,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4363,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1025,(R Z5343 u107 107),Z1025,Z1025⟩,⟨(R u7 Z1995 7),Z6752,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3315 u127 127),(R Z7594 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u7 Z337 7),Z4642,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1224,(R Z5479 u107 107),Z1224,Z1224⟩,⟨(R u46 Z2299 46),Z6875,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3519⟩,⟨⟨Z547,(R (R Z4823 u76 76) u93 93),Z547,Z547⟩,⟨(R u126 Z1541 126),(R Z5617 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7097 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3754⟩,⟨⟨(R Z809 u76 76),(R Z5230 u93 93),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1770,(R Z5809 u107 107),Z1770,Z1770⟩,⟨Z2878,(R Z7258 u31 31),Z2878,Z2878⟩,(R Z4002 u76 76)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4403 u93 93),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5383 u107 107),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2049,Z6780,Z2049,Z2049⟩,⟨Z3351,(R Z7690 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z369 71),Z4684,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1276 121),(R Z5508 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2404,Z6910,Z2404,Z2404⟩,Z3570⟩,⟨⟨(R u78 Z679 78),(R (R Z4870 u76 76) u107 107),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1633,Z5640,Z1633,Z1633⟩,⟨(R u116 Z2643 116),(R Z7140 u31 31),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3824⟩,⟨⟨Z864,Z5252,Z864,Z864⟩,⟨Z1825,Z5835,Z1825,Z1825⟩,⟨(R u57 Z2945 57),(R Z7359 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4264,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z909,Z5295,Z909,Z909⟩,⟨Z1871,Z6714,Z1871,Z1871⟩,⟨(R u57 Z3033 57),(R Z7458 u31 31),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4477 u107 107),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u71 Z1158 71),Z5409,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2099 57),Z6813,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3415,(R Z7747 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z431 65),(R Z4781 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1374,(R (R Z5554 u93 93) u107 107),Z1374,Z1374⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6998 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3633⟩,⟨⟨(R u7 Z723 7),(R Z4896 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1663 1),Z5688,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2709 116),Z7197,(R u116 Z2709 116),(R u116 Z2709 116)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4310 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5324,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R (R u102 Z1972 102) u110 110),Z6737,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u126 Z3203 126),(R Z7532 u31 31),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4594 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1203 u20 20),Z5441,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2207,(R Z6842 u28 28),Z2207,Z2207⟩,⟨Z3470,Z7847,Z3470,Z3470⟩⟩,⟨⟨Z499,(R Z4806 u76 76),Z499,Z499⟩,⟨Z1427,(R Z5579 u93 93),Z1427,Z1427⟩,⟨(R u121 Z2541 121),Z7071,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3689⟩,⟨⟨(R Z779 u14 14),Z5214,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1715,(R Z5793 u107 107),Z1715,Z1715⟩,⟨Z2833,Z7230,Z2833,Z2833⟩,Z3967⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4374 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1053 117),Z5347,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2010 71),Z6756,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3320,Z7607,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z341 7),(R Z4648 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1232,Z5483,Z1232,Z1232⟩,⟨Z2334,Z6890,Z2334,Z2334⟩,Z3528⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4831 u76 76),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1584,(R Z5622 u107 107),Z1584,Z1584⟩,⟨(R (R Z2611 u118 118) u122 122),Z7104,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3763⟩,⟨⟨(R u1 Z819 1),Z5235,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1787,(R (R Z5816 u107 107) u127 127),Z1787,Z1787⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7269,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4022 u76 76)⟩⟩,⟨⟨⟨Z194,(R Z4416 u93 93),Z194,Z194⟩,⟨Z1108,(R Z5388 u107 107),Z1108,Z1108⟩,⟨Z2055,Z6785,Z2055,Z2055⟩,⟨Z3357,Z7705,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z389 1),(R Z4692 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5514 u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2420,(R Z6923 u31 31),Z2420,Z2420⟩,Z3578⟩,⟨⟨(R u78 Z684 78),(R Z4876 u76 76),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1639,(R Z5646 u127 127),Z1639,Z1639⟩,⟨(R u116 Z2647 116),Z7151,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3829⟩,⟨⟨Z883,(R Z5257 u127 127),Z883,Z883⟩,⟨(R (R Z1843 u44 44) u52 52),Z5840,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u121 Z2955 121),Z7415,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4218 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4227,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z891 84),(R Z5282 u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1848,(R Z5851 u127 127),Z1848,Z1848⟩,⟨(R u121 Z2963 121),(R Z7434 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4436 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1125 u118 118),Z5394,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u102 Z2067 102),Z6793,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z3376,Z7715,Z3376,Z3376⟩⟩,⟨⟨(R u1 Z401 1),(R Z4707 u127 127),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1328,(R (R Z5520 u93 93) u127 127),Z1328,Z1328⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6949 u28 28),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3594⟩,⟨⟨(R u78 Z695 78),(R (R Z4882 u76 76) u127 127),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1646,(R Z5674 u107 107),Z1646,Z1646⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7164,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4279 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z935,(R Z5302 u127 127),Z935,Z935⟩,⟨(R u117 (R u102 Z1900 102) 117),Z6719,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7471,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u7 Z305 7),Z4488,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1171 71),(R Z5417 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),Z6822,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3427,(R Z7754 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4787 u76 76),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1386,(R Z5564 u93 93),Z1386,Z1386⟩,⟨(R u108 Z2497 108),Z7039,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3647⟩,⟨⟨(R u71 Z742 71),(R Z5194 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1674 1),Z5695,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u117 Z2758 117),Z7207,(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4340,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5332 u93 93),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u7 Z1981 7),Z6743,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),(R Z7578 u28 28),(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4604 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1212,Z5448,Z1212,Z1212⟩,⟨(R Z2213 u44 44),(R Z6853 u31 31),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3498⟩,⟨⟨Z518,(R (R Z4812 u76 76) u127 127),Z518,Z518⟩,⟨(R Z1443 u76 76),Z5590,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7079,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3696⟩,⟨⟨(R u78 Z787 78),(R Z5221 u127 127),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5799 u107 107),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R Z2849 u53 53),Z7243,(R Z2849 u53 53),(R Z2849 u53 53)⟩,(R Z3988 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4391 u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,Z5356,Z1077,Z1077⟩,⟨(R u71 Z2019 71),Z6763,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3326,Z7617,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z362 71),Z4663,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1245 57),Z5492,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6898,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3546⟩,⟨⟨Z618,(R Z4843 u76 76),Z618,Z618⟩,⟨(R (R Z1603 u93 93) u127 127),Z5627,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2632,Z7122,Z2632,Z2632⟩,Z3782⟩,⟨⟨(R u65 Z843 65),Z5242,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1814,(R Z5822 u127 127),Z1814,Z1814⟩,⟨(R u116 Z2921 116),Z7284,(R u116 Z2921 116),(R u116 Z2921 116)⟩,(R Z4039 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4245,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z897,Z5286,Z897,Z897⟩,⟨(R u108 Z1853 108),Z5860,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u57 Z3020 57),Z7441,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z247,Z4447,Z247,Z247⟩,⟨Z1129,Z5398,Z1129,Z1129⟩,⟨(R u102 Z2071 102),Z6803,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3384,(R (R Z7735 u28 28) u31 31),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z418 65),(R Z4731 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1340 u122 122),(R Z5526 u93 93),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6976,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3614⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4887 u76 76),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1652,(R (R Z5679 u107 107) u127 127),Z1652,Z1652⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7183,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4291,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z942 u20 20),Z5310,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u117 Z1911 117),Z6726,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7502 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4496,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1184,(R Z5425 u93 93),Z1184,Z1184⟩,⟨(R u106 Z2171 106),Z6831,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3439,(R Z7777 u31 31),Z3439,Z3439⟩⟩,⟨⟨(R u106 Z476 106),(R Z4793 u76 76),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1391,(R Z5569 u93 93),Z1391,Z1391⟩,⟨(R Z2504 u110 110),(R Z7044 u31 31),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3656⟩,⟨⟨(R u71 Z749 71),Z5201,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1694 65),(R Z5701 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7217 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4358,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5338 u93 93),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u7 Z1990 7),Z6749,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3304 126),(R Z7590 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z334,(R (R Z4619 u107 107) u127 127),Z334,Z334⟩,⟨(R u84 Z1221 84),(R Z5453 u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 Z2285 108),Z6863,(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3505⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4819 u76 76) u93 93),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5595,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7088,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3735⟩,⟨⟨(R u78 Z799 78),(R Z5227 u93 93),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1765,(R Z5805 u107 107),Z1765,Z1765⟩,⟨(R u117 Z2863 117),(R Z7252 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩,(R (R Z3996 u76 76) u93 93)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4397 u93 93),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5361,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2030,Z6773,Z2030,Z2030⟩,⟨Z3337,(R Z7653 u31 31),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z366 71),(R Z4671 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1265 121),(R Z5502 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2401,(R Z6907 u28 28),Z2401,Z2401⟩,Z3564⟩,⟨⟨(R u78 Z632 78),(R (R Z4848 u76 76) u127 127),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z5632,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R Z2637 u52 52),(R Z7130 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3789⟩,⟨⟨(R u65 Z854 65),(R Z5249 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1818,(R Z5827 u127 127),Z1818,Z1818⟩,⟨(R Z2928 u118 118),Z7346,(R Z2928 u118 118),(R Z2928 u118 118)⟩,Z4191⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4252 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z904 84),(R Z5291 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z5868 u127 127),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u57 Z3030 57),(R Z7448 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z4463,(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨(R u7 Z1141 7),Z5403,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,(R Z6809 u31 31),Z2083,Z2083⟩,⟨Z3390,(R Z7741 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z427 65),(R Z4777 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z5531 u93 93) u127 127),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u46 Z2458 46),(R Z6993 u28 28),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3619⟩,⟨⟨(R u7 Z714 7),(R Z4892 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1657,Z5685,Z1657,Z1657⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z7192 u28 28),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4306,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z952 84),Z5319,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u102 Z1957 102),Z6734,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u116 (R u108 Z3114 108) 116),(R Z7523 u28 28),(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4510 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1197,Z5435,Z1197,Z1197⟩,⟨Z2202,(R (R Z6839 u28 28) u31 31),Z2202,Z2202⟩,⟨Z3446,Z7800,Z3446,Z3446⟩⟩,⟨⟨Z493,(R (R Z4798 u76 76) u127 127),Z493,Z493⟩,⟨(R u84 Z1422 84),(R Z5574 u93 93),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u57 Z2516 57),Z7050,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3665⟩,⟨⟨Z764,Z5206,Z764,Z764⟩,⟨(R u65 Z1701 65),(R Z5789 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2825,Z7222,Z2825,Z2825⟩,Z3947⟩⟩,⟨⟨⟨Z88,Z4364,Z88,Z88⟩,⟨Z1044,Z5344,Z1044,Z1044⟩,⟨(R u7 Z1996 7),Z6753,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3317,(R Z7596 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z338 7),Z4643,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1225 84),(R (R Z5480 u107 107) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u46 Z2302 46),Z6884,(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3521⟩,⟨⟨Z548,(R (R Z4824 u76 76) u93 93),Z548,Z548⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5618 u107 107),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u116 Z2589 116),Z7099,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3756⟩,⟨⟨Z811,(R Z5232 u93 93),Z811,Z811⟩,⟨Z1771,(R (R Z5810 u107 107) u127 127),Z1771,Z1771⟩,⟨Z2888,(R Z7262 u31 31),Z2888,Z2888⟩,(R Z4004 u76 76)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4411 u93 93),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1104,(R Z5384 u107 107),Z1104,Z1104⟩,⟨(R Z2052 u38 38),Z6782,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3352,(R Z7692 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z370 71),Z4685,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1277 121),(R Z5509 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2407,Z6912,Z2407,Z2407⟩,Z3572⟩,⟨⟨(R u78 Z680 78),(R (R Z4871 u76 76) u107 107),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1634,Z5641,Z1634,Z1634⟩,⟨(R u116 Z2644 116),Z7145,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3826⟩,⟨⟨Z871,Z5253,Z871,Z871⟩,⟨Z1831,(R Z5836 u127 127),Z1831,Z1831⟩,⟨(R u57 Z2946 57),(R Z7401 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4203⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4265,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z915,(R Z5297 u127 127),Z915,Z915⟩,⟨(R Z1893 u38 38),Z6715,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z3034 57),Z7461,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4478 u107 107),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u71 Z1163 71),Z5410,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2105 u42 42),Z6815,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3417,(R Z7748 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z436,(R Z4782 u76 76),Z436,Z436⟩,⟨Z1378,(R (R Z5557 u93 93) u107 107),Z1378,Z1378⟩,⟨(R u108 Z2485 108),(R Z7002 u31 31),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3635⟩,⟨⟨(R u71 Z733 71),(R (R Z4897 u76 76) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1666 1),Z5690,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7199,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4311 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5325,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),(R Z6738 u28 28),(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,⟨(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),Z7541,(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4595 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1205 u20 20),(R Z5442 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2208,(R Z6843 u28 28),Z2208,Z2208⟩,Z3471⟩,⟨⟨Z500,(R Z4807 u76 76),Z500,Z500⟩,⟨(R u84 Z1429 84),(R (R Z5580 u93 93) u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 Z2542 121),(R Z7072 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3690⟩,⟨⟨(R Z780 u14 14),Z5215,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1728,(R Z5794 u107 107),Z1728,Z1728⟩,⟨Z2834,Z7231,Z2834,Z2834⟩,(R Z3971 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4375 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1056 117),Z5350,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2012 71),Z6757,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3321,Z7609,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z342 7),Z4650,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1235,Z5485,Z1235,Z1235⟩,⟨Z2336,Z6893,Z2336,Z2336⟩,Z3530⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4833 u76 76),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1585,(R Z5623 u107 107),Z1585,Z1585⟩,⟨Z2613,Z7110,Z2613,Z2613⟩,Z3775⟩,⟨⟨(R u1 Z823 1),(R Z5238 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1788,Z5817,Z1788,Z1788⟩,⟨(R u116 Z2910 116),Z7271,(R u116 Z2910 116),(R u116 Z2910 116)⟩,(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4418 u93 93) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1110,(R (R Z5389 u107 107) u127 127),Z1110,Z1110⟩,⟨(R u102 Z2057 102),Z6786,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨Z3359,Z7707,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z392 1),Z4699,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5515 u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2423,(R Z6936 u28 28),Z2423,Z2423⟩,Z3579⟩,⟨⟨(R u78 Z686 78),(R Z4877 u76 76),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1641,Z5650,Z1641,Z1641⟩,⟨(R u116 Z2648 116),Z7152,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3830⟩,⟨⟨Z884,(R Z5277 u107 107),Z884,Z884⟩,⟨(R (R Z1844 u44 44) u52 52),Z5841,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u121 Z2956 121),Z7416,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4221⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26737 ok26737)
