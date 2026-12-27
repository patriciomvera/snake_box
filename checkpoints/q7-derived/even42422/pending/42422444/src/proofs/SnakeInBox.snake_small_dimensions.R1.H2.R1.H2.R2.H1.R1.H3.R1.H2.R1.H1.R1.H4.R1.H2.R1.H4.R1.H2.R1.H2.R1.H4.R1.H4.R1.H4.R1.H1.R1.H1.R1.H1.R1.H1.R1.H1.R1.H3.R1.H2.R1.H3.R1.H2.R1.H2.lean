import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s23270 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8634085118581622439964) (lf 155653) (lf 155653)) (node (lf 8633913991695816810634) (lf 14227783764) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 6241820741) (lf 1044936278686892054) (lf 6241820741) (lf 6241820741)) (lf 3162371)) (node (node (lf 1155085) (lf 119853479051304) (lf 1155085) (lf 1155085)) (node (lf 105564995944592) (lf 1103509462121775126) (lf 105564995944592) (lf 105564995944592)) (node (lf 53332690034767) (lf 909828290939273254) (lf 53332690034767) (lf 53332690034767)) (lf 3244337)) (node (node (lf 954848892909928580) (lf 6711328820) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115557171377) (lf 6494001586253917896712) (lf 106115557171377) (lf 106115557171377)) (lf 66527500754985) (lf 3359091)) (node (node (lf 1297089473536049180) (lf 1035951066443415606) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 58829979623499) (lf 7674584201973245181964) (lf 58829979623499) (lf 58829979623499)) (lf 1859795) (lf 1053965467436007520))) (node (node (node (lf 1597575) (lf 1116987273641295912) (lf 1597575) (lf 1597575)) (node (lf 97318390292621) (lf 119853479051350) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232641372183) (lf 7453250302382673575962) (lf 52232641372183) (lf 52232641372183)) (lf 3195149)) (node (node (lf 647215) (lf 954857684640104492) (lf 647215) (lf 647215)) (node (lf 34638307581975) (lf 1103492970789290026) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025212113) (lf 7453277332776530870314) (lf 123710025212113) (lf 123710025212113)) (lf 3522875)) (node (node (lf 50031738724379) (lf 622644) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161600707) (lf 8560081958509419560968) (lf 14161600707) (lf 14161600707)) (lf 109412288167125515646877738) (lf 3473789)) (node (node (lf 8338730055520019054755) (lf 8265123232001670463546) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 100344827939109294114897932) (lf 8781559983183671934988) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7986667575) (lf 981870486713860124))) (node (node (node (lf 2483200005) (lf 5771804712) (lf 2483200005) (lf 2483200005)) (node (lf 1433647) (lf 14630551642) (lf 1433647) (lf 1433647)) (node (lf 104576584825608357357961290) (lf 7305676355290286866468) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3227927)) (node (node (lf 9731940489) (lf 94563771973676) (lf 9731940489) (lf 9731940489)) (node (lf 105015911276715) (lf 1103509466014089296) (lf 105015911276715) (lf 105015911276715)) (node (lf 15772442787) (lf 7674755358550294872112) (lf 15772442787) (lf 15772442787)) (lf 3342663)) (node (node (lf 1286173) (lf 15033172020) (lf 1286173) (lf 1286173)) (node (lf 5839118407) (lf 5534689831825006821388) (lf 5839118407) (lf 5839118407)) (lf 7315497005) (lf 119856096297000)) (node (node (lf 88859811120685952352403462) (lf 126456722931776) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040730831) (lf 7453250299084138692628) (lf 16040730831) (lf 16040730831)) (lf 1007709) (lf 1008892084880834588))) (node (node (node (lf 581639) (lf 119852807847976) (lf 581639) (lf 581639)) (node (lf 12819226795) (lf 1103472077786349576) (lf 12819226795) (lf 12819226795)) (node (lf 6241869901) (lf 7453367401470543560740) (lf 6241869901) (lf 6241869901)) (lf 3227943)) (node (node (lf 12013723795) (lf 1116987273641639980) (lf 12013723795) (lf 12013723795)) (node (lf 35738356244535) (lf 7674521149379438624776) (lf 35738356244535) (lf 35738356244535)) (node (lf 131407277777095) (lf 8560226106682844512324) (lf 131407277777095) (lf 131407277777095)) (lf 3514795)) (node (node (lf 778271) (lf 128649974612022) (lf 778271) (lf 778271)) (node (lf 7047094343) (lf 7305586270103599759372) (lf 7047094343) (lf 7047094343)) (lf 974947) (lf 116557561364556)) (node (node (lf 10920940892388331929636) (lf 119853479051340) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 123159329751184) (lf 828747003898052630) (lf 123159329751184) (lf 123159329751184)) (lf 17248805055) (lf 1008892084881031196)))) (node (node (node (node (lf 286731) (lf 128653330300956) (lf 286731) (lf 286731)) (node (lf 26941055131661) (lf 8634058127770183745620) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510330785989) (lf 7674737329858134196246) (lf 121510330785989) (lf 121510330785989)) (lf 3260675)) (node (node (lf 9887797121270128132100) (lf 1053965465221333032) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3557187603) (lf 1103478676735262756) (lf 3557187603) (lf 3557187603)) (node (lf 123710025195727) (lf 7305793449980110340134) (lf 123710025195727) (lf 123710025195727)) (lf 3424565)) (node (node (lf 84023517546408279781031942) (lf 954865381221548084) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1153027620096901296) (lf 7453232278088559411208) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 8121032745) (lf 3252619)) (node (node (lf 2885984291) (lf 819254) (lf 2885984291) (lf 2885984291)) (node (lf 129207314800843) (lf 7453277316283856453644) (lf 129207314800843) (lf 129207314800843)) (lf 991349) (lf 1138788))) (node (node (node (lf 1335443) (lf 116553870114856) (lf 1335443) (lf 1335443)) (node (lf 130303739125901) (lf 1053965465221333078) (lf 130303739125901) (lf 130303739125901)) (node (lf 794711) (lf 7453376403172240179226) (lf 794711) (lf 794711)) (lf 3162383)) (node (node (lf 1302673) (lf 11543150636) (lf 1302673) (lf 1302673)) (node (lf 11437512784544503578646) (lf 1103490772168654896) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1153045214564942032) (lf 7305793452179133595690) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3277119)) (node (node (lf 85232590957989897477251082) (lf 1053958868151468084) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1613893) (lf 7674701293364533772296) (lf 1613893) (lf 1613893)) (lf 131407411765419) (lf 85771235426332)) (node (node (lf 55528357437477) (lf 123157785346106) (lf 55528357437477) (lf 55528357437477)) (node (lf 6376005711) (lf 6125012668180596998164) (lf 6376005711) (lf 6376005711)) (lf 2039929) (lf 10469310492))) (node (node (node (lf 11074084997) (lf 128649974431784) (lf 11074084997) (lf 11074084997)) (node (lf 7449485359) (lf 15033204832) (lf 7449485359) (lf 7449485359)) (node (lf 122610379350171) (lf 7010555471708161441828) (lf 122610379350171) (lf 122610379350171)) (lf 3195163)) (node (node (lf 14026940553) (lf 11543347244) (lf 14026940553) (lf 14026940553)) (node (lf 855787295844221098) (lf 6272523563778688778248) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 107598678058756990325784612) (lf 909834889216999492) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3490125)) (node (node (lf 1946329101) (lf 15704342580) (lf 1946329101) (lf 1946329101)) (node (lf 56630687883331) (lf 6272559594774731063308) (lf 56630687883331) (lf 56630687883331)) (lf 1648378493627318318) (lf 116557561364532)) (node (node (lf 126455515504774) (lf 1008922871206674508) (lf 126455515504774) (lf 126455515504774)) (node (lf 14966972615) (lf 7453340371076686266388) (lf 14966972615) (lf 14966972615)) (lf 2105581) (lf 85767007682588))) (node (node (node (lf 1630343) (lf 622632) (lf 1630343) (lf 1630343)) (node (lf 16040583343) (lf 1103490769484300296) (lf 16040583343) (lf 16040583343)) (node (lf 6510321693) (lf 7674755351953225105444) (lf 6510321693) (lf 6510321693)) (lf 3408169)) (node (node (lf 7748434236364146507923) (lf 8634085127377715462188) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953575611) (lf 7453178234893030866952) (lf 12953575611) (lf 12953575611)) (node (lf 131407143526599) (lf 8191291228506517274698) (lf 131407143526599) (lf 131407143526599)) (lf 3506533)) (node (node (lf 4228112407) (lf 116554944118838) (lf 4228112407) (lf 4228112407)) (node (lf 7047012361) (lf 6272586616372495335436) (lf 7047012361) (lf 7047012361)) (lf 1007667) (lf 9328951372)) (node (node (lf 90067113590792198824411146) (lf 1053965465221333068) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107603027) (lf 6493992586751244533782) (lf 6107603027) (lf 6107603027)) (lf 16040845503) (lf 954848888681562140)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864785690750451752) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403964941) (lf 123159530176596) (lf 59926403964941) (lf 59926403964941)) (node (lf 1098999269653364932) (lf 6493992588950267789338) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3449251)) (node (node (lf 95118293049477) (lf 819240) (lf 95118293049477) (lf 95118293049477)) (node (lf 102266595197074) (lf 909817292534661156) (lf 102266595197074) (lf 102266595197074)) (node (lf 14967070927) (lf 7674737338654227218470) (lf 14967070927) (lf 14967070927)) (lf 3359031)) (node (node (lf 12416376969) (lf 105558217064500) (lf 12416376969) (lf 12416376969)) (node (lf 5570601027) (lf 7010528434717234380808) (lf 5570601027) (lf 5570601027)) (lf 16644907238) (lf 3449251)) (node (node (lf 11476967587) (lf 105565599039546) (lf 11476967587) (lf 11476967587)) (node (lf 1053962173398212746) (lf 7453340366678639755276) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 2040053) (lf 16644137080))) (node (node (node (lf 1089541) (lf 6711312424) (lf 1089541) (lf 1089541)) (node (lf 103915460010125) (lf 819286) (lf 103915460010125) (lf 103915460010125)) (node (lf 8120967253) (lf 828753601907441700) (lf 8120967253) (lf 8120967253)) (lf 3293455)) (node (node (lf 1433739) (lf 1035922479140749356) (lf 1433739) (lf 1433739)) (node (lf 1531963) (lf 111063023444042) (lf 1531963) (lf 1531963)) (node (lf 6913040483) (lf 8560199070791429079082) (lf 6913040483) (lf 6913040483)) (lf 3440961)) (node (node (lf 102814874558611) (lf 6711590964) (lf 102814874558611) (lf 102814874558611)) (node (lf 6778691653) (lf 7453376393276635529224) (lf 6778691653) (lf 6778691653)) (lf 1062978719843958954) (lf 954848892238331932)) (node (node (lf 11544076450) (lf 136351925076026) (lf 11544076450) (lf 11544076450)) (node (lf 7449731147) (lf 7305604288900155785236) (lf 7449731147) (lf 7449731147)) (lf 1153058410315284712) (lf 7822194192156302082076))) (node (node (node (lf 13221601413) (lf 954865381221548072) (lf 13221601413) (lf 13221601413)) (node (lf 4228243495) (lf 136354475212896) (lf 4228243495) (lf 4228243495)) (node (lf 999920078253867210) (lf 7674638258362913259556) (lf 999920078253867210) (lf 999920078253867210)) (lf 3326235)) (node (node (lf 1812111379) (lf 8634031084182186917932) (lf 1812111379) (lf 1812111379)) (node (lf 12953559227) (lf 7453115184498247565320) (lf 12953559227) (lf 12953559227)) (node (lf 61029942616135) (lf 1044949475108126800) (lf 61029942616135) (lf 61029942616135)) (lf 3227993)) (node (node (lf 990878240020267148) (lf 102261292744758) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 126457193447558) (lf 7231790286609372577804) (lf 126457193447558) (lf 126457193447558)) (lf 16040943847) (lf 1138740)) (node (node (lf 57727112241189) (lf 1117009263874179148) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436465229) (lf 7453376399873705295892) (lf 5436465229) (lf 5436465229)) (lf 2007261) (lf 1008892084880850972))) (node (node (node (lf 106507) (lf 116554944118824) (lf 106507) (lf 106507)) (node (lf 1369129474381430828) (lf 1103509461182251016) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 15101305051) (lf 6494019617145101828134) (lf 15101305051) (lf 15101305051)) (lf 3244331)) (node (node (lf 10182836931262867980292) (lf 1116987273641754668) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12819325087) (lf 828752500516749320) (lf 12819325087) (lf 12819325087)) (lf 135805189808295) (lf 3441003)) (node (node (lf 12819095707) (lf 123151745466422) (lf 12819095707) (lf 12819095707)) (node (lf 860229) (lf 7231817308207136849932) (lf 860229) (lf 860229)) (lf 111830139851395718072385586) (lf 1008922874092453972)) (node (node (lf 102816082665643) (lf 819276) (lf 102816082665643) (lf 102816082665643)) (node (lf 102157552558725185994768402) (lf 8560027923010472411158) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 140753462083774) (lf 9150539909450900865052)))) (node (node (node (node (lf 1335429) (lf 1008900880973791272) (lf 1335429) (lf 1335429)) (node (lf 11068532859376786292748) (lf 1117009263874310228) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1098999269653250196) (lf 828753601236353050) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3227913)) (node (node (lf 774704907479523466) (lf 16643981352) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11363716796102272647188) (lf 909818392046288934) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6510338129) (lf 8781559997477323096102) (lf 6510338129) (lf 6510338129)) (lf 3359035)) (node (node (lf 12349259924) (lf 119852807847988) (lf 12349259924) (lf 12349259924)) (node (lf 13624713411) (lf 7231916385199915925512) (lf 13624713411) (lf 13624713411)) (lf 61030076604459) (lf 3375485)) (node (node (lf 12013854883) (lf 8043735281518988918842) (lf 12013854883) (lf 12013854883)) (node (lf 42336231399437) (lf 7453376395475658784780) (lf 42336231399437) (lf 42336231399437)) (lf 8121147479) (lf 864776894657396764))) (node (node (node (lf 4630585349) (lf 102258474139688) (lf 4630585349) (lf 4630585349)) (node (lf 8707655931444491223180) (lf 1008926170010091610) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1794139) (lf 7674593222366639472676) (lf 1794139) (lf 1794139)) (lf 3227925)) (node (node (lf 1433759) (lf 8633913990591875072044) (lf 1433759) (lf 1433759)) (node (lf 11585104751532957909018) (lf 909831586588475454) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15772475619) (lf 7305793455477668479024) (lf 15772475619) (lf 15772475619)) (lf 3211591)) (node (node (lf 6862900449933387776138) (lf 1008926169741606964) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13222035588) (lf 8191264170624869285896) (lf 13222035588) (lf 13222035588)) (lf 7315742797) (lf 1053928084040663068)) (node (node (lf 1368103) (lf 12885606464) (lf 1368103) (lf 1368103)) (node (lf 100949364644900102929465414) (lf 7453223277486374420500) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1007723) (lf 94568469331996))) (node (node (node (lf 7231862348606289805445) (lf 954868679756480552) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879702695) (lf 136354877866086) (lf 11879702695) (lf 11879702695)) (node (lf 999919527894007962) (lf 1044936279626416164) (lf 999919527894007962) (lf 999919527894007962)) (lf 3277089)) (node (node (lf 10134659219) (lf 1008900880974135340) (lf 10134659219) (lf 10134659219)) (node (lf 12953559197) (lf 6124994647185017716744) (lf 12953559197) (lf 12953559197)) (node (lf 131407277777123) (lf 7453376422963449479230) (lf 131407277777123) (lf 131407277777123)) (lf 3490139)) (node (node (lf 990895282651824268) (lf 1116998268757737526) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 581701) (lf 8191020978444014092300) (lf 581701) (lf 581701)) (lf 1076488969238724782) (lf 123154631229494)) (node (node (lf 26940786647049) (lf 128649974693964) (lf 26940786647049) (lf 26940786647049)) (node (lf 15034097870) (lf 8781559987581718446100) (lf 15034097870) (lf 15034097870)) (lf 1810621) (lf 8043618171436002656284))) (node (node (node (lf 1155211) (lf 123151745466408) (lf 1155211) (lf 1155211)) (node (lf 864788446912544912) (lf 909804098395127820) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101304989) (lf 7453277330577507614758) (lf 15101304989) (lf 15101304989)) (lf 3457325)) (node (node (lf 10537312389) (lf 102258474139700) (lf 10537312389) (lf 10537312389)) (node (lf 175926223028272) (lf 7453223270889304653832) (lf 175926223028272) (lf 175926223028272)) (lf 9076870067985174806694) (lf 3285391)) (node (node (lf 14966841503) (lf 704566) (lf 14966841503) (lf 14966841503)) (node (lf 663561) (lf 6272631652368769122316) (lf 663561) (lf 663561)) (lf 2007219) (lf 136348502523990)) (node (node (lf 129205167038635) (lf 16643981388) (lf 129205167038635) (lf 129205167038635)) (node (lf 14698569923) (lf 7453250300183650320406) (lf 14698569923) (lf 14698569923)) (lf 2105537) (lf 981870487385358364))))) (node (node (node (node (node (lf 286725) (lf 123155772080156) (lf 286725) (lf 286725)) (node (lf 8633913991695749628042) (lf 1117009263874195540) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6241820693) (lf 7453340372176197894166) (lf 6241820693) (lf 6241820693)) (lf 3187075)) (node (node (lf 42334217805837) (lf 1053962166686400552) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466419) (lf 765696606900404250) (lf 1466419) (lf 1466419)) (node (lf 52232909938767) (lf 936849888703545382) (lf 52232909938767) (lf 52232909938767)) (lf 3309873)) (node (node (lf 10256632915856606773254) (lf 126450682740788) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9445602264933595545776) (lf 828753600028393480) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 8121032805) (lf 3391859)) (node (node (lf 158336117375006) (lf 15033172022) (lf 158336117375006) (lf 158336117375006)) (node (lf 99740291233317385788735498) (lf 8560027917512914272268) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1859763) (lf 15033491552))) (node (node (node (lf 1204363) (lf 3624304680) (lf 1204363) (lf 1204363)) (node (lf 130304007577771) (lf 1053962166686400598) (lf 130304007577771) (lf 130304007577771)) (node (lf 6510272597) (lf 7453277323980437848090) (lf 6510272597) (lf 6510272597)) (lf 3244301)) (node (node (lf 9961593105864873558022) (lf 94563771777068) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 65425170161703) (lf 909820591472197674) (lf 65425170161703) (lf 65425170161703)) (node (lf 141302345490641) (lf 909828291207708714) (lf 141302345490641) (lf 141302345490641)) (lf 3162431)) (node (node (lf 50031738740763) (lf 116554004594740) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235342531) (lf 909828288926007304) (lf 15235342531) (lf 15235342531)) (lf 130307900137643) (lf 3506557)) (node (node (lf 1351717) (lf 981886980059775034) (lf 1351717) (lf 1351717)) (node (lf 1695823) (lf 5682272796012252938260) (lf 1695823) (lf 1695823)) (lf 2040055) (lf 1008892084880736284))) (node (node (node (lf 4630683653) (lf 123151745204264) (lf 4630683653) (lf 4630683653)) (node (lf 3288719403) (lf 9150639022727563657306) (lf 3288719403) (lf 3288719403)) (node (lf 104576584825608357357961242) (lf 7453250307880231714852) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3277079)) (node (node (lf 11879456909) (lf 981879282807177260) (lf 11879456909) (lf 11879456909)) (node (lf 105015911276699) (lf 5460866824533992112136) (lf 105015911276699) (lf 105015911276699)) (node (lf 59930162520101) (lf 8191264192615101841456) (lf 59930162520101) (lf 59930162520101)) (lf 3195211)) (node (node (lf 1946378261) (lf 819252) (lf 1946378261) (lf 1946378261)) (node (lf 6912860231) (lf 5682263784414951669772) (lf 6912860231) (lf 6912860231)) (lf 15906726061) (lf 1105960)) (node (node (lf 95668720124038) (lf 128655746220096) (lf 95668720124038) (lf 95668720124038)) (node (lf 13893198023) (lf 7453277320681902964756) (lf 13893198023) (lf 13893198023)) (lf 893021) (lf 85768618278940))) (node (node (node (lf 1122439) (lf 123151745384488) (lf 1122439) (lf 1122439)) (node (lf 16040452267) (lf 1103473177297993736) (lf 16040452267) (lf 16040452267)) (node (lf 6241869853) (lf 7674728330355460833316) (lf 6241869853) (lf 6241869853)) (lf 3260711)) (node (node (lf 14161207443) (lf 8634058105779951190060) (lf 14161207443) (lf 14161207443)) (node (lf 96111964126363120197550110) (lf 6051225685288554807304) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 131407277777063) (lf 8191264204709729747014) (lf 131407277777063) (lf 131407277777063)) (lf 3391845)) (node (node (lf 2080595991) (lf 622646) (lf 2080595991) (lf 2080595991)) (node (lf 5436399625) (lf 7453160222693544607756) (lf 5436399625) (lf 5436399625)) (lf 974899) (lf 9328836684)) (node (node (lf 10920940892388331913224) (lf 1053962166686400588) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 15034097808) (lf 7453178242589612261398) (lf 15034097808) (lf 15034097808)) (lf 16577847519) (lf 85768618475548)))) (node (node (node (node (lf 548875) (lf 136349911810076) (lf 548875) (lf 548875)) (node (lf 59926672416811) (lf 119860995244116) (lf 59926672416811) (lf 59926672416811)) (node (lf 121510330785941) (lf 7674755344256643710998) (lf 121510330785941) (lf 121510330785941)) (lf 3285391)) (node (node (lf 9887797121271134789642) (lf 15033172008) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 3959873587) (lf 792723702625468452) (lf 3959873587) (lf 3959873587)) (node (lf 15101321435) (lf 7453367402570055188518) (lf 15101321435) (lf 15101321435)) (lf 3473717)) (node (node (lf 86871553228934) (lf 981886979388424244) (lf 86871553228934) (lf 86871553228934)) (node (lf 1597507) (lf 7674593206973476683784) (lf 1597507) (lf 1597507)) (lf 16644907238) (lf 3375481)) (node (node (lf 2886000675) (lf 15704342582) (lf 2886000675) (lf 2886000675)) (node (lf 129207314768067) (lf 882806691430170636) (lf 129207314768067) (lf 129207314768067)) (lf 958565) (lf 15435874315))) (node (node (node (lf 1597587) (lf 5771788328) (lf 1597587) (lf 1597587)) (node (lf 97318390243469) (lf 15033172054) (lf 97318390243469) (lf 97318390243469)) (node (lf 8120967255) (lf 7674755346455666966554) (lf 8120967255) (lf 8120967255)) (lf 3211535)) (node (node (lf 1433745) (lf 1116987273641361452) (lf 1433745) (lf 1433745)) (node (lf 11437512780695877238806) (lf 1103496269726875696) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 140752589668560) (lf 7453376411968333201450) (lf 140752589668560) (lf 140752589668560)) (lf 3309887)) (node (node (lf 85232590957989897410068490) (lf 14227767348) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 46734412128323) (lf 7305793433487435923464) (lf 46734412128323) (lf 46734412128323)) (lf 1071986469458690250) (lf 85771235524636)) (node (node (lf 55528894308389) (lf 1053944574500438074) (lf 55528894308389) (lf 55528894308389)) (node (lf 7449747535) (lf 6272586620770541846548) (lf 7449747535) (lf 7449747535)) (lf 1693419988264583272) (lf 1116978477548240924))) (node (node (node (lf 13221568645) (lf 442408) (lf 13221568645) (lf 13221568645)) (node (lf 3154468903) (lf 126458870415456) (lf 3154468903) (lf 3154468903)) (node (lf 122610245066955) (lf 7231916400593078714404) (lf 122610245066955) (lf 122610245066955)) (lf 3244315)) (node (node (lf 14027202705) (lf 954857684774584364) (lf 14027202705) (lf 14027202705)) (node (lf 855787295844221082) (lf 6493884492663606050824) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 107598678076771388835266596) (lf 1044943977549987910) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3457359)) (node (node (lf 121506572230797) (lf 16643981364) (lf 121506572230797) (lf 121506572230797)) (node (lf 98531217821735768159698950) (lf 6493920523659648335884) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 13503516619794991923246) (lf 119856096297012)) (node (node (lf 1035923583015338118) (lf 116554944118860) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714439) (lf 7305793440084505690132) (lf 16040714439) (lf 16040714439)) (lf 2105565) (lf 954848888547098652))) (node (node (node (lf 1122313) (lf 116554004594728) (lf 1122313) (lf 1122313)) (node (lf 1450033) (lf 909801899371872264) (lf 1450033) (lf 1450033)) (node (lf 6241820749) (lf 8191264186018032074788) (lf 6241820749) (lf 6241820749)) (lf 3457321)) (node (node (lf 1220629) (lf 123156845821996) (lf 1220629) (lf 1220629)) (node (lf 12953575599) (lf 6125057697579801018376) (lf 12953575599) (lf 12953575599)) (node (lf 127008828350631) (lf 8781695128555888640080) (lf 127008828350631) (lf 127008828350631)) (lf 3539301)) (node (node (lf 6375596055) (lf 1035944469373550646) (lf 6375596055) (lf 6375596055)) (node (lf 663621) (lf 6493947545257412608012) (lf 663621) (lf 663621)) (lf 811091) (lf 128652189450316)) (node (node (lf 90068884478223274941366282) (lf 15033172044) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5704933443) (lf 7231862349700968775702) (lf 5704933443) (lf 5704933443)) (lf 140753999085790) (lf 8265096193911231774748)))) (node (node (node (node (lf 1106053) (lf 94563100622888) (lf 1106053) (lf 1106053)) (node (lf 26941055082509) (lf 9150593983432754987092) (lf 26941055082509) (lf 26941055082509)) (node (lf 1098999269653364884) (lf 7231862351899992031258) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3547567)) (node (node (lf 6346382602072256233604) (lf 136347495727144) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1387137825643986964) (lf 909817292937314340) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14967070879) (lf 7674755353052736733222) (lf 14967070879) (lf 14967070879)) (lf 3408183)) (node (node (lf 12416360585) (lf 12885426228) (lf 12416360585) (lf 12416360585)) (node (lf 5033746499) (lf 7231889363602151653384) (lf 5033746499) (lf 5033746499)) (lf 16644907238) (lf 3539321)) (node (node (lf 12013838499) (lf 981886979388571706) (lf 12013838499) (lf 12013838499)) (node (lf 8634058124478159274122) (lf 7305793435686459179020) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2007253) (lf 774704900767809564))) (node (node (node (lf 872488965) (lf 126450682724392) (lf 872488965) (lf 872488965)) (node (lf 130303739076749) (lf 15704342614) (lf 130303739076749) (lf 130303739076749)) (node (lf 991317) (lf 7010510435711887654948) (lf 991317) (lf 991317)) (lf 3326223)) (node (node (lf 1695883) (lf 11543167020) (lf 1695883) (lf 1695883)) (node (lf 34638576050203) (lf 134705745166440) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181475939) (lf 909828291610361904) (lf 7181475939) (lf 7181475939)) (lf 3522881)) (node (node (lf 120407060603027) (lf 128649974693940) (lf 120407060603027) (lf 120407060603027)) (node (lf 55531042086981) (lf 7674737322161552801800) (lf 55531042086981) (lf 55531042086981)) (lf 1071985919098699946) (lf 981870490002604060)) (node (node (lf 94569074278532) (lf 1008911876090331200) (lf 94569074278532) (lf 94569074278532)) (node (lf 6375989319) (lf 7453178241490100633620) (lf 6375989319) (lf 6375989319)) (lf 9445854497302812360888) (lf 8043555121041219354652))) (node (node (node (lf 11074183301) (lf 102261292744744) (lf 11074183301) (lf 11074183301)) (node (lf 7449468967) (lf 15435874404) (lf 7449468967) (lf 7449468967)) (node (lf 999920078253867162) (lf 8191147092427720228900) (lf 999920078253867162) (lf 999920078253867162)) (lf 3178785)) (node (node (lf 5570207763) (lf 116559775957036) (lf 5570207763) (lf 5570207763)) (node (lf 12685107373) (lf 7453151213295266594824) (lf 12685107373) (lf 12685107373)) (node (lf 61029942616103) (lf 1044957171689521246) (lf 61029942616103) (lf 61029942616103)) (lf 3359067)) (node (node (lf 990895282651873428) (lf 105558217064502) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 126457663250566) (lf 7305577262904345001996) (lf 126457663250566) (lf 126457663250566)) (lf 16040943823) (lf 116557561364534)) (node (node (lf 26940786663433) (lf 119852807929932) (lf 26940786663433) (lf 26940786663433)) (node (lf 53331750412365) (lf 7674737328758622568468) (lf 53331750412365) (lf 53331750412365)) (lf 2007229) (lf 10469425180))) (node (node (node (lf 221195) (lf 1053958868151468072) (lf 221195) (lf 221195)) (node (lf 1369129474381430824) (lf 666609718516678668) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14832853205) (lf 7453250308979743342630) (lf 14832853205) (lf 14832853205)) (lf 3260715)) (node (node (lf 10182981046450943836164) (lf 128654404042796) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 864796144299262110) (lf 7010501413119470108680) (lf 864796144299262110) (lf 864796144299262110)) (lf 9076870068535266394310) (lf 3457387)) (node (node (lf 14966579355) (lf 6711590966) (lf 14966579355) (lf 14966579355)) (node (lf 565257) (lf 7305604284502109274124) (lf 565257) (lf 565257)) (lf 2023669) (lf 1053958870366240852)) (node (node (lf 129204361732267) (lf 136347495727180) (lf 129204361732267) (lf 129204361732267)) (node (lf 14698586323) (lf 6494001593950499291158) (lf 14698586323) (lf 14698586323)) (lf 135255903944894) (lf 1008892084881113116)))) (node (node (node (node (lf 1597573) (lf 1035922479140667432) (lf 1597573) (lf 1597573)) (node (lf 11068532857727317475340) (lf 126458065109076) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5839151127) (lf 7453232287984164061210) (lf 5839151127) (lf 5839151127)) (lf 3260681)) (node (node (lf 774704907278172292) (lf 94561624293420) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1387172460461588500) (lf 909818392448942118) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 794719) (lf 8191291208715307974694) (lf 794719) (lf 794719)) (lf 3391803)) (node (node (lf 12349259912) (lf 123151745384500) (lf 12349259912) (lf 12349259912)) (node (lf 14161584323) (lf 7305703361494888349704) (lf 14161584323) (lf 14161584323)) (lf 109412288176133265261609034) (lf 3391869)) (node (node (lf 15235080355) (lf 8265096210403906191418) (lf 15235080355) (lf 15235080355)) (node (lf 44535388872717) (lf 7674737324360576057356) (lf 44535388872717) (lf 44535388872717)) (lf 8121147447) (lf 85767007567900))) (node (node (node (lf 1409392645) (lf 105557411676200) (lf 1409392645) (lf 1409392645)) (node (lf 8707709976289488486540) (lf 8634085152666482901082) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 51133398212635) (lf 8560036937906308562980) (lf 51133398212635) (lf 51133398212635)) (lf 3277077)) (node (node (lf 1695903) (lf 8265006130714777223212) (lf 1695903) (lf 1695903)) (node (lf 11585104749883086422042) (lf 1103490773510832196) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15504007363) (lf 7453367408067613327408) (lf 15504007363) (lf 15504007363)) (lf 3227975)) (node (node (lf 8043492070650799079562) (lf 1053962166686400564) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 116561454579844) (lf 8560199052099731406856) (lf 116561454579844) (lf 116561454579844)) (lf 7315742765) (lf 10470121500)) (node (node (lf 56628540153895) (lf 8486511185782886891584) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027448523) (lf 7674584206371291693076) (lf 14027448523) (lf 14027448523)) (lf 1007707) (lf 85767007666204))) (node (node (node (lf 73735) (lf 1116998268757737512) (lf 73735) (lf 73735)) (node (lf 12819243183) (lf 136355146301546) (lf 12819243183) (lf 12819243183)) (node (lf 1810525) (lf 7453340379872779288612) (lf 1810525) (lf 1810525)) (lf 3293473)) (node (node (lf 10403094675) (lf 94564711579692) (lf 10403094675) (lf 10403094675)) (node (lf 12684992669) (lf 6272568599774962565128) (lf 12684992669) (lf 12684992669)) (node (lf 128108608643271) (lf 7674755366246876266558) (lf 128108608643271) (lf 128108608643271)) (lf 3162463)) (node (node (lf 253979) (lf 116553870311478) (lf 253979) (lf 253979)) (node (lf 7047012421) (lf 8559955859918876213260) (lf 7047012421) (lf 7047012421)) (lf 958563) (lf 9328951350)) (node (node (lf 57727649128485) (lf 704588) (lf 57727649128485) (lf 57727649128485)) (node (lf 123159329751184) (lf 8191291198819703324692) (lf 123159329751184) (lf 123159329751184)) (lf 1153055660864929980) (lf 864776895462899740))) (node (node (node (lf 1269899) (lf 6711590952) (lf 1269899) (lf 1269899)) (node (lf 105564995961004) (lf 1103472078591655956) (lf 105564995961004) (lf 105564995961004)) (node (lf 14832803997) (lf 8560081975002093977638) (lf 14832803997) (lf 14832803997)) (lf 3522861)) (node (node (lf 14295474325) (lf 5100716084) (lf 14295474325) (lf 14295474325)) (node (lf 106115691421881) (lf 7674584199774221926408) (lf 106115691421881) (lf 106115691421881)) (lf 1908841) (lf 3309935)) (node (node (lf 6510092317) (lf 136347495612470) (lf 6510092317) (lf 6510092317)) (node (lf 7047094281) (lf 7010501415318493364236) (lf 7047094281) (lf 7047094281)) (lf 2023651) (lf 1053962168901124186)) (node (node (lf 129205167022243) (lf 1008922871206690900) (lf 129205167022243) (lf 129205167022243)) (node (lf 14698569875) (lf 7305703369191469744150) (lf 14698569875) (lf 14698569875)) (lf 17249018081) (lf 8634058096983858167836))))) (node (node (node (node (node (lf 286727) (lf 1053928081826021404) (lf 286727) (lf 286727)) (node (lf 1417261) (lf 8265123246295321624660) (lf 1417261) (lf 1417261)) (node (lf 5704818709) (lf 7305793441184017317910) (lf 5704818709) (lf 5704818709)) (lf 3195139)) (node (node (lf 9887652997285959254020) (lf 14630469672) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3691421747) (lf 909811794976522266) (lf 3691421747) (lf 3691421747)) (node (lf 105784551419033653416149022) (lf 1044936279760633894) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3375413)) (node (node (lf 10256777031044682629126) (lf 442420) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1153027620231151800) (lf 7231871349203642138632) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 66527500738601) (lf 3424627)) (node (node (lf 1335331) (lf 1117015860944044086) (lf 1335331) (lf 1335331)) (node (lf 120410416439491) (lf 7453232280287582666764) (lf 120410416439491) (lf 120410416439491)) (lf 1728691) (lf 15033524320))) (node (node (node (lf 1335435) (lf 102258474123304) (lf 1335435) (lf 1335435)) (node (lf 103915460059301) (lf 1117012562409111638) (lf 103915460059301) (lf 103915460059301)) (node (lf 712789) (lf 909828290133966874) (lf 712789) (lf 712789)) (lf 3260685)) (node (node (lf 1187979) (lf 981879282806980652) (lf 1187979) (lf 1187979)) (node (lf 65424633159703) (lf 1103509463463952426) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709958095056) (lf 1044936280029069354) (lf 123709958095056) (lf 123709958095056)) (lf 3211583)) (node (node (lf 85231410240267290920763402) (lf 981901273039798324) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161633475) (lf 1044936277747367944) (lf 14161633475) (lf 14161633475)) (lf 131407411962059) (lf 3539325)) (node (node (lf 55528894275619) (lf 8634058113476532584506) (lf 55528894275619) (lf 55528894275619)) (node (lf 5436465227) (lf 7453160227091591118868) (lf 5436465227) (lf 5436465227)) (lf 16712130791) (lf 85768618180636))) (node (node (node (lf 9463472261) (lf 6711328808) (lf 9463472261) (lf 9463472261)) (node (lf 3288719399) (lf 136354072559706) (lf 3288719399) (lf 3288719399)) (node (lf 104576584825608357357895706) (lf 7674611236765148987428) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3293463)) (node (node (lf 14026940557) (lf 94564711497772) (lf 14026940557) (lf 14026940557)) (node (lf 105015911211163) (lf 6051162634893771505672) (lf 105015911211163) (lf 105015911211163)) (node (lf 107598678076773038304280644) (lf 8781560002974881234992) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3342667)) (node (node (lf 1946378253) (lf 136347495727156) (lf 1946378253) (lf 1946378253)) (node (lf 47834057990211) (lf 6051198665889813790732) (lf 47834057990211) (lf 47834057990211)) (lf 15906717868) (lf 1138728)) (node (node (lf 1035923583015338118) (lf 136352327729216) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966972619) (lf 7674638249566820237332) (lf 14966972619) (lf 14966972619)) (lf 1711434936395595868) (lf 1035913683047710748))) (node (node (node (lf 1237127) (lf 6711509032) (lf 1237127) (lf 1237127)) (node (lf 12819226791) (lf 1103478674856214536) (lf 12819226791) (lf 12819226791)) (node (lf 6510321749) (lf 7453376408669798318116) (lf 6510321749) (lf 6510321749)) (lf 3309863)) (node (node (lf 12013756563) (lf 119858310889516) (lf 12013756563) (lf 12013756563)) (node (lf 11732417495893935505438) (lf 6125012661583527231496) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 135805324288199) (lf 8560226107782356140102) (lf 135805324288199) (lf 135805324288199)) (lf 3424613)) (node (node (lf 4228112411) (lf 136347495530550) (lf 4228112411) (lf 4228112411)) (node (lf 860231) (lf 6051225687487578062860) (lf 860231) (lf 860231)) (lf 1007715) (lf 119856096297036)) (node (node (lf 1400875) (lf 14630469708) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 6125057705276382412822) (lf 1728595) (lf 1728595)) (lf 16577847487) (lf 1053928081825824796)))) (node (node (node (node (lf 286739) (lf 94561624227880) (lf 286739) (lf 286739)) (node (lf 24741897609229) (lf 9150566961834990714964) (lf 24741897609229) (lf 24741897609229)) (node (lf 117112149942421) (lf 6125057707475405668378) (lf 117112149942421) (lf 117112149942421)) (lf 3293443)) (node (node (lf 95117487743109) (lf 1117015860944044072) (lf 95117487743109) (lf 95117487743109)) (node (lf 12550824099) (lf 134702523777060) (lf 12550824099) (lf 12550824099)) (node (lf 15101321423) (lf 7674728331454972461094) (lf 15101321423) (lf 15101321423)) (lf 3506485)) (node (node (lf 10134659209) (lf 1053944574500094004) (lf 10134659209) (lf 10134659209)) (node (lf 4765294659) (lf 8560036922513145774088) (lf 4765294659) (lf 4765294659)) (lf 16644907238) (lf 3408249)) (node (node (lf 6644129827) (lf 1117021358502264886) (lf 6644129827) (lf 6644129827)) (node (lf 981897982089117834) (lf 909828289194442764) (lf 981897982089117834) (lf 981897982089117834)) (lf 958549) (lf 15436177510))) (node (node (node (lf 1597603) (lf 119852807651368) (lf 1597603) (lf 1597603)) (node (lf 130304007577765) (lf 1117015860944044118) (lf 130304007577765) (lf 130304007577765)) (node (lf 991319) (lf 6272640672762163413028) (lf 991319) (lf 991319)) (lf 3244303)) (node (node (lf 1695889) (lf 1008900880973873196) (lf 1695889) (lf 1695889)) (node (lf 16711688377) (lf 1103509463866605616) (lf 16711688377) (lf 16711688377)) (node (lf 140752589652176) (lf 7674755355251759988778) (lf 140752589652176) (lf 140752589652176)) (lf 3350935)) (node (node (lf 102815008792731) (lf 1117009263874179124) (lf 102815008792731) (lf 102815008792731)) (node (lf 5704884293) (lf 7674728314962298044424) (lf 5704884293) (lf 5704884293)) (lf 1071986469458690218) (lf 85771235541020)) (node (node (lf 55528894341157) (lf 12483067962) (lf 55528894341157) (lf 55528894341157)) (node (lf 5302214727) (lf 7010456383720266088468) (lf 5302214727) (lf 5302214727)) (lf 136905775456441) (lf 774704901304713244))) (node (node (node (lf 10000375941) (lf 136347495350312) (lf 10000375941) (lf 10000375941)) (node (lf 4228243499) (lf 9150621011627589025888) (lf 4228243499) (lf 4228243499)) (node (lf 122610245066907) (lf 7305703376888051138596) (lf 122610245066907) (lf 122610245066907)) (lf 3277083)) (node (node (lf 1204243) (lf 8043735273822407524396) (lf 1204243) (lf 1204243)) (node (lf 855787295844155546) (lf 7231754255613330292744) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 107598678076773038304034852) (lf 936859785516154954) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3277139)) (node (node (lf 121506572181645) (lf 954865381221548086) (lf 121506572181645) (lf 121506572181645)) (node (lf 113263053914246) (lf 828743704692031500) (lf 113263053914246) (lf 113263053914246)) (lf 1648378493358686254) (lf 123154631229492)) (node (node (lf 26940786663461) (lf 1053958868151468108) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040845519) (lf 7453367392674450538516) (lf 16040845519) (lf 16040845519)) (lf 2105533) (lf 85767678771228))) (node (node (node (lf 1188972292462395396) (lf 981901273039798312) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 35737416605737) (lf 1103492968507588616) (lf 35737416605737) (lf 35737416605737)) (node (lf 6241820701) (lf 8191291207615796346916) (lf 6241820701) (lf 6241820701)) (lf 3162411)) (node (node (lf 29139004465171) (lf 1053936877919043628) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953575583) (lf 6272631650169745866760) (lf 12953575583) (lf 12953575583)) (lf 135805726941383) (lf 3359083)) (node (node (lf 6375858207) (lf 1117009263874179126) (lf 6375858207) (lf 6375858207)) (node (lf 7047094341) (lf 828747003226963980) (lf 7047094341) (lf 7047094341)) (lf 811059) (lf 1138764)) (node (node (lf 90068884532267570048622602) (lf 1117015860944044108) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6107619411) (lf 7453223278585886048278) (lf 6107619411) (lf 6107619411)) (lf 140753999085758) (lf 954848889621086236)))) (node (node (node (node (lf 1138821) (lf 954857684640038952) (lf 1138821) (lf 1138821)) (node (lf 59926672416781) (lf 1053958868151599188) (lf 59926672416781) (lf 59926672416781)) (node (lf 1098995421161226388) (lf 7453223280784909303834) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3178761)) (node (node (lf 702640716170477700) (lf 15435874344) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1387172460461703204) (lf 1103509463061299236) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1008928926708908190) (lf 8191264187117543702566) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3424567)) (node (node (lf 101165137297544) (lf 116553870311476) (lf 101165137297544) (lf 101165137297544)) (node (lf 97322144410151951708749891) (lf 7305676339897124077576) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 2031849) (lf 3187075)) (node (node (lf 15235063971) (lf 102261292892218) (lf 15235063971) (lf 15235063971)) (node (lf 44535388921925) (lf 7453367388276404027404) (lf 44535388921925) (lf 44535388921925)) (lf 2023543) (lf 85765396955164))) (node (node (node (lf 1409359877) (lf 426024) (lf 1409359877) (lf 1409359877)) (node (lf 6936768500368374268044) (lf 1117021358502264918) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 991329) (lf 7305658340891777351716) (lf 991329) (lf 991329)) (lf 3178773)) (node (node (lf 1433735) (lf 1116987273641377836) (lf 1433735) (lf 1433735)) (node (lf 32439015923739) (lf 127555697860712) (lf 32439015923739) (lf 32439015923739)) (node (lf 7181492323) (lf 1044936280431722544) (lf 7181492323) (lf 7181492323)) (lf 3547567)) (node (node (lf 120409073885339) (lf 704564) (lf 120409073885339) (lf 120409073885339)) (node (lf 14228693186) (lf 8560181037701221892104) (lf 14228693186) (lf 14228693186)) (lf 1941613) (lf 1008892087766876188)) (node (node (lf 11074289796) (lf 12885524544) (lf 11074289796) (lf 11074289796)) (node (lf 7449731143) (lf 7674539170375017906196) (lf 7449731143) (lf 7449731143)) (lf 1153058410315284664) (lf 774704904525938716))) (node (node (node (lf 13221666949) (lf 1053944574500093992) (lf 13221666949) (lf 13221666949)) (node (lf 7449600047) (lf 15704342628) (lf 7449600047) (lf 7449600047)) (node (lf 999920078253801626) (lf 8560081973902582349860) (lf 999920078253801626) (lf 999920078253801626)) (lf 3211553)) (node (node (lf 1812127763) (lf 9150539918246993887276) (lf 1812127763) (lf 1812127763)) (node (lf 12685107357) (lf 7674512142180183867400) (lf 12685107357) (lf 12685107357)) (node (lf 57731273252903) (lf 1071984267011932264) (lf 57731273252903) (lf 57731273252903)) (lf 3391835)) (node (node (lf 990895282651873420) (lf 1008911876090232886) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1035941177349128326) (lf 7453151215494289850380) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16040943791) (lf 9328836662)) (node (node (lf 57727649128487) (lf 123151745466444) (lf 57727649128487) (lf 57727649128487)) (node (lf 6510223439) (lf 7674755343157132083220) (lf 6510223439) (lf 6510223439)) (lf 1941725) (lf 1116978477548355612))) (node (node (node (lf 352267) (lf 14227767336) (lf 352267) (lf 352267)) (node (lf 106114751783085) (lf 1103463281961631756) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832853149) (lf 828759099599880230) (lf 14832853149) (lf 14832853149)) (lf 3309867)) (node (node (lf 14295408787) (lf 9150638997438796218412) (lf 14295408787) (lf 14295408787)) (node (lf 1581121) (lf 7231862342004387381256) (lf 1581121) (lf 1581121)) (lf 9076870068535266394278) (lf 3162479)) (node (node (lf 12819095703) (lf 126450683002934) (lf 12819095703) (lf 12819095703)) (node (lf 7046995977) (lf 7453178237092054122508) (lf 7046995977) (lf 7046995977)) (lf 2007267) (lf 119856096297046)) (node (node (lf 102815948431523) (lf 15435874380) (lf 102815948431523) (lf 102815948431523)) (node (lf 14295916739) (lf 7453232285785140805654) (lf 14295916739) (lf 14295916739)) (lf 2105593) (lf 85768618557468)))) (node (node (node (node (lf 1204359) (lf 1053936877918584872) (lf 1204359) (lf 1204359)) (node (lf 11068532859376786243596) (lf 128657088397396) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6376054807) (lf 6494019610548032061466) (lf 6376054807) (lf 6376054807)) (lf 3293449)) (node (node (lf 385055) (lf 837764092583641132) (lf 385055) (lf 385055)) (node (lf 34638307680295) (lf 1103509463195516966) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510338129) (lf 8560226090190170095654) (lf 6510338129) (lf 6510338129)) (lf 3440955)) (node (node (lf 12349243528) (lf 6711509044) (lf 12349243528) (lf 12349243528)) (node (lf 15235326147) (lf 7453277314084833198088) (lf 15235326147) (lf 15235326147)) (lf 109412288176133265261609002) (lf 3416479)) (node (node (lf 12013887651) (lf 954865382295502906) (lf 12013887651) (lf 12013887651)) (node (lf 100344827939109294114947140) (lf 7674755338759085572108) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7986798679) (lf 954848888546983964))) (node (node (node (lf 2483134469) (lf 5100716072) (lf 2483134469) (lf 2483134469)) (node (lf 8707709974640019669132) (lf 123159932829786) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232909840411) (lf 7010528450110397169700) (lf 52232909840411) (lf 52232909840411)) (lf 3162391)) (node (node (lf 1695919) (lf 105564659515436) (lf 1695919) (lf 1695919)) (node (lf 105016045559987) (lf 1103509465208782916) (lf 105016045559987) (lf 105016045559987)) (node (lf 15504007331) (lf 7453376415266868084784) (lf 15504007331) (lf 15504007331)) (lf 3260743)) (node (node (lf 8043618172539944263818) (lf 14630469684) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 14228693124) (lf 8781559980984648679432) (lf 14228693124) (lf 14228693124)) (lf 7315693645) (lf 94567328481320)) (node (node (lf 88858040197222780681601030) (lf 123158187999296) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027448519) (lf 7453232284685629177876) (lf 14027448519) (lf 14027448519)) (lf 1007675) (lf 954848888547082268))) (node (node (node (lf 188423) (lf 116553870311464) (lf 188423) (lf 188423)) (node (lf 16040468655) (lf 16443179131) (lf 16040468655) (lf 16040468655)) (node (lf 6510321755) (lf 8560145024297365651492) (lf 6510321755) (lf 6510321755)) (lf 3162407)) (node (node (lf 12013707411) (lf 1053936877918928940) (lf 12013707411) (lf 12013707411)) (node (lf 864795044787617948) (lf 6493929528659879837704) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 128108608643239) (lf 7674737355146901635140) (lf 128108608643239) (lf 128108608643239)) (lf 3318163)) (node (node (lf 253975) (lf 119852807847990) (lf 253975) (lf 253975)) (node (lf 4765294601) (lf 8781316788803793485836) (lf 4765294601) (lf 4765294601)) (lf 958547) (lf 1138742)) (node (node (lf 57727112224777) (lf 136347495612492) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027440272) (lf 8560226080294565445652) (lf 14027440272) (lf 14027440272)) (lf 17248936159) (lf 105563585773596))) (node (node (node (lf 1400971) (lf 704552) (lf 1400971) (lf 1400971)) (node (lf 97318457409680) (lf 1103478675661520916) (lf 97318457409680) (lf 97318457409680)) (node (lf 1826911) (lf 882806693175001126) (lf 1826911) (lf 1826911)) (lf 3178801)) (node (node (lf 14295408773) (lf 116553870131252) (lf 14295408773) (lf 14295408773)) (node (lf 106115691389105) (lf 8560027915313891016712) (lf 106115691389105) (lf 106115691389105)) (lf 66527500755045) (lf 3342703)) (node (node (lf 158333969612828) (lf 14630469686) (lf 158333969612828) (lf 158333969612828)) (node (lf 860169) (lf 7231862344203410636812) (lf 860169) (lf 860169)) (lf 2023635) (lf 14630871130)) (node (node (lf 6862972516324592599178) (lf 116554944135252) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 981901281160872082) (lf 7453277321781414592534) (lf 981901281160872082) (lf 981901281160872082)) (lf 17249018049) (lf 119857237147676))))) (node (node (node (node (node (lf 155659) (lf 10469802012) (lf 155659) (lf 155659)) (node (lf 26941055131685) (lf 981901273710936148) (lf 26941055131685) (lf 26941055131685)) (node (lf 102762974726246480931749908) (lf 7674728322658879438870) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3227907)) (node (node (lf 9887797112474035109892) (lf 123152013983784) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 3959857203) (lf 909811795379175450) (lf 3959857203) (lf 3959857203)) (node (lf 12913153249393756454942) (lf 7453340380972290916390) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3391797)) (node (node (lf 10256777044239291965446) (lf 102259682132020) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1153027620231151792) (lf 7305658325498614562824) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 7047258153) (lf 3539315)) (node (node (lf 2617548835) (lf 126450683117622) (lf 2617548835) (lf 2617548835)) (node (lf 129206509461699) (lf 7453250294686092181516) (lf 129206509461699) (lf 129206509461699)) (lf 1108019663920054450) (lf 1106020))) (node (node (node (lf 1597579) (lf 5100699688) (lf 1597579) (lf 1597579)) (node (lf 130303739125925) (lf 123152013983830) (lf 130303739125925) (lf 130303739125925)) (node (lf 8120885333) (lf 7453340374375221149722) (lf 8120885333) (lf 8120885333)) (lf 3293453)) (node (node (lf 1187975) (lf 1008900880973856812) (lf 1187975) (lf 1187975)) (node (lf 11437512784544503578662) (lf 1103489672657010736) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 140752589668572) (lf 7453340383171314171946) (lf 140752589668572) (lf 140752589668572)) (lf 3244351)) (node (node (lf 85232590831888008332066826) (lf 116554944118836) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235375299) (lf 7453340364479616499720) (lf 15235375299) (lf 15235375299)) (lf 131407411962027) (lf 3383707)) (node (node (lf 29140078370853) (lf 1008908577824047162) (lf 29140078370853) (lf 29140078370853)) (node (lf 5436465223) (lf 7674521155976508391444) (lf 5436465223) (lf 5436465223)) (lf 2023655) (lf 1053928081825529884))) (node (node (node (lf 10000343173) (lf 126450682740776) (lf 10000343173) (lf 10000343173)) (node (lf 4228259887) (lf 1053965465221365856) (lf 4228259887) (lf 4228259887)) (node (lf 104576584816600607743361050) (lf 828759099465662500) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3162395)) (node (node (lf 11879456905) (lf 1053936877918847020) (lf 11879456905) (lf 11879456905)) (node (lf 102816351084699) (lf 6124949611188743929864) (lf 102816351084699) (lf 102816351084699)) (node (lf 107598678076773038304280612) (lf 909831590682116158) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3457357)) (node (node (lf 15944730714125) (lf 15435874356) (lf 15944730714125) (lf 15944730714125)) (node (lf 56630151012419) (lf 6124985642184786214924) (lf 56630151012419) (lf 56630151012419)) (lf 1957999) (lf 11543863340)) (node (node (lf 126455045701766) (lf 981901273039798348) (lf 126455045701766) (lf 126455045701766)) (node (lf 16040714443) (lf 909828289731313684) (lf 16040714443) (lf 16040714443)) (lf 2105589) (lf 10469408796))) (node (node (node (lf 1368199) (lf 128649974612008) (lf 1368199) (lf 1368199)) (node (lf 16040452263) (lf 1103489669972656136) (lf 16040452263) (lf 16040452263)) (node (lf 6510321741) (lf 7674737337554715590692) (lf 6510321741) (lf 6510321741)) (lf 3326247)) (node (node (lf 14161240211) (lf 1008900881242652716) (lf 14161240211) (lf 14161240211)) (node (lf 11732412989545260630046) (lf 6493947543058389352456) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 128108608413863) (lf 8781587036667273412678) (lf 128108608413863) (lf 128108608413863)) (lf 3457381)) (node (node (lf 6375596059) (lf 1008922871206674486) (lf 6375596059) (lf 6375596059)) (node (lf 581641) (lf 6125012663782550487052) (lf 581641) (lf 581641)) (lf 1007699) (lf 123154631229516)) (node (node (lf 58827831877675) (lf 123152013983820) (lf 58827831877675) (lf 58827831877675)) (node (lf 5839167571) (lf 6272631657866327261206) (lf 5839167571) (lf 5839167571)) (lf 16577716415) (lf 10469605404)))) (node (node (node (node (lf 548899) (lf 837764092583575592) (lf 548899) (lf 548899)) (node (lf 59926403964965) (lf 8634085149367948017748) (lf 59926403964965) (lf 59926403964965)) (node (lf 121510330671253) (lf 6272631660065350516762) (lf 121510330671253) (lf 121510330671253)) (lf 3318163)) (node (node (lf 95118293082253) (lf 128649974808616) (lf 95118293082253) (lf 95118293082253)) (node (lf 12550824083) (lf 101166076616740) (lf 12550824083) (lf 12550824083)) (node (lf 15101321375) (lf 7453376409769309945894) (lf 15101321375) (lf 15101321375)) (lf 3522869)) (node (node (lf 12416376981) (lf 12482723892) (lf 12416376981) (lf 12416376981)) (node (lf 5033730115) (lf 6494019600652427411464) (lf 5033730115) (lf 5033730115)) (lf 1908966) (lf 3424633)) (node (node (lf 11208532131) (lf 16643981366) (lf 11208532131) (lf 11208532131)) (node (lf 1053955576127045770) (lf 1044936278015803404) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 958517) (lf 15704612970))) (node (node (node (lf 7158066364012550996100) (lf 123151745187880) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577741) (lf 128649974808662) (lf 130304007577741) (lf 130304007577741)) (node (lf 794709) (lf 6494001601647080685604) (lf 794709) (lf 794709)) (lf 3260687)) (node (node (lf 1302667) (lf 94564711317548) (lf 1302667) (lf 1302667)) (node (lf 16644571321) (lf 111063023394890) (lf 16644571321) (lf 16644571321)) (node (lf 1859683) (lf 8191264189316566958122) (lf 1859683) (lf 1859683)) (lf 3408193)) (node (node (lf 120407194837147) (lf 123151745466420) (lf 120407194837147) (lf 120407194837147)) (node (lf 6778626117) (lf 8560172030501967134728) (lf 6778626117) (lf 6778626117)) (lf 1071986469458493610) (lf 85771235721244)) (node (node (lf 94569074278532) (lf 128655343566906) (lf 94569074278532) (lf 94569074278532)) (node (lf 6375989323) (lf 7231817312605183361044) (lf 6375989323) (lf 6375989323)) (lf 141303956185273) (lf 774704902915325980))) (node (node (node (lf 11074117765) (lf 864793387331960872) (lf 11074117765) (lf 11074117765)) (node (lf 7449468971) (lf 128657893703776) (lf 7449468971) (lf 7449468971)) (node (lf 122610245001371) (lf 7453277329477995986980) (lf 122610245001371) (lf 122610245001371)) (lf 3293467)) (node (node (lf 1543675923) (lf 954857685714108460) (lf 1543675923) (lf 1543675923)) (node (lf 846779546229620890) (lf 7305541231908302716936) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1892455) (lf 999910180299456586) (lf 1892455) (lf 1892455)) (lf 3490133)) (node (node (lf 846763051944411276) (lf 1008908577555300406) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1035941177349128326) (lf 7010429357724455305228) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 13503516619794991923246) (lf 1105972)) (node (node (lf 22542605918217) (lf 14227767372) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712209) (lf 7674728321559367811092) (lf 1712209) (lf 1712209)) (lf 2007277) (lf 981870486713974812))) (node (node (node (lf 79174032212100) (lf 1008922871206674472) (lf 79174032212100) (lf 79174032212100)) (node (lf 1369121227842879528) (lf 909801899774525448) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 6241755165) (lf 8560289139485441769508) (lf 6241755165) (lf 6241755165)) (lf 3195179)) (node (node (lf 46732801187861) (lf 11543543852) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819325103) (lf 6493992579054663139336) (lf 12819325103) (lf 12819325103)) (lf 131407143297191) (lf 3391851)) (node (node (lf 10671579287) (lf 119852807929910) (lf 10671579287) (lf 10671579287)) (node (lf 5436383241) (lf 7010456379322219577356) (lf 5436383241) (lf 5436383241)) (lf 679987) (lf 116557561380948)) (node (node (lf 90068884532267569981440010) (lf 128649974808652) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107586627) (lf 7674584207470803320854) (lf 6107586627) (lf 6107586627)) (lf 140753998954686) (lf 8634031075386093895708)))) (node (node (node (node (lf 1204357) (lf 981879282806915112) (lf 1204357) (lf 1204357)) (node (lf 11068532859376786292772) (lf 14227898452) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 9003002017000365523092) (lf 8560027925209495666714) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3211529)) (node (node (lf 774698310208405636) (lf 15704342568) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1387172460461703188) (lf 1103478676869480486) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1843297) (lf 8560199068592405823526) (lf 1843297) (lf 1843297)) (lf 3522871)) (node (node (lf 10067542152) (lf 5771984948) (lf 10067542152) (lf 10067542152)) (node (lf 13356277955) (lf 7453250292487068925960) (lf 13356277955) (lf 13356277955)) (lf 1925227) (lf 3219847)) (node (node (lf 11476983971) (lf 12482871354) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921869) (lf 7674728317161321299980) (lf 44535388921869) (lf 44535388921869)) (lf 8121147495) (lf 85765531172892))) (node (node (node (lf 2483101701) (lf 136347495333928) (lf 2483101701) (lf 2483101701)) (node (lf 8707709976289488486564) (lf 16643981398) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1549304248956272724) (lf 7453232293481722200100) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 3195157)) (node (node (lf 1695879) (lf 837764095402262572) (lf 1695879) (lf 1695879)) (node (lf 11585104751532957909034) (lf 909831586185822270) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6913024067) (lf 7453340386469849055280) (lf 6913024067) (lf 6913024067)) (lf 3457347)) (node (node (lf 120409073868947) (lf 136347495612468) (lf 120409073868947) (lf 120409073868947)) (node (lf 116561454579844) (lf 7674755336560062316552) (lf 116561454579844) (lf 116561454579844)) (lf 7315742821) (lf 85771235917852)) (node (node (lf 11544076420) (lf 116561118134336) (lf 11544076420) (lf 11544076420)) (node (lf 7449862223) (lf 7231862348601457147924) (lf 7449862223) (lf 7449862223)) (lf 1153058410180968632) (lf 8633850931400998748188))) (node (node (node (lf 13221798021) (lf 12482723880) (lf 13221798021) (lf 13221798021)) (node (lf 11879702699) (lf 16643981412) (lf 11879702699) (lf 11879702699)) (node (lf 990912328639266970) (lf 909828290805055524) (lf 990912328639266970) (lf 990912328639266970)) (lf 3244321)) (node (node (lf 5570256915) (lf 981879282807259180) (lf 5570256915) (lf 5570256915)) (node (lf 12953559213) (lf 6051207670890045292552) (lf 12953559213) (lf 12953559213)) (node (lf 61029808136231) (lf 7453367415764194721854) (lf 61029808136231) (lf 61029808136231)) (lf 3473755)) (node (node (lf 8117414155484147122316) (lf 12885426230) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5436399685) (lf 7674512144379207122956) (lf 5436399685) (lf 5436399685)) (lf 16040911055) (lf 119856096297014)) (node (node (lf 57727112241161) (lf 6711590988) (lf 57727112241161) (lf 57727112241161)) (node (lf 6510223437) (lf 8191264177221939052564) (lf 6510223437) (lf 6510223437)) (lf 1941693) (lf 837755297698627612))) (node (node (node (lf 614411) (lf 1117009263874179112) (lf 614411) (lf 614411)) (node (lf 106114751766673) (lf 1103472078054785036) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101305045) (lf 7305703377987562766374) (lf 15101305045) (lf 15101305045)) (lf 3326251)) (node (node (lf 117108525670547) (lf 136350985551916) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362592305) (lf 7305649318299359805448) (lf 4362592305) (lf 4362592305)) (lf 9076843046387410583718) (lf 3211631)) (node (node (lf 14966579351) (lf 128649974693942) (lf 14966579351) (lf 14966579351)) (node (lf 860241) (lf 7674539165976971395084) (lf 860241) (lf 860241)) (lf 2007251) (lf 9328951382)) (node (node (lf 129204227498147) (lf 15704342604) (lf 129204227498147) (lf 129204227498147)) (node (lf 14295916691) (lf 8560036930209727168534) (lf 14295916691) (lf 14295916691)) (lf 2105569) (lf 10469687324)))) (node (node (node (node (lf 1335431) (lf 11543085096) (lf 1335431) (lf 1335431)) (node (lf 97318390292645) (lf 136353669906516) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839052823) (lf 828755800259641370) (lf 5839052823) (lf 5839052823)) (lf 3178765)) (node (node (lf 647199) (lf 94563100688428) (lf 647199) (lf 647199)) (node (lf 30239992635415) (lf 909820591069544490) (lf 30239992635415) (lf 30239992635415)) (node (lf 794705) (lf 8781587019075087368230) (lf 794705) (lf 794705)) (lf 3506491)) (node (node (lf 1269787) (lf 126450682921012) (lf 1269787) (lf 1269787)) (node (lf 13624729795) (lf 7674638242969750470664) (lf 13624729795) (lf 13624729795)) (lf 109412288176133265261412394) (lf 3441021)) (node (node (lf 15235113123) (lf 102261292974138) (lf 15235113123) (lf 15235113123)) (node (lf 100344827939107644646129676) (lf 8191264172823892541452) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7986798647) (lf 85767678656540))) (node (node (node (lf 4630618117) (lf 116553870131240) (lf 4630618117) (lf 4630618117)) (node (lf 8707709976289488437388) (lf 1053962166686482522) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 50033349713947) (lf 7231889378995314442276) (lf 50033349713947) (lf 50033349713947)) (lf 3211543)) (node (node (lf 7600842271574581133446) (lf 954857684640301100) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105016045559979) (lf 1103509465343000646) (lf 105016045559979) (lf 105016045559979)) (node (lf 15772442819) (lf 7674737344151785357360) (lf 15772442819) (lf 15772442819)) (lf 3293511)) (node (node (lf 8043618172539877081226) (lf 123152013983796) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5302181955) (lf 8560226073697495678984) (lf 5302181955) (lf 5302181955)) (lf 7315693613) (lf 9328754728)) (node (node (lf 88859811084653856798556166) (lf 12885721152) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14966989007) (lf 7674593213570546450452) (lf 14966989007) (lf 14966989007)) (lf 1007725) (lf 85767678754844))) (node (node (node (lf 319495) (lf 5771984936) (lf 319495) (lf 319495)) (node (lf 11745452199) (lf 134705744666728) (lf 11745452199) (lf 11745452199)) (node (lf 6241869909) (lf 7305793448880598712356) (lf 6241869909) (lf 6241869909)) (lf 3211559)) (node (node (lf 10403111059) (lf 11543429164) (lf 10403111059) (lf 10403111059)) (node (lf 1564735) (lf 7453160220494521352200) (lf 1564735) (lf 1564735)) (node (lf 135805726957799) (lf 8560181070686570725444) (lf 135805726957799) (lf 135805726957799)) (lf 3342687)) (node (node (lf 516127) (lf 123151745384502) (lf 516127) (lf 516127)) (node (lf 663623) (lf 5682272791614206427148) (lf 663623) (lf 663623)) (lf 1007735) (lf 12483387450)) (node (node (lf 57727649128457) (lf 1008926169741606988) (lf 57727649128457) (lf 57727649128457)) (node (lf 123159329751184) (lf 8781587009179482718228) (lf 123159329751184) (lf 123159329751184)) (lf 17248936127) (lf 85767678951452))) (node (node (node (lf 1663115) (lf 1008926169741606952) (lf 1663115) (lf 1663115)) (node (lf 105564995960976) (lf 1103472078725873686) (lf 105564995960976) (lf 105564995960976)) (node (lf 53332690034775) (lf 891813892429758502) (lf 53332690034775) (lf 53332690034775)) (lf 3211569)) (node (node (lf 117108525670533) (lf 5771804724) (lf 117108525670533) (lf 117108525670533)) (node (lf 141300197744825) (lf 6272640657369000624136) (lf 141300197744825) (lf 141300197744825)) (lf 57731273498665) (lf 3482023)) (node (node (lf 158336117096476) (lf 1117012562409111606) (lf 158336117096476) (lf 158336117096476)) (node (lf 1663051) (lf 7453223273088327909388) (lf 1663051) (lf 1663051)) (lf 2023603) (lf 123154631262304)) (node (node (lf 8633859947400709554314) (lf 1053958868151484500) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1744981) (lf 909828289865531414) (lf 1744981) (lf 1744981)) (lf 17248821441) (lf 1008892085149630492))))))
set_option maxRecDepth 524288 in
private def p23270 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28c72bc30b068e133c1d18cbd1cab01a41aa4e5184a205940398e511ca70acc0c581ef0cde1c5c35282e69ca309440b28e4f97f22c5c0e986649c9b36243534e4b8906028a724cc87196e309c6538b2717220914039818b03a60824723cd8b03d5391666b8cd91a2e336a6cfcc1b15d2308c5ba8c2100be09440e980710412367a721c12b1c8337540f74e3f85a60b326eacdd50c9938f6039825105422ff456f8bf916c6074c159818b0412362c0f746ab8dba1aaa181c5cb0bb20c0a71dccb303a62c8a718c1690cc91b1635686c48c531c5432341c380ce00a40e1460380ee38c424f86030c51040e06781029c7308f471bc0c304fd38d603d81731c5d35760338d5c9c67063c0da4d759aea07ba21dc43f0876340a317c62f014538c61d280a29bd3017c6f44e2f819638b61df80be9c5700a400f810a9c5336640444e2784ba09fa31dc6f90c75389617b817c9c4703140ac4e2180ea36a270fc24b1ac91b0e0658e1c8d731ae438b86c29c3b01f412b80be8d07028c3418104872701fc1c94e1b80ce096405f4e19815a02f413e4e17809e026a70ac2a10cc9384e1508da89c2307bc00681249c1f16846814631814618c4706c6dd0df61532705c0ad04fd38266d686709c0f36640424e058456355a306c05b006e062430681ee8c6718cc0514e03840a09f2700c05b020937fe05480b904f937f628c83829bf70b840be4df98c52028a0dbc1b7037d1c0e38e87030ae137de38486411bb537d602d81cf006e01b26f9c49707b537c6211817e9bdf074c12286649adb0bdc139466580b6363c36e8665037a00340018d6c9b1f016c30e86451b1d1aa637c86a89bdb0bd410282788c87190c13c4deb84560a026f4c0d502c601d415982a1024a376c6c4864a9bcf1b7433a4de5817a0f826f1c19104751b0635686c09bc30bf413f4d999b32028a6efc62b014537760a0817c9b5f36bc0be4ddb81aa040a0f4c2b303d1376622e83ed08fe110a6e9c0b91ba51a6e38e869a9baf362432b4dd58df219ca6e9c0a904fd374603483bd069b0c5c1a64dcf8cea1b743134dcd818608ac13c4dcb840a09c26e4c079018608ac6d1460d8cea004436e860c9b8f08ac13e4dc584b2070a6e1c5ab1b831714386871d0e3519ae34586ff0cd51b5638e86d48e1f1c443874dbf8c62028a6dec58f050e0a5a6cfc18b1b3e35926ddc287052936e61e080be9b6f03046cb4da78b1e0a1c6d34db583d635d60518d750cdd36ce38a866c9b631c243304daf8cae36b638486189b4b017c0e98da49b570bd41394da980ba028c34181089b4f0a540cd82b88d331c9c34c439180fe0e426c5c66f1b1609ba6d2c03500d9188638b86209ac7358c1374d038ae217146818700824718a433680a3024607ba6d1c04f0125368603a805f031636446cfc1eb0cbe367638b866e9b37017c6c84d998c521c5430f4d9780f201140494d95808a011c0ab462d8c5a028a35dc7090d75364e32e8d91831606fa6c7c06d0002040a6c6c0491a39362e38b867e8c17182c0514d898e121902341c6410e1218b2305c60b0c5d183e30786829b0f1c5431e4d85835622a26c1c05d006e358603680a31ac218526c0c2651aff019c0e14d7d8df21932321c2f502f9182e30586430205025603c80949ad735ac32e4d7b82c6040a6bcc7150cb935de38b86489aeb1c5c31546038c0635ce329817e9ae30bd41d1817d01463584329413d80f604f26b7c6430df2198a6b6c10300da18f46b5c7150c2935a638b86369a4f01fc6934d678c1e1992377c71d0ddd06de33280a30c1e18c20d8c1b1003206da6b2c18b0379358e051867d1ac31c543144d5f80ce09946aec18f0385356e034831706a1354e0258d128e331c642e24697818e09f209fc07b027d184e30986968337354c34c41998332066c2c3429381d6068c14946b18e1a1a1e38e86868c231c3c30886b105f135660c9802e9aaf013c0d946918e4e1a426aac0fb02a5354e39386849a570a5c344c5c51a561a22382c7050ae135462d185ec8da71c9c3694d4f85960b3414681fe9a9b1c443444d4b85b2176a1f1c26103f90f661ec80ad07c5352600b802b066d351e16582cf00fa064413081fe844b064411281fc9a330c7c68c4d4580fe0f0c18f83929a8734dc59f836516653506137865d0e2a19f269fc2d3059d34f61e4817709291a8e38a86a29a7717e469cc2d70bb534de1bb835f166934d6034834c9a671be4321434f869e139626d84e50b0d34c60bb810a9a5f02cc05b802e9a5b17143728d2b8e221c7a0c9c193032a161a694c06907860d32693c3c5072534961e680be8b6f17f42db46db8e2a1b6a691c5910b6d34862c885a30b69347e03180c700dd3476031806e9a37168c2d3850a9a3301fc1e1838c8947128c25085da9a1f01fc18c8d0e9a2f0ef468ac069062e0d3a689c063019201ba688c063077a0d3a687c3bb071934361de834c9a17171417c871b0e3a1aba684c4610b760e0429c8d07888234162e286d31a071c9c38c4d01832e07f228fc5bb0a720e0428f4cff8b1216ac2638cfd8e1a1b8e38e86e299f7171433c86ff0e4133e62dd84610702111a67bc0e7027533d667a8a11084e28aa67ac42b08622802679c3f507ee00ba678c5bd05160b8415b41cb832e097c0e54cef88ba16ec23f83ed088133b6216843512e1) (ReplayFast.packedGroup 6 0x19ea36cc6e10db11b3e37086ce8d931b8436443b98dfe0ee218ac6ff06291bce37f86f28d8f1bfc36346e78dfe1b9a304c7270c111bb639386ec8d5b1ab437e46df8d5a1b7a36ec6dd0df50fc637c83f08cb31be432c46058e2e18122e2c7250b891c0639185c48d9b1c6c2e246cb8e42171235bc71f0b8915c638385708c131c042b843f18d9a0fc21dcc6cb07710c5635b83148023182400846078c0e0042302c6050021180630080109b5f016c6d74dc58566059412682e29b77017c70f4d7b81aa01746bd4d5588f63552326c15b0c9936460338dc49acb163c6dd4d298b7637621f1c07d07c5089603e82248b6f16442db4d0d80ae3472680c0691a190e3603f838c813701e404d409780f2025a1c7c07f071d071e03381c6838b019c0e241c980ce0722101c07d040507f603e81fc83ff01f40ff420180fa080267bc07d1a0116c62c885b08827164c209410b80ca042a049c0790125026603c80988833164c20c44158b261052208c5930821105e2c984168b6716442d945b58b2216d265bc07b19ed04ee03d813a827301ec09c435180d20d421a9c06906a519b618f8d288cbb012468f4647819236320e5c067039518de2fb85da82a309a46dc40a3814605446438cb7184e329c55c8ab71bb62c9c30c8bc9021e331a30cc1d302b6062c039824500be03440a180351b4a185430b86190e2a1c5c38486010c8e197433686370cae004432681271b2235940f580f302fe12dc1f782b50b3e082c2328d029bb704446634daf9b5e01b26e5c205035d19fe33887090c32369233ac075170a2ef410480d1028e07b46ea812482a3028c0a88c2318f232840398165056609440c581ef0cea1b743278cb30c9a043c5e1464d80e603440a1812482a30544051864d184231cc58b816505ee19fc5e0810f1945368e25f802e8cff050c6d78da48cf31a2c337c6ff0cf119360a880a30c9a19bc5748ddb1766043c612466f831601d412382b31b9607bc33787170cfe368c0878e3b1ad9368e1238da28c9b091c60d816505660bdc3268bbd021e32026edc1d3048e369430c87090d0235b26e5c247031603440a186489b472b4c0e98d6c8c9b050c320c12302f905460518151022232ca0a8c0a30c8219346d1414f82a217640a74da38222328a6cfc14502862d526cbc075056607bc33a86dd0c4e192400080848c9b19346c9c111184919360c582470c9a19240688cdb822204345e3464d822204340a18bc68c9301d40b282b31c820492320c1111901048e03a86590caa1be438b86730c923842051c0a30246321c65b8c27194e0914039818b06aa2e44104814503d619d436e8627010a00ec5e48113198d0d5602280c11a39048e0918c2318f232845fe8073056609440c586408247048c1aa864d18422fe45c382f7028a335e0b282711bae05f2326c24700ea062c3268be316c60594159820903de19d436e86270c9e05140428001024919360c58075048e05a41508cd716ea08240f5864d0ce1335e0c58075048e0acc320c1ef0c7b19c4384864104e10d561238c7318362fd45c2807502ca0acc06a820903da19d436e864f028a0492091c12306aa30845fc81650182091c138863d0e2a194c33e82f702fa05046e58d9686ab0d545f182a102d2062c12382f719ae1936384864d1849335e03a80c10cae19c40be81eb028208146cb464d80be1904081862b82262eca1aac18b00ea091c15981ef0ce219bc38487170c8219540b2827117fe0bdc0be814302262e92138c16500be0a846ed4123983631cc15980c1048e048c0a08d971b46081433787170cfe0bdc138412397ea03540b282b300ea049432487170caa3892051cd9f0c9a321c65b8c27194e2c9c6018d93031601cc0e9824506aa048c5e4804d02c6062c03981d3048a017c55c8ab7028218ac03680a30072031466b8cdb06c6336470bc317067118ae06a816300e6185430c87150e1218f433686571c0207ac0bf820b19de117468240a3869a07ac33787170c561954051817f0746125c1ea8df787c2336a1a6c079040a025a091c0d5031601cc0e9824500be00d46d286150e2a180432e8123002206fc1d1830b068e3364034834c9b27062c03981d3048a19840a083559c8e01e410282071c2e316a1a6c05f069a0d5430a84cf0e2a364a1a6c06d00720d3466b466181aa058c039805f024e192c32487090e2e186432086610c5619540368e01037e028c0bf80390682133c1ea8e448d4b01cc721464d9b3e37dc63c8c7318362fd412380750566059406a864d024a0bdc0a18bbd1c6219bc38b86a505c938c60268075048e07bc0f68185031208140d78c369b4701d403c81ef03da06241028da3186d355e338866f0e121c5c320862b1c960412326c2b300ea091c32686f90ce607bc0f68185031208146ab8c369bef09446fb82a117c62ff456f8bf900e6074c159818b03de19bc38b867f1ad937de1288df715d2308c5f181d31c6137de128807302ca394c0b282511c9e32826cfce491b3e37dc63c8c731612306c5c2824700ea0acc019820903da19d436e8627028a02126fbc2a11c7a2f8a6cfce491b3e392403981651ca231e46398b0917ea2e1412382b300b608240f68df70ce139460b2807300be09447288b1d19422ff45c482b30316035401981ef0ce219bc38487170c0e198431580110382)) (q (ReplayFast.packedGroup 6 0x5745eb467f8d321c620c6c09b1be21c140c6867e97af0d34062818b00be090c03a81eb1b3a377c1d183dc831b01340c6467f8cfe013c0c6c0c519d1026e6f8818b00be0d54051818d039a074c57c8ae9166e056c027824300ea2f640f582050136090c03a8bd903d609b40be865317ae1b820c6cdf103163824392818d1b4e3052704cdf10e0a0de410582050e4a06c46344e01862e34d237dc02d06711a761bc8c2a8d2b062c12180351b4a1c9430a8617182a35e46d98d69009e06f46cd81eb03de167c10286fb0516024c15c81410d3a03c434a80cf055119fe392867f02862ee26ebc49b083a05fc6eb81049bfb09142698d41037d37c60028c1a9bb710840844dab8dc235ca54cc15b0ce636746be86591532377a5e8c40501e51c160ad80050316017c121807501462f4405580a90182031459b849f17ae36fc3708de70ca607bc382818297a3028c0028bd1009a33a61a6820a97a3056c0c5824317a20304569814301a2376c6d54bd18316017c121807517a22b4c0a180d10e462be40278a9198d62a42671c17f0cae18e46d886071b3612dc5494c6b82b619cc6ce8d7d0cb2377c093817f074610e42408497167205e424a4bd99b3a377c5ebc3a9075637f25e8c0790316090c02281111522018c0ad805f048601d433886731b3a36246d88d7d0cb2377c6cd83a3099e2a645e8814301a205fc0938497087212043918bd702f236346354bd7899e2f5c3238bec97af041420f849506a6338a5e8cba501aa041420f835317a12a660ad8a99028603440bf8127087212045eb8179093e33a25ebc4970746127c24a8ce895330e8c5ea83a907562f5c5ec8179153136ae05480ab02b60bcc17a817d0cb702a405582430cb6194c3078dab1be1373e6e782f28c7718ec0084dfd967217a459e4df980da00cc5c64df1831636cc0f782b105e537be2678e549bb70ac46eac1251baa07ba549c0f11bb603ca548c34d03d519fe0c5805f048601d433f820717722a4454980d11b4a00d430a86171af236cc3008d69037a366c0f784b701e203cc2cf82b51bb735941f58dd98c121a1233fc18b048609bc0f5867f1771373e13485ea9b4302f41794d57808a025211cc209031908d611c85d704691c8e0c58243040e1c8a54dc04f012d2a6613480be8417062c0c6c2430e450016051820b1aae2c246408a9b1532090c16f8da1170a001410481450066043c0428bf5031a187a6d0cd571612076461b82431b42369e10281b09b43320461b82df1b42369c5de810f17ea056c54d8a99031a194c0bf8497093e126c6498c95077e03141f04da7986e3684068804f02b6369c6d981eb030a06d26d3c0350c6a194c079842f02fd36860a08da106f2324a0c6cd87031a35ea6d0c04f1a63031404a42ff85fe34c26b6c085000607aa69bc0d502b6187c31286290cb204940be8705856219d617a82f2800b090c5c28209028a362c0ad8075177a19d4068803b010a188c30f86250c7218a46d9865901e603c409381eb02fe0fa422f8d65000a1a1437086138da61204220420b8146355c584820b170a08240a28033010a184c311420b84163202309cdad00d9106e0ad8143006a36ba105c24305be082c5de804d021e2fd420d8205040e06c461b409b8282026a20dc15b15362a6469b818d0c2a01b401c83671916385c647418d81aa361c6d9870503da07ac2d0841b056a063415386130ae11876062809684df062401b81eb1c1201b2105c05b02b62a6c54c824300ea050c068803500da185430b861b0c3a18a43708d690cb2183c09380f302fe0fa422f848108821b4c38c820b04dd355e0ad824300ea35b45c28209028a3204088811317ea2ef402e803b010a355c30f862501921b8432c8c931b2f0f540bf4d8f8a8608ea6c5c03d0312360e0428dcf03d535b60608c811aaf056c088811317ea2ef406a81431aae363461b4d578486081c0c4804103d619c433986391b1219640798df10209350e18e831b0b0d34de6c78d7b1bce34cc0f5861b000601b2698c5af055d1c9e2fa8d208e4b090c10381890e47362c0f5471f828e1c7a390c11117f11c7e06886488e3b36ec3318d331af51c6e0b58d568e2f09346cb407180e238a20dbc05f036d0d3e034834e8c1b01d4306471582ba360a324c24d0c9107a603a81e88e23091c6b6470980ee37f2383c4fb1a85040e0ae810280df01a4037470582ba380237fc15d1bdd1bf61258da08df716f46d346f986f234da290c0651a6101b602d806c8a3b16e4290451b8b721472265c5b90a3511162dd8444888316ec22044c98b1613221a5c58b099504960398124837b017c0de408980e202220f5c07503d5049e0398126825701cc095408580e20212030c061069504a603981288383017c0e041bf80be06fa084c05d0211041602e8104820f0174083408780e2021a045c07101150a662c78298852f163c14b429b8b1e0a6a203c58d080d0a562c7829483df01d40f7438380ee0e0a2d5c5890b550ade2de82b6888f16ec22344438b76110a15dc5bd05750ae62de82b883db01d40f644cd8b161332262c58b0989131e2c584c68deb1c4438246958e221a52372c7110dc91b3638e86cc8c0f1c2430346d18e121b4231cc7090c711b8638a8df88c031c5430046b58e2a1bd2359c6b50d651a8635a86a08d1f1ad4347467b8d6a) (q (ReplayFast.packedGroup 6 0x3784640405b983631cc643824d067e00c458482b30c320bd40ad812302fe0014061807300b637ac61b405b892e016c0c481ef1b3a377c1d183d507c2324a19fc005018632041a480050186050460d8143177a0134049820500622c240ad8dc9186e3204639818900b601cc643824d056607a46ce8ddf067e03540878bf4867f0e8c639860d06160cfc69a8c8e8ceb05e4179420f88ba016c370826f0902083c683465b8c9a1854036800100061922326c2b3049a18a46d981ed001a07ba0f6c2b302ca0492018cc1b000a00c46408b85018e31cc0f68c8706930bf41a441ed83da044c5de41ed828e034412682b302ca1c7c09281850312193c61b8de70092372c0f6434984b609fa018c005183631cc64080310692321a0cac22d0a6206540da464184b605e47174635897214c2315c67502f918660ad864086930bf4063825b04f2081403c8dcd0226044461b818917ea01745de814301a2096c0ad80c700c601cc6eb8c9502f238bc1a48c99049e2a640f54031856609340ad804502262ef406881431baa06140c48c37045606ba002c031000a32ca06cc0d9021505460ba806502a1181e0bf80870a93188432a4005806200146514483806605146d743b9879239521a4c2691a490aa61e48352813735a4079400580623094002818b048a026c10481eb1bce189c339865900ea017c018815b028a05fc6df820b0116125c1d183d31646333406483da813700c46128031171a001401883551646026c06283791999026e04d804d03a633a211cc31701470f2469a409b955e2ac430c8bc68063028c04d803118f2308c6508b890496062c0a28215189e08e458e82a59b4e082a14fc6170c36188432c808702fa1184685423982262e2463c824b1846051410a8bc3007631e4125815b031603446ea82b500e6017c16f86351b0e18a430086e1024e08e4082811117f908e61858345090632f46618d01198217a41d58cc4842b08346c5420b8066360a018c09b01460014122803118422dd40c5820903d619c46d6820b15d2074c019806c841709146108b75031618ac0a4803b055100c6018820b170e00cc0a28a9f1546074c0ad82df1b5e01b430a86170c3618a43108d690cb20214043817f042a119c2e286a104722f040878bf901aa1bfc67881248473034432680f1050e0ada105c2450316082c01982a48417074c3928b7f03620814105403180622c5c3908031170e2c5c11c803b02262f0211cc0d500622e1c0a28b1702b6017c16f8239039a310c3238cad02262f0424f817f0cae195431c8d891aee03c40818125050a35940cd82b6847303540188b87028a2c5c0ad8073048a017c089814f1bae32bc0bc82391886363405580c91a6e32b4043849f07a236aa11cc1a3042608d43c940318316056c039824500be08e40e6834900620ee434a829f0412051401d81eb0ce636746f386591bbe189c0bf808b07a6044c6898bd48773017c122818b039a0d24000815b00e6196c3038209028a07ac33886730cee36746f38d891afa19643568ddf0c4e35ec082812702fe022c0dd871b07da118422083d30dae152420f83b88c0f2dfc0898647173a2d540218b951a1a02b41af8e0117310d261528ad116fe0a7c3238b9d02b601cc06a8d8d015a127c1a481131b3e05fa1a4c6570ca6362430386e1020a0c2c1a28d35173108e60c5823906921a4c34acad115be00ec0878ad28d27044c349803b053d0d2611c818b048a0a94568829f82222d8a11cc18b048a017c14f865b0692044c0c5823916aa010c6a98b948cb703540398ad10412051463581ea8693044c0c5815b048a367c1a4869300762e745bf849f02fe196c6c6469384722d521a4c2071b1601045aa429f831609141528ad102260a7c06487231b1a2dfa152c14505510a7e38e82a5053e03540c5815b00e6091402f8d9f1baa16f41548a79173a2d54391849f19c50aa61048d82800b306c0028c728137028c1aa809b18f2308c6508b1d06f2330415481cf0692313a31ac6350ca603c40be8605852a0d3634386af05f10d261b98367197632f40278e16855303140ad80730496062c02f807905be0d3403686150c2e18a46bc8db30dc235a46dd8d9b03de0e8c145859f06922ff4154806502ea043c34980bf17861b5413480d1028603cc6628601024e0fac1db845f08810d2603980d506910d36062824b0316017c01880391976025c10281eb0dfa36742678ddf1a2e0d0c65e43498496062c02f806d0c2a35e437086011cae366a17fc49f02fd08ce2708e54831b04146b781c081370d54051809b18e62a846108b17048a01cc0e9818d178201340878bf902c603541bc8cad0e0a08cc621837d19620bfc11881b08467017c0c38df5006e1c5430a86170c0a0e8c6c38d79061604140df8349099e3954655418d984201cc122805f05be034401a815b0286369430a86170c3618a43708d690cb2193409380f101e605fc14382b707d2117c240869f0db2110204dc355014601d41218df100be062c04d80c5031a07340e981d515f22cec02786950e0a0d3411981ea869b013c062834c84672ba40878adf01aa013c53682ff0462024c0a08c6a846308cc11885da8e0b03140a680948d2b090c5748ad30286034457c804f018a01d4548418d813603146f8835501460b7c0c68ae90d2a2ecc026810f17c6) (ReplayFast.packedGroup 6 0x36746c48d7d0cb2377c138803703da0344081817d021e365c666417d9b2e302a081cd9717a900de6cf820f028a2d8a000c15b00b600c401b81cf0496062c00281030002316c5c8814505490006002803100b600dc0e781030496062c03a805f056607bc33886731b3a379c6c48d7d0cb2377c3138271074605f40ca820f03da00040878b8d010e05fc1eb849707b63332107c10f028a2e320cac3a316c605140bf849707aa0f6c605417d9b3e07b400080d116aa021c0bf83d7092e0f6c5ea41038206316c086c22b1535040e125818b00ea017c15981ef0ce219cc6ce8d890cb2377c1388103021a05f417a8deb074605fc24b83d507c231a20bec2b30c3104360a08dc918ae050c0878bb882072fb46e4822b0282022e0be82f5050100de0ad803100b6092c0c5807500be00dc01c81ef05662e44019806d0c2a185c30d86e10c4219641d18145010e05fc24b83d31bed00e6125807500be19c46ce8dad1b62377c0368d9b074600e40198343099e2e5468a8b98806f0014018805b006e022c663808b15722adc06b810f1791035e125818b00ea017c0688035028601b46ea86150c2e186c15a86291af218046b48659024e36ec6cd84b702fe0fbc2cf820f1525022e125818b00ea017c159865b03de05043388d9d1b9236b46d88ddf1bea01b46cd83a300720d0c2678c611a2a319201bc24b031600dc60182b30cb607bc0a086711b5a37d40368bed0066035a01bc24f0496062c135866505422adc55c8037172200cc0a2806d04161984108829e806f092c12786650542035401b8c5b011637aa01bc24b0cca0a840c5807500be00dc6fa86151b0e35e43708601020a366c1d1830b068a133c72a8cd881170bd4125818b0116300c159865b03de05043388dad1bea120c5f680d79b922d8a045c2f504961994150841b1792120c5c8808b040a08ac1378c5a8117013404b405b8062001406b805b15d2031c12d827f05fa309202dc24b0316016c05480c701862b440a2815b01162b7c591810f02462b4c15880d11ba9022e0ad825b0496062c06a8dd505620bcc17e8b2280b7016c1a48b2280b7096c02d8081011605d40888145021a053c0ad824b042a018c0c5807500be315c02481030ca605f417a8279040a06540f587391b3a02fc1d18dde820736cc119408b8496062c02f815b01160514081817917fe03546eb8cce8253361c6b9410380be062c125815b0116051410a806302062ffc00a802504b6092c0c580d51baa0ac462b81af040a07ac33986590c55040e0ad825b0496062c03a805f017e0e8c6ef8d9d03de0ac4094408b8102096c03a82fd022609e46cf820503d619cc6ce8de70cb2377c3138085011605fc01d803f07a62f346a98bd480b7092c0c5805b0206056c0868d9f16aa03446ea82b1171a048e0ba825b05fa0bca081c17500c6096c125818b00ea017c03c80bf0746056c0818dbf0c5e05046f3865902fa37b40f5405b8496062c02f815b00b62d8c5c680d504b601d417e8279040a07ac0898d9f1baa048c1588675173d016e0ad834900b62ffc03c806304b6092c0c5807500be03546ea82b1025205e466781230467380c0f54129849601d402f823280b70d240ad825b0496062c02f814100b6040c102817903d619c46c4812917fd08ce05f8d7105e504a606a8105083a333a091c6731afa035438d81268207018c03a80791b6e02fc10283a31b69035e018824b031601d402f800501ae031c06180cb15d22c9c568815b166e0acc0a281231baa07bc326817f0002367430f8ddf07a6021a06bc031000a035c6138ae90c2608cc5ba815f150e2a14125818b00ea017c1508129176600ec0a48103019e18fc3228d33002218846b48d9d1ace18bc6b6808701e60704108846b06560fac25b8347062a1b2a119c61304663054022822b012d08ce150860d028208cc125818b00be040c02080cf0c7e19146b48d9d1ace03c40f581a71b751836125818b1b6e08140f586711b121834309cd9317c5183602f82a1020608ce5d981298226309206bc0310496062c03a805f000a08cc0ad81450c1a29ac5378b270566192438b864d024607bc00080d70422187c0bf86731b3a021c2338d7d1bbe1c6430981288c1b092c10a860d0cba316a31ec45d0d6d18360c5871f1bd218f2240c25d04f108ce018824b031601d402f80050466056c3068b2715a20acc6f48079024607bc56f817f0ce6367403284971afa377c09483a30872120459c81771a7a02fc598825d076a2cf2306c03103161834349c0451a3918f666d8ba502262ffa306cb910c9237a40688b63021a2d52127c16502c6300a119c0310496062c1198b270566050c0f78ad30ce236241388adf021e2c8a119c24b0316093c1198b90849f05046ab42339b3e0acc08681ef0c7a2d8a02dc1411b6e024c026814315a500c60028c7300622c24306825b0d26016c1278c9904fe02b40658c9306f60dbc1b18c971916323c0c4c3170465016e0028c1b18e600c4584805b170a051410a8c370312032c649836f06c6322c64780571c2d062600281890c191a4e17e8c808cef032c1ee460d80622c2402d8b85006631cc60d8005190e093415981650c1a1934091861f010a08141bc8c93019618640bf82f5092e379413c460d9836016c0a28b84867f10e4095405b800a030c02d818984b6)))) (q (q (ReplayFast.packedGroup 6 0x1f403d82bb150619fa35cc2d700f2005403e80250d5f06d411e469f8d961b9c262469d80f201f403d8b6902922eaa34cc015004a06d2138c2710a351a56090877a8c9b16f4366419f8b7a067a324c07900f6192432646558d1e1952349c023002a0402341c53f0eb519e61438d2a8cef1d9c21887608ce31dcc21887808ccb1d4c21887588cc301e403d847902a9196e0a4814316ed196605880a504f9195638985aa8c9b2eb40a48b6e8c93050c0a28b4e8c8b014404b42b790e20cbc42e419f8a76079c38c8699056d06760ce819f0b0d190e2c3819f059d18e603a82431b7d18ae30e82db012918a61d6831300c21ae41c1462781960f7a312c3b10626135c030462381aa13a230dc3cb06a5186612b827c8c2b0ef41ee461399fa16aa306c4b306950e5e1cb839516a1181e1c685328c030fa4684404380862f422a4c07d04c202fa276c0e5027d13a602e8682896f015c0da44ab8bee17aa252c0bd015a0714241c0191a39106e0b780df02150cf61e1833c87df05c4162826105e50fae16283e2850308bc061809684f70a04055827a87ab252c41a850512850f4e184864109590f4625884c6869311e4253434788ee10421a2c0db02710d0e1f98410867b0c7c72a4335866a006c19e4341850a1a3c14a432b88e60fcc20942338a6e08ca191c56d09890c561f9841686171b2c379851c85c707e469f42b587e61142152c2d30bb50a7e07d841284e31bcc365426f83f214b2127c6c70dad091e14382ba846701dc03a822b8966147210bc05f0d7e1aec6b3862d001206fa10ac07707621b82107c017035d07b603c815483d7014404a419585660b9a0bec0530369051e12382f705c501c625c852a807f0e6401f8070824f11e40ac412586ce0dcc65c410d84ba0f042ac4107889a32da081c4ab0b961292078c0850a9205fa06bc0c701a3012c68e40938982368a045c4390929021e27484ed0b0d01b623d85da80b70c8c1908586806f01d412682b31ae900d612d82fd007100ce6a183368063133c1a84005877a3952000c005000200dc0188ca304b60bf401c8379195900c60008ca30002308465381650062094401b807300be001401a81cf1886016c5c3806d028a00cc138810f17f100ce019863f1a661884317808707460f4433b8cac80db310c02d8b8718420594128807300be2f040a3806d019632b4045809305fd022e019808501ae3662036cc211886016c5c38bc1028e01cc03682050116024e0a380d1006601cc32b86550ca618e43108d770dc203c40798087024a049c06b8d6508be1504196839d0d921a32036c033010a187c31286e10cb20e8c06b817f1be632b202dc0c3021900d66108ca702ca094470a8bf9006a2e1c019806d0c2e18840818085010e150402d806d0c2e35a430a862904a2059413580d1083603c409282e10126041a081c14700b500d665382511842059470a8bf9006a016a049c1871bea35ac0de403584a2059470a8bf90126034401a806d0c2a18a46bc812508360b840de8185030e381462140938286016e0878bc0806f00046108005162e016c651825b018e0bf40888113006e09e45fc8bc1170e08140b180d50076051c04286230c3e189469b8d890c5219640bc8105024e05fc23f8cae80b700140008b170062329c02d8ca3184205941358113006e2f045c380d10076051c08186211ad235dc0498085010e03c40928541020f359433c8216820718fc1388720812700ec3108d69010a069c078405b8002329c0028b170062328c0638c2102262f0401b8b87028e016c13f8113018e09740a787a70a5e150c140405b9842044c5e08037170e051c17a8cd70e4100de0638692800300c4002805b0002096c01b8c2505fa1a7401cc0cb04fd00de0ad824b0316017c01b8039039e024c5c68c570206032c666814506de082c664820500ae1bec0d9410384b60514701820a8127024c17e825b00ea36fc6f3810303d5024e1a480cb05fa096c04981450416040e102827a81af0f541e8860681272e741d583a9174217a45cf4039806e062c125803903d6024c0f782df0b7a37e430d86590c2e18841358b8d0066120c108814502fe021c2338aaf1a15024e0c5824b007207ac10281ef0562096c17e827901520bca01bc25b006e186c32c8093039e38dc17a82fd18ae37746e44093849600dc30a818b1b6607ac10281ef0b7a186c32c810301262f1c55780d68127096c061804d012605043214103806e1854125818b1b6607ac10280c304b60bf413c40378186096c6fa8e3705fa371c62b40018002309c0af805b000200140188037184e040c065869c8207040c61281cf182a05f4125818b021e2f8c15081071b4e07aa083c24b031601d402f86711b3a36246d88ddf020e07041d18341099e0d4c614417d96ea00cc125818b00ea017c5d981490416081404586550ca61884370808707460f441ee8c2a82072dd4019824b031600e470a806d03de2f8c30a8d791b760b846128daf0292040a01bcc2702be030c6138037039e043460a4037984a092c70a8be3031600dc0be86150c3635e46d986591b7637ec0f7417d80da00d4081c10f176500de061824b0282372460a826f040a0262000c05b0062001400080c3019600dc5c881450316092c1058205042a06c462d403782b6092c0c5807500be0acc0f786710ce6) (q (ReplayFast.packedGroup 6 0x87c13c472b88ea176a357c5d30d5d051e0af81468e4309140db471d85a60b2a38dc47502b11b5e3fa842b0ffd1b560c386c784a606fa350c47b08211a761e58e54889b113409f4199833235fa12ac43d025505b60b6825505cd04260b180d502111a5612581c08cff038c085467b85b6055409380db027d19c64e0855113850c9e1e38525064e0e3a332c5990b3625e228fc51f0c931bcc36b406580ca018c08b46358e1a1b8c26245fd8b4e17aa1d0c53d074116de2ff8d388b6712cc262443f88f212a21d0c32f0a061312191c6cb0d8e0e82108cd4d0dca0c8c14b41b380fe01f431a419f8366067c10842fb8b1e0bea108c50d042202c40128d7f03661d743a2878d03763212108c21109f606cc3a2878d0a0216dc3c842118b4e13ec0d982110dfa1e42108c5fd0b6500063af800104221e420cfc5a3033d0aee29c871a843301fc03d847508a908462d185fd036616d20cfc5fd0b6902ce148858680031d7436a81b30e8e02cc32480010e761d6c2c480b100f201f4012807b08c6048414585bd183e2db45f082110b8a1a8415c82a11afe3062000c7470166192439d85890b7a00043b8846d0efe14fc2e2868f0d3a1d32000c74701661924000873b0eda06cc03c807b01062db409087810ef900060d987470166192403f807d0e3a11c400081e7033e1ccc33f872e833f0a2c2c481e70a76116c2de819f0b8a0aec16f867b04321d2a000c747016606cc324871d08e2116c2ea828b0b3616242de800100fe01f433287310e661ce41f48531095e340a000c28b0b7a01e403d80010ed61a5433840018b361624058807f00f201f4012807b0a6212bc25c81c500021c842a080831a062db421f877c8e431c843b08d0307d21d9238ec1b30e6a1d9c041877100f2009c00a877f06760ccc5c5467f8702328a324c7150f0902ce3a3807900f602cc324871d05b219fa38ec7470166192438e85890b7a1ccc22e86650b8a1a3c39b872b0d3b06b46b246658a7e1cda324c665092e192421887308c930a2c2c485bd00f201ec16c8155029e116c0758749052e1a3c32485c48ccb125c396866505b21a0e03c807b0cff11ec0aa40b38e8e16242de8469086202cc34187530e321c743698757024234a43aa40b3886202cc215876e81671d1c2c484690b7a1a7429f85c50d420a2c38e80b305720484215877481671c7405981210ef902ce38e877d05be1c7436a874708d216242de869d0a7e1c643698497016602c40578079004a01ec69484950bf217bc2d381c50cfe020c3b14303892a17c210cc303010609ac10c469d88561dda338c08316d919262a0872083671b54156879103661d7c3a38729016200946bf875d05fa192416b807900fa00943c4817d0e7e08f2324c07900f6053c39d869d0c920acc338473f8e8a166c29a85430f1e1cfc0d587508e7f12cc3a2850519fd1ca603c807d0d3208d2392c4c70e471b9c3454717850a0a5a0d9c1b30ebd1c5616c86608d2703ac0ab4677876218c2180c6dd1b7d06ce15687910daa01e403e807b0cee06cc18087290d3a1a4c38e87410e7e04840418b68860300941028015035e0c0403e807b0e4a303a180c0b1004a35fc10280a500fa069c18087150e2e2bfc0ec827d18e11c5e03c807d039e1c5c56d8ac905fa2c4415081450e591c56089869d0e550c0610280b1014a01e403e807b06022da237ec7450a0a1e220d9c0b1040a029413e81b28cff2d7c5b382a116dd19c603c807b0cfe19220d9c1b3055a1e440128205002a1c542e585d90cee0c1c0f385d5040a01fc03e807b0dfa19c429785310bd2160422c87588ce31a5423984710ce11c5e0e781cd161d0bee3448d6483671b5415687910cee06cc17d87170e461cec34e81210d261d6e38e877c8e4b1dec39d4723840a02c405286fd0e4609f4392472383ce1c8a392c7250eb31dcc3a5c72f02421d92392c07f00fa01ec22b84550b0214cc2fc85e9060d1c8e34a871d0ce11c5e1028015004a1c5c3ac87158e4606bc38a471781620814052807900fa01ec5b486fd181e0c06109827d18390bee03c807d00f60c043ad82fb0e2e1c8e03c807b041a081c5b542fb85f60c0439181210e4a1d2c34e475b85f60c043918205002a00940d7871502421dec392874b85661922391c205002a00940d780b11afe01e403e872d0e521cac0d387150e460acc5bd820918911c961028015004a06bc18082fb016235fc34981130e3a1d5c3a087250e9506ce15687910cee29ac39d8121040a02c40528015004a06cc13e875b0e2a1cfc0d4876894db12cc2634a6b855a1e4433b82050162029400a8025036609f43c087730ec91e0603f807b0916115234ec69d028a1a7403c807d02862d223bdc07900fa05145bc47738efa1cec3adc07900fa01ec09080830e2a2dac1038b688eb3081432c46958d2a1ce2390c53f0ed119de16c807900f619840a7815501d603ec22d87491b7a1a3c33b85bd0b121c823a4c74d08621d22392c07d034e1c5439182b318662bcc0e98c488e4730f45f382a118591c862a085c48e3f0e04220471d80fe01ec23987048e3712cc0f383810a391c5e5b4821318391c5603c807d00f62d94607820918211c161f984568dfb005401281ae8cff19fc1508ba302922d7a36ac0af0046042a35fc4d90b0d19fe03c807b175205245b342bb8b7a) (ReplayFast.packedGroup 6 0x2e762e485ec973317e417485ee93df1c643698cf8918b23144f746a38d46194a5cac9ef0a7227925c3c47b170d2e4607d81588d270f942b78692971b069c14a44f789ee13d4543c3cb1a691a4e5438416835f064c0d7421b8b1e1adc3658d4d0cde0a6410d80810d252e2e0d38af2964311a423387e4961317d4584424785a2091c2fc8b208e8f33fc386856d0e8d158e2b187389713119c22e89e2970f03ec20c4b858a7e2dda5bdc3ed08812de60d681ab10312dde0d6834096eb06b40d588209273246c230893896e70b3c165826103fd28e64f3846114710c2e16681e506152dbe1bb837106ca33725b6c58305912dae23983f308220cac18c8b6980aa0ce25b3c0eb0e2d2d8e0d3888696bf2c3430647ff8ffe119c23487e28f4711bc3d147ff93ce11bc3ff47c196be246c23787c096bf119c23487ba8683163c1a04b3d9a9a2bca59dc3ed1195184630885aa8c2714dc30985b296730fb45014a2587ce28924f0c45f08d6278259bcd2d0b652cc622f846b12312c9e29d870093bf117c235846513bd2c8e2b9857509e52c86174877c963b00646c84b17850a167c3044b11837630ea481c59712052c36391829a9613168c2f54aff8e720d2a55bc597156d2be60d68af3850a0a52513c4270862289a462c53711892b6e0d6808304350d061a085c493df27bc29f853d118d27be476854113dd231629d853911891fa621587e88dd31ba4375868f0d9e2b6c14c4ae984d608da56fc33301de1c042b382970d9e2b6e2b7840695a714e429b89e693e714e429b89f295a306ac1e84abb884e1fd255cc3bb071d2ade27e85aa8acf1a3434786cf0b8a159c2034ab18a7a18d2557c31f07860e3a3bec77d0bdd2a8e21387f2954316e42598537153f34b426349519b7a0a5c1428950953728ec2158a228423084435b4a998de21b942d94a938b12162c4a247b18bea1ec2548c029027d2a1e0758296950b0f9c37a422b8a6e08aa541c32909f616ca3c0c5f90bd519e62de858f0cf1157636786e88a3b1e042ad855d0a3a192422347818e320c2c369878094f3169c27c4a6f886228a62138a2894d7109c49a416f82de037c09d424785d2091a35ec6cd0d6e1c346a686bd0b5527062b5830a8df31a1414a40b7816e1be249bc01b0369047608e811a816b007c05a82028ee309dc11f42478bf21dc20cdc24703363592486c80b01de287a185c5b906151e3e2c5878e8f6b10a44fe47718be217bc2d387708f63168c2f747ad8a6e285a3c7c5b90a6e12cc185478d8b7a16e448644238862108c49b467b88f219ea357c1611bad00de0b280368c6b13f431a424d8b9e1aba0cac24d03291e260ea8dfc8edb14dc3b64707879e1c1a3abc5430ead022601e80888e870da43a1406786ce019a12ac16704a91e1e065861483d309340f4470987621c223bdc4730ef50dd60b983748c1b14dc306462b818a18aa037c0c700dd11360b9844c844b098411247378bea1cda083c173020d1e162fa8d508f07097c67b439187220e3c1f98319082d1e062b584468eff0f3413180be8efb15fc164477b826a1d7a3bcc2e90bd91dde12c81c88eeb00a400b81b48ee7063c0e3411d81b2047204cc0c501311dc61e382630a52156234ac18b0d291dbe2fb85ee8edb0ccc306476b8ed6295429e89f68ed714e429b89f08ed311dc209470786c60dba05bc0b70e0d1d9e063827e8ecb0b3c10f8d468df302dc37c8b3e816f0d9c05b444d81ce11323b1c0c11aad1d863d787b506661ec23afc3f308a51d760b983448eb7161c6a184bd005d1d26270869c8e7f1cfc0e987488eb31d643ad87ad03561ed23adc1a703521f0a3acc7930f4a06b43ca475783f208da3aac5f906091d4e29e84c48c6b165c25886350b551c861428d028d8f135c363437b830e1c821bac44f0275089615f822486df0dec1b7837519c90dee66e837b19bd18861ba8aba810b18840424749839e31323a1c3610e911bfe15086fe8113084c04446b18b561ac414b43df86ca0dc4595406786e60df466f401380ce0d9c00940a7831606da034c53f035a0a6c032c7230999004e03283df00ce17dc03480a706e60de40098cdc8e5f092c6cd406787be01940348063003e029c3a9806716660dac595817d15ee004c2ff872f0e862c6a3a9c06306be0d6459685f70027004c2564751966a0d64597474f86b22c6a3a6cdb1037d1d0e0e687428e43073439047378b4616c2010c6550e2d004e0108013081e0cda1efc3df0f051af62b1829680cf01a40338737192102de1bc837d19c9029e05b80a707b91aee35e86bb1a6618b4003810487bf125c1ef474986b62cb2399c73316190f7e1ef87488e9705240a18b728e9310d421487788c47058c31147478d0e0a523a0c1ad0a7e1332398c2d50e610f7e3a1873507bd1816142860487bf1d041ef80b5014e01a40318013003e06d41af837915ee073413f8b1a8e8b107c5f247418e6e0f7a39fcc3503b231da39bc06900ce018c1af8379160d0f7e39a87430e6e004c00f81b5016e029c033874f0f0e06ac1ef8c388e77376414a47378026007c0da80b5014e09fc39d81cf03a61cdc628473b814e02d413f80630026007c0da873b0e6e2bea39dc063039a1cdc58f47398e460a5239bc0b7014e0f8239ac2ad0e4d1cce0e68b208e6311d409a81528e5f02d4053827e8e5b))) (q (ReplayFast.packedGroup 6 0x291603d807d059d28d62e6815880b303e402c41fd952207f247ac07f146904ce09988f487b702a41ed4a4382e204fa107c029041d28d618c802e9457033c0824a2984c2080a192c325071928962108622941b11d41fd8133141a2f9422b4a0d88ea25ec229838f026634ba4f7c60d144a28320f0c1a703c1277e0d38d64931b014430e40f788f633cc01780f7082525fe1488d4292f711d42284977878e0e324b7c18b006d24ce44681bb149924660478154922f02fc047867a91eb0fec22948e587ae248231bc4790c6d23762a184790b6d2366216893491af28742138a329197141440f48c1886610b446548b587d2117c32448a380ca0a5239dc4b309951ce65058461139d1b2647b81ad129519265ff87188c870fa459d460d87d22ce22e0c2ef17420b22201c47b0825086e10d84031491158e3248cf88807100c10d8499885628c2201c97f0437086c2c28403053f11ec14f444589961924222439d88c227a210dc21b073a293a211c563098d0e7625985b908062ea4515821b8846086c215839d0b8211742dd88dd0a7e2ddc4bb44238a6e086c215839d0b8211742dd858b080611ec211847b0b760b5407d8d550826230408f83e513dd108e29b858b035a1adc6a686e5053618340758642873b086c21588a31266086c2e0839d096614dc215845d0b76162c5c38329164e1adc48b86c90db21b9424c834a873b086c1ce842b0846248a2e0c8b50806086c5d48b9511ae17044728b5f08f606b407d8a9b09661cec1f2856f082e0ca439c860c8e77162c39d897c91af236421588d691b310ac54d896f0b722dda45ac403175224f23b6c47d13bd190e19484188437190c1ce8a430eda047c10d476d88ba16ec21c8a290b16236445a81ad11c20fb43b648d9945215ac25988d9146922d622e85bb087228a42c586b7167a246210dc39d0c86290c22e85bb080611ec514858b05aa0b3c0f2821b096625ec0d688b5181e238210dca2911ea086c4c6497b948611742dd839d1452162c35b8d4d12f62bcc45a497b8b161adc6a6897a8c87190c09a8a848c87100c1ce864314892ea609a864385aa0b2c2c983f30ef6179c3214b5f8b32166c4b74a998da61112542c39d1489290e1ce894a945314fc29b88f48807100c5248a29080610c450b4a29880625fe1ce8a5692f7252c57c898e92e3141441f492995322ea246ccbab0b161db4259892914851db635b87010dea1b64694897e88071db4508897b150a28a42dc853712e2100c0d6842711b1100e200840316bd25c62c586b7084e353446c8af912e12a163b68a11125e109c4bdc39d14a11db6462897b08620e7452d839d12f6108c232858b0b7212cc35b8d4d0dca1db40d688e1150a22d23b6c39d12f61db4579896492f70e7467a8a1e9233263445a897b123225fa515ca2b11d50e761ce8a49073a3054527473b850a1cea60ac39d183623ac25985b91457162c4c18a3d128228ac0d6828507da16846ec8af297cf218c230887e843706b4142821a8deb0a142d086f4950b0a142d08a84975312cc28d4a6d835629b2321c64316e52cde2dc8b3694db2bcc3918a6c96d716ec2dc88e295ff06b4541c73914d925862dd85b9147d256e13187849253341469449199a521b6459347b5878a1252322c64909950e761ce842f05aa16442fa8c150f690e76217839d08ce11745b5839d08b6119c21788c5096624643228135125223144ad88bf050a06b449dc737052a13ec392464588ba119c4e08ba911860a140d686450529246622d845d08ce24644b08be68c8b1a2c3738a82873b10bc46282d5183a191449d839d0aca15a45b5832f15fe306e2fa859105aa306a57fc8e3035a2bfa5b5c9cd13c611ec4b0c13512530fcc5b58456873b162c38086b70d923534372892907ae0cbc1ce837f12c2238c38288d0927717d42c8893a8c8b162c2dd86450e321adc3698d4d0dca24a41eb832f064602044b088d108f603ec46e8157023e34a24b0cc190e8124a64638af912c119164948645170d307621788c5183e0cbc2dc858b0d6e1b9460e470588f604d43824c1f8b72162c35b8d4d0dca2a0c48a895b15f222fa541cb8715061cda60ac47b182924ee16a8c1b1275307660c85b2983711d460a4c1989f61cda60ac5450bb5303e14283ed1c1d2a862c58aa0964f16e459343db81760f6a605c3cd09290c0e2fc83029807169c2f64bff8da6110a5fec42914012fe6028815697eb00a401683fc97db10c4215892297cf119c232891497470ba45d14be5878a0e3a5f1c46b13d52f862dc86cc97b3119c4e749df8a8e17aa4e4c285176527064ef89c889330e041ce839f093208344e0844097af0fa467c4bd1803200b419b4a058b7616e451d49c99392119c22e89c6939327242308a04941316ec2dc8a0894270a142cd82a69407284c2178435140528b65e082c89427284c2198a2c942727ec2168a12945b10945164a038852280a322c47b01f619146aa48ff8b36166447f4bc988ce117448c4bc785960b3403e8bc0978701ec03e82cc8c8b106c3224bc1851a0a3c0174bbd80f601e40ab4645977a19140ac4bbd82b2030408b4ba3859a0b2c03e857f17452ee623d84189767163c6954bad85d20c125d5c5bb0b72290a5d4c46708ba25725d2c25703fd2e8e2fc82e91a9e0b345d0c2630bd92e7e2cc859b12e1) (q (ReplayFast.packedGroup 6 0x120e66484829997123c0814cc9815a00b469a4cc79a6a02b468e4cc3899e071a58ecb1d1a392dce18780d116a11cb605682610e59029e03a80a68f130fbc5a146ad839a074c5a28ac307d70d7c3238b568403058426981d5048a089403a807300122d245a18789037e0b1413082050cce080435685170a950896122805f036e36fc1bd8d63030a062c36e8b45040a2d242a5822507d60f8c28b82c116e51ad63368b548a9b19f435a854c99732d340888367158532ce0ad841b168530c60888b4c8d7f135c18683b500c1137e26f86be985f0b6c0478158868b104c14f8344934b16e44d2474b85a61d2a5d8c3ed088126962dd85bd13490e5e1cb8bce87332ec45ea839916ad2ec61cd839516a92c0600d8e5495e301340804aef80aa0402575c591055e2aca56dcadb18b232140e78b2495b72b6c0eb81d115e12b6e61881dd16051d2e69f8171059111260b98449027904e607281388e671ccc575874b15b61ccc575874b15dd2bae39981db03ba07445804adb83aa2baa3c8c53d15b51bf61b18357165d191637e879088830e0429c8645088106ce2a181b2959315fc2c184f286df13ec1b4836e8e97075c0ef81dd185d08363a58bb0815f01e403e8ac9015e2b141038aca815f08241068aee800302c4057800105e505fe0a2817e983301f403d8aec961f01f403d8e3e95db0b44166479198321e42564cac915da084c5874ca38b4e12e465c4b8984fe08d2148c02d00560a425bcc5390b72163c1f683810dea1bc42654b638b7214e423786cc94db14dc53640b5847a08fc05a8e1c951b170c51dc50519650e765c4839d14752a060fc82d30eae0b1e11e80c301290a26163858681db0a2407682968b670ccc2d94a4594e22b041b18abe93f715e42e9802500fa005403c8a45049a0002497c53d0845239e2cd865515e50bfe417893f0352229a079c93501d603cc08b82ff0836328a2e3cb7916c6239a17fccc305fd0a562b6829485ff164c50040f393f617442e380f3080a248c5598abd0222354c54084ad158228ac0ae849f1b12195c17f8141125d29fe6c480ef0cae0bfa491c5910a2903ce079859310d627f40d5892281e73314546811114fe033c515863f1ad20d5453b803b029203ca662c049036a06440d885d30b9e0d5432e823a956f370455b4cbd8a7e32f259bc245037d286e29b8b3689fb285c27e8a1a864714f41914cc381de1fda4fdc87d0b2228dc2828a30925f164c3f9892f01de27ea222c53907021184222466b8a8612e429641e18cd60782660c4b90aa214b2574c2e119e20be40f28ae880db164c16d806c997b06b42114cbb83ea34fa65cc55109e51bee00c86fa996b09940cc4cb38356108a658c551161131ee1e683c500e12bf62d3855109e90a2e0dd828a8e6731ec3998afc98f731ec0e981cf18a931ee61d81d918f5060624e8180995f17542eb8154803f00b4012801f00320b545164cad8b2611cc2ed4641961219043c240f182b603c259dc47108f204ea45bc5d50bb208ea022c0451675227645b889d0356203a655c05508211c7e1f6871e86eb150c0fc82cd0592160c07283750a61329e1098d40882f11ec20b4ca38ba617440a94ca18ab20f342f74c9984c6080a63acc7518b232d40e68c8498eb32640ed81d118e9326662381d51861325e2fc8ba10bdd325619787529927163423686cc96e3050c0a48b7097632ec45a94c8f9a02322e00d8d1c975f05145d74bb1828a2ec24a2cb5112030d645a948378a02322c44c4821912620dc0d68820915f069c0d489448a03140464788909137226c48081a7115d226e0d581a91135323e27e88948a0314042828a52835f01240d74c8b94ae13fc52c4c878a0e295a640c4ad01962fee25383bf07b9041656e836717f5035606a810498f3064c0be4c7785b205520cbc19709c60712242c485019a31ce21c813a98af315c6354c71815202ec1ee4c6b8bfe11dc2538117082631a60bb867e98cb17fc630c4770959316e0158017067125fe016802b12fd315e2ff84771aa612b2627c24304e5312602481b4988717ec256400f832e097c6bf400b8016003c0db4c3d876e153a155c05d00be0aaa61cc4710916114a3a3c2670391108e3a3856108451d1e3a385aa986f0f141c64c358716114247ac05711e930ce26b84d319951cf603e8079046a1cf2616c0c900c605e47164c2b82d6376a3afc4730ebd30a60d584cc984f12e41374c258b0a0b2a611c69b054d30860908d28983f03bc38b4c1d848e1142153c28705710a2e14582a698370d746704c1588f6352a349c6870b7a0a1c30486cd08b61a4a607c26f03f22db2137c54304dd06560b2819496ef17e45bb473b8a6e1cea5ffc5ff087d16ce29b85b28eaf0b4c3ab4be58bf60d22099c47502650d0e23983429527163c54947218b1e1c8221dc5bb087519de03b86768c17017430546bb80ba1aea515c15d14552f2613b8275017d2f1e23086b6972b17dc2388b94975b03bc6de4bab8bee34825d4c055066d2e8617682eb017d2e5624584a896ef0b445d649f393e6296a3b8c08f0ee12d7e03d807f08ad2cf62be857f01d12cee060809692732f2449c46179aee185a59cc2d9024d2cc61f983f7027d2c9e0178131178d2a6e07d84a7029e11342094a9188ce209a492cb31124a118448a4a8581f60caa526c20705f1) (ReplayFast.packedGroup 6 0xdc5ae808703862d1c02f80df168602740158e55099e056c33b403782ca021c01b8b4f03862d1c02f80df168601cc07180e1013a0334015802914ea17942f4858716b2059c0508b55075e10f431786331afa1b1412a82b1031a080c5a480a7099e15620c6c5170972185a0b2c023010e070c5a380e301c200ac53a819516b605941a78b5282cb008c00e8ccf010e02fc0e18b470d5a2d2c66680cb1586048e1b18b56814314941c74087806e2d3c0e18b4701be03840568087014205945a986ad16962d3409182fd1a7e09e20b2c0a103862d1c0438b4903160e8c0568037169e017c06f8b4300e6027406683c907860f2c5ac8b5516ba059c21e85190c661a9436282b10e122dcc56181d3169a048c5a540a183862d1c0438b4901be2d0c071816516a60f241e183cb16b211645aa8b5d02ce10f428c80a11105059667c808716920e8c0568037169e070c5a380df1686027401183bd02a20efc5a98b5d16b2135c0b380a6810f32cc04383c3077633e45a9408781be2d0c039809d0746070c5a3805f0c5e35f431986c5010e03340148b550142080c158825516b20f2427840a196aa2d741d18073013a017c31986c51b7e1b7428b80a1087a2d641e48b5309ae152a050c3a30056005c1c1830f06722d42043c3a3019a00a41e583cd078e2d4c5ac8b55087a095418980a0806f070c5a3805f01be2d0c03980e1013a033401482df02ca083c1f18d7d006e0e8c1e583cd078e18cc5a98b5916aa1b1421e825506260acc1dc8382806f0f8c6be820f01be2d0c16f81c3168e038c0708023005229d401b84cf010e137c5a98b5b032a07bc0c68b4883df059404e80cd0056062c15980a70e5e04ac1d6865f08722d546ce83930a2e07ba0cacccf03aa075c5a58ccd158506362a881fe806f0f8c6be820f01be2d0c0b282df03862d1c07180e1019a00ac01484eb0ce600dc5aa865103fe349c5a48439031900de015820f0ce6037c5a18073013a05940e18b4700be038407184eb1b7e379c1f186a91afa0b7c066802914e629d431181ff1692178c0c582b3032a07a42c3803702560a8c14e84af0a7610ea311c05f14ea145c2f185870a4e188a339c20f01be2d0c039809d02ca070c5a3805f0056038407184eb0c661b141f18d7d05be03340148b590ce62d5421e825505662d240ff85170c2f0e0c18986168ce72d0c1c7865180be145c294862392de2d22275c4eb16b20ecc30bc69d16a513ae53a869d16a6185c1d68b5487c7083c06f8b4302ca070c5a3805f00e6038c070809d14ea18bc1f183a7074a2d4c5aa808706790f8e01580e101c6083c06f8b4302ca01cc04e81c3168e017c3178023003a333c1d180bf09d62d6433182df005229d45ab8e2f01922d2c56181d307c62d4c1d68b550c2e133c3978b490a5207fa30bc5590a4a178c2c343e394ea0f8a275ca7507662d4c1f1c0870d390ee628b81ff1691083e5ae83e301be2d0c039809d02ca070c5a3805f09d636fc36e802b07722d6410784d706a22d4a107c09d187a145c10743b980560ee4278ccb916a513ae1da83b119c50f8e2d384f0841f037c5a1816505be070c5a3805f01c2027401481ff1692062c15983e303d207bc5a682050a3204445aa8ac309d6029c0e7820f168913c65ae80df1686059416f81c3168e017c03980e301c20274066802b005229d42c384b903fe2d240c582b307c607bc28c8b5509d618bc6be812b0872349c2f944eb80560e8c1c743e380e6027406686731b3a35f46ef812b076a0ec421c8b531a8a2d520ffc2030e3a07fa15fc4eb09e2161a050c3830562336204ec241005235fc12080cd0056005c00e8023199e2d1c1298251048a092c5ae8b4f16962d2404e8ccd15860f8c1588bc1058a0afc5a180a10eca2d142f4855916b2188c1fd839316aa37d430b82548c4729d404384df19ee2d4a050cb4704a22d3c1298b5d19d22d1c1258b4904a62d742948b550a2e09445a783e3058a2d0c15880a1019a00ac21e82550ca21b141c18313150e2d4a1f1cb47048a2d2c6678023048202741288b4f003a02fc1258b4900520f8c13b82f2813b2d1c1298b5d078e2d541e68b59003a188c5ab824b169209445a780a1013a090406680290aa6080c15882c5168610f412a86510dbe1274243462384a62d7466783c10d85180e2f5857b0a5512161e58ccf04ba333400a806e883b107402f807702c20ea424f8ccf048a180c319862309d2050436f8485168534060658d1d0036035c5a883591a022d4a688c25d1b71343628c854e928b354c4a28d0b8146006c689831716a2340e1b58b568493333c1208249199a2d2a0e8c1d103aa2d1432e8b4a999f340c5618c7116ae02a46674d0398e20de45ab4cfd883a2d620cec19d04050cfe101839305620cfa645c41f168118c60ba810a8c5b322c688425f899e097c5a482591696099c5ae805d0482383431c41c184be2d2403a826716ba017412083ab0c610636159812a801b05a402e82a1000e18b46d48db1001a0702003c00700120632084c24104b2096c5a38b4f03160a840e08d6f021133e61af8b5699ef0da45ad4ce98bd22d62671cb55067a2d4a66dc5e916b9336628b820299af34045ab4ccf81a20dac5a84ccd80c6031c05f46c3848a092c5a586c31691090e02d8d00832f0904121824504922d245a3819716b9))))) (q (q (q (ReplayFast.packedGroup 6 0x2d4a005c00d01922b0c0058b5a801b2d6c0068ac300170f04005400d9a26034400d8b510e922402005c37306ce2d440c48b5280130c5c3a4400781963442001c02b00122d4c0018b43000e0e8c1d983ad16b22d54227838c800f00340038b5d00e6027c01b8b41013a03340ae84e8800f001c5ac800d013e000c5a1800916a600dc5a0809d019a00740118ccf00162d2c71a8b5702ba0d8c5618ccd078a2d5403b84e8801700245a98087168e135c04f803716820274356815d0015003604f8087168e00245a980371682027406f80e516ba135c0068b4f04b609845a58b490d5a0d7c3978b570cce1b0431286bf16aa343c5a840e5813e021c5a3803716820274066826904c62d3c5a481690542388206fc09f010e2d1c0038b5900062d0c01b8b41013a03342278b5500ee037c5ae8269169e05a470940df80062d0c0038b59089e2d5421c809f010e2d1c0048b53006e2d0404e84d7001a18a45a7851904c22d2204fc00916a600dc64540878386037c01b8b4104ca2d3c0b4825e800f001c5a38037168205ac01481c704be35fa003c0371682001c1508087169d001e0048b53013e2d7426b8037168205ac210809d019a001c6d44087810e2d2c0048b5300062d0c01b8b41013a03345a682fd07de2d2403a816b084213a204fc087169600dc5a0816b00122d4c210809d019a0974274807380062d0c015802900ea01dc5a4807316a9021e01b8b4102d600245a98421013a033404f8b5d09d200a403a807716922d5404385291931027e01b8b4102d600245a98421013a135c356800a810f000c5a1800916a600dc5a080cd05620b145a782a1185639340a34073878e14a410181370725002e10b800b00c1000e0048b53006e2d0404e807300062d641d98a248007021c5a7800319b5021e0728b4b013e2d1c01b8b410542021a072c00316ba027c5a380371682058c039800916a60274066801d0046333c12e80e5017e032c5ab83a7144a182c0c68b5881cb000c5ae800916a60f0467c4087810e027c5a380e500122d4c01b8b41003a008c66783a3074e02fc5ab80c90dfe2b0a043c00316ba027c5a380371682058c0048b53013a033401580bd04d2098c5a78b4905420acc0b280e502560eb421c8b550aaa0e4a001c09f168e00dc5a0816300e600245a9809d09ae0ed400181091696021c0738ac3054206545a74109800600245a9809f168e135c01b8b4104ae2d2420f8108800700245a983b5013e2d1c01b8b4102c601cc02e809d1b7e359c0918b4b0d5a021c3638ac300063582091c0371682027c5a380e7169a0a845a7800916a60bf43b38ac30072048a073c00901ce2d4a04fc09f01bf00a40e3409f805236042678b4f013e2d6c26e84e301bd039e1da80e5806e2d040398163019a027430540df80122d4c5ae83b5006e2d040b1807300ba0274066802b005235fc0078ddf1b7e02f45a48d770dba0acc09584390c0e0e4c0f4409f806e002408f84fb013e099c0e1409f967a2b24279858101d1002601b8b4102ba00dc5a080e501be2d1c5a682a1169e05b4561809f02ce133c02e809d0056005c00e8023199e29d40ca800916960bf417985a7178206dc0eb81cf16b62d1426d84e10b0e2d740738b4300e636fc36e854f0a2e09ec1698764836f00ac01b8b4101ca0a845a7809d02ce133c04f8b4d00122d2c17e80a716920fbc5a18073036e061c5a2872d1a6900260158a87013a027c0b384cf02da2b0c0e980a7169200dc5a080e505422d3c5ae8225001201cc17a87888013089413980090e9a1a020cac25b04c22d2c5a481d3014d037e0b68ac3013e059c07280371682017401484e71b22003c6bf8b5b16962d2413281df169e05a406f863905c2183c627416d8056005c66340a1815a34d204fc09f01422d3a04fc09f02ce133c0728037168200ac01482a1168e35fc0e08cd6814305b456183a3005600740118ccf032a02fc13480a116b906560648d0b16ae0ea45ac418d854217a45a7416d806e01ac08b41678056395401b8b41013a03341d183c907862d645aa816b00ee13a401b8b41079233f2072c16707922d6401b8b41074605ac066809d07862d5403b860a81bf037c5a580e5168e09640e140e5806e2d040b4807500ba027415081bd07460f241e5862f16b22d74354816c81bf00dc5a0816900ba027401580df168e0a840ca83a307920f2c31c8b5903de2d7206fc18d1686039c072802914ea0afc06f820f817a07120f7c6ab02d9037e53a818d1686039407382bf01bd06f601b8b4102d2027401582a1032b065435382e6832b36c46f78694831b033401b8b4102d206340958439037a06545a382a10056395426786950cc61aa40a341bd87920f0c5ac843d16a9065604e8037168205a402e81950c721b7401581bd16ba037c2678d1903d334345aa419580560e8c0ca81bd89de39520cacb5d076234645aa418d806e2d040b4807500ba02746be862f0746059e0158d3482cb193c3558de70c9636c40c582a103d206f41368dc481bf00ac72a408789ae0dec1f58b44806f00dc05e802b1a6a13c201bccb916a600dc5ae802b010e02861d58cd6810f037c5a1815b02ce02845aa803716ba059404381c3168e017c039809d019a00ac014862f1b7e35f436e80a70a9e2d2428b833e82cf32e45a980a116aa133c19e40a189e2) (q (ReplayFast.packedGroup 6 0x194e2fb84ac8b3f004c5ff80070b3d19460d584b1050a2c5c37c43198cca0712100cca306323464100464f89721544299464b8b2e0712322c0c507b913c616984f08c7307e45b6806287f7004c1fd8c35005d18a623886288127004c04946338aa2309a255c48b095518be5cc857d08e23072316c5510bf918a624584828c4b150c2ed46238972154429685c90bf9186623186488c2f143c39b460f8b76341a162c2c50279182e14280eb0d61171e29e854a8b3f17fc16c83088b3b16ec0e2457988de071218ac473062915c60e78bf28acf0b845268cf08ac7054c315814e8a9b1434399454b8b762f1a1d7c285075d14ee2fb8c028a531d3c58c4525897214762a88a788a3307ec167450980aa2fe2278c54303f20b8c16685790b06176c2ef826e89df0fcc65b44eb89221d7a274cba10ea90d861b08b3f183633921bdc5970b36211a130c26106f50d86383836116690bfe2e382fe828705140a1800287fb11c423b83fc89bb132c55944c9998e006426444cb8996133e28185091121132e6438898899335fc05e8d3488971e0417940a18096347418b80a0864b112c1e28324894b09b447b432388d60ccc1914487890e12521fdc3fb0949131e23c80a6894b0fe401744878bee17b2242c427086221e2241c5f7094d120603183c704dd116602781b4889f119c3d14449975a285a21ec543098207dc296443b85a607e46c7442180fa1dfa09cc171058604e220ecc451702082462843ef85d20b44164405d80ba017c5fb43eb80960cea1f1c14f02b211d452142e785ce0a5a1f0c843109a10c441f43d38baa172425643d18bf20ba400e43c3889a1d742248412877314fc29e88c8876f016c27c43b58b7616f448543b38b16286a1d7c59b0d610eb62c486bc8757154403843a9855e04621d3c07904690e9632b815a820300ac00d81008727265c29e89ac81ab195c6c480d4871f35245774383850e0c160d58304864f0c9c228437b8afe15e42c2819c82ff038431840f581ea03f4017415b82b605fa100c4b904010d861b086fc86eb0b4c1ba436388c21c7a15fc029057d0d3e16c87708493032c12443498bfe097a19fc5ff06910cb60658480863312e457e41898bee062215ac47305690c4e23b8418861f16ec28e430d85aa2c9a182c53715050b9e2c68566857f005c50642b788f22a6a159c53b15fd0a8e2c786f4853b14dc494429585a22e8a0c8c1b1036a064445b409d889e02720b1c0531ab103560b180d48517014418c833884f30b1405480ab148607f406d8c2e84e7121c36d865284cb09941b3835f06b22cb2132c26506e60dac599426599ba0de459541c984ca0722134c59f0515099e23b80d98cfe036420940878bfe11e416c83d3010d098e23c84ac84bf11dc2534255895a354c08b424987820f82120c1cd194d089611280bf0926325a112c4910aa61e0210ec08308de33ec10e4217834e06a44a142018aa201c429985430f0507be58683d083d30e042b184ca83a3166c0e2c5891b85070e0d581bf8b1e1b2c2e286e70d1e06fa0e0c53f035a1b8c34381bf852a131a0dec47b02b2053c16a8b30836f12c42ce8570832f0a1c451419589c61d1a0c4c5a7091a155c2f5416d82da0624432405b80b634d20c6c2650ce9062619682b6830b084c1048c3e82db0cc415b416b8b4e17ba0b4cdcf0bdd059e1dd838c82cb05540268152828f014c0278156826f1adc2b284c48257036c09d4123809a34c2084c05b06a1027e0d5809f0535039e2a181f905a608f2072c3330ea5037e2b28cfe814f0b6c0a9409f8e46132204ec1730f69021e2ff82d9060901de3448b8a80e7140c26640638a8607e429840618b76163445a401d85b20c1a006c5cb1469002e06182210c31000e001800b022d000e0018ccf0215002e00e8b5300162d6c0068072803b0074064800d16ad007600e8b5d090a2d2c1e5800b16b619140318ccf017e0904133826304d22d1c5a48b4f03aa062c03084cf037e36c4340871080c300745ae8269169e057c1318b4900ea12145a5800b16b6099c5a381d500be09040308b570e2219f437083a516aa0c7c34e401d80162d6c00e84d116a6134c5a384cf00ee02ac66481c480ef002c5ad801d099e13445a984d3168e34742528b0080c30324316401d803a2d4c0058b5b00c201ce5ab8d5306b62d42030c01d16a6002c1b08b5a8047031c58e401d80162d6c00e80ad077a2d5c068836d16a100760058b5b003a008c5a581d503b62d1c5a2818f1891008e00e800b16b6191466780c71c3607445a3401d80162d6c3228ccf003a2d1c0118b4b018e386a011c01d168e120c011800b16b6191412480611b022d3a030c3b70a9a1c4200ec00b16b619141248d0b16b205840308b4f00e62d2c00e871080e7342c5ac8161076e002c5ad86450492018c66780c71c3a029c5a44061876e002c5ad8645199e08045a5825b1999007602f800b16b6191403180030d0219f46d88215037e1b545aa8185168a0c7c024802e801b002c1bb8b5a8017002c5ab800d004600dc5a386b5003a2d2c0058b57186210745a0403789ce12941a9401d81ae00745a840239a162d6200ecd030017002c6808b4a8017002c0648c8e8017065c27d800b16ba30c45a0894516b20edc0ae8b531a26108400c804b0d762d4435f830d168e330c030400d86be) (ReplayFast.packedGroup 6 0x44537439180220e4436bca0f085627fa31dc5bd03890e4600888410ed603ec2cd84cf0b561c34371870f03a20e4431d813687231b2c1c889608c770ca45c345b38022270a2b3c6e50b65148621a842d13a9100631883a98a4217ba0bbc3ed1171004626783a900221d4c2cd85b90a6e184c4958401038900462cd85ab0e1a1a1c2d480110e2e1b1c07581770ace307c55d45678b3616ac38685b90f5a228a1d4c59b099e16ac3868589075218ec2b387c30b36133c2d5870d0d0e16e438b80eb06561cb43b581c48acf133c1d4863b0b3616e429b861300220ca41a185668c7716a430843a9899e0ea42cd84cf01f611ec20c83290c261faa315c32b0e59184607d81768acf07441f8c7c708c624f21d4c59b0b561c341f880110f820ea21f8c5890dae1f0c48b89e70856275a1d4c5b90a6e0742188c329062904e62d381390b0d0aae23781d08467173416a82b6834b16a40bbc4790752106c0a9814f0b9a129c25681770c56005c08540ed96ce2522069c96911fa2a3441f40438b3616e40e240418e1222fa008c59b0b561c34343871711ce01043858691050a0aac37785b90b1214dc25982330c2606940218c9303a21c0c07684630622004421683f0808701042d5870d0dde16e42c484b30466184c0d2870301a60c4431d804285c32bcc26785670c222e2c1704567903a159c42a48ed911e2e2c4764971942a21cc4b7c1ab15e518462cd8af30c220734509496b84da237a3f4caf90fd124763e081d08f871f0c5b1891c92bf14e44b1495d811e02fa4a2c46703a11f2639787c90a961f3a49fc42b127d24a61a883210821245e2c78b628d7f17dc35f491585b2054a000c2e90001242e16b891881bf157c06f41398afe04e2131c5ff04c50b160b882c4920711e4621463985a618e215fc02b057d098616082608d27163c34949018b1e2ada120c245048109c62dc8270826f162c09b41e98a7207a20dbc58b036d037e2df80de868b2cc41a2444188c2110247ac543150122e62c78b16830305840c042fb8b7a0bea340cbc30d011fa62b389aa85c30b8445c46e18dc210c43f443b78afa0eda09cc585027230e246bcd43175113a62ab84e8919b10345d448b5899e0712451ca171926201a43cc46308de278a262c5890d6e071437285610b32166c262897290cf11e459c80db18ed217642e8b86814f03ec23d80a690c72a44417412f815204ba37fc45f0dfd217607d85ff04c6354c6354841949e119c4fb474d8b362102396c74d0e5905ae2fc82e902d521362dc8a54908716e446b47bd8f7a1e6c23087a08f7b11bc231886088db11b43de846b0f7511b6236846f1229200640087ef08d61f92400c46d08de27323fcca6b12551e963d2846f10c91fb64c485051095112e1df83c108951fae24c8a488fa32fb44a047b58b32166c4b947a793b614e451947a389de34fa0bac17702ea17ba3c4c59b0b2e261a3bfcad3148d1dc62de85b910a91d764f089cb08c2281a36dc75d0db51d962cd8902864f165c19346db8db61fb23afc981086225aa3adc75b08d211bc4af444f889e218c234879a8ebb11b423587e28eb71f2423387d08df32c8440046f58df211b437a475590ce11bc3d34753924e109c49842e7850a03bc19982e68e9f25c44b443278b32166c4ba41e788e215ec193419b83ce04840cd474d88c629023a1c7430fce11843fe474388de118c4f24139891604e21b7c42d10f904e609c876e86db0dbc3a18b2b06da2cca397c46f08c62572396c7f908c21f8a38fc9a708ce26522ebc5d707a62634093471d88d6258a38dc42d086627f2388c5bd0b7222e2193c58109160c9c255470988d61184466404f809e014c0ac4707936a150445e470588f217fc6a5446588ca2f64508446588ca2f8a07ac65701e91bfe23589e48dfb109c43e46f990ba11bc3ce46f588d61e6a244c0ab1bc912162428488897712ec43a40f581ea1da2370caa30fd51b7e23084b317611b7623885da8db711bc4e546cb8b7a1b2a36ac2d9172104be16c8475025e025e0b2809718ed046e08c811b008e344a25ec2d90e3512ee232846b10c51226435842b10dd116625e8581097603d4209423b846e116411d43899956104a10ec54104390e16244845117fe0e141c48ab88d9716e44d546c7944e285a362c2d3181d1b0e2ff801c810f1c54043833e8d83164c60a46bf891e129a275c2d509d51af632b84128d6b0f441748c190d6a31dc35dc12d0cf91ad611783d08003000433b46ad891e15642f8413f827e31da339c48d091e0bac33946ab891e19f2278cbbd017e388c32944eb81f611ec2fb8159095a26345dc439188f604d438284eb09e20e42354c0fb08f617dc25384ad185e12341ee45639c7208da148c29100b50ede2c08585076d10fe21f80bf018a049a15bc47b056e0a7c07d8bb9095a129c028844d0ac51a9e17485f91732302c2f6465f867e194c247865e8c5f122c317465388f2194a210c5990389004e009842089d3004c27441638026058a07ac01301e9021e0098086844b004c11246a5802623d2003c013000d1a560098c968c83004c3204681802628b233ec013179119de0098ba0861b004c18640f7802603da339c013122d199e0098bc08cc7004c3ad45498026152232fc0131c5d02fe00980be805f004c0174657802633ca137c09304dd))) (q (ReplayFast.packedGroup 6 0xe6c2a6472d8f061f94429454d8f6a22444a1837d0eb623ba1cdc9430a9a23142fc82950d960e6c39687310d9623143c489ac8e5b1b6c396859302711e260e8889b05f50e6e3c4839b0f4a07121cdc39b0e350a5616882e90c5e0a5434e8dff027600a400b802b174a1a023f4c48b06911a7617482d10bf20c1a2a6c37d0a9a1a7442987a50fcb16f4398c1c50b3221ea34ec9430a9a1c6c2c985a90bf20e6c09c8622873711dc2d4850d11de27c440381a701060e6c5c1454d86fa0ba4317872d0d261e242a6859d1101153617486930b521c6c2a68b768d27154429d4481933a109c4cf438d86521a4a1b0c1ab05f5018e0fc88f50d3a1cc400b801b062a018c2c1836105c5018e0318481071911261c98449100d16de2c985b68fc3222421888728d7707e431c8aed0d8a0f1c35d45b78a8616da38ec0df0e3a07122a0c3430a811d0646588ee8e471c8c3a044cd866613323ebca8d08d9153623b8c650fb21f5c17e81c90a991f666a9811308311f5e23b85ff05a23204183408781f6021c3eb8c6a8c23072456d41c7838e31d43998045022612f20e3c00f038e1d1c0e48019005200742e486108faf01140898b388e570b6439547c9834e311a02cc09100b113ae2fb84eb056d16ce2d984ac8f871cfc3038af68f6f11ec07f81588dab11ec36a409788f20b6404b413f88f2219c09f46d785b203ec36b454b9116119c43444bb918a1dc425d81c48a83150449e854b1241182e305832a8f6711e42ff8c8107a11b062fc86c08a8322a42a089208f5b23fc0e2475f8c9a24223adc5ab0e1a1a1c5c58b8d0eb615a40e2474b862a220a37fc5d9047d1a7647a805101cd12962528898816301f403c80a501622e22311c5150401122619a85110dfd0c9631183250c9d00e6244803887370264256433d867a1a74297400580ce00141bb439587360e545bf46078e7e2c1c0e68b1a894b12944e243618e9604ea0b3cd1902ce0d8227cc5550aa602fa1d5c75f17cd0a06246857b0bce1b0c00582810036181a0c6c4b90a86169c2a8818d0756346427c47118f5a2242335c1a91541165e38881c484d319ac13485968cd727d429e8a52831b1544007866b0319165e3d7898887bf15842cb878907be06a445841e78bf2169c2a18551075618b42f683c505da125209cc3f303ce04e23a6c5990e991ebe29e89628f5b14f44344783903e1504434475f88ba119c43046ad8216045a072c5ab038a1c342dd85650b7a0ee4371899901ca264a32bc6570ed102e62fc80b901760bb435647398e7223da179c5f70aa219ac316853b03e60bca187c381061d1d4e5b88baf00051d4619483468a47048c25642f3891e0bca1fdc3330765068623a857d16be15ec31b848b12f60fec29181a0827b04f40b881730bdd1ce62a089f88e6323d402680e68e5f292429e89ea8e3b15841ef418d897215442d387830c4614b40c68b9c8e23165c2cd875e8e130b240b882ce8e0710943f846f98df2295a37fcb6f0dfe33841af8cde8ddf1bbc29e853f117d1bfe1b5835919c9047605d811c8df314f44fc42c7858e08da377c8cf0a82272a27ec4fd143d0f7e2c58a9e877316ec2de89a2873327ac21889ce86fb0ee4477854113e1067611a823f0a86067212cc33506c1066612c819886ef1bbc1be837106ee2cb2033c06707be171a1cbc399072e2f32377c6ef06e60dac59f46ef965e0de467046e191160f5c43446d7801a0f8c18345b788ee16da334cb0706b22c12308c52d0a5e01fc049436d9b223604183436186da0d822e3c0670ea1170e1b98367024a076462f45b3877e129a262c2a90c362c22261c3d713f1078e33481e287231bfc39c4319863211bc23087b286331ebc23188c286230c4423784610fb10c464c984630fad03b623184610fc1034e1888136802300444c58011131203b418c8011099e0e4438e80d2872316a430883910b3218a439787cc8723170c2c485ab0c261c3c19483430f910c660088cec85c32534218894e81db00442dc895f099e0c62008c59b0b66133c2d5870d0d0e03b40088949050a239c35880eb07220b842618805183e285423b832b0832258451f832908c6231426244c3850a133c2cd86b101d616ac38686870b1232f43db8c1f11a211dc19587690832238c5b583e50652118c38184c309890b861708285099e166c35880eb0b561c34343870f0e6223b42678589197a231c47188c50a950b862cd84cf0b561c34343869b0e161a4438986b305c10e4600880ed129216cc46285c704360e422e3c8c5099e239c2cd85ab0e261acc386869b0d0e1fa426788e9118e1c444a2456b8b5604de386870f0dc604da202c5bd03a103b607680110ad6166c26785ab0e1a1a1c4a486e10e2e1b8c3878405183e25c2202c801099e20143f784050a7a04da2b5c56b0b36133c2d5870d0d0e00444a4871701d603b423b832b08320ca42cd84cf0b561c34371870f0b12171c43c876b099e1b5c26245c78fca20142e387fa8dcb0d5411f46e18fca307c4e646d7826e25822b5c0ed00221dac1c8c59b099e16ac386868712920e443708c1f0dad0e461c889e9085627621c8c39108de1be21c8c59b099e16ac386868712921c5c075832b0b36133c2d581d10e1e16242a58a23085628120d2c56b080d03b61c8859b099e16ac38680110d0e03b40d243918722) (q (ReplayFast.packedGroup 6 0xdf43e8809d94761b1a041c4cf004211d400585f90b5215442aa808305be0ba42f484a7013a0df41bd80b9052a16ac358870d01d61a6c48a881f023e070415c8852813b14340e382fd0139020e2d48555025e17e400e8659000e09f40618b950daa280a005c4cf0042002c04185450d82034c17481370133270404c872d027b151436089c1134a0df4267813d0b360b843c487d0827b27041be80e4826f133c010800b0106151406982e905da04fc04b865281a70b642fc801d0bda37fc70c85730c6e0c0a066c37d0b52143404e8ab507560dec0e240838b52133c010800b01a6020c2f3808705d20bac176837d092a386422583c90c460c9c06683ab01bf02e4128872c819b14340e48733008a1b5424440838b52133c010800b01a6021c2fc862d0f021654041409d8392143404e869718e9020e0e485a90a1a0ba416f837d099e008416c8083019a0eac12880b8819b133c01082d905be0ba4041814101be06ac6378c5905fa1ccc022811102262fc41f180cd0d5d037e267837d12721532041c37d12860ee4041408785d20bb409f8045012e2ffc043851504020aa412c4097818a187404b80171485034e16c85f9003a17b42f88dff1c3215cc24a87b3027e0a0431b400b899e00842fc800b0a8a1b043958573095617b416f8071890a0df40388a3b0fa1027628686108017133c01080d3001602741be8a850fa228ec24240b9817216f4412409d85d20b7c26789430f6a16ac38686870d362544075847505b2054c08f82a71359002e2d484cf0042034c2fc801d1c32189c2fc85ed0b4e15ec2f8800b01f60aa4244400b88ea0b6425e81530016027429940d388ea04bc16c85f90e2a122c255862d0be204cc2be857f0ae607241758385034203e421f40999382034c46280df052a026415987e081bf231451d40d3929204f44e0866b105e10c441440718436231416c87b50d9601c4041c083023e355436340b990c6034a041c5ab038a1c34611871e80e324fc4984021810601c405c844f0e22037c01081370b7a215a010c711106a113c16b85f905d2060c01088490b7204de3a681c480431c44227859b0b561c340b5859b0042074409b80eb0b7616e4194874a82d7113c2c48be10fc1037e2278887108a10c40e888710b7a16e44298063111d02e60418071017205ac0d580df151a09a43d781be84d3020c03880b902d606ac473416b920a020c03880b904d205ac3c6810d123909a60b5808300e202e416b85f911fe150c08687c10b1216ac38682690ebe32b41da81c484d310c43e0891b066604da0b5c5f901060b5c17481830ed601c405c8a3b010601c42fc82d705d2060c4a485b90f821dac3d640b98ffe02e40b5876b0d9609a20b5c2d701721b1c3ff85f90a8632b41dc816b04d31ed40e2416b89321cba05cc2d70bf20ba40c1876b0ffe26240218a5480e3020c0388711017220d40b582690ee20aac3f4874d0b560714386870b06221d54259838d0c250aae2c486f503a21adc4c5883d0ace20fa134c711017205ac16b85f90a8616dc37a874d0b520394134848b0c5a14320b5c83505ae17e41748c190c5e060c1588547110a212c434887d112e12cc5bc40b98e2220c43d288450556166c31d885280e30b9405c80710cca16ac38681ab0d0e35941c98a3a80e30b9408680b900e21e344a4816b0fd223fc1f881c486331934483416b8fae05ac2cd88fb07f623f20b5c10d038901c62d482e5021a01c405c808305ae17e42a185b70aa21f5c28688ff04d1043629e892080e3020c05c88ff05ca01c43b5878d1292184c19481c50fae0d0c1f84071821a0b7c16b85f90a8616dc21e8d8102d6169c03884b90a3a12ac68c416b8fae23fc2d5870b0d2216a4286816b04d307140728a5f0db905ae1348392821b14ec0cf82b08173020c16b85f905d21a740c18275017205ac650810d0bc6040a0b5c2e9183205aa172c08312860aac3da85ab0e1a1a1c4a880eb05ca16dc3b586cb0c560712172c6870b121b6c224864d09010ac616b85f90be21234247867d060d0aae16b85f905d21a7460c862f0172151c0c189f1131228c45208a5516f212d4529816b83121aac0b5418383f20dd43be40b985d230642fc86c50a7617c405c848d0cf9057e65e881e81a7192c41940838736020c1be815f1476113c65e8819101a166c01084310b56094407580d31029057e41a87c1115205160d4871c827b229c21888a081070e6c0af837d028a020c0c1813d0b2604e465e8319013104f637a8cbd0133203c202880c81070df40af8083104a208c41387950b7a0aaa041c1450b4e0df40af839b0bf222a40d482b10b2604e449e813d121e24843e3808302422d9404c8c64856311b438e414586fa057c1cd8145056232f4407881b10261e4c2de846f12010ac60a2818386fa28ec1cd414586fa057c0a2837b104a209c3ca85bd0af105162d4850d02be0e6c0c188a903520d2463283c30132305c5c181450f8d060e1be846d0306157c2cd83de852b0a1414388388307071438e85bd035222720afc39b05d218bc1be82950d260c9c0af8183197a0c64128ccbd038a16ec40b418387e21674416415f8b521a7417482950d261ddc28682b1092e0e6c17a8731035630ec62e825102be0b9435181828e6322a44828947042e2c422a6c71d038a06a42dd88a48737) (ReplayFast.packedGroup 6 0x404387750bf2027400e80930b2611ec3608231045a1b5a049c0010346027404987d0803b17e416c82e9003a087c1f7877d059a15fc0b981350d4d0276041808700e301c404e40938126108a05ac02d126d027638a833f0d8618a41e88672810b0214186408783620002042c1fb0d0101d603a8a3d08d21ff2041c0850a0a020c4344085810a018c0d188e700c6068c3d78422810b2484041c4cf010611bc29e806303461c72041c4cf0f8e018c0d1892e80c710b40318a3080f70ccc203406380f6020c54680631241020e042806300f614140008011013a166c2d5870d0e261a1c359896f010e020c0738757018609ac71380d305f1020e282889f01060512043c589010e0c6204ec8fb0f5e28ea042c06300f600044a9859b0a0a244432a896e80c701ec29e8a3b00c61f5c3e083f10b2604e41f980850ea22ac2031c53d00f6141405c833306521c7451d8001002216a415780630b3607442d58ab50a1a033404e80978c660bca031c0010022226c47e806311f216f43d6407b90d2140c06d807b0dea11bc23087970f42166c305407b81b614f405a8cbd000216a41578011017201ec194833301d6037c04b81d10b7616f452e817b01ca0c54189887e81cb2144437886d102a17dc23885430549025e0758cbd0002004441f880d062a0c4c031818d012e211a06fc79d0f2e0c540e885bb0f4102d600080db002220ec000879908de14f465e81d1016a20442de885900c6213a06dc0db08de1e5206dc53d01720ca41998823105207442dd83431059034e16f86c4819b16ec3e883431279025e0758cbd0002004448085bb012e05ec3e583150f9d025e2de85bb115a259c0318096817316242b585610abe1a7a05ac46f0a7a0b9a04ec70f0b1215044954099865e065a04bc9a1062a266a049c53d0731021e0868942810b247c23787c4810714fc29e889e80f70eb42af85690d6101d622e80ec80db11e4278405d8b76186201ec5d50d6900862c683228017163c328400584f20b12000c4cf004200040058005007a09dc02e85510aae01ea02ec5f9099e008416c800100160ba401e85a9000a017403682fd04ee17a4176819f09f2167c042405d85fa09dc2f482eb05da0b640a082f50872020c10c807b000e13a41d1850d19a633440b0849d04e6060201ec00b000a17a400084cf004217e4394803d0aae19dc1a780870baa129c67a403d801600142f484cf0042179400085a90e520ba401e80970d2a0f045ff82ed013233d201ec5e905d6020c2ac83c707820f2c15a8488800b133c01082d90002002c174800500ba17e4036803d012e0bb42fe807500f606243b589c10172039203dc2e905da0b6433b807b00f232bc05a40758a8606cc63d867c807b17e4267802105b2000400582e9000a017403682fd05da05042d4850d0392067c62c8c85156619f403a803d010901b623d806d045e024c0aa40858ed6133c2d4850d156a27042cb4075827e08bc382403d8746335412982050a2e150c03a83c5079214bc61982210a9e2e3c37b803d010901d628b83a319aa094c02f8cd30c06058468c8c330f160c042a7405d899e0084000800b05d20bb404c84cf00420004394800b05d2001404b867700ea01740c4876b1382027405cc59b0e9a23fc3da836105c10276267802100021ca400582e9000a025c33b80750312270402e876b01c901d600582e9099e008400082ed00ea026623d8345014d01d600584cf00420004002805d0ed61ca417480970cee01d44e0832701c901d6246833e80bb16a439482e9012e19dc03a805d03ce143204bc2d9069e023c2ea8caf0127056406d8a4280eb0b6439485f90a860d3c360823f0cee024403a83c5079214ac2c085830aea12fc0498d3b0676052c0a6830901d2044403340758122150c360843d05b21ca42fc87810c0615f42bf8573070e34ec017833b029605341848167022203a202ec8dd091a15cc3c0400580160ba417582ed0002133c01082d90bf216a423a8083057e042c002827700ba17f4248867700f607b202ec2fd040a050428681c9033e01745598c59190a3354600867d0e56094c0ae83a3044608bc6528b8f00ea00f47034005899e008423a800b05d20bac00082d90bf21ca400285a70bfa124433b834f1216023c2e7844d033900162678021150a0012043c08f0da9001600585a90a1a133c01080010e520bac0418475000a19dc24887810afa114455783bb0911001617482d90bf2023c6178309046a28a408980f9005a0cec002408388ea150c1a78d3b0d7215cc112400b8002133c01085f9003a020c0058cf4810717e400e807184ea1c5432f400b80da08bc36a4001899e00842d4800b00e200042a286c101060bb417485e9010e04f425d859b07c1021e09f809717fd020e2a286c1099e17e400e86591bfe001c131821b01310006038800b06fa133c01085a90aa615442aa850d0e8e020c17480870002033417e809d0e660eac1bd80de813b0ba417682d9008a044c06486d502b2053c1f184890baa07f4015833c8107002c2a8855500e2133c01085f9003a19646ff800704fa030c36a826301060dec2d5870d103e22440e08834810727041be809d06fa250c3b2854c80e3002c26780210bf211d404185450d8202e416f85e9094e01c205cc5f90a8a1cac4fd86c1025e00740038b95090a)))) (q (q (ReplayFast.packedGroup 6 0x2ce290818305ca33d42c9808308f6069416d868301a61a8437d8c5b03ee140c5cf85ab0e1a1b8c1d084af0b4e02ca172c2e5086a23aa0fbc1f705161a9407341f783f2150c31c85df0a5d034e1fb83f307ea07dc069802e85cb00742d48205026d0b8618b8b6885af292c0dd898285a3378c11f41f7805a150c26081f6857f01f415f41f783ee0afa162c02f0cce32ea15fc52d12ee14c207cc0f911dd0ae642d87ab02f62232140c1cf18c509e624f8b0a803f007c10d42258832012c35e420f87b2099206fc49b01bd07be0078777046d05de2dd8176835b1c8c57c419b835613fc0f7419188d606ac29e8333044904f625c84e11a3214aa05bc0b71ab60dda08dc23f0092064207ecbb706d62eea07ac66906e60d9c64440db86a20d4c016820e81b3163c56f40758b1604f2021c42d008601d400880d905a218a40c182d710ba28bc3fa8931144221ec4cf88db034e066a06cc07500860044267834918ca0efc06c80a507b9036642e80db18ca11dc35f80d902361f6463580fd06920efc42e85ff0b2616a405180f5035a0c1c2f382eb0bd2018c0c98d5d081a071c28985c6835b17fc64040758572109c50e828100860ae4213827900ea14dc0d6428180860ae4213827900ea285414081ac85730ae40c18a2e85730ae44218075099e060c0e88972857314dc29c89d6850314dc38d42798c522822021c183008610ac52385b90b3209e403a88b4808709e40c18075099e25cc0218a2e84f309e421587a684f31dfc569853d13d101d603a8629030609e423089f084f3290413c8391099e19945c383290c260a04546888284f31d0c3148075886a09e403a8465099e0cac0758941075e33b213cc465150a119415c8465170e0e74332832904f228e215cc46708ba10ac54289d284e709cc57381cd15c90ade27082b581462c220c0c25d03010ace13688ea84cf073457a4255876621ca092c1250a51069616d862481df12c44b781ab09fe1c9204fc0ef03560a6c04f81a50d19046629e8467038501b6036888b085221f2036c119113201b40418890838f15dc1db40d385b6034a03dc46b00f506de16d891882e323644a5412f82e2071a08cc87d106a17ec425842510ea11dc35f8267023211dc241847d10961684314888507da0a142c7806d0f52118c2dd82b30d161a14347866f0da618245bd837f025e22442598897012e193c40f81e50f2221a2097c629110a0fb42dd81b682331c5c0758255062501b603684790bee04bc43a825f091e036407d8118825f01b439386fd113101b62fb806d056e04ba036c06d0b0a0a7c097c12f10e901b616a82b3055e2f94246848f10fa168c2fb85c100da03ec212887485670ac4156c2ad17550ac61b78898836f22540db889085570a3411d4247926626120f9c551198218cc0f982468513147c1b14107820e0a220f1c1ab04da07040f14065865e14f428381ab00ca25ba154ca71054f2afc1ae8abc853325fc5b442958bf6168c6388168852317bc0bf85868287050c1b587528503252413cc4cf0c2503fe07f883480ef163c03b41ad899e10820afcc4d083e2fa209bc1ad04f204dc47788911286069c4738988826f06b413c80f9026e22a447388b2826f09e40d6815f01f206c4140891301fe04da140c279035a32f213ec47900c5057e0af8834835b09e454981b10e820f5415787ed04fa14fc57c8505035a020c3478869151e1714235854b09d621d213ec27b041a1f24448427984f612940d88219055e311a13ac569127509ce5718c0d03a63042137c5f90ef109a664e8ceb09ae3392129cc9f09aa339a128c25104a5096e27c826e84b311dc19a425384b2320c1b58c7c82b70d1c08040d581aa056a128c2530c2a31fc128835918f9094612c8dd104a2354c581425984a609640688b0284b30de464140938d32024a129c253190602b41b5835f18fa380463f4129829204a4515425384a631f406483731605094e0648b031ba209461b38c7e848f17d42d18b090cea17b2009c5490026121a120c90d129508be31c8375048d08b61f682a2844b0a64374868d0696069636781a4843f145426e41398b1604e210cc821043222bc5ba88aa8433224c45788f083c32e2c13681e0841b05344df4201958a2b2c0e68ac6830f061c12081cd166d07f62ec85d5047a08fc12b876683eb26fc403817b1491060e00e8010810f0b4c2fc82e9010e060a0f6c2911a69049e07d8233024d079e37d84b68393138430d41c7858613b20e2cbf5032505ae0b581c5038e0734303841f15b1071e57b841f15ad071639f81d903a61d120b5c16b083e2fa42b88adc8297016c121814a836721f40d4c96b137106862e1816b06b22c620cfc0bd1c15067606484ac831b0ddc13285ad0211060612d878482d7181c626416783921d1c3c241638552186c2f5416187822c220a6c89104da23ba0a5c3c90951050e0a1865b176905163a98359041904ae277812b0ed104fe25a8270827b163c41841398b1a163c493413784f6132c28a8c54825f109443e410d83562a8207fc26d115103e607c8d85103d03e60d481ad106903b623d80ff0a12105a074ca5108ce27e2072c4c314a1037e24f8c6c81b702d4031401f83ea007a069c0910f6d033603e83a68173140c65e409d82620b3a00ec4cf0039024e05a8162810f1aec21d401d8106) (q (ReplayFast.packedGroup 6 0x42c1ff8b91022e041c07580750f8605ac1b38437040209cc36883a480eb1dac03285bb0f7a01d414e808d10f501d603a888f0422252206ec235012b003c0d0408d853a0a2443240338c2e1cd404b8029046a003c05680ab0b46076c10186fb034100a604a85d50bb208dc0668151199600a4118848d020500a6066809502a2332c2ea84770bb208dc23c8763043e18a42d180ab011a00cc06e878502fe05bc085802901c2038c0ff8527003905fe06680950baa176423c8477046e1d8c10f8151011a00cc08b40dd82fe045a019c7270ec6168c57880dd006505fe39385a302fe00ce019818c846302fc2a4895a82a311e43b185a3018a048c250876f1612054408b421f83120cd4322813d83121cdc31485a304ca138409e84db09ce1e140e38261003902560668483091e123410f80ab012a0f744814095819a120c247848d043e02ac2fd8523091e1d8c04a8017802e1ab210fc0bf018a310a0d0c06d01eb03d43e181a10b860d6413342198baa1bfa041c08316d107ee12c8c4282b72c2424684c5056e139c70081c702b502e631480648003000405c41078002041a0f9c001053107b6000829083bb0004121414b8002052a0c6c0010319071600081c483b700040f640938002024a0ebc0010c49075600088d68213000408441d1800213920ccc0010331072e000863680b7000402d41c18002137a0d7c00118f10696000897e832700040d7418f800232d2019c001006504c600082a481e7000433140d7800208c2041c0011a8501ce00081928083000425140238002176a00ec0010b0d00565c5806c8023000433680a306421394160864e800f010413b808301f609dc0398083003a004423c829f024e2e1c11986610d52175c2c0828b00a226340a985310cae040c0fd844c8003000400385d30b9e008c372801480473314000401580020d540008015022604c42e885d30b22164c0ac802301ae063c53b81490e0603ca0c7c1310b22086206bc00714f629f41098002804716442c988d5084a238200ac591043d00062c882b10002164401180150b22077c0e985151539008e00380010b222a5c0ea85151559005653181d50045000600385d30b22173c000850d106e072c5388aad002a035c54a823703b2207a06bc0070ba6173c0c780d6802b08140d88007155a2a541038aa48003005400081a509ce29c403681d903e62a5200ac1a5002a07042718a44838315d42b985910a2a13ca000c1a5002a001c2e985cf155a2aac2738aa90382075c0038015034a2ab42738aa9155607040008a888383001c0e88357154d069600385d30b9e070400381a514ca164454481dd0561074602b8e32834b069400385d30b9e01b40ed81c114c106960ef81a4802b074400a41d7801e08da000c5910432000409b4015802a001c2c8859303ae14545568a9503b208ec0b68abc8477164c19a41d78b22008e28a8a70802b005401141d5800e075c0ea8a6483e7001c2e985cf0383063c00780d7847606c2011c923049a0ef405a8d34802b015c2c980b50675001e0e885910a2a001c0f9802314e1001e0f985750ae6001c49184f714e2006c68f400781ae00542b985910c36144455f81c1000e0f041248dd304a637fa06bc1f30b22096c288883714e2031c06b8d1d157a006c1a88359157d096e49181f30aea15cc2c884f51646096c2658a7084b7031c68e801b099107ce0f98787124601ac2c9833506ed07ce2c98923066a01ac0f982a6849b0aa40f9c1f30c4229a20f9c35b06d2299a0e8c591099507062c98ac106ae0cd455e4015802a01f40128079049a19620d2c591056104c62c98040816723944a040918a8607ca031c28d0a31010e16a8079011e02440598131025a096a020ccf5003a018c02081c10bee11e402181a5012e16a42858aea8383010c00e80970a01010602086290866282a020c5bb0082117c38d88d9084e25e45c288de808328042cc8a170c5201043a788d907222e1446940418b1216ac38686e30dde010436685bb0aca281c64a89c6808324943ae81c10081018e041871a8017168c0b882e7086609a431485a30b4e018c52c89ef125a25b450c800b10ed02e623c81a480c7007400882690bee15cc031808308f2069446080b90ff1018e00e801104d217dc31485730eba25a44938a070b760ba447381d103461bbc13e81a500c50ba62d385a309f90b9e17385a314ad0b9e17385a31132168c2d38a5900160ba41f380ef0a7a2742174c5a3146d002e00585bf01dd0b9e2d1898e84d3168c50142478b761922072ca5901ca0f64289824704d10ae62f783cd0bd9007600e8277885a28c2129c67d04ee123c34a424784a6134c2688c9083770ae452c8247037625640bd87d4832316ec31e408585aa0212052c0a501a1004e246801280f70ccc0d5853d032215b42b7834b0aba01ea0f7c77303dd0b9629f81be82370d5408d4275800e1902032ca41127a25f4442806513c908be2df8274810f0ba4043822e841308241098c4085c70b44624408785d20b642fc808703f21df4362808f059a05cc27c41f789fe2b420c1c17b128102ce17181f9051e0b34178825a80e710d400e818305ca33d42c9808308f6069416d868301a61a8437d8c5b03ee140c290853d065218d42a18b9f135216ac38687130dc61a6c3598073034602cc4dd8ae91301) (ReplayFast.packedGroup 6 0x10e00380090a6e12cc00681e50a8e162c16a85cb0bee177404e82cb0b0a010c032409d8bee001c00485370966162c0978043815609c2006c007001212cc29b82d5059a0b2408f812f0b0a15fc00680430b9203a2021c5ef0bda11f42a3844500c20a7c061400d85aa0b242bf82cd025e047c0038009096600342e485ef0bda11f42a38162801b0b540e582c90afe1614166812f025a027402182af1c6e158c3b381af001a0ea408a4043817a097404585f28013081416a8141012e150c319800903f2010c41b81ef0a1a1a6404382af04a232945c7824b0316082c0158b2482cf0fb40624163888a02ba09fc5470156163c09f809682c3180403a413d825e049409e415b85f602320a8c381015d005e00380cd00da036400b819b02e1011600585ec802f054400b82ad01b9005e19f80eb1672098c23c82d902a605cc0388045002e18720a8c0eb18ae0c4a0a2c09519de03120a1c0350216104a055c45d08c202aa032c45300c904f622a80648277115c03241398716019209ac49300c904ce2488064825f04d4032412b87f20192092c47500c9042e2398064820f0c6c466409d85aa0272082c5510b4e09ba07ec461061d03d6057846f013103c619781ac813b0a3c04e40e985a60aaa073c77b00c9001e0038a5681cb001c0dd40e3800e0392070c00701d10376003824081b3001c52c40d7800e1b22069c0070e71033600386f88197001c25240c7800e1832062c007146d030e00389d0816b001c4b240b1800e2772057c00713f102ae00389ec8133001c4054097800e296a04ac00714a1024e0038984811b001c4d8407d800e1f5203ac007143d01ae00389f280bb001c4c7404f800e23da020c13300c900d61f9806480570d5432e82e2804f09b44ab402587e60fd42c08543057e034a00ec6990161004e29e84cc802315140e5400f8b1e1c62004c04301cd00162d185fb001e0044015831b063a00746a9800508f211dc2508aef03da045a002c00f003a00144c68d53002200b400480270056004c39a86290bf6125c35f85b3021609d419a84eb02560f740558d7f00da1f0c0b581a906ce041457380d5159500760fd800e8023002400785fb0022240c6658c61066e012c00e4011801e004424780250053316c0854025801e354c5b481168023003c6a987350b4617ec3b7829504be0bc46a48ba90d590026007873700120c5c15a400f8052004c39b8735000a013c00887b10f0a11f42a3832d032a072407a81250366143c1068551001e01f4035873c801f00143148065001e207436f88128023013c39b802503920ef439b80050b4617ec584816303ba076c00882bd0a8a0102012c04f0e4e00d40148013012a013c39b8727006a004c0148025001e049427d8735000a168c03680f5031e059c192820d11e622a453688b2801f00a409280130b46017406281510906003c035c06b00ea0234103836718bd02361b38ca880eb0dcc035c07500d6081c1ac8b1480eb2bd41038b1280bb049402e807515ea084c566407580d6084c1ac8ace80d70d6457b405d86e60d9c62f821317250096092802500fa01e46c080f50e7a02bc1b3837304122e4a027c0290e6e332c081890304ca028c0e4802b02b61ab2014c0130e6e13ec3938735000a18a42d185fb092e01ac014835502260c4c0e481630cda1e145848189056e076c02d801b002204bc1308d130ca6050c3ac80fd00de1d6403a8c4b16fa304c0c2803b01e100a601480c90bf62fec250816107b900a600980290e4e0014621847708f2040c23e804f0c5200ac61b808d008a01941be8113028a047c02e821700d9017609c864300b9023600280450e4e1cd439b806b002613ec088808c80eb1d8403a841c811b09ec3ac809300ea3144633808d17dd024e13d8c4b18be2fac046c41f036501d63ac8761072a1f8c3cd87db03c61eea027cc430e4e332c59d8479000a01140098113028a1d64014c02918c60d64633402986be0dac62f4013836200162fd80050052004c03c815101ad004e0278b090f0a05e400287370eea042c2468d5f0026168c03a8053022d01d60da8073038e143a027c0750bd200a4250848f08fa1cdc002854709f618a42d185fb016a1d24287855103ce013c03686290eea04ec05a869900ca023404b814507ca024a027c2db0cf6008c02782270d01025e0d1806502761d0c046814500a60b143b580970ed6252452a89af013227da04bc09713e2265c1c18920812f11041c0855b0c1d02363f388070fee1b7c40440758bf6129c01487370e4e168c3b78035000a02d43ba88b70a1e32c413083fd038100a601480050e6e02d40518749161100a6009800504ca015c05a80288067074c0364029988611dc19d4013800a18a42d180490c8e310c23b81c50369001600280130186032c06380ad0152194c62183d30bb208f41e9801d098a380409e401d988611dc1328d49071e1ab2009c00503021cd413f40058b4600a411a8219000a120c007c629091e004a002c029043217ec0ce873709f600a410c80cd09061cd405682350c5201942dd85a30b52003c30b80970ed600cc03a8785038e001413081d1036e007422c833501ea1ef40b6808d084a095450b408d90f61e7c42f886b01b220aa03ac2d3012e08d4007847d09f602a40f282190c52125c2a384d909c203741948c5b066a))) (q (ReplayFast.packedGroup 6 0x11ec23b85d90baa1cd41ec801107ea1024205801f0ec600ac0fe401f84ca34d405d867f022d003e00784771492007c23d817b08521fda00fc00108ee1cd44dc84291379003e00084fb021616ec23d847708b61cd400789b9085222ec4a089b301e22552007c01f02f610a4007401f86fa250417f81be8023004400f8001036a168c039401f803e103c01081eb0ec602a401481168043000400f85d50bb2103c39a81fd047e045c6e98028803f000420885d90baa0d1c20a86a10e6a007c091803905a205f411f401f80021c9c000801f082a10442e58113002a16b40d7401f800210442e58415003e348c2d885a5022602da00fc001082217642ea8011003e16942d680211a3e046a010c265023a0d4a00fc0010822172c20a85b50226099400f81d10211007e00084150822172c2da811304ca072433680110d4217642ea82c70b0614ac1308784802300041c484770bb2175400d8735003e10540238053009a004410c823d1a6a095c705401f871211dc1ec80010712175402b85d900a208f410c804b021611dc2e58735002a007c6e9819f011600042e587b1196217f413081c0803f0e242e5804b002f143c00ac0010b62169405b401180aa083a007c7bf0fe61f7c3cf81190fe9003600280008013161438484ef059d001e232845f0171000600084971406001c000849702e2002407080cd0b7a0a1c5d980eb0285001e000849702e2002407080cd0b7a0a1c5d980eb0b1e1c6436980af018a051461083810132025c00a8a03004a100a000c0c5015e025405c846102e2163c00485bd019a1a24000804f02e200244ef806c8003025405c83ed0bee00240b882870b1e02bc2de800d0002025c00383810966003c6de868b0d0a1bcc36986090e760d8c2ca876c801f02540068017015d003604a80b907da02bc230800902e2163c0668099024219e406e8477090611f4123400980120234057806d002200340668171001e16ec2dc80b9002a025a007c04f0b1e069c10e80f500ee01f2006c26b0d3a032a004c00d011a025c007800902e203d42dc80cd003d003e007809701d600240b880f50b1e16e406687010db202bc010814307020512010c0eb001203d405c8381000e1e3c0f284770ed21afc2c287a2801f025c066800902e216e4010400d805e02342a1800d02e218cc06c80f5019a003c003402f8172150c046800d05a618cc0f7802f055e0394128402f8a861ae4043402181ea017406e89c8803f272402e4017817203ac23c8461002e025c035801f070208cc093829f170e054c04083e50652047c1cf824f088d005e07584790022005c03a8233024e0a7c5c38153004a11344c68102802f118423c801707d200bc01e85cd0082047c25680eb029e02041e78021000d01061f48461088611f4253403d81d611e40a9811f088611f40e585c9094d00be017853501a60b6c0e5402f8b1a005c682401f802202bc04b806b00ea03ac235858d002e023438c80af0da61bb45eb811f098e013c15d8006802f16ec05c4015826e0384069804f00da069c003815b002e0172008c03d002a05c400880090436001c29f805d00da005e077810501b1004600482d5002204dc0828016801b002416a81cb04360034097812500c6008c017804100fe059400f4041824a04bc16a813d02761784612402f825604e409d400d8012034c00482d50396003423285bb005d00f60048136805f001c02e817101ae0d0200fc085005e178402040158012013a006c009009e0024069805d05aa072c004821b001a05c42c780950322353400a400f8962163c2dd871900ba05dc062400d85aa1a0c23d812f006a04ec03180ed027203da005c2b90115002600580a70086007c23e8007001212cc29b85b902e2162c08f812f01560034058800f07022a62005c00b0086007c17882ef00120b5401e812f024a04cc0aa807912b9010e005801f0bce0bc417782d508f212343548661017e023c61781550586075423c85e10bce12b40a58c2d0a2a019a00fc01f08f2120a00fc00905aa007c01e812f024a019409e8041025601fc16281471b2a142402c403d800e02bc04a858b0936058200fc007001212cc29b81710b16039c062800d815616e41f6800d07021adc30782a308fe024a006c0b50b421c82005c0090a2e0b5400685f900e2007c34e836d007a2e643be800b04461b0201ec5f900e2010c01e86c11405010e15c83cd0792169c071400d800e002429b82d5001a079404e82230442072c022804308fa02f4063811f025e018407e80c2818f0b54006809d0446072c0f28221017a11940038009096614dc2c580c702a20c2a063c12502a902f60048171000e0b5423d80bd025e0552022c00d03ca027411182d50396001c00485370a2e05c42bf85a705960364097813f0089010e2f780430be5027600681f103ca2c3c0048171000e0b5404e8045025e04941658585050615fc032813b0bda04cc09a837f0b9202fc115808f0de208fc0ab8d4d05250116003804503ca1aa405ec0ab096614dc2dc858b0d6e1e3c1c080bc808b12cc29b85b90b16002c02280c70be617dc23e80ab0d6e342405e409d801a07940038009096614dc2dc81710a8e146c378809d023e04bc05e816703d102f605a822d016102760218007001200342a382d50a6e12cc0f2858b04e2116c0118229195d) (q (ReplayFast.packedGroup 6 0x1b4003800900020014426806f085e0bfa002c00900da00042dc800500de2952002c005029a06c40208a8a800315940d58000800f002c004800f006213ec03681ab002e003400a810d03560b94009806f0021000e0018006802b000c232401380062872008c00311a500160018057008a01340048331002200c4002804909f601b423581ab013e01ec0cb8013008e03ac01c86eb08f2010c16a868f095a16cc57c815907ba023c01f401180060134217803c801f000c50b400b8a1e00c2004c009001a10bc4a04009800624aa002c0490a7a0112001c031001e001401b8003014a1062002c00f000a00740058057001203ec07582d303ae346c00683d9002a02cc01486e10022006c132817b01060a0c00c401b85c201c200cc4fb00ce0c145274011803600f2001c00f006e089420c800301a1002e0278011034a002c02583388017013c0088c5b001607cc08b4011801a013c02b8031001e104420c8071006a00dc13283db0021005e2b280008017015c200400580da001414f80350b7600340058043007e00f4012845d00ca01da005c005001a2e1c194800b11d6260c4a0803109f606b4524400b800a01b4016829f07ea00d4020800b002e237a005c00500da00b414f83f5006a01040058935002f11fc0d880190075002e002806d005a005c14f8035092e15f407d8b87034e181416f8057004e002a00bc00501f601b44bc801f12090016011803300da003401884fb000a00f44c18a4903c20a1418281ad03720b5c527832900e21492002c02b000a044c08780eb006200cc036802102f6010c14281a705361a2c37384fb001a013c0228065060a07dc034805d065201841ec8016804301b40d384fb0082011c3e9802103c2181415081b117d10016019806d000a1f1c00f87f6800b00cc0368005003e05ec017401f834e00c400784190362104c1fa8329028613ec020847f0076007c0d6806a8077314c63480a302bd00ce01f87b9001a05ec475402d804200b400688ea805b0a7c01a85bb004203fc01884fb11920464035402780ae02a40ba80d1022d0086136806c8017002c02f401b87ae012200cc21701f1000e01680190192009c019800300360524664803b015238ac006802117a201440ae80cf145604a431f842f013500b601680ad1a6a006406480030182009c0168b9b06b20fac5cb4003815200640608027006638ac0068cc900a6000c1af849f00422d844a08a1102ba29fc5154053801a009c24f802106be0dac5e88c05179605740944021884a0082028cc0906b2301a019c037003100a640183d70fcd009e37d8019001e00dc20c4019805a006419c800d1992083a011c0050f8d005e007826500b6104200ac02b0036044c00a80530ca6040c6308101071e028c132401580da006c015811300ae005427d805100522504013832900aa005c29a8073020e316c019801d01e60a0c14b868b0dce30a452440178036009c014802b0226015c00a806d002e0cd400780fb004600cc098805880670bfc01982b3007901664a084fb00b201bc524898314da293a00bc01b0056044c02b8016804f00a4015801b0226015c00a806d04ca018c015811304ca01c4508805109c2139c030805b035e009c1988a48805310bc0148bfc80b70f242c2805a805300ac00d811300ae005400780750052099203ac02b00a2006c089840d035e01d457d80df06ce08e4633407580361034214802f00560144036811300f201f41b381d900ea32fc27380da80fb2c7c0e682f71616063c594407980361034214802f01f600ac028806d021e044c135819900ea2b8413c817b0f9a1efc38b82a1069901d61b381cf1922126c11c8c9a80e3003c014c41100520fd40384073803600ac08985c9002d009e59682811919007e00f80268023007c008401d803e0072000c22f000101c615b800080df000400f809080d7007c1064067803e07d2032c01f0e0d018e262800080c32c24000405f8f62000202ec01f0ce1016600f82dc80af17d400040538bf60002028c5ad0001013e2d18000809b007c4db4049803e26d2023c01f0fb9011600f89be8087007c4ab4041803e09ea01fc01f117900f600f89bc8073007c4c84037822600aa019c01f04f606c462840318e6e000200dc001005600e45ee85af003600c45e9836715aa0d540688111000602a40568ba7083e00cc0078143082631840de83f7011631cc5ed8bb509360352019c335003500c600d8d5b003e00e45ee801b01422b542738bbf1c02067c0198bc480370004015803917ba2f3c1ac8bd306e62b5401b8bbf007a2f1412283550006017c2d6801b02222e9c0ae803106420c7c5ea8397007e07245ef403f842a0ec430f803f011208140c98bba80632f3c1b98ad51a3a02b41ac8d3517a5006e01e8bc500722f745e7837315aa0d54001835917a600dc5df801b00922eec0188186807b007c5e7837315aa0d645e9806f0036067c69a403980720dc45e74039807a00e45e2801f033e380201ec36517a500e61b88bcf00da077c0508ad4805f007c4dc402b8e4e0002004c00f05a6075c20984190b0a0fd41fb86fb067208940288159022e002420d863103e207fa014c00f1ab624a2002c01f122600040028182804b007c48940218852284200fc7350001003e000800f0e6d00460b4800b1b42022a007c001001e) (ReplayFast.packedGroup 1 0x2c018806d09f6001c004800300020014006876b03850036018806d001213ec0e1806f06f900160068007085e2922000c00d0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23270 : (runProg 6 (evenMask 217) (s23270,get4 s23270 0) p23270).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h8 h16 h28 h30 h36 h44 h56 h64 h76 h80 h84 h90 h91 h102 h107 h114 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u100 := (R u36 Z1818 36)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s23270 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5038,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1073,(R (R (R Z5758 u56 56) u107 107) u120 120),Z1073,Z1073⟩,⟨(R u44 Z2147 44),(R Z7255 u28 28),(R u44 Z2147 44),(R u44 Z2147 44)⟩,Z3317⟩,⟨⟨Z247,(R (R Z5166 u84 84) u114 114),Z247,Z247⟩,⟨(R (R Z1234 u84 84) u120 120),Z6226,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2403,(R Z7591 u28 28),Z2403,Z2403⟩,Z3547⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5321 u90 90) u91 91) u114 114),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1643,Z6807,Z1643,Z1643⟩,Z2675,Z3833⟩,⟨⟨(R u16 (R Z782 u8 8) 16),(R Z5489 u91 91),(R u16 (R Z782 u8 8) 16),(R u16 (R Z782 u8 8) 16)⟩,⟨Z1879,Z6954,Z1879,Z1879⟩,(R u121 Z2961 121),Z4660⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5071 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1105,(R (R Z5790 u107 107) u114 114),Z1105,Z1105⟩,⟨Z2207,Z7337,Z2207,Z2207⟩,Z3373⟩,⟨⟨(R u7 Z316 7),(R Z5198 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1358,Z6470,Z1358,Z1358⟩,⟨Z2482,Z7637,Z2482,Z2482⟩,Z3596⟩,⟨⟨Z609,(R (R (R (R Z5370 u56 56) u90 90) u102 102) u120 120),Z609,Z609⟩,⟨(R u65 Z1700 65),Z6837,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2744,Z3877⟩,⟨⟨Z859,Z5559,Z859,Z859⟩,⟨Z1950,Z7026,Z1950,Z1950⟩,(R u57 Z3034 57),(R Z4913 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5093 u84 84) u91 91) u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1129,(R (R (R Z5825 u56 56) u114 114) u120 120),Z1129,Z1129⟩,⟨Z2316,Z7505,Z2316,Z2316⟩,Z3425⟩,⟨⟨(R u71 Z361 71),(R (R Z5259 u102 102) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1484,Z6682,Z1484,Z1484⟩,⟨(R u121 Z2551 121),Z7718,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3651⟩,⟨⟨Z652,(R (R (R Z5400 u56 56) u90 90) u120 120),Z652,Z652⟩,⟨(R u36 Z1770 36),Z6884,(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R u62 Z2792 62),(R Z4160 u84 84)⟩,⟨⟨Z943,(R (R Z5644 u56 56) u120 120),Z943,Z943⟩,⟨(R u71 Z2013 71),Z7112,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u62 Z3182 62),(R Z4945 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5140 u84 84) u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1169 71),Z5974,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u62 Z2356 62),Z7540,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3501⟩,⟨⟨(R u65 Z427 65),(R Z5283 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1554,Z6759,Z1554,Z1554⟩,⟨Z2645,Z7810,Z2645,Z2645⟩,Z3763⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R (R Z5460 u91 91) u102 102),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨(R u36 Z1824 36),Z6910,(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R u57 Z2939 57),(R Z4516 u102 102)⟩,⟨⟨(R Z992 u28 28),(R (R Z5726 u102 102) u114 114),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z7178 u28 28),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,(R u127 Z3247 127),(R Z5005 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5051 u56 56) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1079,Z5764,Z1079,Z1079⟩,⟨Z2167,Z7273,Z2167,Z2167⟩,Z3323⟩,⟨⟨(R Z270 u8 8),(R Z5174 u84 84),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u57 Z1245 57),Z6358,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2429,Z7605,Z2429,Z2429⟩,Z3566⟩,⟨⟨Z519,(R Z5330 u90 90),Z519,Z519⟩,⟨(R Z1658 u80 80),Z6812,(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u36 Z2686 36),Z3854⟩,⟨⟨(R u1 Z817 1),(R (R (R (R Z5496 u56 56) u91 91) u114 114) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1911,Z6986,Z1911,Z1911⟩,(R u62 (R u57 Z2966 57) 62),(R (R (R Z4684 u56 56) u114 114) u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5078 u84 84) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1112,(R Z5798 u107 107),Z1112,Z1112⟩,⟨(R u44 (R u36 Z2247 36) 44),Z7377,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,Z3382⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1364 u28 28),Z6506,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2504 u80 80),Z7660,(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3610⟩,⟨⟨Z623,(R Z5378 u90 90),Z623,Z623⟩,⟨Z1712,Z6851,Z1712,Z1712⟩,Z2761,(R Z4052 u84 84)⟩,⟨⟨Z877,(R (R Z5569 u56 56) u120 120),Z877,Z877⟩,⟨(R u7 Z1986 7),Z7055,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3071,(R (R (R Z4918 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5098 u84 84) u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1139 7),(R (R (R Z5840 u56 56) u114 114) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2325,Z7513,Z2325,Z2325⟩,Z3443⟩,⟨⟨(R u71 Z367 71),(R (R (R Z5265 u56 56) u102 102) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1495 u125 125),Z6719,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2584,(R Z7742 u28 28),Z2584,Z2584⟩,Z3677⟩,⟨⟨(R u16 Z663 16),(R (R (R Z5412 u56 56) u90 90) u120 120),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1779,Z6889,Z1779,Z1779⟩,(R (R Z2847 u56 56) u63 63),(R Z4276 u90 90)⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R Z5710 u102 102),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u71 Z2021 71),Z7139,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3201 126),(R (R Z4955 u91 91) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R Z5145 u56 56) u84 84) u102 102) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1175 71),Z6002,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u62 Z2364 62),Z7552,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3509⟩,⟨⟨Z436,Z5294,Z436,Z436⟩,⟨(R u127 Z1583 127),Z6773,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2651,Z7834,Z2651,Z2651⟩,Z3782⟩,⟨⟨(R u7 Z722 7),(R (R Z5467 u91 91) u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1828 36),Z6920,(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u57 Z2944 57),(R (R Z4532 u102 102) u114 114)⟩,⟨⟨Z1044,(R Z5734 u102 102),Z1044,Z1044⟩,⟨(R u57 Z2089 57),Z7204,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u127 Z3257 127),(R Z5012 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5060 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1086,(R (R Z5771 u56 56) u120 120),Z1086,Z1086⟩,⟨(R Z2183 u108 108),Z7309,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3333⟩,⟨⟨Z290,(R (R (R (R Z5180 u56 56) u84 84) u114 114) u120 120),Z290,Z290⟩,⟨(R (R Z1282 u90 90) u91 91),Z6377,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u127 Z2441 127),Z7613,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3572⟩,⟨⟨(R u76 Z580 76),(R (R Z5341 u90 90) u102 102),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u1 Z1668 1),Z6820,(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R (R (R Z2716 u84 84) u100 100) u114 114),Z3861⟩,⟨⟨(R u65 Z843 65),(R (R Z5518 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1921 u102 102),Z7003,(R Z1921 u102 102),(R Z1921 u102 102)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4724 u56 56) u120 120)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5082 u84 84) u90 90) u114 114),Z35,Z35⟩,⟨Z1119,(R (R (R (R Z5804 u56 56) u107 107) u114 114) u120 120),Z1119,Z1119⟩,⟨(R u44 Z2254 44),(R Z7491 u28 28),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3388⟩,⟨⟨(R u71 Z325 71),(R Z5217 u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1447,(R Z6547 u28 28),Z1447,Z1447⟩,⟨(R u57 Z2509 57),Z7676,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3616⟩,⟨⟨Z631,(R (R (R Z5384 u90 90) u107 107) u114 114),Z631,Z631⟩,⟨(R u36 Z1726 36),Z6863,(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R Z2770 u125 125),Z4084⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z5584 u56 56) u120 120),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u7 Z1993 7),Z7061,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z3118 u108 108),Z4927⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5105 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1146 7),(R (R Z5850 u56 56) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2342 u125 125),Z7517,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3449⟩,⟨⟨(R u1 Z392 1),Z5273,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1530 126),Z6725,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2619,(R Z7761 u28 28),Z2619,Z2619⟩,Z3727⟩,⟨⟨(R Z700 u80 80),(R (R Z5425 u91 91) u114 114),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6893,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R u127 Z2862 127),(R (R (R Z4304 u56 56) u90 90) u120 120)⟩,⟨⟨Z974,(R Z5715 u102 102),Z974,Z974⟩,⟨(R u36 Z2031 36),Z7152,(R u36 Z2031 36),(R u36 Z2031 36)⟩,(R u126 Z3205 126),(R Z4959 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5151 u84 84) u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1206 u8 8) u56 56),Z6022,(R (R Z1206 u8 8) u56 56),(R (R Z1206 u8 8) u56 56)⟩,⟨(R u126 Z2377 126),Z7567,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3521⟩,⟨⟨(R Z461 u12 12),(R Z5301 u114 114),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u127 Z1595 127),(R Z6796 u28 28),(R u127 Z1595 127),(R u127 Z1595 127)⟩,Z2659,Z3805⟩,⟨⟨(R u71 Z745 71),(R (R Z5474 u91 91) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u44 (R u36 Z1832 36) 44),Z6924,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,(R u57 Z2948 57),Z4564⟩,⟨⟨Z1051,(R (R (R (R Z5740 u56 56) u102 102) u114 114) u120 120),Z1051,Z1051⟩,⟨Z2105,Z7213,Z2105,Z2105⟩,(R u127 (R Z3261 u125 125) 127),Z5019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5066 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1100 u30 30),(R Z5777 u114 114),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2188 u108 108),(R Z7322 u28 28),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3353⟩,⟨⟨(R Z297 u102 102),(R (R (R Z5190 u56 56) u84 84) u120 120),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1312 u28 28),Z6425,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u44 Z2459 44),Z7622,(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3589⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u108 108),(R (R Z5365 u90 90) u102 102),(R (R (R u76 Z595 76) u80 80) u108 108),(R (R (R u76 Z595 76) u80 80) u108 108)⟩,⟨(R u65 Z1692 65),Z6831,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2735,Z3873⟩,⟨⟨(R u65 Z851 65),Z5543,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1931,Z7016,Z1931,Z1931⟩,(R u57 Z3021 57),(R Z4908 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5088 u84 84) u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1125,(R Z5817 u114 114),Z1125,Z1125⟩,⟨Z2295,Z7496,Z2295,Z2295⟩,Z3415⟩,⟨⟨(R u71 Z330 71),Z5231,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1470 u30 30),Z6579,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 Z2544 121),Z7705,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3644⟩,⟨⟨Z646,(R Z5390 u90 90),Z646,Z646⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),Z6871,(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,(R u62 Z2780 62),Z4108⟩,⟨⟨Z917,(R (R (R Z5622 u56 56) u107 107) u120 120),Z917,Z917⟩,⟨Z1998,Z7089,Z1998,Z1998⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z4934 u56 56) u120 120)⟩⟩,⟨⟨⟨Z87,(R Z5117 u84 84),Z87,Z87⟩,⟨(R u71 Z1161 71),(R (R Z5866 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2347 u125 125),(R Z7529 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3472⟩,⟨⟨(R u65 Z415 65),(R Z5278 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 Z1542 126),Z6751,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2640,Z7776,Z2640,Z2640⟩,Z3739⟩,⟨⟨(R Z704 u80 80),(R Z5441 u91 91),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z6898,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,(R Z2874 u120 120),(R Z4344 u91 91)⟩,⟨⟨Z982,(R (R Z5721 u102 102) u107 107),Z982,Z982⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),Z7162,(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,(R u126 Z3209 126),Z4971⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5158 u84 84) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1229 u84 84),Z6077,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u126 Z2390 126),Z7582,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3531⟩,⟨⟨(R u76 Z477 76),(R (R Z5313 u90 90) u91 91),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6800,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2665,Z3823⟩,⟨⟨(R u71 Z751 71),(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u44 (R u36 Z1836 36) 44),Z6947,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,(R u121 Z2953 121),(R Z4614 u107 107)⟩,⟨⟨Z1058,(R (R (R Z5750 u56 56) u102 102) u120 120),Z1058,Z1058⟩,⟨(R u121 Z2126 121),Z7232,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u127 (R u126 Z3294 126) 127),(R Z5030 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5039 u56 56) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1075,(R Z5759 u107 107),Z1075,Z1075⟩,⟨(R u44 Z2149 44),Z7259,(R u44 Z2149 44),(R u44 Z2149 44)⟩,Z3318⟩,⟨⟨Z267,(R Z5168 u84 84),Z267,Z267⟩,⟨Z1235,Z6245,Z1235,Z1235⟩,⟨Z2412,(R Z7592 u28 28),Z2412,Z2412⟩,Z3550⟩,⟨⟨(R Z514 u12 12),(R (R Z5322 u90 90) u91 91),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1654,(R Z6808 u28 28),Z1654,Z1654⟩,(R u36 Z2680 36),Z3835⟩,⟨⟨(R u16 (R (R Z783 u8 8) u12 12) 16),(R (R (R Z5491 u56 56) u91 91) u120 120),(R u16 (R (R Z783 u8 8) u12 12) 16),(R u16 (R (R Z783 u8 8) u12 12) 16)⟩,⟨Z1897,Z6957,Z1897,Z1897⟩,(R u121 Z2962 121),(R (R Z4662 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z5073 u84 84) u90 90) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1106,(R Z5792 u107 107),Z1106,Z1106⟩,⟨(R u44 Z2243 44),Z7347,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3375⟩,⟨⟨(R (R u7 Z317 7) u8 8),(R (R Z5199 u90 90) u107 107),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨Z1359,Z6471,Z1359,Z1359⟩,⟨Z2488,(R Z7646 u28 28),Z2488,Z2488⟩,Z3606⟩,⟨⟨Z615,(R (R Z5373 u90 90) u107 107),Z615,Z615⟩,⟨(R u65 Z1701 65),(R Z6842 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2755,Z3878⟩,⟨⟨Z864,(R Z5560 u114 114),Z864,Z864⟩,⟨Z1977,Z7037,Z1977,Z1977⟩,(R u127 (R u121 Z3045 121) 127),(R Z4914 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5095 u84 84) u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1132 7),Z5833,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2318,Z7506,Z2318,Z2318⟩,Z3427⟩,⟨⟨(R u71 Z363 71),(R Z5260 u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1485,Z6713,Z1485,Z1485⟩,⟨Z2567,Z7720,Z2567,Z2567⟩,Z3663⟩,⟨⟨(R u16 Z653 16),(R (R (R (R Z5405 u56 56) u90 90) u114 114) u120 120),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R u36 Z1771 36),Z6885,(R u36 Z1771 36),(R u36 Z1771 36)⟩,(R u126 Z2807 126),(R (R (R Z4178 u56 56) u84 84) u120 120)⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R (R Z5647 u56 56) u120 120),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u71 Z2016 71),Z7122,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u62 Z3191 62),(R (R Z4946 u90 90) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5141 u84 84) u102 102),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1171 71),Z5978,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u62 Z2358 62),Z7541,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3503⟩,⟨⟨(R u65 Z428 65),Z5288,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1574,Z6765,Z1574,Z1574⟩,⟨Z2646,Z7820,Z2646,Z2646⟩,Z3776⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z5461 u56 56) u91 91) u102 102) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1825 36),Z6911,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u57 Z2941 57),(R (R Z4520 u102 102) u107 107)⟩,⟨⟨(R Z996 u28 28),(R Z5728 u102 102),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),Z7182,(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,(R u127 Z3254 127),(R (R Z5006 u102 102) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5054 u56 56) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1080,(R (R Z5765 u56 56) u120 120),Z1080,Z1080⟩,⟨Z2169,Z7278,Z2169,Z2169⟩,Z3324⟩,⟨⟨(R Z271 u8 8),(R (R (R Z5175 u56 56) u84 84) u120 120),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R u57 Z1248 57),Z6359,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u127 Z2430 127),Z7606,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3568⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z5332 u90 90),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1659,Z6813,Z1659,Z1659⟩,(R (R (R Z2713 u100 100) u114 114) u120 120),Z3858⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5503 u56 56) u91 91) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1914,(R Z6993 u28 28),Z1914,Z1914⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4699 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,(R (R (R Z5799 u56 56) u107 107) u120 120),Z1114,Z1114⟩,⟨(R u44 Z2248 44),Z7383,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3384⟩,⟨⟨(R u71 Z321 71),(R Z5206 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1365 u28 28),Z6514,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2505 u80 80) u108 108),Z7667,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,Z3611⟩,⟨⟨Z625,(R (R (R Z5379 u56 56) u90 90) u120 120),Z625,Z625⟩,⟨Z1717,Z6856,Z1717,Z1717⟩,(R Z2766 u125 125),(R Z4060 u90 90)⟩,⟨⟨Z879,(R Z5573 u114 114),Z879,Z879⟩,⟨(R u7 Z1987 7),Z7056,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z3093 u28 28) u64 64),(R Z4919 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1141 7),(R (R Z5844 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2332,Z7514,Z2332,Z2332⟩,Z3445⟩,⟨⟨(R u71 Z370 71),(R Z5268 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1496 u125 125),Z6720,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2585,(R Z7752 u28 28),Z2585,Z2585⟩,Z3684⟩,⟨⟨Z687,(R (R (R Z5415 u56 56) u90 90) u120 120),Z687,Z687⟩,⟨Z1791,Z6890,Z1791,Z1791⟩,(R Z2848 u56 56),(R Z4284 u90 90)⟩,⟨⟨(R Z969 u91 91),(R (R Z5711 u102 102) u114 114),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u71 Z2022 71),Z7145,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3202 126),(R Z4956 u91 91)⟩⟩,⟨⟨⟨Z141,(R (R Z5148 u84 84) u107 107),Z141,Z141⟩,⟨Z1182,Z6005,Z1182,Z1182⟩,⟨(R u62 Z2365 62),Z7554,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3512⟩,⟨⟨Z440,(R (R Z5295 u56 56) u120 120),Z440,Z440⟩,⟨(R u127 Z1588 127),Z6793,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2655,Z7848,Z2655,Z2655⟩,Z3783⟩,⟨⟨(R u7 Z723 7),(R Z5468 u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u44 (R u36 Z1829 36) 44),Z6921,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,(R u57 Z2945 57),(R Z4540 u102 102)⟩,⟨⟨Z1046,(R (R (R Z5735 u56 56) u102 102) u120 120),Z1046,Z1046⟩,⟨(R u57 Z2091 57),Z7207,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u127 (R Z3258 u125 125) 127),Z5014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5062 u84 84) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1088,Z5772,Z1088,Z1088⟩,⟨(R Z2185 u108 108),Z7312,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3339⟩,⟨⟨Z294,(R (R Z5181 u84 84) u114 114),Z294,Z294⟩,⟨(R (R Z1309 u28 28) u30 30),Z6379,(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨(R u127 Z2443 127),Z7618,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3574⟩,⟨⟨(R u76 Z586 76),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u1 Z1672 1),Z6821,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2717 u84 84) u100 100) u120 120),Z3864⟩,⟨⟨(R u65 Z845 65),(R Z5534 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1923,Z7009,Z1923,Z1923⟩,(R u126 (R u121 Z2997 121) 126),(R Z4904 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5083 u84 84) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1121,(R (R (R Z5811 u56 56) u107 107) u120 120),Z1121,Z1121⟩,⟨(R u44 (R u36 Z2256 36) 44),Z7492,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,Z3390⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5219 u56 56) u91 91) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1461,(R Z6562 u28 28),Z1461,Z1461⟩,⟨(R u57 Z2512 57),(R Z7691 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3619⟩,⟨⟨Z632,(R (R Z5386 u90 90) u107 107),Z632,Z632⟩,⟨Z1729,Z6864,Z1729,Z1729⟩,(R Z2771 u125 125),Z4092⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z5601 u102 102),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u7 Z1995 7),Z7062,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3119,Z4929⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5109 u84 84) u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1148 7),(R (R (R Z5854 u56 56) u114 114) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2344 u125 125),Z7519,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3469⟩,⟨⟨(R u1 Z396 1),(R (R Z5274 u56 56) u120 120),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u126 Z1535 126),Z6742,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2620,(R Z7766 u28 28),Z2620,Z2620⟩,Z3733⟩,⟨⟨(R Z701 u80 80),(R (R Z5432 u91 91) u102 102),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6894,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,(R u127 Z2865 127),(R Z4332 u91 91)⟩,⟨⟨Z976,(R (R Z5717 u102 102) u107 107),Z976,Z976⟩,⟨Z2032,Z7153,Z2032,Z2032⟩,(R u126 Z3206 126),(R (R (R Z4963 u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5153 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1207 u8 8) u56 56),Z6029,(R (R Z1207 u8 8) u56 56),(R (R Z1207 u8 8) u56 56)⟩,⟨(R u126 Z2380 126),Z7572,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3522⟩,⟨⟨(R Z462 u12 12),(R (R Z5307 u56 56) u120 120),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1600 u91 91),Z6797,(R Z1600 u91 91),(R Z1600 u91 91)⟩,Z2660,Z3806⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5475 u91 91) u107 107) u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u44 (R u36 Z1833 36) 44),Z6925,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,(R u121 Z2949 121),Z4576⟩,⟨⟨Z1053,(R (R Z5741 u102 102) u114 114),Z1053,Z1053⟩,⟨(R u121 Z2115 121),Z7216,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u127 (R Z3263 u125 125) 127),(R Z5022 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5068 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1101 u30 30),(R (R Z5780 u56 56) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u44 Z2193 44),Z7326,(R u44 Z2193 44),(R u44 Z2193 44)⟩,Z3355⟩,⟨⟨(R Z298 u102 102),(R (R Z5193 u90 90) u91 91),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6427,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u44 (R u16 Z2461 16) 44),Z7624,(R u44 (R u16 Z2461 16) 44),(R u44 (R u16 Z2461 16) 44)⟩,Z3591⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u108 108),(R (R Z5366 u90 90) u102 102),(R (R (R u76 Z597 76) u80 80) u108 108),(R (R (R u76 Z597 76) u80 80) u108 108)⟩,⟨(R u65 Z1694 65),Z6832,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2740,Z3874⟩,⟨⟨(R u65 Z853 65),Z5544,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1937,Z7017,Z1937,Z1937⟩,(R u57 Z3022 57),(R (R Z4910 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5089 u84 84) u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1126,Z5819,Z1126,Z1126⟩,⟨Z2304,Z7499,Z2304,Z2304⟩,Z3417⟩,⟨⟨(R u71 Z331 71),Z5240,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1472 u30 30),Z6602,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 Z2547 121),Z7706,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3645⟩,⟨⟨Z647,(R Z5393 u90 90),Z647,Z647⟩,⟨(R (R Z1763 u102 102) u114 114),Z6872,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,(R u62 Z2781 62),(R (R Z4112 u56 56) u120 120)⟩,⟨⟨Z926,Z5633,Z926,Z926⟩,⟨(R u71 Z2007 71),Z7090,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z4941 u90 90) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5125 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5869 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2348,Z7533,Z2348,Z2348⟩,Z3473⟩,⟨⟨(R u65 Z418 65),(R (R Z5279 u107 107) u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1546 126),Z6752,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2642,Z7782,Z2642,Z2642⟩,Z3750⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R (R Z5454 u91 91) u102 102),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R u36 Z1821 36),Z6899,(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u57 Z2935 57),(R (R Z4348 u91 91) u114 114)⟩,⟨⟨Z983,(R (R (R (R Z5722 u56 56) u102 102) u107 107) u120 120),Z983,Z983⟩,⟨(R (R Z2078 u100 100) u102 102),Z7164,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,(R u126 (R Z3210 u125 125) 126),(R Z4980 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5159 u84 84) u107 107) u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6114,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u126 Z2393 126),Z7586,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3534⟩,⟨⟨(R u76 Z479 76),(R (R (R Z5316 u90 90) u91 91) u102 102),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1633,Z6801,Z1633,Z1633⟩,Z2666,Z3824⟩,⟨⟨(R u16 Z774 16),(R (R Z5479 u91 91) u107 107),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨(R u36 Z1837 36),Z6950,(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R u121 Z2955 121),Z4636⟩,⟨⟨Z1067,(R Z5754 u107 107),Z1067,Z1067⟩,⟨(R u121 Z2128 121),Z7241,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3302 126),Z5032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z5043 u114 114),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1076,Z5761,Z1076,Z1076⟩,⟨(R u44 Z2151 44),Z7265,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3319⟩,⟨⟨(R Z268 u8 8),(R (R (R Z5169 u56 56) u84 84) u120 120),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u57 Z1239 57),Z6269,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2423,(R Z7595 u28 28),Z2423,Z2423⟩,Z3563⟩,⟨⟨(R Z515 u12 12),(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1655 u80 80),Z6810,(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2681,Z3837⟩,⟨⟨Z811,(R Z5492 u91 91),Z811,Z811⟩,⟨Z1908,Z6965,Z1908,Z1908⟩,(R u121 Z2963 121),(R (R Z4664 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5074 u84 84) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1107,(R Z5794 u107 107),Z1107,Z1107⟩,⟨(R u44 (R u36 Z2244 36) 44),(R Z7356 u28 28),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,Z3376⟩,⟨⟨(R u71 Z318 71),(R Z5200 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1361,Z6486,Z1361,Z1361⟩,⟨(R (R Z2502 u80 80) u108 108),(R Z7650 u28 28),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,Z3608⟩,⟨⟨Z620,(R Z5374 u90 90),Z620,Z620⟩,⟨(R u65 Z1703 65),(R Z6846 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2757,Z3879⟩,⟨⟨Z873,Z5562,Z873,Z873⟩,⟨(R u7 Z1981 7),Z7047,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3046 121),(R (R Z4915 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5096 u84 84) u91 91) u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1135 7),(R (R Z5835 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2319,Z7507,Z2319,Z2319⟩,Z3428⟩,⟨⟨(R u71 Z364 71),(R (R Z5262 u102 102) u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1487,Z6717,Z1487,Z1487⟩,⟨Z2581,Z7722,Z2581,Z2581⟩,Z3670⟩,⟨⟨(R u16 Z654 16),(R (R Z5406 u90 90) u114 114),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1776,Z6887,Z1776,Z1776⟩,(R (R (R Z2821 u102 102) u114 114) u120 120),(R (R (R Z4180 u56 56) u84 84) u120 120)⟩,⟨⟨(R Z966 u84 84),(R (R Z5650 u56 56) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2018 71),Z7123,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z4947 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5142 u84 84) u102 102) u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1172 71),Z5986,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u62 Z2360 62),Z7546,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3505⟩,⟨⟨(R u65 Z430 65),(R (R Z5289 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1577 u63 63),Z6766,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2647,Z7825,Z2647,Z2647⟩,Z3778⟩,⟨⟨(R u7 Z719 7),(R (R Z5462 u91 91) u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z6918,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,(R u57 Z2942 57),(R Z4524 u102 102)⟩,⟨⟨Z1023,(R (R (R Z5729 u56 56) u102 102) u120 120),Z1023,Z1023⟩,⟨Z2083,Z7202,Z2083,Z2083⟩,(R u127 Z3255 127),(R Z5008 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5058 u84 84) u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1082,Z5766,Z1082,Z1082⟩,⟨Z2171,Z7307,Z2171,Z2171⟩,Z3325⟩,⟨⟨Z285,(R Z5176 u84 84),Z285,Z285⟩,⟨(R u121 Z1279 121),(R Z6362 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u127 Z2435 127),Z7607,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3569⟩,⟨⟨(R u76 Z574 76),(R Z5336 u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u1 Z1663 1),Z6816,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R Z2714 u84 84) u114 114) u120 120),Z3859⟩,⟨⟨(R u1 Z830 1),(R Z5504 u91 91),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1919 u102 102),(R Z6995 u28 28),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4700 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5080 u84 84) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1115,(R Z5800 u107 107),Z1115,Z1115⟩,⟨(R u44 (R u36 Z2250 36) 44),Z7489,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,Z3385⟩,⟨⟨(R u71 Z322 71),(R Z5215 u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u76 Z1439 76),Z6526,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2506 u80 80) u108 108),Z7673,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,Z3613⟩,⟨⟨Z628,(R Z5380 u90 90),Z628,Z628⟩,⟨(R u36 Z1723 36),Z6858,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R Z2767 u125 125),(R Z4064 u91 91)⟩,⟨⟨Z882,(R (R (R Z5574 u56 56) u114 114) u120 120),Z882,Z882⟩,⟨(R u7 Z1990 7),Z7059,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3106,(R Z4921 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5100 u84 84) u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1143 7),Z5845,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2334,Z7515,Z2334,Z2334⟩,Z3446⟩,⟨⟨Z387,Z5269,Z387,Z387⟩,⟨(R Z1497 u125 125),Z6723,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2586,(R Z7754 u28 28),Z2586,Z2586⟩,Z3703⟩,⟨⟨Z696,(R Z5421 u91 91),Z696,Z696⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z6891 u28 28),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R (R Z2850 u56 56) u63 63),(R Z4288 u90 90)⟩,⟨⟨Z971,(R Z5713 u102 102),Z971,Z971⟩,⟨(R u71 Z2023 71),Z7146,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3203 126),(R (R Z4957 u91 91) u107 107)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R Z5149 u84 84),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1193,Z6006,Z1193,Z1193⟩,⟨(R u62 Z2367 62),Z7558,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3517⟩,⟨⟨Z446,(R Z5299 u114 114),Z446,Z446⟩,⟨(R u127 Z1589 127),Z6794,(R u127 Z1589 127),(R u127 Z1589 127)⟩,Z2656,Z3801⟩,⟨⟨(R u7 Z725 7),(R Z5471 u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1830 36),(R Z6922 u28 28),(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R u57 Z2946 57),(R (R (R Z4544 u56 56) u102 102) u120 120)⟩,⟨⟨Z1047,(R Z5736 u102 102),Z1047,Z1047⟩,⟨(R u57 Z2095 57),Z7209,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u127 (R Z3259 u125 125) 127),(R Z5015 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5063 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1092,(R Z5775 u114 114),Z1092,Z1092⟩,⟨(R Z2186 u108 108),Z7314,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3351⟩,⟨⟨(R Z295 u102 102),(R (R (R Z5184 u56 56) u84 84) u120 120),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6394,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2449 u107 107),Z7620,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3575⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R Z5363 u90 90) u102 102),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1680,Z6822,Z1680,Z1680⟩,(R (R (R (R Z2718 u84 84) u100 100) u114 114) u120 120),Z3866⟩,⟨⟨(R u65 Z847 65),(R (R Z5536 u102 102) u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1925,Z7010,Z1925,Z1925⟩,Z3018,(R (R Z4905 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1123,(R Z5812 u107 107),Z1123,Z1123⟩,⟨(R u44 (R u36 Z2259 36) 44),Z7494,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,Z3412⟩,⟨⟨(R u71 Z328 71),(R Z5220 u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1464,(R Z6563 u28 28),Z1464,Z1464⟩,⟨(R u57 Z2518 57),(R Z7695 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3620⟩,⟨⟨Z635,(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),Z635,Z635⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),Z6867,(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,Z2772,Z4096⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z5605 u56 56) u102 102) u120 120),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u7 Z1996 7),Z7063,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z3120 u108 108),(R Z4931 u114 114)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5111 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1149 7),(R (R (R Z5857 u56 56) u114 114) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2345 u125 125),Z7520,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3470⟩,⟨⟨(R u1 Z398 1),Z5275,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1536 126),Z6743,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2623,(R Z7768 u28 28),Z2623,Z2623⟩,Z3735⟩,⟨⟨(R Z702 u80 80),(R Z5436 u91 91),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1817 u107 107),Z6895,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u127 Z2866 127),(R (R Z4336 u91 91) u107 107)⟩,⟨⟨Z977,(R (R Z5718 u102 102) u107 107),Z977,Z977⟩,⟨(R u36 Z2035 36),Z7158,(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R u126 Z3207 126),(R Z4964 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1210,Z6030,Z1210,Z1210⟩,⟨(R u126 Z2384 126),(R Z7578 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3524⟩,⟨⟨(R u76 Z470 76),Z5308,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1606,Z6798,Z1606,Z1606⟩,Z2661,Z3818⟩,⟨⟨(R u71 Z748 71),(R (R Z5476 u91 91) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1834 36),Z6926,(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u121 Z2951 121),(R Z4592 u107 107)⟩,⟨⟨Z1054,(R (R (R Z5744 u56 56) u102 102) u120 120),Z1054,Z1054⟩,⟨(R u121 Z2117 121),Z7221,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u127 (R u126 Z3291 126) 127),(R (R Z5023 u107 107) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5069 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1102 u30 30),(R (R Z5783 u56 56) u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u44 Z2196 44),Z7332,(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3357⟩,⟨⟨(R u7 Z314 7),(R Z5194 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1352,Z6442,Z1352,Z1352⟩,⟨(R u16 Z2463 16),Z7625,(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3593⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u108 108),(R (R (R Z5367 u90 90) u102 102) u114 114),(R (R (R u76 Z598 76) u80 80) u108 108),(R (R (R u76 Z598 76) u80 80) u108 108)⟩,⟨(R u65 Z1695 65),Z6833,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2741,Z3875⟩,⟨⟨(R u65 Z854 65),(R Z5545 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1945,Z7022,Z1945,Z1945⟩,(R u57 Z3032 57),(R Z4911 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5091 u84 84) u91 91) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1127,(R (R Z5820 u56 56) u120 120),Z1127,Z1127⟩,⟨Z2310,Z7503,Z2310,Z2310⟩,Z3422⟩,⟨⟨(R u71 Z332 71),(R (R Z5244 u56 56) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1474,Z6622,Z1474,Z1474⟩,⟨(R u121 Z2548 121),Z7712,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3647⟩,⟨⟨Z649,(R (R (R Z5394 u56 56) u90 90) u120 120),Z649,Z649⟩,⟨(R (R (R Z1764 u100 100) u102 102) u114 114),Z6873,(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R (R Z1764 u100 100) u102 102) u114 114)⟩,(R u62 Z2789 62),(R Z4124 u84 84)⟩,⟨⟨Z938,(R (R Z5635 u56 56) u120 120),Z938,Z938⟩,⟨(R u71 Z2010 71),Z7101,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u62 (R u57 Z3131 57) 62),(R Z4942 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5138 u84 84) u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5915 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u62 Z2351 62),Z7537,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3498⟩,⟨⟨(R u65 Z421 65),(R Z5281 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1547 u90 90),Z6753,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2643,Z7798,Z2643,Z2643⟩,Z3756⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R (R Z5456 u91 91) u102 102),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨(R u36 Z1822 36),Z6900,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u57 Z2936 57),(R (R (R Z4360 u56 56) u91 91) u120 120)⟩,⟨⟨Z986,(R (R Z5723 u102 102) u107 107),Z986,Z986⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),Z7165,(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,(R u127 Z3245 127),(R (R Z4988 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6126,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2401,(R Z7589 u28 28),Z2401,Z2401⟩,Z3545⟩,⟨⟨(R u76 Z481 76),(R (R Z5317 u90 90) u91 91),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1637,Z6804,Z1637,Z1637⟩,Z2668,Z3825⟩,⟨⟨(R u16 (R (R Z779 u8 8) u12 12) 16),(R (R (R Z5485 u56 56) u91 91) u120 120),(R u16 (R (R Z779 u8 8) u12 12) 16),(R u16 (R (R Z779 u8 8) u12 12) 16)⟩,⟨(R u44 (R u36 Z1838 36) 44),Z6951,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,(R u121 Z2956 121),(R (R Z4640 u56 56) u120 120)⟩,⟨⟨Z1070,(R (R Z5755 u107 107) u114 114),Z1070,Z1070⟩,⟨(R Z2131 u107 107),Z7242,(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u126 Z3303 126),(R (R Z5033 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5044 u56 56) u114 114) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1077,(R Z5762 u114 114),Z1077,Z1077⟩,⟨Z2161,Z7267,Z2161,Z2161⟩,Z3321⟩,⟨⟨(R Z269 u8 8),(R (R Z5172 u84 84) u114 114),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u57 Z1242 57),Z6271,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2425 u63 63),Z7599,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3564⟩,⟨⟨(R Z518 u12 12),(R (R Z5329 u90 90) u102 102),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1656 u80 80),Z6811,(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u36 Z2682 36),Z3841⟩,⟨⟨(R u1 Z814 1),(R (R Z5494 u91 91) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1909,Z6976,Z1909,Z1909⟩,(R (R u121 Z2964 121) u125 125),(R (R (R Z4682 u56 56) u114 114) u120 120)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5077 u84 84) u90 90) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1109,(R (R Z5796 u107 107) u114 114),Z1109,Z1109⟩,⟨(R u44 Z2245 44),Z7364,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3378⟩,⟨⟨(R u71 Z319 71),(R Z5201 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1363 u28 28),Z6502,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2503 u80 80) u108 108),Z7654,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,Z3609⟩,⟨⟨Z621,(R (R Z5376 u90 90) u114 114),Z621,Z621⟩,⟨(R u65 Z1704 65),Z6850,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2758,Z3881⟩,⟨⟨Z875,(R Z5566 u114 114),Z875,Z875⟩,⟨(R u7 Z1984 7),Z7048,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u127 (R u121 Z3055 121) 127),(R Z4917 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5097 u84 84) u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1137 7),(R Z5839 u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2320,(R Z7512 u28 28),Z2320,Z2320⟩,Z3441⟩,⟨⟨(R u71 Z366 71),(R Z5264 u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1490,Z6718,Z1490,Z1490⟩,⟨Z2582,(R Z7735 u28 28),Z2582,Z2582⟩,Z3675⟩,⟨⟨Z657,(R (R (R Z5409 u56 56) u90 90) u120 120),Z657,Z657⟩,⟨Z1777,Z6888,Z1777,Z1777⟩,Z2825,(R (R Z4244 u56 56) u120 120)⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R Z5709 u102 102),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u71 Z2019 71),(R Z7131 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3200 126),(R (R (R Z4949 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5144 u84 84) u102 102),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1174 71),Z5998,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u62 Z2362 62),Z7547,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3506⟩,⟨⟨(R u65 Z431 65),(R Z5292 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1579 u63 63),Z6768,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2649,Z7826,Z2649,Z2649⟩,Z3780⟩,⟨⟨(R u7 Z720 7),(R Z5466 u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6919,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,(R u57 Z2943 57),(R Z4528 u102 102)⟩,⟨⟨Z1032,(R (R Z5732 u102 102) u114 114),Z1032,Z1032⟩,⟨(R u57 Z2086 57),Z7203,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u127 Z3256 127),(R (R (R Z5009 u56 56) u102 102) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5059 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1083,Z5770,Z1083,Z1083⟩,⟨Z2180,Z7308,Z2180,Z2180⟩,Z3326⟩,⟨⟨Z287,(R (R Z5179 u84 84) u114 114),Z287,Z287⟩,⟨(R u121 Z1280 121),(R Z6363 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u127 Z2437 127),Z7612,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3570⟩,⟨⟨(R u76 Z575 76),(R (R (R Z5337 u56 56) u90 90) u120 120),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u1 Z1666 1),Z6818,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R (R Z2715 u84 84) u100 100) u114 114) u120 120),Z3860⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5506 u56 56) u91 91) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1920 u102 102),(R Z6999 u28 28),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4712 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5081 u84 84) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1118,(R (R Z5803 u107 107) u114 114),Z1118,Z1118⟩,⟨(R u44 (R u36 Z2253 36) 44),Z7490,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,Z3386⟩,⟨⟨(R u71 Z324 71),(R (R Z5216 u91 91) u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z6545 u28 28),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2507,Z7675,Z2507,Z2507⟩,Z3615⟩,⟨⟨Z629,(R (R Z5383 u90 90) u107 107),Z629,Z629⟩,⟨(R u36 Z1724 36),Z6861,(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R Z2769 u125 125),(R Z4080 u102 102)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5581 u56 56) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),Z7060,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3115,(R Z4926 u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5102 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1145 7),(R (R Z5847 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2336,Z7516,Z2336,Z2336⟩,Z3447⟩,⟨⟨(R u1 Z389 1),(R Z5271 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1498 u125 125),Z6724,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2613,(R Z7756 u28 28),Z2613,Z2613⟩,Z3713⟩,⟨⟨(R Z699 u80 80),(R Z5424 u91 91),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R Z1814 u100 100),Z6892,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R Z2851 u63 63),(R (R (R Z4302 u56 56) u90 90) u120 120)⟩,⟨⟨Z973,(R (R (R Z5714 u56 56) u102 102) u120 120),Z973,Z973⟩,⟨Z2030,Z7147,Z2030,Z2030⟩,(R u126 Z3204 126),(R Z4958 u91 91)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z5150 u84 84),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R Z1205 u8 8) u56 56),Z6007,(R (R Z1205 u8 8) u56 56),(R (R Z1205 u8 8) u56 56)⟩,⟨(R u62 Z2368 62),Z7564,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3519⟩,⟨⟨Z459,(R (R (R Z5300 u56 56) u114 114) u120 120),Z459,Z459⟩,⟨(R u127 Z1594 127),Z6795,(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2658,Z3803⟩,⟨⟨(R u71 Z742 71),(R (R Z5473 u91 91) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1831 36),Z6923,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u57 Z2947 57),(R Z4556 u107 107)⟩,⟨⟨Z1049,(R (R Z5739 u102 102) u114 114),Z1049,Z1049⟩,⟨(R u57 Z2100 57),Z7210,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u127 (R Z3260 u125 125) 127),Z5017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5065 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1098 u30 30),(R (R (R Z5776 u56 56) u114 114) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2187,Z7318,Z2187,Z2187⟩,Z3352⟩,⟨⟨(R Z296 u102 102),(R (R (R Z5187 u56 56) u84 84) u120 120),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6406,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2454,Z7621,Z2454,Z2454⟩,Z3579⟩,⟨⟨(R (R (R u76 Z594 76) u80 80) u108 108),(R (R (R Z5364 u90 90) u102 102) u107 107),(R (R (R u76 Z594 76) u80 80) u108 108),(R (R (R u76 Z594 76) u80 80) u108 108)⟩,⟨(R u65 Z1689 65),Z6823,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2719,Z3868⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5539 u56 56) u102 102) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1928,Z7011,Z1928,Z1928⟩,(R u57 Z3020 57),(R (R Z4906 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5086 u84 84) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1124,(R (R (R Z5814 u56 56) u107 107) u120 120),Z1124,Z1124⟩,⟨(R u44 (R Z2265 u12 12) 44),Z7495,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,Z3413⟩,⟨⟨(R u71 Z329 71),(R Z5229 u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1469 u30 30),Z6577,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 Z2521 57),Z7699,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3627⟩,⟨⟨Z644,(R (R Z5388 u90 90) u107 107),Z644,Z644⟩,⟨(R (R Z1760 u100 100) u102 102),Z6869,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R u62 Z2777 62),(R Z4100 u114 114)⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z5614 u56 56) u120 120),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u7 Z1997 7),Z7087,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z3123 u108 108),Z4933⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1158 71),(R (R (R Z5860 u56 56) u114 114) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2346 u125 125),(R Z7525 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3471⟩,⟨⟨(R u1 Z405 1),(R Z5277 u107 107),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u126 Z1541 126),Z6750,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2632,Z7770,Z2632,Z2632⟩,Z3738⟩,⟨⟨Z703,(R (R (R Z5440 u56 56) u91 91) u120 120),Z703,Z703⟩,⟨(R u36 Z1819 36),Z6896,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u127 Z2868 127),(R Z4340 u91 91)⟩,⟨⟨Z980,(R (R (R Z5719 u102 102) u107 107) u114 114),Z980,Z980⟩,⟨(R u36 Z2041 36),Z7160,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u126 Z3208 126),(R Z4968 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5155 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1222,Z6046,Z1222,Z1222⟩,⟨(R u126 Z2386 126),Z7581,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3525⟩,⟨⟨Z473,(R (R Z5310 u56 56) u120 120),Z473,Z473⟩,⟨(R u16 Z1614 16),Z6799,(R u16 Z1614 16),(R u16 Z1614 16)⟩,Z2663,Z3820⟩,⟨⟨(R u71 Z749 71),(R (R Z5477 u91 91) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u44 (R u36 Z1835 36) 44),Z6927,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,(R u121 Z2952 121),(R (R Z4600 u107 107) u114 114)⟩,⟨⟨Z1056,(R (R (R Z5747 u56 56) u102 102) u120 120),Z1056,Z1056⟩,⟨(R u121 Z2119 121),Z7225,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u127 (R u126 Z3293 126) 127),(R (R (R Z5026 u56 56) u107 107) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1103,(R (R Z5786 u56 56) u120 120),Z1103,Z1103⟩,⟨(R u44 Z2198 44),(R Z7333 u28 28),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3372⟩,⟨⟨(R u7 Z315 7),(R (R Z5197 u90 90) u102 102),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1355,Z6469,Z1355,Z1355⟩,⟨(R u44 (R u16 Z2472 16) 44),Z7626,(R u44 (R u16 Z2472 16) 44),(R u44 (R u16 Z2472 16) 44)⟩,Z3595⟩,⟨⟨Z599,(R (R Z5368 u90 90) u102 102),Z599,Z599⟩,⟨(R u65 Z1698 65),Z6834,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2743,Z3876⟩,⟨⟨(R u65 Z856 65),(R (R Z5553 u107 107) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1949,Z7024,Z1949,Z1949⟩,(R u57 Z3033 57),(R (R Z4912 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5092 u84 84) u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1128,(R Z5824 u114 114),Z1128,Z1128⟩,⟨Z2313,Z7504,Z2313,Z2313⟩,Z3424⟩,⟨⟨(R u71 Z333 71),(R Z5258 u102 102),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1475,Z6646,Z1475,Z1475⟩,⟨(R u121 Z2550 121),Z7713,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3649⟩,⟨⟨Z651,(R (R Z5397 u90 90) u114 114),Z651,Z651⟩,⟨(R u36 Z1766 36),Z6876,(R u36 Z1766 36),(R u36 Z1766 36)⟩,(R u62 Z2790 62),(R (R Z4148 u84 84) u102 102)⟩,⟨⟨Z940,(R (R (R Z5640 u56 56) u114 114) u120 120),Z940,Z940⟩,⟨(R u71 Z2012 71),Z7102,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u62 Z3181 62),(R (R Z4943 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5139 u84 84) u102 102) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1167 71),Z5947,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u62 Z2354 62),Z7539,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3500⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1553,Z6758,Z1553,Z1553⟩,⟨Z2644,Z7801,Z2644,Z2644⟩,Z3757⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R (R Z5457 u91 91) u102 102),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z6901,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,(R u57 Z2938 57),(R (R Z4412 u56 56) u120 120)⟩,⟨⟨Z989,(R Z5725 u102 102),Z989,Z989⟩,⟨(R (R Z2080 u102 102) u120 120),Z7166,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,(R u127 Z3246 127),(R (R Z5003 u102 102) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5165 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6178,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2402,(R Z7590 u28 28),Z2402,Z2402⟩,Z3546⟩,⟨⟨Z484,(R (R (R Z5318 u90 90) u91 91) u107 107),Z484,Z484⟩,⟨Z1639,Z6806,Z1639,Z1639⟩,Z2670,Z3830⟩,⟨⟨(R u16 (R (R Z780 u8 8) u12 12) 16),(R Z5486 u91 91),(R u16 (R (R Z780 u8 8) u12 12) 16),(R u16 (R (R Z780 u8 8) u12 12) 16)⟩,⟨Z1871,Z6953,Z1871,Z1871⟩,(R u121 Z2957 121),(R Z4652 u114 114)⟩,⟨⟨Z1072,(R Z5757 u107 107),Z1072,Z1072⟩,⟨Z2136,(R Z7251 u28 28),Z2136,Z2136⟩,(R u126 Z3306 126),(R Z5036 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23270 ok23270)
