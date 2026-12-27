import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s30010 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375481) (lf 57349) (lf 57349)) (node (lf 12013887651) (lf 123151745450008) (lf 12013887651) (lf 12013887651)) (node (lf 128106595131529) (lf 981886980059775034) (lf 128106595131529) (lf 128106595131529)) (node (lf 974899) (lf 999900281473581064) (lf 974899) (lf 974899))) (node (node (lf 9740205143287027277830) (lf 85770967351324) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3288719399) (lf 1116978477548601372) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 123152013983828) (lf 1728595) (lf 1728595)) (node (lf 1153055660864929980) (lf 6272586620770541846548) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 401425) (lf 136348502523956) (lf 401425) (lf 401425)) (node (lf 1107989973884518550) (lf 13690896460) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 140202833862875) (lf 134702523645972) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244315) (lf 999900282681540634) (lf 3244315) (lf 3244315))) (node (node (lf 120407060603027) (lf 136348770959460) (lf 120407060603027) (lf 120407060603027)) (node (lf 6644342851) (lf 102260219002932) (lf 6644342851) (lf 6644342851)) (node (lf 1908841) (lf 134704671522884) (lf 1908841) (lf 1908841)) (node (lf 3227975) (lf 999903583229689918) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335429) (lf 3359103) (lf 1335429) (lf 1335429)) (node (lf 1324083581831888902) (lf 105563585773596) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 14698537163) (lf 1008911876358930496) (lf 14698537163) (lf 14698537163)) (node (lf 1859763) (lf 5682263784414951669772) (lf 1859763) (lf 1859763))) (node (node (lf 80999653353768227677749252) (lf 13422878792) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226791) (lf 11543412780) (lf 12819226791) (lf 12819226791)) (node (lf 12618104422856248672326) (lf 1008926170010091610) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1153061708313116862) (lf 882806691967041556) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 10403094675) (lf 900825483422728203) (lf 10403094675) (lf 10403094675)) (node (lf 855786745484361882) (lf 819286) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 141302345490649) (lf 101165137092630) (lf 141302345490649) (lf 141302345490649)) (node (lf 3162407) (lf 972885282657959972) (lf 3162407) (lf 3162407))) (node (node (lf 103914386186381) (lf 85768618082328) (lf 103914386186381) (lf 103914386186381)) (node (lf 55531042054213) (lf 1117002666804314164) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040960171) (lf 134705074339934) (lf 16040960171) (lf 16040960171)) (node (lf 3260753) (lf 14497022032) (lf 3260753) (lf 3260753)))) (node (node (node (lf 2483101701) (lf 9060122648) (lf 2483101701) (lf 2483101701)) (node (lf 11611234467) (lf 864776894657495068) (lf 11611234467) (lf 11611234467)) (node (lf 121509793849485) (lf 981894675970048072) (lf 121509793849485) (lf 121509793849485)) (node (lf 16712130791) (lf 6272586616372495335436) (lf 16712130791) (lf 16712130791))) (node (node (lf 7527046280383705464964) (lf 16644104312) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959857203) (lf 819252) (lf 3959857203) (lf 3959857203)) (node (lf 104576584825607806998102042) (lf 666607519493423112) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3482023) (lf 972888580119150612) (lf 3482023) (lf 3482023))) (node (node (lf 46732801122309) (lf 112156897542155) (lf 46732801122309) (lf 46732801122309)) (node (lf 106115691405487) (lf 139653412798566) (lf 106115691405487) (lf 106115691405487)) (node (lf 59930162274341) (lf 1103475378334548006) (lf 59930162274341) (lf 59930162274341)) (node (lf 3178801) (lf 118759605190694) (lf 3178801) (lf 3178801))) (node (node (lf 6375596055) (lf 16643981336) (lf 6375596055) (lf 6375596055)) (node (lf 56630687948871) (lf 139646433132596) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315693613) (lf 6493920521460625080328) (lf 7315693613) (lf 7315693613)) (node (lf 3539291) (lf 1044942872669454404) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13221666949) (lf 136348502523928) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292621) (lf 864776896133988380) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 1117004865827668044) (lf 6375989323) (lf 6375989323)) (node (lf 9187586568371679461560) (lf 101164465651724) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1695883) (lf 1144008871808172043) (lf 1695883) (lf 1695883)) (node (lf 12819308695) (lf 12885590080) (lf 12819308695) (lf 12819308695)) (node (lf 15101305037) (lf 666609718516678668) (lf 15101305037) (lf 15101305037)) (node (lf 3211535) (lf 891813891356016662) (lf 3211535) (lf 3211535))) (node (node (lf 86871553228934) (lf 6711590923) (lf 86871553228934) (lf 86871553228934)) (node (lf 1581121) (lf 918828887621337132) (lf 1581121) (lf 1581121)) (node (lf 131407277777123) (lf 1103489672657010736) (lf 131407277777123) (lf 131407277777123)) (node (lf 3522875) (lf 891813893100847152) (lf 3522875) (lf 3522875))) (node (node (lf 10625756967207314882576) (lf 105558753935384) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 40136939708425) (lf 7527136375461634375738) (lf 40136939708425) (lf 40136939708425)) (node (lf 1144045712428351662) (lf 8559964864919107715080) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3359079)))) (node (node (node (node (lf 548869) (lf 3473785) (lf 548869) (lf 548869)) (node (lf 55528894275619) (lf 139646433132568) (lf 55528894275619) (lf 55528894275619)) (node (lf 1044945627757707400) (lf 1116994970223149114) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 811091) (lf 7305793433487435923464) (lf 811091) (lf 811091))) (node (node (lf 109960827576454) (lf 1008892084880637959) (lf 109960827576454) (lf 109960827576454)) (node (lf 4228243499) (lf 1035913683047989276) (lf 4228243499) (lf 4228243499)) (node (lf 5839151123) (lf 1117019159478976596) (lf 5839151123) (lf 5839151123)) (node (lf 14093884496544902529086) (lf 693635711844433940) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11879456909) (lf 864793387331960843) (lf 11879456909) (lf 11879456909)) (node (lf 34638576050203) (lf 13691027532) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202699612367) (lf 1103490770289606676) (lf 140202699612367) (lf 140202699612367)) (node (lf 3375389) (lf 828755800930730020) (lf 3375389) (lf 3375389))) (node (node (lf 120409073868947) (lf 1144050653250650123) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161584323) (lf 1144016568389681204) (lf 14161584323) (lf 14161584323)) (node (lf 7047274569) (lf 134703462613062) (lf 7047274569) (lf 7047274569)) (node (lf 3162443) (lf 118760410644548) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1335431) (lf 3473791) (lf 1335431) (lf 1335431)) (node (lf 10847144907794593103878) (lf 10469687324) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388921925) (lf 1035933474257403968) (lf 44535388921925) (lf 44535388921925)) (node (lf 958565) (lf 6493920523659648335884) (lf 958565) (lf 958565))) (node (node (lf 86321394720901) (lf 1138772) (lf 86321394720901) (lf 86321394720901)) (node (lf 35737416622125) (lf 11543543852) (lf 35737416622125) (lf 35737416622125)) (node (lf 15034163400) (lf 9371981937213971415130) (lf 15034163400) (lf 15034163400)) (node (lf 17249067201) (lf 1044936278552674324) (lf 17249067201) (lf 17249067201))) (node (node (lf 12013723795) (lf 105562445086784) (lf 12013723795) (lf 12013723795)) (node (lf 12953559213) (lf 123159932829786) (lf 12953559213) (lf 12953559213)) (node (lf 140752589668568) (lf 765696607303057434) (lf 140752589668568) (lf 140752589668568)) (node (lf 3309863) (lf 8560181053094384680996) (lf 3309863) (lf 3309863))) (node (node (lf 990895282651873420) (lf 11543085080) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 112713432342723) (lf 981896874993221684) (lf 112713432342723) (lf 112713432342723)) (node (lf 16040681643) (lf 130856380227694) (lf 16040681643) (lf 16040681643)) (node (lf 3424597) (lf 122060287705182) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630618117) (lf 102263909990424) (lf 4630618117) (lf 4630618117)) (node (lf 6862972516324592599178) (lf 981870486713958428) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1062970472097464516) (lf 1144024264971305032) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2023655) (lf 693631313797922828) (lf 2023655) (lf 2023655))) (node (node (lf 647185) (lf 94561490010123) (lf 647185) (lf 647185)) (node (lf 1466531) (lf 105565599039546) (lf 1466531) (lf 1466531)) (node (lf 122610245066955) (lf 1103472077786349576) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211529) (lf 999917874464931860) (lf 3211529) (lf 3211529))) (node (node (lf 85771907383428) (lf 9060401236) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953575583) (lf 94563637559340) (lf 12953575583) (lf 12953575583)) (node (lf 107598678076771388835266596) (lf 101166210834470) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309873) (lf 7305793449980110340134) (lf 3309873) (lf 3309873))) (node (node (lf 14966579355) (lf 94564711235608) (lf 14966579355) (lf 14966579355)) (node (lf 98531217821735768159698950) (lf 139646433148980) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 7305577260705321746440) (lf 1957999) (lf 1957999)) (node (lf 3318163) (lf 1044943972181082182) (lf 3318163) (lf 3318163)))) (node (node (node (lf 73735) (lf 10469212171) (lf 73735) (lf 73735)) (node (lf 103915728511117) (lf 7527172387765978988572) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449862223) (lf 981896875664425036) (lf 7449862223) (lf 7449862223)) (node (lf 1007725) (lf 882782498147827724) (lf 1007725) (lf 1007725))) (node (node (lf 1433759) (lf 105557411659787) (lf 1433759) (lf 1433759)) (node (lf 12819259559) (lf 12885721152) (lf 12819259559) (lf 12819259559)) (node (lf 53332690034775) (lf 1103478675124649996) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326223) (lf 1071957876451164182) (lf 3326223) (lf 3326223))) (node (node (lf 1677893641) (lf 139646433148939) (lf 1677893641) (lf 1677893641)) (node (lf 106115691421873) (lf 94564711563308) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407277777063) (lf 134704671359024) (lf 131407277777063) (lf 131407277777063)) (node (lf 3309887) (lf 1044936280431722544) (lf 3309887) (lf 3309887))) (node (node (lf 2885984291) (lf 1035933474257109016) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874309) (lf 9150449853951027707962) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944113) (lf 828752500516749320) (lf 7449944113) (lf 7449944113)) (lf 3285391)))) (node (node (node (node (lf 548875) (lf 3219847) (lf 548875) (lf 548875)) (node (lf 10773348923200854310916) (lf 123152013983768) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99739700883462732043010058) (lf 900825484228100160) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023669) (lf 891787498379329544) (lf 2023669) (lf 2023669))) (node (node (lf 352267) (lf 1105972) (lf 352267) (lf 352267)) (node (lf 7449600047) (lf 9150593952646429409308) (lf 7449600047) (lf 7449600047)) (node (lf 46734814781461) (lf 1117012562409111638) (lf 46734814781461) (lf 46734814781461)) (node (lf 141304358887615) (lf 828752501322055700) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1543675923) (lf 102260219002891) (lf 1543675923) (lf 1543675923)) (node (lf 105015911276715) (lf 14630469716) (lf 105015911276715) (lf 105015911276715)) (node (lf 1144037465621479582) (lf 118757188919316) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3522845) (lf 8560081973902582349860) (lf 3522845) (lf 3522845))) (node (node (lf 8043618172539877081226) (lf 85765396856856) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15235342531) (lf 981890277923356724) (lf 15235342531) (lf 15235342531)) (node (lf 136904835915977) (lf 1103512763877933126) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391821) (lf 118760544862278) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1597579) (lf 9060401163) (lf 1597579) (lf 1597579)) (node (lf 1035923583015338118) (lf 136349911810076) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388872717) (lf 918844281857867848) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023543) (lf 7305577262904345001996) (lf 2023543) (lf 2023543))) (node (node (lf 112710479126669) (lf 15033171979) (lf 112710479126669) (lf 112710479126669)) (node (lf 106114751783085) (lf 12482723892) (lf 106114751783085) (lf 106114751783085)) (node (lf 136354476007624) (lf 1144037459110953056) (lf 136354476007624) (lf 136354476007624)) (node (lf 1157564758855778496) (lf 7305793440084505690132) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 7748434236364146507923) (lf 105559827677195) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738356244527) (lf 139652607492186) (lf 35738356244527) (lf 35738356244527)) (node (lf 6778806339) (lf 1103486373316771876) (lf 6778806339) (lf 6778806339)) (node (lf 3244331) (lf 8560289139485441769508) (lf 3244331) (lf 3244331))) (node (node (lf 253979) (lf 13422362648) (lf 253979) (lf 253979)) (node (lf 918844288368394372) (lf 1117004865827602484) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 130857723052202) (lf 5682227753418909384712) (lf 130857723052202) (lf 130857723052202)) (node (lf 3359063) (lf 1071978769453793374) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9463472261) (lf 112155286503435) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 1116978477548339228) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854107422429315212) (lf 9150566955237920948296) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 206716307161204) (lf 8560027917512914272268) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 81605370723245044590002182) (lf 918828887084204043) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1387172460461703204) (lf 12482953274) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 999920078253867210) (lf 101164197568520) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326217) (lf 828752501456273430) (lf 3326217) (lf 3326217))) (node (node (lf 10470203524) (lf 6711574539) (lf 10470203524) (lf 10470203524)) (node (lf 12819325103) (lf 837764094328520748) (lf 12819325103) (lf 12819325103)) (node (lf 61029942616103) (lf 134701315129382) (lf 61029942616103) (lf 61029942616103)) (node (lf 3473717) (lf 1044953871946678310) (lf 3473717) (lf 3473717))) (node (node (lf 4362313753) (lf 6711312408) (lf 4362313753) (lf 4362313753)) (node (lf 927851487757353094) (lf 1144034160575987764) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 13503584176538181550126) (lf 8191020976244990836744) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3490145) (lf 8781650087062056714310) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1122439) (lf 85770967089180) (lf 1122439) (lf 1122439)) (node (lf 6936768500368374268044) (lf 900805694092541980) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14966972615) (lf 1144026463994675276) (lf 14966972615) (lf 14966972615)) (node (lf 2105565) (lf 1044912086343876620) (lf 2105565) (lf 2105565))) (node (node (lf 1187857) (lf 9060384820) (lf 1187857) (lf 1187857)) (node (lf 16577454247) (lf 112163608428616) (lf 16577454247) (lf 16577454247)) (node (lf 69825498701855) (lf 1103509461450686476) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162391) (lf 891795194960723990) (lf 3162391) (lf 3162391))) (node (node (lf 85231410240267290920763402) (lf 1117012563684425818) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 141300197695665) (lf 981879283478380588) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407143526567) (lf 14497022069) (lf 131407143526567) (lf 131407143526567)) (node (lf 3522881) (lf 8560172052492199690288) (lf 3522881) (lf 3522881))) (node (node (lf 6644097059) (lf 981894675969933336) (lf 6644097059) (lf 6644097059)) (node (lf 119310502125765) (lf 8043699252721969889338) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047094321) (lf 828759097586614280) (lf 7047094321) (lf 7047094321)) (lf 3441009)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441021) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11074289796) (lf 139646433263640) (lf 11074289796) (lf 11074289796)) (node (lf 120410416455883) (lf 105559827841088) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023651) (lf 1044909887320621064) (lf 2023651) (lf 2023651))) (node (node (lf 1400971) (lf 12483387450) (lf 1400971) (lf 1400971)) (node (lf 16040468655) (lf 11543150636) (lf 16040468655) (lf 16040468655)) (node (lf 1531287650685190164) (lf 136347495727190) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 140203773386943) (lf 828755799856988180) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1812127763) (lf 981886979388424203) (lf 1812127763) (lf 1812127763)) (node (lf 855787295844221098) (lf 16643981396) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1843297) (lf 1103512760522489876) (lf 1843297) (lf 1843297)) (node (lf 3326241) (lf 118759605174308) (lf 3326241) (lf 3326241))) (node (node (lf 15944730714125) (lf 918820090991050776) (lf 15944730714125) (lf 15944730714125)) (node (lf 55530505150531) (lf 109956800512052) (lf 55530505150531) (lf 55530505150531)) (node (lf 136355080093896) (lf 16443441232) (lf 136355080093896) (lf 136355080093896)) (node (lf 3539277) (lf 111063023091786) (lf 3539277) (lf 3539277)))) (node (node (node (lf 7158066364012550996100) (lf 1105944) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994520702000933650442) (lf 774704903452196892) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12249124496039062568972) (lf 1008916274136907848) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523800679) (lf 8191020978444014092300) (lf 8523800679) (lf 8523800679))) (node (node (lf 112711552835717) (lf 15436144742) (lf 112711552835717) (lf 112711552835717)) (node (lf 864788446912544912) (lf 688180) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12765696389844703002698) (lf 1144050653250650212) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3293443) (lf 891794095449096212) (lf 3293443) (lf 3293443))) (node (node (lf 29139004497941) (lf 109957874253835) (lf 29139004497941) (lf 29139004497941)) (node (lf 11732417495893935505438) (lf 15435874404) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15504007363) (lf 134704671260708) (lf 15504007363) (lf 15504007363)) (node (lf 3440941) (lf 882806693175001126) (lf 3440941) (lf 3440941))) (node (node (lf 2080595991) (lf 14630469656) (lf 2080595991) (lf 2080595991)) (node (lf 1630279) (lf 123151745450036) (lf 1630279) (lf 1630279)) (node (lf 893029) (lf 828739306377019400) (lf 893029) (lf 893029)) (node (lf 3391835) (lf 972886384317087812) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10000375941) (lf 9060401176) (lf 10000375941) (lf 10000375941)) (node (lf 11068532857727317475340) (lf 8043618171436002656284) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5436465223) (lf 9150620998433449492552) (lf 5436465223) (lf 5436465223)) (node (lf 136904835801273) (lf 828759097855049740) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1433745) (lf 1008900880973791243) (lf 1433745) (lf 1433745)) (node (lf 12819308723) (lf 136351925076026) (lf 12819308723) (lf 12819308723)) (node (lf 999919527894007962) (lf 134699301863432) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260685) (lf 828759098526138390) (lf 3260685) (lf 3260685))) (node (node (lf 84023517438318590189256710) (lf 139646433132555) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 140200551866527) (lf 8043645201829859950636) (lf 140200551866527) (lf 140200551866527)) (node (lf 61029808136231) (lf 909820591472197674) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391803) (lf 118759605223466) (lf 3391803) (lf 3391803))) (node (node (lf 6510092313) (lf 900822184887795736) (lf 6510092313) (lf 6510092313)) (node (lf 1035941177349128326) (lf 139646433263668) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 17114718415) (lf 7231799291609604079624) (lf 17114718415) (lf 17114718415)) (node (lf 3391845) (lf 8781695136252470034526) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1122313) (lf 837755301926486044) (lf 1122313) (lf 1122313)) (node (lf 8707709974640019669132) (lf 918820092602056732) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436448841) (lf 126450683002964) (lf 5436448841) (lf 5436448841)) (node (lf 2007229) (lf 7305586274501646270484) (lf 2007229) (lf 2007229))) (node (node (lf 5435957261) (lf 9328836660) (lf 5435957261) (lf 5435957261)) (node (lf 1107989974287270054) (lf 13422592072) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 69825364418639) (lf 693635714730115092) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293463) (lf 999917874599149590) (lf 3293463) (lf 3293463))) (node (node (lf 87421711769747) (lf 1117015860944044043) (lf 87421711769747) (lf 87421711769747)) (node (lf 1153027620231119024) (lf 9150620983040286703660) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 9076870068535266394310) (lf 118760007491646) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227973) (lf 118759067615280) (lf 3227973) (lf 3227973))) (node (node (lf 15235063971) (lf 1144024264971190296) (lf 15235063971) (lf 15235063971)) (node (lf 119310502125705) (lf 102261292957754) (lf 119310502125705) (lf 119310502125705)) (node (lf 1657384043480219696) (lf 891813890416492552) (lf 1657384043480219696) (lf 1657384043480219696)) (lf 3391859))))) (node (node (node (node (node (lf 90117) (lf 3408249) (lf 90117) (lf 90117)) (node (lf 15235113123) (lf 6711574552) (lf 15235113123) (lf 15235113123)) (node (lf 128107668906121) (lf 8486484160886587736122) (lf 128107668906121) (lf 128107668906121)) (node (lf 1007715) (lf 1044936277747367944) (lf 1007715) (lf 1007715))) (node (node (lf 79174032212100) (lf 85767544340491) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228259887) (lf 1144000075715477532) (lf 4228259887) (lf 4228259887)) (node (lf 5839167571) (lf 1117015860944044116) (lf 5839167571) (lf 5839167571)) (node (lf 2089087) (lf 828747003763834900) (lf 2089087) (lf 2089087))) (node (node (lf 663569) (lf 136347495333899) (lf 663569) (lf 663569)) (node (lf 16711688377) (lf 13690912844) (lf 16711688377) (lf 16711688377)) (node (lf 123710025195679) (lf 101165002874900) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277083) (lf 8560172040397571784730) (lf 3277083) (lf 3277083))) (node (node (lf 120409073885339) (lf 139646433263627) (lf 120409073885339) (lf 120409073885339)) (node (lf 5033746499) (lf 981886979388424244) (lf 5033746499) (lf 5033746499)) (node (lf 7047274597) (lf 118760410144836) (lf 7047274597) (lf 7047274597)) (node (lf 3260743) (lf 891820490707484740) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (node (lf 10847144907794593103878) (lf 109961632350236) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14698504387) (lf 8486511185782886891584) (lf 14698504387) (lf 14698504387)) (node (lf 1728691) (lf 6051198665889813790732) (lf 1728691) (lf 1728691))) (node (node (lf 81000833945388945089052676) (lf 13422362635) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452263) (lf 11543429164) (lf 16040452263) (lf 16040452263)) (node (lf 12618104422856248672278) (lf 8486511200076538052698) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1148553160883421374) (lf 891813891221798932) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 12013707411) (lf 918839882200645639) (lf 12013707411) (lf 12013707411)) (node (lf 12953559227) (lf 15435874390) (lf 12953559227) (lf 12953559227)) (node (lf 1153045214564942040) (lf 134700241387542) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3211559) (lf 8560172045895129923620) (lf 3211559) (lf 3211559))) (node (node (lf 846763051944411276) (lf 1035913683047514136) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 55531042086981) (lf 1144024264971190324) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906463915) (lf 134705745428584) (lf 15906463915) (lf 15906463915)) (node (lf 3342673) (lf 122058139484240) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630585349) (lf 9328558104) (lf 4630585349) (lf 4630585349)) (node (lf 12550774955) (lf 900805692213329948) (lf 12550774955) (lf 12550774955)) (node (lf 130305886871693) (lf 109957874368584) (lf 130305886871693) (lf 130305886871693)) (node (lf 2040055) (lf 828747003226963980) (lf 2040055) (lf 2040055))) (node (node (lf 7527046286980976582794) (lf 16643981323) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3557187619) (lf 15435874356) (lf 3557187619) (lf 3557187619)) (node (lf 122610379350171) (lf 1103463281693196296) (lf 122610379350171) (lf 122610379350171)) (node (lf 3514795) (lf 8560199058696801173524) (lf 3514795) (lf 3514795))) (node (node (lf 83417800140907063963435012) (lf 112159514984524) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106115691405471) (lf 139654620758136) (lf 106115691405471) (lf 106115691405471)) (node (lf 107598678076773038304280644) (lf 1103478676869480486) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211569) (lf 999900283486847014) (lf 3211569) (lf 3211569))) (node (node (lf 6375858207) (lf 17046683672) (lf 6375858207) (lf 6375858207)) (node (lf 98530627489893313900199942) (lf 6711590964) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941709) (lf 828743704423596040) (lf 1941709) (lf 1941709)) (node (lf 3162463) (lf 1044953873959944260) (lf 3162463) (lf 3162463)))) (node (node (node (lf 13221798021) (lf 136347495104523) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577771) (lf 864776897073512476) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449731147) (lf 1144026463994544204) (lf 7449731147) (lf 7449731147)) (node (lf 1040507) (lf 118759604977676) (lf 1040507) (lf 1040507))) (node (node (lf 1302663) (lf 102258474123275) (lf 1302663) (lf 1302663)) (node (lf 16577454265) (lf 12885606464) (lf 16577454265) (lf 16577454265)) (node (lf 15101304989) (lf 1103463281961631756) (lf 15101304989) (lf 15101304989)) (node (lf 3244303) (lf 101165136740374) (lf 3244303) (lf 3244303))) (node (node (lf 1677910037) (lf 136348502523990) (lf 1677910037) (lf 1677910037)) (node (lf 4362592305) (lf 918828888695078956) (lf 4362592305) (lf 4362592305)) (node (lf 128108608643271) (lf 1103490772168654896) (lf 128108608643271) (lf 128108608643271)) (node (lf 3211583) (lf 101166881570864) (lf 3211583) (lf 3211583))) (node (node (lf 10625756967207314849808) (lf 105558888153112) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 57729796874311) (lf 8043645209526441345082) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449976913) (lf 828747002958528520) (lf 7449976913) (lf 7449976913)) (lf 3424615)))) (node (node (node (node (lf 548871) (lf 3506553) (lf 548871) (lf 548871)) (node (lf 55528894341157) (lf 123151745466392) (lf 55528894341157) (lf 55528894341157)) (node (lf 1044953874296258696) (lf 1144016568390025274) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 811059) (lf 882780299124572168) (lf 811059) (lf 811059))) (node (node (lf 1138699) (lf 1008892084880637963) (lf 1138699) (lf 1138699)) (node (lf 7449468971) (lf 981870487385358364) (lf 7449468971) (lf 7449468971)) (node (lf 14698569923) (lf 1144050653250650196) (lf 14698569923) (lf 14698569923)) (node (lf 14093884496544902398014) (lf 972862191839690772) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11879456905) (lf 864793392365174842) (lf 11879456905) (lf 11879456905)) (node (lf 11585104751532957909034) (lf 126457528238156) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 140202699612319) (lf 1103492969312894996) (lf 140202699612319) (lf 140202699612319)) (node (lf 3391773) (lf 8560054952304818077732) (lf 3391773) (lf 3391773))) (node (node (lf 6862900449933387776138) (lf 1144050654123114616) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15235326147) (lf 900825483422728244) (lf 15235326147) (lf 15235326147)) (node (lf 8121032805) (lf 134704671539270) (lf 8121032805) (lf 8121032805)) (node (lf 3195211) (lf 999906881764573252) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597575) (lf 3506559) (lf 1597575) (lf 1597575)) (node (lf 11745419427) (lf 119857237147676) (lf 11745419427) (lf 11745419427)) (node (lf 44535388921869) (lf 1144019866924908608) (lf 44535388921869) (lf 44535388921869)) (node (lf 958549) (lf 828743704692031500) (lf 958549) (lf 958549))) (node (node (lf 95117487743109) (lf 1106006) (lf 95117487743109) (lf 95117487743109)) (node (lf 4362477615) (lf 126455380754476) (lf 4362477615) (lf 4362477615)) (node (lf 16644833497) (lf 9372063002007264231514) (lf 16644833497) (lf 16644833497)) (node (lf 17249018081) (lf 1071957876316946452) (lf 17249018081) (lf 17249018081))) (node (node (lf 14161207443) (lf 105558888153099) (lf 14161207443) (lf 14161207443)) (node (lf 12953559197) (lf 14630551642) (lf 12953559197) (lf 12953559197)) (node (lf 140752589652184) (lf 909811795379175450) (lf 140752589652184) (lf 140752589652184)) (node (lf 3326247) (lf 8560199067492894195748) (lf 3326247) (lf 3326247))) (node (node (lf 8117414155484147122316) (lf 426008) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 112713432342661) (lf 1008918473160097844) (lf 112713432342661) (lf 112713432342661)) (node (lf 15235375275) (lf 1103509466953613406) (lf 15235375275) (lf 15235375275)) (node (lf 3473749) (lf 127557845844072) (lf 3473749) (lf 3473749)))) (node (node (node (lf 2483200005) (lf 105557411430411) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 1008892084880834588) (lf 1417261) (lf 1417261)) (node (lf 990904631520952460) (lf 8265123239698251857992) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2039929) (lf 972862191302819852) (lf 2039929) (lf 2039929))) (node (node (lf 385055) (lf 837764092583575563) (lf 385055) (lf 385055)) (node (lf 1466515) (lf 109963645616186) (lf 1466515) (lf 1466515)) (node (lf 122610245066907) (lf 1103473177297993736) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227913) (lf 1044953870738718740) (lf 3227913) (lf 3227913))) (node (node (lf 10470203538) (lf 5772050443) (lf 10470203538) (lf 10470203538)) (node (lf 17114341567) (lf 94564711301164) (lf 17114341567) (lf 17114341567)) (node (lf 107598678076773038304034852) (lf 1103489671985922086) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3375413) (lf 8560172046994641551398) (lf 3375413) (lf 3375413))) (node (node (lf 12819095703) (lf 102258474123288) (lf 12819095703) (lf 12819095703)) (node (lf 113812943986883) (lf 119853479051316) (lf 113812943986883) (lf 113812943986883)) (node (lf 8523735143) (lf 7453151213295266594824) (lf 8523735143) (lf 8523735143)) (node (lf 3342687) (lf 1071965570347958342) (lf 3342687) (lf 3342687)))) (node (node (node (lf 188423) (lf 10470121500) (lf 188423) (lf 188423)) (node (lf 130304007577741) (lf 900805693018800156) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893198023) (lf 1008918473428697164) (lf 13893198023) (lf 13893198023)) (node (lf 208915397509228) (lf 8560172032700990390284) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 1695903) (lf 105562444922932) (lf 1695903) (lf 1695903)) (node (lf 12819259543) (lf 126456722931776) (lf 12819259543) (lf 12819259543)) (node (lf 69825498701915) (lf 1103490769752735756) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178773) (lf 7305793441184017317910) (lf 3178773) (lf 3178773))) (node (node (lf 1269787) (lf 1008926169741606923) (lf 1269787) (lf 1269787)) (node (lf 106115691389105) (lf 1116987273641623596) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805324288199) (lf 1103509463866605616) (lf 135805324288199) (lf 135805324288199)) (node (lf 3350935) (lf 1071957878195994672) (lf 3350935) (lf 3350935))) (node (node (lf 6644080675) (lf 1144019866924613656) (lf 6644080675) (lf 6644080675)) (node (lf 44535120437257) (lf 900822185693216826) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449747505) (lf 7231862342004387381256) (lf 7449747505) (lf 7449747505)) (lf 3309935)))) (node (node (node (node (lf 286739) (lf 3375485) (lf 286739) (lf 286739)) (node (lf 94569074278532) (lf 1035951066443415576) (lf 94569074278532) (lf 94569074278532)) (node (lf 12175202411205714526218) (lf 9371864829330008408128) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2007267) (lf 972886380290555912) (lf 2007267) (lf 2007267))) (node (node (lf 614411) (lf 425995) (lf 614411) (lf 614411)) (node (lf 11879702699) (lf 9371954881531346681884) (lf 11879702699) (lf 11879702699)) (node (lf 1531287650685304900) (lf 123152013983830) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 140204310388959) (lf 8560027921910960783380) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1812111379) (lf 102263910203450) (lf 1812111379) (lf 1812111379)) (node (lf 105015911276699) (lf 15033172052) (lf 105015911276699) (lf 105015911276699)) (node (lf 9371954918371161129118) (lf 1103503964429336596) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3178785) (lf 882806693040783396) (lf 3178785) (lf 3178785))) (node (node (lf 1286173) (lf 837755296490422296) (lf 1286173) (lf 1286173)) (node (lf 14161633475) (lf 105559827677236) (lf 14161633475) (lf 14161633475)) (node (lf 136355080093896) (lf 134703731048522) (lf 136355080093896) (lf 136355080093896)) (node (lf 3440973) (lf 999907981276201030) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1335443) (lf 85770966892568) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 774704901304713244) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 8486421118188385828936) (lf 59928820162573) (lf 59928820162573)) (node (lf 8523817079) (lf 7453151215494289850380) (lf 8523817079) (lf 8523817079))) (node (node (lf 112711552868493) (lf 819207) (lf 112711552868493) (lf 112711552868493)) (node (lf 106114751766673) (lf 12885426228) (lf 106114751766673) (lf 106114751766673)) (node (lf 1794139) (lf 9371981940512506298464) (lf 1794139) (lf 1794139)) (node (lf 3162371) (lf 7453367392674450538516) (lf 3162371) (lf 3162371))) (node (node (lf 1220629) (lf 1144019866924613643) (lf 1220629) (lf 1220629)) (node (lf 69823350956091) (lf 15033204832) (lf 69823350956091) (lf 69823350956091)) (node (lf 6913024035) (lf 1103489671851704356) (lf 6913024035) (lf 6913024035)) (node (lf 3309867) (lf 828755801064947750) (lf 3309867) (lf 3309867))) (node (node (lf 253975) (lf 13690830872) (lf 253975) (lf 253975)) (node (lf 109964384813188) (lf 1144026463994478644) (lf 109964384813188) (lf 109964384813188)) (node (lf 129757540335786) (lf 6051162634893771505672) (lf 129757540335786) (lf 129757540335786)) (node (lf 3424599) (lf 1071984267011932264) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10000343173) (lf 9060384792) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 1144000075715215388) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062970472097415308) (lf 9150593976835685220424) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 206716307144808) (lf 828753600296828940) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 1187979) (lf 918828891312324652) (lf 1187979) (lf 1187979)) (node (lf 1387172460461703188) (lf 119859250413626) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 999920078253867162) (lf 1103489669972656136) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3178765) (lf 7231862349700968775702) (lf 3178765) (lf 3178765))) (node (node (lf 1237015) (lf 136348502523988) (lf 1237015) (lf 1237015)) (node (lf 12819325087) (lf 8043618180232095678508) (lf 12819325087) (lf 12819325087)) (node (lf 57731273252903) (lf 1103509463195516966) (lf 57731273252903) (lf 57731273252903)) (node (lf 3506485) (lf 8560289140584953397286) (lf 3506485) (lf 3506485))) (node (node (lf 6509797401) (lf 126450682724376) (lf 6509797401) (lf 6509797401)) (node (lf 8486430125394151096454) (lf 123152013983796) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 17114718439) (lf 8559955857719852957704) (lf 17114718439) (lf 17114718439)) (node (lf 3514795) (lf 127557845188688) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1237127) (lf 85765396856843) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488486564) (lf 8486403079600620503068) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040714439) (lf 9150621000632472748108) (lf 16040714439) (lf 16040714439)) (node (lf 2105533) (lf 1044953870201847820) (lf 2105533) (lf 2105533))) (node (node (lf 1140957193) (lf 5637570571) (lf 1140957193) (lf 1140957193)) (node (lf 16577454231) (lf 13422461000) (lf 16577454231) (lf 16577454231)) (node (lf 52232909938767) (lf 1103512759985618956) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211543) (lf 972886381230080022) (lf 3211543) (lf 3211543))) (node (node (lf 85232590831888008332066826) (lf 123152013983751) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 869299194305118384) (lf 1008900881242652716) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 135805726941383) (lf 14497022075) (lf 135805726941383) (lf 135805726941383)) (node (lf 3547567) (lf 891809488611885104) (lf 3547567) (lf 3547567))) (node (node (lf 11208532131) (lf 1008916274136809496) (lf 11208532131) (lf 11208532131)) (node (lf 128106595147973) (lf 918836585276473402) (lf 128106595147973) (lf 128106595147973)) (node (lf 1657385143260479568) (lf 972874285662470152) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 3457393)))) (node (node (node (node (lf 1106053) (lf 3473789) (lf 1106053) (lf 1106053)) (node (lf 94569074278532) (lf 94568469331996) (lf 94569074278532) (lf 94569074278532)) (node (lf 13893214411) (lf 981890277923536960) (lf 13893214411) (lf 13893214411)) (node (lf 2023635) (lf 999917873659625480) (lf 2023635) (lf 2023635))) (node (node (lf 1663115) (lf 12886007872) (lf 1663115) (lf 1663115)) (node (lf 11745452199) (lf 102266124582956) (lf 11745452199) (lf 11745452199)) (node (lf 47834326425623) (lf 139646433263702) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153061708850118878) (lf 828759098391920660) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 3422740499) (lf 102261292744715) (lf 3422740499) (lf 3422740499)) (node (lf 855787295844221082) (lf 17046683732) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6510338129) (lf 1103472078725873686) (lf 6510338129) (lf 6510338129)) (node (lf 3195173) (lf 1044936279626416164) (lf 3195173) (lf 3195173))) (node (node (lf 1946329101) (lf 85767544340504) (lf 1946329101) (lf 1946329101)) (node (lf 55531042021443) (lf 981894675969933364) (lf 55531042021443) (lf 55531042021443)) (node (lf 16644907208) (lf 14496522320) (lf 16644907208) (lf 16644907208)) (node (lf 3178833) (lf 118760813297738) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1089541) (lf 196619) (lf 1089541) (lf 1089541)) (node (lf 102816082665643) (lf 774704904525938716) (lf 102816082665643) (lf 102816082665643)) (node (lf 12249124497688531337228) (lf 109957874352200) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8523800663) (lf 8559955859918876213260) (lf 8523800663) (lf 8523800663))) (node (node (lf 112711552966797) (lf 15435874315) (lf 112711552966797) (lf 112711552966797)) (node (lf 105564995960976) (lf 704564) (lf 105564995960976) (lf 105564995960976)) (node (lf 12765696389844703002650) (lf 9372063008604333998182) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3318163) (lf 972886381095862292) (lf 3318163) (lf 3318163))) (node (node (lf 46731190542357) (lf 1117002667811340360) (lf 46731190542357) (lf 46731190542357)) (node (lf 11732696719620923834398) (lf 16643981412) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1859779) (lf 1103503965503078436) (lf 1859779) (lf 1859779)) (node (lf 3457325) (lf 891813892429758502) (lf 3457325) (lf 3457325))) (node (node (lf 4228112411) (lf 15033171992) (lf 4228112411) (lf 4228112411)) (node (lf 56630151028807) (lf 6711574580) (lf 56630151028807) (lf 56630151028807)) (node (lf 893005) (lf 5534689829625983565832) (lf 893005) (lf 893005)) (node (lf 3440987) (lf 8560181070686570725444) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11074117765) (lf 119852807421963) (lf 11074117765) (lf 11074117765)) (node (lf 11068532859376786243596) (lf 837755299309240348) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6376005711) (lf 112155958083660) (lf 6376005711) (lf 6376005711)) (node (lf 9445854497302812360920) (lf 8560081960708442816524) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1695889) (lf 1008900883859898412) (lf 1695889) (lf 1695889)) (node (lf 12416606375) (lf 139650460008506) (lf 12416606375) (lf 12416606375)) (node (lf 15101305051) (lf 134704671031304) (lf 15101305051) (lf 15101305051)) (node (lf 3293453) (lf 972874286601994262) (lf 3293453) (lf 3293453))) (node (node (lf 10256777031044749778950) (lf 119852807929867) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 17114325167) (lf 9150449846254446313516) (lf 17114325167) (lf 17114325167)) (node (lf 65427854647335) (lf 1103509463463952426) (lf 65427854647335) (lf 65427854647335)) (node (lf 3440955) (lf 909820588586516522) (lf 3440955) (lf 3440955))) (node (node (lf 6510092305) (lf 102260219002904) (lf 6510092305) (lf 6510092305)) (node (lf 1646665) (lf 1117019159478976564) (lf 1646665) (lf 1646665)) (node (lf 17114718383) (lf 7305586267904576503816) (lf 17114718383) (lf 17114718383)) (lf 3424613))) (node (node (node (lf 9739988966106397196292) (lf 864776894657298443) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8707709976289488437388) (lf 9371864809538799108124) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510223437) (lf 136347495612500) (lf 6510223437) (lf 6510223437)) (node (lf 1941725) (lf 675621313334919188) (lf 1941725) (lf 1941725))) (node (node (lf 139273) (lf 119852807651339) (lf 139273) (lf 139273)) (node (lf 1107989974287270038) (lf 126457259802696) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 105784551419033653416149022) (lf 1103472078591655956) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326231) (lf 1044953870872936470) (lf 3326231) (lf 3326231))) (node (node (lf 102815008792731) (lf 1117015862219309152) (lf 102815008792731) (lf 102815008792731)) (node (lf 1153027620096901296) (lf 9372062976718496792620) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 9076870068535266394278) (lf 1103509464806129726) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342661) (lf 1044931877553176624) (lf 3342661) (lf 3342661))) (node (node (lf 11476983971) (lf 112155823800344) (lf 11476983971) (lf 11476983971)) (node (lf 128106595147913) (lf 1116994970223018042) (lf 128106595147913) (lf 128106595147913)) (node (lf 1007735) (lf 909828288926007304) (lf 1007735) (lf 1007735)) (lf 3424627))))) (node (node (node (node (node (lf 155653) (lf 3424633) (lf 155653) (lf 155653)) (node (lf 8338730055520019054755) (lf 126450682986520) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1044953874296258756) (lf 9150566947541339553850) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1007699) (lf 1071957875511640072) (lf 1007699) (lf 1007699))) (node (node (lf 900799099506311300) (lf 85771235786780) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449485359) (lf 1008892084881113116) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 136347495727188) (lf 6107603027) (lf 6107603027)) (node (lf 69826438225983) (lf 7231817312605183361044) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5436219409) (lf 139647037456436) (lf 5436219409) (lf 5436219409)) (node (lf 16644571321) (lf 119860458373196) (lf 16644571321) (lf 16644571321)) (node (lf 140202833862863) (lf 1103486372243030036) (lf 140202833862863) (lf 140202833862863)) (node (lf 3293467) (lf 1044953871141371930) (lf 3293467) (lf 3293467))) (node (node (lf 102815008776339) (lf 1117019160754192486) (lf 102815008776339) (lf 102815008776339)) (node (lf 13356277955) (lf 102261292744756) (lf 13356277955) (lf 13356277955)) (node (lf 66527500755045) (lf 1103509465208782916) (lf 66527500755045) (lf 66527500755045)) (node (lf 3293511) (lf 909834889216999492) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1138823) (lf 3408255) (lf 1138823) (lf 1138823)) (node (lf 1324114368157466630) (lf 112160655638556) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8043708269824413548682) (lf 9150593972437638709312) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1108019663920054450) (lf 6124985642184786214924) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 81000834017446539126980612) (lf 1106004) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040583343) (lf 119858310889516) (lf 16040583343) (lf 16040583343)) (node (lf 136904298930377) (lf 9150593986731289870426) (lf 136904298930377) (lf 136904298930377)) (node (lf 17249067257) (lf 101165002522644) (lf 17249067257) (lf 17249067257))) (node (node (lf 14161191059) (lf 105562176651328) (lf 14161191059) (lf 14161191059)) (node (lf 12685107373) (lf 16643981398) (lf 12685107373) (lf 12685107373)) (node (lf 123709958095064) (lf 134704671146006) (lf 123709958095064) (lf 123709958095064)) (node (lf 3227943) (lf 891802891542118436) (lf 3227943) (lf 3227943))) (node (node (lf 990878240020267148) (lf 1116978477548142616) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 97926090784102505085681668) (lf 112155823800372) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040878283) (lf 127557845344360) (lf 16040878283) (lf 16040878283)) (node (lf 3375445) (lf 127555697705040) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1409392645) (lf 102263641554968) (lf 1409392645) (lf 1409392645)) (node (lf 12550791339) (lf 918820090991247388) (lf 12550791339) (lf 12550791339)) (node (lf 121509793800333) (lf 1035937872303800392) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114783975) (lf 7231817308207136849932) (lf 17114783975) (lf 17114783975))) (node (node (lf 7527046286980775231620) (lf 16644137080) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3557187603) (lf 16643981364) (lf 3557187603) (lf 3557187603)) (node (lf 121510733439131) (lf 666607519896076296) (lf 121510733439131) (lf 121510733439131)) (node (lf 3383707) (lf 118757188567060) (lf 3383707) (lf 3383707))) (node (node (lf 83418980732527781374738436) (lf 1117004865827602443) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 140200686117051) (lf 837764092583641132) (lf 140200686117051) (lf 140200686117051)) (node (lf 107598678076773038304280612) (lf 101166210785318) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244337) (lf 1044936279760633894) (lf 3244337) (lf 3244337))) (node (node (lf 10671579287) (lf 94561490010136) (lf 10671579287) (lf 10671579287)) (node (lf 98531217785703672605851654) (lf 126450683002932) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941677) (lf 7010429355525432049672) (lf 1941677) (lf 1941677)) (node (lf 3244383) (lf 118760544010310) (lf 3244383) (lf 3244383)))) (node (node (node (lf 7231862348606289805445) (lf 139647037456408) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 95119232770189) (lf 8486367050803601473564) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 112156897624140) (lf 6375989319) (lf 6375989319)) (node (lf 1007707) (lf 1044936278015803404) (lf 1007707) (lf 1007707))) (node (node (lf 1433735) (lf 102263909990452) (lf 1433735) (lf 1433735)) (node (lf 12416508055) (lf 119859653066816) (lf 12416508055) (lf 12416508055)) (node (lf 14832738461) (lf 666609718919331852) (lf 14832738461) (lf 14832738461)) (node (lf 3260687) (lf 999900282413105174) (lf 3260687) (lf 3260687))) (node (node (lf 13745439023113) (lf 136347495612427) (lf 13745439023113) (lf 13745439023113)) (node (lf 175926223028272) (lf 9371864818334892130348) (lf 175926223028272) (lf 175926223028272)) (node (lf 128108608643239) (lf 1103492971191943216) (lf 128108608643239) (lf 128108608643239)) (node (lf 3244351) (lf 118759605272624) (lf 3244351) (lf 3244351))) (node (node (lf 1335331) (lf 981890277923356696) (lf 1335331) (lf 1335331)) (node (lf 44535120453641) (lf 864793389747929146) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449976881) (lf 6272631650169745866760) (lf 7449976881) (lf 7449976881)) (lf 3457383)))) (node (node (node (node (lf 155659) (lf 3539321) (lf 155659) (lf 155659)) (node (lf 55528894275589) (lf 6711590936) (lf 55528894275589) (lf 55528894275589)) (node (lf 1044953874296242312) (lf 9372062984415078187066) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 679987) (lf 972885280778911752) (lf 679987) (lf 679987))) (node (node (lf 106507) (lf 1116978477548142603) (lf 106507) (lf 106507)) (node (lf 4228243495) (lf 1008892085149630492) (lf 4228243495) (lf 4228243495)) (node (lf 14698569875) (lf 119853479051350) (lf 14698569875) (lf 14698569875)) (node (lf 14093884496544365527102) (lf 6272631656766815633428) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 96766755176584) (lf 918836583665713159) (lf 96766755176584) (lf 96766755176584)) (node (lf 11585104751532957909018) (lf 136353133035596) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1144037465621479630) (lf 134700107169812) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3440925) (lf 828759099465662500) (lf 3440925) (lf 3440925))) (node (node (lf 8043492070650799079562) (lf 10469212184) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13624729795) (lf 918839882200645684) (lf 13624729795) (lf 13624729795)) (node (lf 7047258185) (lf 118760544362566) (lf 7047258185) (lf 7047258185)) (node (lf 3244363) (lf 1044942878038360132) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1204363) (lf 3539327) (lf 1204363) (lf 1204363)) (node (lf 15503515811) (lf 123155772080156) (lf 15503515811) (lf 15503515811)) (node (lf 59928551710789) (lf 9372062987713613070400) (lf 59928551710789) (lf 59928551710789)) (node (lf 958517) (lf 7010429357724455305228) (lf 958517) (lf 958517))) (node (node (lf 112709673787525) (lf 1138774) (lf 112709673787525) (lf 112709673787525)) (node (lf 4362477613) (lf 136350985551916) (lf 4362477613) (lf 4362477613)) (node (lf 16644776136) (lf 1035951066443448416) (lf 16644776136) (lf 16644776136)) (node (lf 17249018049) (lf 972881983049285652) (lf 17249018049) (lf 17249018049))) (node (node (lf 12013756563) (lf 105562445103168) (lf 12013756563) (lf 12013756563)) (node (lf 12684992669) (lf 126458467762266) (lf 12684992669) (lf 12684992669)) (node (lf 1859683) (lf 1103473179177041956) (lf 1859683) (lf 1859683)) (node (lf 3162411) (lf 118758262308900) (lf 3162411) (lf 3162411))) (node (node (lf 990895282651824268) (lf 12482723864) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 112163609419970) (lf 112156897542196) (lf 112163609419970) (lf 112163609419970)) (node (lf 130857723248842) (lf 1103512766159634536) (lf 130857723248842) (lf 130857723248842)) (node (lf 3490133) (lf 130856380727406) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630683653) (lf 105562444922904) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131685) (lf 85768618278940) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062962225558880396) (lf 981894676641169480) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1693419988264583272) (lf 828752500785184780) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 647199) (lf 864785690750451723) (lf 647199) (lf 647199)) (node (lf 12550824099) (lf 112162668904506) (lf 12550824099) (lf 12550824099)) (node (lf 122610245001371) (lf 1103478674856214536) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260681) (lf 6125012669280108625942) (lf 3260681) (lf 3260681))) (node (node (lf 10000416900) (lf 119852807913483) (lf 10000416900) (lf 10000416900)) (node (lf 140200686117039) (lf 1116987273641361452) (lf 140200686117039) (lf 140200686117039)) (node (lf 1892455) (lf 1103490771497566246) (lf 1892455) (lf 1892455)) (node (lf 3391797) (lf 891803991053746214) (lf 3391797) (lf 3391797))) (node (node (lf 14966579351) (lf 109955995041816) (lf 14966579351) (lf 14966579351)) (node (lf 127007083520195) (lf 1035947767908483124) (lf 127007083520195) (lf 127007083520195)) (node (lf 7449927727) (lf 666607517010395144) (lf 7449927727) (lf 7449927727)) (node (lf 3408225) (lf 999917877820375110) (lf 3408225) (lf 3408225)))) (node (node (node (lf 319495) (lf 774704900767711243) (lf 319495) (lf 319495)) (node (lf 103915460010125) (lf 900805693153017884) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972619) (lf 9150593979034708475980) (lf 14966972619) (lf 14966972619)) (node (lf 2105589) (lf 891789697402585100) (lf 2105589) (lf 2105589))) (node (node (lf 1695919) (lf 109960223064116) (lf 1695919) (lf 1695919)) (node (lf 12013854871) (lf 136352327729216) (lf 12013854871) (lf 12013854871)) (node (lf 53332690001999) (lf 909804098797781004) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195157) (lf 882787995705966614) (lf 3195157) (lf 3195157))) (node (node (lf 50031738724379) (lf 119853479051275) (lf 50031738724379) (lf 50031738724379)) (node (lf 141300197744817) (lf 1144008871808499756) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108608413863) (lf 1103512762401538096) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408193) (lf 7305793455477668479024) (lf 3408193) (lf 3408193))) (node (node (lf 2886000675) (lf 918844280247222296) (lf 2886000675) (lf 2886000675)) (node (lf 57729259970569) (lf 900822185827434554) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315726417) (lf 828753600028393480) (lf 7315726417) (lf 7315726417)) (lf 3375473)))) (node (node (node (node (lf 548883) (lf 3391869) (lf 548883) (lf 548883)) (node (lf 11544076450) (lf 1144037459110920216) (lf 11544076450) (lf 11544076450)) (node (lf 12175256455500821782538) (lf 105558888316992) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 2007251) (lf 8560181037701221892104) (lf 2007251) (lf 2007251))) (node (node (lf 1155211) (lf 1138740) (lf 1155211) (lf 1155211)) (node (lf 11879702695) (lf 1035913683048103964) (lf 11879702695) (lf 11879702695)) (node (lf 1531287650685304852) (lf 1035951066443415638) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 140204310388927) (lf 828753600833699860) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 3422724115) (lf 102260353220619) (lf 3422724115) (lf 3422724115)) (node (lf 105015911211163) (lf 819284) (lf 105015911211163) (lf 105015911211163)) (node (lf 1144037465621381278) (lf 1103509461987557396) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3244321) (lf 891813892295540772) (lf 3244321) (lf 3244321))) (node (node (lf 1946378261) (lf 864776894657298456) (lf 1946378261) (lf 1946378261)) (node (lf 15235375299) (lf 1144019866924613684) (lf 15235375299) (lf 15235375299)) (node (lf 16644907238) (lf 1103509465611436106) (lf 16644907238) (lf 16644907238)) (node (lf 3457357) (lf 1044943977549987910) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597587) (lf 85763786211339) (lf 1597587) (lf 1597587)) (node (lf 90067113590792198824411146) (lf 7379472334386467536924) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12249124497688531386436) (lf 9150503904843137646664) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8121147495) (lf 666609716033650700) (lf 8121147495) (lf 8121147495))) (node (node (lf 95118293049477) (lf 819211) (lf 95118293049477) (lf 95118293049477)) (node (lf 105564995961004) (lf 13422362676) (lf 105564995961004) (lf 105564995961004)) (node (lf 52232909905995) (lf 9372063005305799114848) (lf 52232909905995) (lf 52232909905995)) (node (lf 3187075) (lf 882786896194338836) (lf 3187075) (lf 3187075))) (node (node (lf 29139004465171) (lf 109960223162440) (lf 29139004465171) (lf 29139004465171)) (node (lf 69823350956079) (lf 126458870415456) (lf 69823350956079) (lf 69823350956079)) (node (lf 13060754226330580041762) (lf 1103490771363348516) (lf 13060754226330580041762) (lf 13060754226330580041762)) (node (lf 3375405) (lf 828759099599880230) (lf 3375405) (lf 3375405))) (node (node (lf 516127) (lf 688152) (lf 516127) (lf 516127)) (node (lf 112163408068740) (lf 5772050484) (lf 112163408068740) (lf 112163408068740)) (node (lf 130857051963562) (lf 6272523563778688778248) (lf 130857051963562) (lf 130857051963562)) (node (lf 3490135) (lf 1044953873557291070) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11074084997) (lf 5637341195) (lf 11074084997) (lf 11074084997)) (node (lf 11068532859376786292772) (lf 7527109337371195686940) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1695823) (lf 1035937872303915080) (lf 1695823) (lf 1695823)) (node (lf 141303956300009) (lf 828755799320117260) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1187975) (lf 94563637493771) (lf 1187975) (lf 1187975)) (node (lf 11363716796102272647188) (lf 123157785346106) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 999920078253801626) (lf 1103490769484300296) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195149) (lf 8560027923010472411158) (lf 3195149) (lf 3195149))) (node (node (lf 47830836387863) (lf 136347495596043) (lf 47830836387863) (lf 47830836387863)) (node (lf 17114325179) (lf 837764095402262572) (lf 17114325179) (lf 17114325179)) (node (lf 61029808365639) (lf 1103512761730449446) (lf 61029808365639) (lf 61029808365639)) (node (lf 3522869) (lf 828759099868315690) (lf 3522869) (lf 3522869))) (node (node (lf 6510092317) (lf 136347495333912) (lf 6510092317) (lf 6510092317)) (node (lf 1035937878814244998) (lf 126450683117620) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040911055) (lf 8781316786604770230280) (lf 16040911055) (lf 16040911055)) (node (lf 3309923) (lf 1044957173837004894) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1368199) (lf 85771235524636) (lf 1368199) (lf 1368199)) (node (lf 8707655931444491223180) (lf 9150485866255372320796) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040845519) (lf 9372062994310682837068) (lf 16040845519) (lf 16040845519)) (node (lf 2007277) (lf 6272568606372032331796) (lf 2007277) (lf 2007277))) (node (node (lf 139277) (lf 9328820276) (lf 139277) (lf 139277)) (node (lf 16577257623) (lf 13422477384) (lf 16577257623) (lf 16577257623)) (node (lf 69825364451415) (lf 1103464382010146836) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227927) (lf 8560181045397803286550) (lf 3227927) (lf 3227927))) (node (node (lf 85232590957989897477251082) (lf 123152013983755) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1153027620231151800) (lf 9150593961442522431532) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 135805726941351) (lf 134705745166440) (lf 135805726941351) (lf 135805726941351)) (node (lf 3178821) (lf 972886382974910512) (lf 3178821) (lf 3178821))) (node (node (lf 11476967587) (lf 109957874253848) (lf 11476967587) (lf 11476967587)) (node (lf 110514274869385) (lf 9371864826031473524794) (lf 110514274869385) (lf 110514274869385)) (node (lf 1657385143260479536) (lf 855785093397463048) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 3482023)))) (node (node (node (node (lf 1138821) (lf 3506557) (lf 1138821) (lf 1138821)) (node (lf 11544076420) (lf 10469408796) (lf 11544076420) (lf 11544076420)) (node (lf 13758980291) (lf 105559827857472) (lf 13758980291) (lf 13758980291)) (node (lf 2023603) (lf 1044953869933412360) (lf 2023603) (lf 2023603))) (node (node (lf 1155085) (lf 12885426187) (lf 1155085) (lf 1155085)) (node (lf 12819226795) (lf 105564659515436) (lf 12819226795) (lf 12819226795)) (node (lf 52232641372183) (lf 1144040757645852758) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153061708850118846) (lf 972874286467776532) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 5570224147) (lf 1116994970222805003) (lf 5570224147) (lf 5570224147)) (node (lf 855787295844155546) (lf 14630469718) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 193520556818512) (lf 1103478675795738646) (lf 193520556818512) (lf 193520556818512)) (node (lf 3227941) (lf 7305793448880598712356) (lf 3227941) (lf 3227941))) (node (node (lf 1279038238836817932) (lf 85767678558232) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 46734412161093) (lf 1008916274136809524) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040960227) (lf 134705744511056) (lf 16040960227) (lf 16040960227)) (node (lf 3211601) (lf 999910180299456586) (lf 3211601) (lf 3211601)))) (node (node (node (lf 872488965) (lf 1138712) (lf 872488965) (lf 872488965)) (node (lf 11745468587) (lf 9150359765465805717532) (lf 11745468587) (lf 11745468587)) (node (lf 121509793849541) (lf 1117002666804412488) (lf 121509793849541) (lf 121509793849541)) (node (lf 7986798679) (lf 8781316788803793485836) (lf 7986798679) (lf 7986798679))) (node (node (lf 6346382602072256233604) (lf 15436177510) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105564995944592) (lf 14630469684) (lf 105564995944592) (lf 105564995944592)) (node (lf 12765696389844702937114) (lf 134701986570288) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3350935) (lf 8560181044298291658772) (lf 3350935) (lf 3350935))) (node (node (lf 46732801155093) (lf 112155823800331) (lf 46732801155093) (lf 46732801155093)) (node (lf 11732696719070832476190) (lf 17046683748) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1859747) (lf 1103509463061299236) (lf 1859747) (lf 1859747)) (node (lf 3506477) (lf 909828290939273254) (lf 3506477) (lf 3506477))) (node (node (lf 6375596059) (lf 819224) (lf 6375596059) (lf 6375596059)) (node (lf 56630687899719) (lf 126450682986548) (lf 56630687899719) (lf 56630687899719)) (node (lf 892973) (lf 5682263782215928414216) (lf 892973) (lf 892973)) (node (lf 3473755) (lf 118760409792580) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221601413) (lf 9060515864) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292645) (lf 9150422815860589019164) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449747535) (lf 112156897607756) (lf 7449747535) (lf 7449747535)) (node (lf 9445854497302812360888) (lf 882806691430170636) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1302667) (lf 94564711235595) (lf 1302667) (lf 1302667)) (node (lf 12416606359) (lf 109964048269376) (lf 12416606359) (lf 12416606359)) (node (lf 14832853197) (lf 1103509461182251016) (lf 14832853197) (lf 14832853197)) (node (lf 3326221) (lf 855785094336987158) (lf 3326221) (lf 3326221))) (node (node (lf 10256777031044682629126) (lf 123151745466379) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 17114325151) (lf 7527172396562072010796) (lf 17114325151) (lf 17114325151)) (node (lf 108203214782563847118798918) (lf 134702523875376) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473723) (lf 1044953872215113770) (lf 3473723) (lf 3473723))) (node (node (lf 10625612833327407104016) (lf 102261292744728) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 44535120453701) (lf 1144040757645852724) (lf 44535120453701) (lf 44535120453701)) (node (lf 140203773452495) (lf 675614716265152520) (lf 140203773452495) (lf 140203773452495)) (lf 3457381))) (node (node (node (lf 79791760533807327459983364) (lf 900805696709787676) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1433647) (lf 85768618541084) (lf 1433647) (lf 1433647)) (node (lf 6510223433) (lf 119853479051348) (lf 6510223433) (lf 6510223433)) (node (lf 1941693) (lf 972859992816402452) (lf 1941693) (lf 1941693))) (node (node (lf 3288473609) (lf 123154631229492) (lf 3288473609) (lf 3288473609)) (node (lf 1107986675349635222) (lf 136352864600136) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 105785658228184424664121374) (lf 1103473178103300116) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162395) (lf 828753601236353050) (lf 3162395) (lf 3162395))) (node (node (lf 120407194837147) (lf 136348502524004) (lf 120407194837147) (lf 120407194837147)) (node (lf 4765294659) (lf 900822184887795764) (lf 4765294659) (lf 4765294659)) (node (lf 9076843046387410583718) (lf 1103490773510832196) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3162439) (lf 1044953872617766960) (lf 3162439) (lf 3162439))) (node (node (lf 12013854883) (lf 1008918473160097816) (lf 12013854883) (lf 12013854883)) (node (lf 128107668906181) (lf 1116994970223034426) (lf 128107668906181) (lf 128107668906181)) (node (lf 974947) (lf 101164197216264) (lf 974947) (lf 974947)) (lf 3506547))))) (node (node (node (node (node (lf 286725) (lf 3449251) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 136347495596056) (lf 1351717) (lf 1351717)) (node (lf 972888033719779464) (lf 9371927876426256826426) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1007667) (lf 8560145008904202862600) (lf 1007667) (lf 1007667))) (node (node (lf 109960357789828) (lf 981870486713761803) (lf 109960357789828) (lf 109960357789828)) (node (lf 3154468903) (lf 85768618557468) (lf 3154468903) (lf 3154468903)) (node (lf 6107619411) (lf 139646433263700) (lf 6107619411) (lf 6107619411)) (node (lf 14093884496544902529118) (lf 7305604288900155785236) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 9731940489) (lf 864793392096739386) (lf 9731940489) (lf 9731940489)) (node (lf 1531963) (lf 123158993305676) (lf 1531963) (lf 1531963)) (node (lf 140202833862815) (lf 1103489670777962516) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326235) (lf 828753601907441700) (lf 3326235) (lf 3326235))) (node (node (lf 120409073901723) (lf 1144050653854679160) (lf 120409073901723) (lf 120409073901723)) (node (lf 13624713411) (lf 1116994970222805044) (lf 13624713411) (lf 13624713411)) (node (lf 8121032807) (lf 1103512763743715396) (lf 8121032807) (lf 8121032807)) (node (lf 3342663) (lf 107764488208452) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (node (lf 1324114368627269638) (lf 10469670940) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1679437) (lf 9371954901322555981888) (lf 1679437) (lf 1679437)) (node (lf 991349) (lf 6272559594774731063308) (lf 991349) (lf 991349))) (node (node (lf 81000834017453136398098442) (lf 688139) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1450033) (lf 123156845821996) (lf 1450033) (lf 1450033)) (node (lf 136354476007624) (lf 1144034160576069722) (lf 136354476007624) (lf 136354476007624)) (node (lf 17249067233) (lf 999900282278887444) (lf 17249067233) (lf 17249067233))) (node (node (lf 10403111059) (lf 105558753935371) (lf 10403111059) (lf 10403111059)) (node (lf 12685107357) (lf 17046683734) (lf 12685107357) (lf 12685107357)) (node (lf 140752589668572) (lf 1103509462121775126) (lf 140752589668572) (lf 140752589668572)) (node (lf 3260711) (lf 972886382169604132) (lf 3260711) (lf 3260711))) (node (node (lf 990895282651873428) (lf 1144000075715018776) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 97926681079912863791333380) (lf 112155958018100) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040878251) (lf 134706148081774) (lf 16040878251) (lf 16040878251)) (node (lf 3391829) (lf 130854232637520) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483134469) (lf 102258473893899) (lf 2483134469) (lf 2483134469)) (node (lf 12550758563) (lf 85767544537116) (lf 12550758563) (lf 12550758563)) (node (lf 130305886822541) (lf 1117002666804428872) (lf 130305886822541) (lf 130305886822541)) (node (lf 2089207) (lf 7305604284502109274124) (lf 2089207) (lf 2089207))) (node (node (lf 385041) (lf 17046757502) (lf 385041) (lf 385041)) (node (lf 1532083) (lf 17046683700) (lf 1532083) (lf 1532083)) (node (lf 121510733373595) (lf 1103464381204840456) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178761) (lf 1044916484390387732) (lf 3178761) (lf 3178761))) (node (node (lf 85771907383428) (lf 1117004867103031372) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953575599) (lf 864785690750517292) (lf 12953575599) (lf 12953575599)) (node (lf 107598678058756990325784612) (lf 134702523793446) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3260721) (lf 1071957877524906022) (lf 3260721) (lf 3260721))) (node (node (lf 12819095707) (lf 94563637493784) (lf 12819095707) (lf 12819095707)) (node (lf 98531217821735768226848774) (lf 136347495612468) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15906480301) (lf 7231790284410349322248) (lf 15906480301) (lf 15906480301)) (node (lf 3277151) (lf 999907975236288582) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1105927) (lf 10470088732) (lf 1105927) (lf 1105927)) (node (lf 97318390243469) (lf 9371810766343270563868) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731143) (lf 1117004865827684428) (lf 7449731143) (lf 7449731143)) (node (lf 1007675) (lf 7305793435686459179020) (lf 1007675) (lf 1007675))) (node (node (lf 1695879) (lf 105562176487476) (lf 1695879) (lf 1695879)) (node (lf 16577405095) (lf 123158187999296) (lf 16577405095) (lf 16577405095)) (node (lf 1826911) (lf 1103472078054785036) (lf 1826911) (lf 1826911)) (node (lf 3293455) (lf 1044936278686892054) (lf 3293455) (lf 3293455))) (node (node (lf 1677910025) (lf 139647037456470) (lf 1677910025) (lf 1677910025)) (node (lf 106115691421881) (lf 981879282807242796) (lf 106115691421881) (lf 106115691421881)) (node (lf 131407277777095) (lf 134701986218032) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277119) (lf 999900284157935664) (lf 3277119) (lf 3277119))) (node (node (lf 2617548835) (lf 105559827677208) (lf 2617548835) (lf 2617548835)) (node (lf 57729259986953) (lf 8486367067296275890234) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944145) (lf 6493992579054663139336) (lf 7449944145) (lf 7449944145)) (lf 3244399)))) (node (node (node (node (lf 286731) (lf 3187075) (lf 286731) (lf 286731)) (node (lf 10773132750418740527108) (lf 119853479051288) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1663051) (lf 7527172407557188288576) (lf 1663051) (lf 1663051)) (node (lf 111830139851395718072385586) (lf 8560172030501967134728) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 221195) (lf 11543830572) (lf 221195) (lf 221195)) (node (lf 7449468967) (lf 8486511165991677591580) (lf 7449468967) (lf 7449468967)) (node (lf 119860928987282) (lf 1035947767908483158) (lf 119860928987282) (lf 119860928987282)) (node (lf 141304358887647) (lf 6493992585651732906004) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1204243) (lf 918836583665713163) (lf 1204243) (lf 1204243)) (node (lf 11585104749883086422042) (lf 704596) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1008928926708908190) (lf 134704671129620) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3490077) (lf 972874287541518372) (lf 3490077) (lf 3490077))) (node (node (lf 8043618172539944263818) (lf 774704900767711256) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 14161600707) (lf 105558753935412) (lf 14161600707) (lf 14161600707)) (node (lf 8121032777) (lf 1103509465343000646) (lf 8121032777) (lf 8121032777)) (node (lf 3342667) (lf 108863999836230) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1335435) (lf 1105931) (lf 1335435) (lf 1335435)) (node (lf 15503581351) (lf 10469802012) (lf 15503581351) (lf 15503581351)) (node (lf 42336231399437) (lf 918844280784126024) (lf 42336231399437) (lf 42336231399437)) (node (lf 2040053) (lf 7231790286609372577804) (lf 2040053) (lf 2040053))) (node (node (lf 95118293082253) (lf 15033491552) (lf 95118293082253) (lf 95118293082253)) (node (lf 11215908654132681342992) (lf 139649520484396) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 136354476007624) (lf 1117015860944076896) (lf 136354476007624) (lf 136354476007624)) (node (lf 17248821441) (lf 8560145015501272629268) (lf 17248821441) (lf 17248821441))) (node (node (lf 14161240211) (lf 981890277923356683) (lf 14161240211) (lf 14161240211)) (node (lf 1564735) (lf 136354072559706) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 1103478676735262756) (lf 6913040483) (lf 6913040483)) (node (lf 3195179) (lf 1044925280483409956) (lf 3195179) (lf 3195179))) (node (node (lf 1302559) (lf 12885426200) (lf 1302559) (lf 1302559)) (node (lf 918844288368394372) (lf 1035940071326974004) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 130857723248810) (lf 5460866824533992112136) (lf 130857723248810) (lf 130857723248810)) (node (lf 3539285) (lf 1044957171689521246) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4630814725) (lf 109960223064088) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131661) (lf 1035913683047710748) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062970472097464460) (lf 8486484168583169130568) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1693419988264583272) (lf 972867688861040652) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 647215) (lf 864785695783780396) (lf 647215) (lf 647215)) (node (lf 12550824083) (lf 12482936890) (lf 12550824083) (lf 12550824083)) (node (lf 120410684874907) (lf 134702523547656) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293449) (lf 828747003898052630) (lf 3293449) (lf 3293449))) (node (node (lf 85771907383428) (lf 123151745449995) (lf 85771907383428) (lf 85771907383428)) (node (lf 140200686117023) (lf 7527109346167288709164) (lf 140200686117023) (lf 140200686117023)) (node (lf 61029942616135) (lf 1103492970520854566) (lf 61029942616135) (lf 61029942616135)) (node (lf 3424565) (lf 999917875672891430) (lf 3424565) (lf 3424565))) (node (node (lf 14966841503) (lf 123151745187864) (lf 14966841503) (lf 14966841503)) (node (lf 127007486189767) (lf 1117012562409111604) (lf 127007486189767) (lf 127007486189767)) (node (lf 8523735087) (lf 972858892499451912) (lf 8523735087) (lf 8523735087)) (node (lf 3440993) (lf 1044953874094161990) (lf 3440993) (lf 3440993)))) (node (node (node (lf 581639) (lf 774704907143184412) (lf 581639) (lf 581639)) (node (lf 130303739076749) (lf 8043681221830785957916) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714443) (lf 1117004865827799116) (lf 16040714443) (lf 16040714443)) (node (lf 2105581) (lf 8560181039900245147660) (lf 2105581) (lf 2105581))) (node (node (lf 7600842271574581133446) (lf 112155286732811) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819161239) (lf 139650862661696) (lf 12819161239) (lf 12819161239)) (node (lf 69825498701911) (lf 134699570298892) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227925) (lf 8560172038198548529174) (lf 3227925) (lf 3227925))) (node (node (lf 50031738740763) (lf 1117012562409111563) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115557171377) (lf 1116987273641639980) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407143526599) (lf 16443179088) (lf 131407143526599) (lf 131407143526599)) (node (lf 3440961) (lf 882802289357127728) (lf 3440961) (lf 3440961))) (node (node (lf 3422871587) (lf 109956800512024) (lf 3422871587) (lf 3422871587)) (node (lf 57729796874249) (lf 918836584202731578) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315529777) (lf 6494019600652427411464) (lf 7315529777) (lf 7315529777)) (lf 3408241)))) (node (node (node (node (lf 548899) (lf 3416479) (lf 548899) (lf 548899)) (node (lf 94569074278532) (lf 126450683117592) (lf 94569074278532) (lf 94569074278532)) (node (lf 12175256455500754599946) (lf 981890277923520576) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2007219) (lf 118756383260680) (lf 2007219) (lf 2007219))) (node (node (lf 1269899) (lf 12482723851) (lf 1269899) (lf 1269899)) (node (lf 12819243183) (lf 1144000075715608604) (lf 12819243183) (lf 12819243183)) (node (lf 12544308434414017740820) (lf 1117015860944044118) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 140204310257855) (lf 6494019607249497178132) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 5570207763) (lf 102263910219834) (lf 5570207763) (lf 5570207763)) (node (lf 102816351084699) (lf 15435874388) (lf 102816351084699) (lf 102816351084699)) (node (lf 1144036915530023070) (lf 1044916485665652756) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3277089) (lf 101166076264484) (lf 3277089) (lf 3277089))) (node (node (lf 1946378253) (lf 900805692213133336) (lf 1946378253) (lf 1946378253)) (node (lf 1613893) (lf 918844280247222324) (lf 1613893) (lf 1613893)) (node (lf 15638249672) (lf 1103512764146368586) (lf 15638249672) (lf 15638249672)) (node (lf 3490125) (lf 1071965575314260038) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597603) (lf 85771235328024) (lf 1597603) (lf 1597603)) (node (lf 10994466657705893576714) (lf 7527046286976412385308) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12249124497688531386380) (lf 981894675970031688) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8121147479) (lf 972858892767887372) (lf 8121147479) (lf 8121147479))) (node (node (lf 112710479093893) (lf 1138788) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318457409680) (lf 13690830900) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232909840411) (lf 1117019159478976612) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195139) (lf 8560172037099036901396) (lf 3195139) (lf 3195139))) (node (node (lf 46732801122323) (lf 109956800512011) (lf 46732801122323) (lf 46732801122323)) (node (lf 69823350956063) (lf 136354475212896) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892579) (lf 134701180911652) (lf 1892579) (lf 1892579)) (node (lf 3391789) (lf 855785095410728998) (lf 3391789) (lf 3391789))) (node (node (lf 778271) (lf 704536) (lf 778271) (lf 778271)) (node (lf 112163609419908) (lf 119852807913524) (lf 112163609419908) (lf 112163609419908)) (node (lf 1941613) (lf 6493884492663606050824) (lf 1941613) (lf 1941613)) (node (lf 3359067) (lf 891820483728162884) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221568645) (lf 9328820248) (lf 13221568645) (lf 13221568645)) (node (lf 11068532859376786292748) (lf 837755298235498524) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5436465227) (lf 1117002666804543560) (lf 5436465227) (lf 5436465227)) (node (lf 141303956185273) (lf 8560054939110678544396) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1302673) (lf 981879282806915083) (lf 1302673) (lf 1302673)) (node (lf 1387172460461588500) (lf 12483067962) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 990912328639266970) (lf 1103492968507588616) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244301) (lf 828753600967917590) (lf 3244301) (lf 3244301))) (node (node (lf 10256524826167014998022) (lf 136348770959444) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 140200551866543) (lf 9150422824656682041388) (lf 140200551866543) (lf 140200551866543)) (node (lf 56631493189671) (lf 1103478677137915946) (lf 56631493189671) (lf 56631493189671)) (node (lf 3359035) (lf 8560081977201117233194) (lf 3359035) (lf 3359035))) (node (node (lf 6509764625) (lf 139646432870424) (lf 6509764625) (lf 6509764625)) (node (lf 1035941177416278150) (lf 136347495727156) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16040911023) (lf 828744803935240200) (lf 16040911023) (lf 16040911023)) (node (lf 3375461) (lf 1071984269159415912) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1630343) (lf 837755296490422283) (lf 1630343) (lf 1630343)) (node (lf 8707709976289488486540) (lf 918820091528314908) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510223439) (lf 6711590996) (lf 6510223439) (lf 6510223439)) (node (lf 2007261) (lf 828744804740546580) (lf 2007261) (lf 2007261))) (node (node (lf 3288473613) (lf 5771788299) (lf 3288473613) (lf 3288473613)) (node (lf 855785096216887446) (lf 123158724870216) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 69825364451407) (lf 1103466581033435156) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277079) (lf 1044917583902015510) (lf 3277079) (lf 3277079))) (node (node (lf 85232590957989897410068490) (lf 1117015860944044039) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1153027620231151792) (lf 1116987273641754668) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 131407143297191) (lf 134702925742142) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195205) (lf 8560181059691454447664) (lf 3195205) (lf 3195205))) (node (node (lf 12013838499) (lf 1117002666804314136) (lf 12013838499) (lf 12013838499)) (node (lf 128107668906183) (lf 981886979388637242) (lf 128107668906183) (lf 128107668906183)) (node (lf 1657385143260282928) (lf 882806691161735176) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 3359091)))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 102265050841116) (lf 1368103) (lf 1368103)) (node (lf 14698520779) (lf 8265123235300205346880) (lf 14698520779) (lf 14698520779)) (node (lf 1859795) (lf 5534689831825006821388) (lf 1859795) (lf 1859795))) (node (node (lf 42334217805837) (lf 12886040640) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452267) (lf 112161729380396) (lf 16040452267) (lf 16040452267)) (node (lf 65426780905495) (lf 1144050653250650198) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153061708849987774) (lf 8560081965106489327636) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 10134659219) (lf 1144016568389681163) (lf 10134659219) (lf 10134659219)) (node (lf 846779546229620890) (lf 15033172054) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123710025212121) (lf 134702523662358) (lf 123710025212121) (lf 123710025212121)) (node (lf 3309861) (lf 882795692287361060) (lf 3309861) (lf 3309861))) (node (node (lf 86322065875085) (lf 1008892084880637976) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530505183301) (lf 109957874253876) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040960203) (lf 134706147213392) (lf 16040960203) (lf 16040960203)) (node (lf 3244369) (lf 1044946176573243466) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1409359877) (lf 94560952975371) (lf 1409359877) (lf 1409359877)) (node (lf 102815948431523) (lf 837755296490618908) (lf 102815948431523) (lf 102815948431523)) (node (lf 112713566560397) (lf 1144024264971288648) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114800375) (lf 828744804203675660) (lf 17114800375) (lf 17114800375))) (node (node (lf 7526974222789667537028) (lf 16643981319) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1466419) (lf 15033172020) (lf 1466419) (lf 1466419)) (node (lf 12765696388194831515674) (lf 1103458883646619656) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3449251) (lf 909808493958610964) (lf 3449251) (lf 3449251))) (node (node (lf 46732801187861) (lf 981896874993221643) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953575611) (lf 136354877866086) (lf 12953575611) (lf 12953575611)) (node (lf 57731139018789) (lf 1103512761596231716) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522861) (lf 101166210482214) (lf 3522861) (lf 3522861))) (node (node (lf 4228112407) (lf 15435874328) (lf 4228112407) (lf 4228112407)) (node (lf 56630687883331) (lf 136347495596084) (lf 56630687883331) (lf 56630687883331)) (node (lf 7315693645) (lf 6124985639985762959368) (lf 7315693645) (lf 7315693645)) (node (lf 3490139) (lf 999906875724660804) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11074183301) (lf 6711083019) (lf 11074183301) (lf 11074183301)) (node (lf 103915728511147) (lf 864776895999770652) (lf 103915728511147) (lf 103915728511147)) (node (lf 5302214727) (lf 1035940071327039564) (lf 5302214727) (lf 5302214727)) (node (lf 9445854497302812229816) (lf 909828289194442764) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1433739) (lf 1116987273641295883) (lf 1433739) (lf 1433739)) (node (lf 12819308711) (lf 112163071557696) (lf 12819308711) (lf 12819308711)) (node (lf 14832853149) (lf 1103512759717183496) (lf 14832853149) (lf 14832853149)) (node (lf 3162383) (lf 882806692101259286) (lf 3162383) (lf 3162383))) (node (node (lf 10671546515) (lf 9060515926) (lf 10671546515) (lf 10671546515)) (node (lf 9371810785588751483038) (lf 900814490185564204) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 108203214782563847118798886) (lf 1103486374122078256) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506491) (lf 882806693846089776) (lf 3506491) (lf 3506491))) (node (node (lf 10625756948515482959888) (lf 918839882200645656) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 57729259987013) (lf 1144050653250650164) (lf 57729259987013) (lf 57729259987013)) (node (lf 140203773452463) (lf 972859992011096072) (lf 140203773452463) (lf 140203773452463)) (lf 3506533))) (node (node (node (lf 9740205138888510980100) (lf 918820090991050763) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3288719403) (lf 1035913683047972892) (lf 3288719403) (lf 3288719403)) (node (lf 101553310987325458780586000) (lf 1117012562409111636) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1810621) (lf 8559964871516177481748) (lf 1810621) (lf 1810621))) (node (node (lf 5435957257) (lf 6711312395) (lf 5435957257) (lf 5435957257)) (node (lf 1107989974287171734) (lf 139651399532616) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 123710025195727) (lf 1103478675661520916) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195163) (lf 101165405175834) (lf 3195163) (lf 3195163))) (node (node (lf 102814874558611) (lf 136347495727115) (lf 102814874558611) (lf 102814874558611)) (node (lf 5033730115) (lf 918836583665713204) (lf 5033730115) (lf 5033730115)) (node (lf 9076870067985174806694) (lf 134703328395332) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211591) (lf 104465953325118) (lf 3211591) (lf 3211591))) (node (node (lf 15235080355) (lf 112156897542168) (lf 15235080355) (lf 15235080355)) (node (lf 119310502109321) (lf 1144016568389910586) (lf 119310502109321) (lf 119310502109321)) (node (lf 974931) (lf 118759604944904) (lf 974931) (lf 974931)) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p30010 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fca896c77d0d8d1aee03480930d764472870d0e103c544ae1c18416a0ff0a1c83f478b90221e2a3c0c099052603ba36fc06901a21b7c40786c700fe001c10e46e381a21b7c371880f0ffe1b1c3c0807d00120f0a894c075052a03ba893c3eb08fd43160dd808f2189449606d80ed056d448e01e80a4a147428c068512181b60aea88ec45700d20e0c88e511f80d244761f283c4a237034437186cb00fd1ba637480d0a23301a40b38158a22f035c07482b6a22b1b2c3cf476781a21b943f4876706710cf606886e50fd21d9c19e50e382ce438a889c6df01a14446184833c843b087411147f9902e1fe4307510f80d2010403d510d82ce03ec1408728a21706bc06b80e90d0a0cec848c36105751ca603490a90f921ca41108013000e4242854c0690d9e1be485450a3a146089a884c7e90ecd1c9e068872703c5441e14b82f8a12b006406890950d6d1cce3e48732a20b01cc0b081cb05f1440e08f910180e607340b050ff827604e45c050f78376023c87b47798ffe1de287ec1f504ed1e1e3b58786a1f70dac15d50f9823e053287bc33902e21da43e487048d7b1af406850f580b60996132821383ea084a370c6e101a1425e18480d1212e05c2376c03f00d203ec0ca807d0dda050a879c36b060143c603480f3014201f4877c6cb0dad08d61848234a1db121c27484baa1d713a465850df81d2437a874c0910469433e31390cea1cf04840d650e586660d923acc8170eb1438e03480fb036607740ab90e18dea1c5286fc0d70575437608490d4a1b71e8c3b586dca1b3017c0a646db8e661f2436d50d7852a0aea86ac267056d193e32790d38cd6200c40b8814a1a3035c07180828ca3189c2428650a19f18cc32747b9902e1ee2402c80710091b9e37380d0a19b1ed43e9882a8f4f205c3d350cb8c5a0b04169468b8c7613bc34550c985820b42863c5851fdd2086411882120b51bb637688110d91431608c90a4a18711d428950c1846e1cbe06890950e5d1cb6407872ca077015481d422983da156411447258ffe1c9285fc7150d971ffc36550b980da42e285ec06b02ad429603580d1214a05723abc8230ead42ee31682d120ce193a85cc03f00f51b5640886d49fe7183c3358ff30fed42de362868aa113151430790890fad42d639190ad90221cba851d0a30e49427e03690ac8e4306c40cb80d101461af636f880f0da51aee3c380d10d7a1ba235ac7210e521ad435d86c70f0a427a859c6e301a1427e84f807ea16303441e286e3215f1ffc3c050ad83da088a855c383093a0f22854c07b000a055a3a1c0a1055e1b5440887428107014c04150a7a142034237ac7ff0de9429637a90a38ffe1b8a850c6e52056055a3a4c6bb0e91427e00483c48de3203c378509d80d6010407d816720f701ec068907b0d8d1c0e3f48702a10f421c068508da11a1c8284dc1b902ad426640787208dff204437f477d901e1df284bc6ff212b204437050938e26077a843d0870dcd1c9e83d8712831f025c0c746f78dee1fa4393509182ae01ec847c6f1211b203c363508b90221bb2844c8230fed421e11090858d761ca2841c0510105420614b8109056d087639480d10d761b9a10ac215004208720c8c097032141fe0f682208323049c0c8507d855e03443a0907b901e1b7a043c071010d41e603a82a103e608c283bc8290fe717d4360c6c10fe541d6319868920e73fa4326507180ee0e141ea506f8d121b1641086c51027204c335506d82160ada835c09703213fae3198feaa09f07f40ff86248d870cac272904e8ca312543d686510d86202a834c0b108a5416e319905aa0cf200c3a6c8170e991afe40286bf0ede0d92832c2a706c9418e3158483092941860768514a0bf190c31786ad0606197a82ec1f90071416e331868aa03f0b4c3a7c66b203e1d3a82cc6270ca1415e38687a9900e1ea282ac63f0d39085e02f8216a0a71e943dbc8230f6d1fee30787bb100e1fea3d8c8230f614146403874ea09f02c40d44ff98c263fe2826c32b0d01412e14e8248a093170c26e841f0891411e33186870be6208441187ec8f9f147440288070f9d4116352865ca08718ac2418492a083007c01a83aea07f0d1418d503d80e2042c041503b80e2100c0434511871a144281cc5830b1631ca81bce1707c6384a81ac325063d40ce06b80db0a1d40c6354902f86521a021e8c07707a140b63c1902b8fd21bda814c3d3204f158c2b58624a04b03840738038a04716e4314854b204319ac3ed901f900e20620fcc1f703f2189280ec07708d60f4280dc0770cb619041ec501988ea03ba80bc125091d4056270844ea02719043305011806a053a807c07101051f0e40787c2a01b1384229500b8c5e18fc32f500980e2042c042500780e21004042500588fe1df4407879aa00718fc3228592a0030a642f04511813611ac212450d8a2203ac2864fff8cd60d9440a88170ed93ff62e386151ff7139419686809ff30cac7fbc4e50d013fd633587b71fe7208c4094ff183f609227f7c6270c9e151440187d9902e1f6212ac25509ef19ac39d87f51035130633284f70982118c3434fed824a04bc0d34feb8c9e1a247f4c8011fcf208c4104fe58c4e18dc3284fe3825e06327f0c5bd055a17e27efc66509d2121c25c44358b7610d27eec2ad0b7a0952326c6270c993f6e23c847d18d9) (ReplayFast.packedGroup 6 0x40b6896807e903301ac24e8819205a05728e6c04500d603d48e4815723971bc436951c9833602828e3c04301fa0fb403f51c58a6e16b23b3c28306c61d9a8e1c4e30359470602183e1078a46fe896807ca37b014405f51bb838a049c0c551b98b8e11428dbc4cb1fc514a606d853722b9149629486710a4946d614b82b6a00f015c80351b3837e42f28d8c0f9009210c405251af8316063c09784d0a35b01542018084a35701640a647ff80e21ffa8d4c04100fd42e629e90b8a34f12cc28751198ade15cc3124391832e44621c7c391071e189284bc0910512425a372c09105120c2437251a5a11a088a8a8c4850971443e0f39151221d468e1fc8084a3430fcc1e9519f88b61e228cec073039603ba1b7c36f0d01466e01e83eb086201f48ccd0ef0145465e2e185b2a32b042c8865193803e403a8c7c35f064e463a8c8c299056d05c618482890dfa1cb40b88013047105c618481bb02e1463e163831ea31b0d0c077518b839e406238ec1e9046e1c7410851898bc2461e29b85b2a30b0df41e151838b8a09e28c0c161006a0f428bfc38b076545ce23a9172a2fb11c41ec5019854a40628bdc47107ad45e60e590b6a2ef42fc0ef517588e20f428b9c69922b945c6019814ca233094488c516f85820c2a8b6c431014545ae1ff8086a2d300dc10c516787e60f428b2c56707b109be37b822284db09bc1368680a2c70e141e851618cb212b28afc49d02b9424e3c49092a2bb0a942f0515b870a0f628acc54d07b1455e03f908d20fd4556365807ea2a711cc1c283d2a2a31b1c84c8220a29f0154807514d8aa6452e1be83c4a2931714139427588e603ba138c2750cfa09c28a3c5b90fa51a46152869106bd44de3cd847ea26b170c340512b86c2438a307c7b50c1d449e1c283b2a2471ccc11b511f8b8a09da88cc04703d2028436d823687170e2c1c48624a22706f43c4509b80f6423c84d500b8d4a402a38ec71d0e611b163628686a21b014c80750f1902a1f4428e50d1a1a205823a1c0f7008e094c3a150c58f2e205285bc11f02c142ae1fb83d6a147059c84d509d8cb2166217fc05921f10bde17b861d05fd404601190108e8702343a15083811a44d283ac06d043940a603690a2a037198c85b472181ea1c827f5c07720511aee22f86ba8d6b01bc35a48238366427211ac0910469207e07f9126903b024c895481b851a4312114c06f0451206623090aa8ddb044c3764817811a43c2408c6631fd5203e317901a82af06cc0ab480780ee44da3ffc10b21051ff60d991188feb06cc88647eb88b2447a3f2c08d22451f8e331907480ff01a403f407b80d201ea03ec06900f902060348080897b199425e44b98cca12e22a3c6290a8d1526314854882e3023c0b8422180da0882052c08d014908de048823682e7023c0b94177811e05da1e2c06f0789028604680a08827024c20943c380de0f0a1e4c06f07910f1e03783c682eb023c0ba422580da0892111c06d0445089e036822682bb01ac0ae415980d605620adc06b02b510460498410882b024c20a40a3811a028a053c08d014d10d623d843485ab18b416a42d38c5a0b4a16bc62d05ad12663158498892f18ac24b44958c561252168c62d05a108e60488238882f024c20b46878cc61a1a185c667061512fe33284be8977199425d430f8cce0c3a186c6670619194e3138652892718ac24946898cc61a22346c6630d19152e314854a8a8718a42a145458c521512041c07301051f8640387e28f67201c3d947db900e1f6a3e9c8170ff91e4640b87908e6f205c39b470b902e1c2a38ec7ff0e391bbe3ff86ee8f13203c88946b3901e1aca3b9c80f0f111dc63b987708ec31dcc3b047558ee61d5239fc7730e7d1c463b987108fa31f4c3e847bf8fa61efa3dac7d30f691eb63e987ac8f2f1f4c3cb470f8fa61c3a3eec7f50fc91e563fa87948f971fd43ee46b990461ae23e4c8230fc11dae3b587ca8f471dac3d1477b8ed61dea29ac7c90a691fa63e487ea8e3f1f2438f47c78fd21f1a38bc7e90e2d1ade40886b68eef20443bb471b90221c6a335c81f0cd5205640e866a8ffb205433547f7903619aa3eac8190cd5183e3fe860e8d731fdc30745358faa14d200cc6b900311ade35b80188d671acc00c507f80da41fa84dc11900d6426a8a1c1b12285432631690c8a1db1994876468b8cc61a2a825c099209541163179044a02718bc809442581361092062c0950189030604a80c0846301d41184249813209227f8c0991fe1196e317865a87a701dc1e9408980e2022205fc095017d02f604a80bc81870254061416180e60582042c07101091976317865c8cc318bc330465f8c5e197a7f1c0971fc5063604b818c8317025c0c543d580ee0f521ebc07707ad40761c6901ca013015480451458d4e1a028a1c08f022606540b850b98a7600e239dc7f50e75069607e90b88347069433f81a28ed30a0c0808363055d13ce0288107201d0cf627a84f306790f6603b83d886f31f243b4437386f219cc1b9478f8ed61e3a8a0c05520791bf640786fca27f023407b8253008e02820abc11102c6055a89ec27902120aea89dc035076944e60f982188e5f035c06d85168dcb1cbc11c40d18dca034289bc3fb010944d635e80a4a26703bc0168160a2630a6415d50a180d2034403490a0a25f0d8c0ee44b5896a)) (q (ReplayFast.packedGroup 6 0x4cd61939334a64b4c9441c4eb180ee4d041f283eb1d614d0603b80711b920f746e3533980e601c49a05325804e006c0a69345259a196499280e701c6145403986f726714d2e1f283eb1f054d26015801b07654b36321830325994d1e1f28f92a68b417c999d333107147061be91c0a687498c95682d09c3701c470d53418dee370c03980711cef058c6eb46f782ce05a473b415d84461bdc0ae533f9bba058c6e6533d804e006c0a6533b82ca3b8a99cc0711c014cce99988aea66f172c3435233865a48ca99ac4df0306069a73dc16702d239ea999c1d911354cc607280d5057521c61918376906721c4419532f89be1a02996c13d26464cae94f90caa65301d40398355058e0c02993cee302ce37f2992c07500e60d2c17b5323827a418a94ac67925294c862018088a63f1b343c183e50786002403e531d8b5216ac2bc531b850241d235ac6b50445081630f862304094c66163832506354c5e0e28160a62b137c0d6531383ce4c461478222a2ab11fc8aa879ea5e30144978516b80ae45aa987c7790f194c3623983d2a61714dc2da53098ada49da983c43f260b0e1c21253038c8e1a72980c4cb20d53fde1938ff6a5ff12dc0bb52fd80d6070437352fb872a189297cc0d501a60e1c0308038a5ef133428852f5850e088a979c061076905460cf8150a5e3041c0425235865a06a48e1812120d523c619192349103220447889a1027a29f2478c139027e280a440c9d1149a04ec5dd48339066214c09f884090e323c4438813d110123c609d813911e144ce0399132a5df01d4118802f01dd4bb640187d90a854bae1918680a5d3191434d52e78c6a1932817c6af205d4b96029808685ab182c16a52e38bfe180495152e189c6149a94dc64706964a6a3a8c58b0ea21f2c2a285fd0c16193483382d48ea31d4440482d50c02193296fc67d0cde0dda96ec5b90b1a4b6e1d09212a5b318242488548a5af107c228443b8fee1e5421d4435a18a10d296ac32d0b8e02ec13b513b803e44ea8c3c09b0132461a969c2a70be94a9e31692a6a5a318b496552cf8c824b36356865ca5971f5482882d0a34b469403f47a58f4a1ec425152c581360254018801d25894b2609d9062a58f0cbc34e4e5584a639527f9c52f0c523fca962c3b308954b0e04d80950b86113a960c7ad09254afe04a802d003a025c0a681aaa57b082c86452bb89ca113a95cc5c90d113a0e74181971c554ade401874d21954ad616992b38eaa203482c52b1812a02649478270a55f1514956c7cb0ea14aae1958885812a025c44252a98b1622da388c7110cd54a9e3a790c8a54b200c3a690c89d033a040cb8e81012a02640ca8e26910b138c0d44857890a1252421c885254a210c09f8856a54b04ec09c88f4910b20dc43a813d11094a8e24a92a185a64a7e3aa87aea53b0254016801d012e05340d1529b8d521a7a94cc7f70d8217ca94bc329012a007404c802f252b086413c47f38fe61fda949c7f70f96150a740c0950132025c720819b1d014a4606f80d30575474622f91d0a51f00740178218928716ec2dc89428a6b199c3e940198a6a0062946c2c1203d39260cd81951c914a2e06f80d3056d4a2636087f6a3f747ec3ea5287a42a124a942c67f06f54a0e313864d10064a063ec87d30c06151293fc29b03f608c293ed08f217949ee14a9276a4f32c54580839f15e5080e10082030c4949de0f98230a3430e148d05275812611843c45273851a070c859527180b249be0848261018149b60e38315031549ae31c8688a4d311cc1eb526785260ada932c29304ba07d412452638b7248a2410c8211001498624284baa4bf10ac2148e2ea4bb0ab47ff525b8bea49663608808a37f46fc1e152578b6a170c212502d88b20f9481683c6a4ab00f421580a2a4a712dc2085251a1de0282927c099053a03ba926c5c30b5d492e08881191c414926096906aa48f018c10c524580c600e229cc5390c921892921c2b30652171c0598276a48309fc0f4824d046d48fe233854f0789486e235921aa47b0c54825523b865e08cc18c523984d60af608480c0856b0af406c82b4a46f41443b75235867e0b1c18c523389ca48c605d81aca45f2b14916c58b158148ae3d28fe70d0d48a62978544a44b120c91250898a5e4222913c7d11055489634584950f52209a911c6ad0d010546090818a8297054400f814aa44316e4409521f8c561fda90ec4750bc1486e1c683d28e231c440ce43b78b8a1a021d6c3ad00460eda90cc05d087e485e1c383aea42b1eb440a52138f4e1f642a18609092548461d18438a41f120c3d38492a41b023404891eea41716ec8ef475b8eb641448655209848640d2903d1ff09294816197831aa3d713748f5520389be060c269520189d612f28ffc7ad101641628fec08f0126477424287bb23f71ea424a51f98c6641628fbc29d06bd47d623d85bb086d47ce249839708a547c61928680a3df0ab412b51ed827e06728f5c41f09a147a612185aea3cf19ac2fd9058861f204c1608757061d47961218318a3c70b0418751df812602348ef51e1a1a641628efc47b086d1a5e34b831aa1db43b43dd880520b1477624284bea3b701b43c290af210a42cc00782228d871394361832b01de02540d451d989ba135a8ebc38507e20f428eac05d017d474e02f8218a3a30e0c1f391cf878a) (ReplayFast.packedGroup 6 0x477c3cc87950e7e4e6a9d0c5b711c318b43fb866311c14e762e2939ca73f18b433387f6a73b18b42db87f70cce47fa9cdc62d0cfa19bc2db87f70cc6199c2e291ff11c20d14350869f0b424e6630e831891c3023404888e11272260a8ffc08d0122246c49c88ca92c30a9c1bb49398416096242fc093011a217c49c8479073a10dc3c987a92086258242fc4a512fe217c4b0863723fe4c8a4bac5c511b9253e33d866f0a4d23664a085b70126023404885c511b225d410582590e7a1e5c21c83a3129d4e5e28088d6a72b18c4322863f1176237c2c3864ca72720143265391a72225d249bc4a512720e8c49b538d8126023404884f704ae17ac3fb8795086d25069c685c312814e46280896ca71b4e442e2938ca72316dc048808d041609649c7c73920a21cfc31682d10c0e19aa9c6c5c311a14e2e31b864ca7130d1434e538786964c0a9c2c033003e0862371c6e3000600448df53838b72150a8e7d1cf0449495e92b85aea6c3059c9b0538181fa1ad29bfc62305f94df6847807c8ed309343b446b5a39e1ad29bdc475039e1a6428953798d4e1a7a9bac58d26e9163e2c685890b1e32da81bc3e509d907c60f890369b7b38740f8cdbd03e14dde57c93758b1e2cea9b9c3a307422bc262cc5830b1a162c62c4c5598ae161c62a5251807a4942980c12f26014066038810720314dc60f3828d044146f608391bca0e718cc8398686a6df0dfc2148410a6db159c986525181e6494403d536b825e133c8355369809e0fa429f83a6a6cf170c29d841d0b594d9650d8a2f041628729b1c09b00e60bd4176904f0c4a0e5401c5353848609ca9a4c6190c26187c827933b852a08c2999c2612623017405e52ed82164c82758c089010e036c6eec02307a137562df85429b7718d429792ed0c9925262ac931083df13940d6411b8ee6104a033c3db00ce046c9a480731bba0f841f28eec8237046c4a480671b760f841f283e703de3ac47e04dbb83de046c4a480671baa01c432c8dbaa653192c2565307890a124a959c6871fd24162895c1e72635427e1b783048d7f1afc3294fb7899a06327a6c48f0c49046e7a6811b02ca20e27c1c6c72132089a725c19b032a392a7a6c07100ce07bc70683dd1c2d3d2630d86230601252608d883900e2019c03989491bae0f9499d4949823620e40b289489de70e0c2094dbf838212740ac4833865e0bda276c4ed07d60fb47e444ed9f6e0fbc7dd41a58b7219aa033cdbf07b601dc039883309da019c0d98ef107d64d2477540679b7e046c0b483db00ee01d40398ef31e9a3bc47b981a505023f1441780669de736fc08d816901f60f6c03b807507d611f40ef87150d963bcc0d293491e913bce03b93491ed913b64198dbf01f6046c01f807700e6427c23e84ed1f063b82276c3db023636fc419909f07de13b403b80731de5427e4198dbf023601dc0398ef109db0444895933080cf06cc088816901f6019c36386cd0de21e2438b87fd03be146427693529de73bcc8b08ef49f0706cc7c14f7d836603ec7c14e0b8d9601ea419c11b032620ca6e0c19b01ea028a6dfc07100ee384c03880771bf20f6c2568659269201dc0388dbb1c1238441f48e149b77257c70783dd1c3125260f7807700e2252208dcdbf03de01dc038811b129337e46fb83dd1bf9046e6df807700e2046c99e8dc88237046c6e081ef1b7e0f6c0398071267a371c6dd83df093a374c4a4859a9bbb01cc0388dd907ba37724afc3e31c15252603886591c1e25241d0895e9b7f3df41f58dbf00ee4cf475c4f8382ce45dc03d40a584a602927becdbf03de37041ed80771f6e0fbc03b8f8322c23eea6dfc3e507c2046c0f780731b7e3bb27a8c78b08250dbe1b8836e9d6319646eac3db095915762e5855c9ba31d5416b4dcb9b863a8c1f28ea49b8b193483382d29b834cf403b8dc11d760f947624dc180e2373a6dfc49d115536f61f283e71fa533160f6907499833d4477d87f51ef9152e2e0820b05ae4ab42a5497d83ce08824b3c287213d0eee14081e704a6420c05283bb0dae1c9411148318c7e196a408c5d30d391f5e0c182c706351ae6323932882374cf408d449fa566432a10ec60105a507c67e283ef1f9d046e08d80771d723ac40f7c3db2691046e1ed811b07c20f94015801b07663ad208dc0711ba201c403a8dbf00e636ec6e180e700ce06cc6e78dcd1d624ccc22c83e307ba040c32c811b077a126c24f81ef043a07c40468093011e36bc6e58dbd099a4c1a10ec07100ea36fc07280d5051a0a046e290fb1b8107c60d9821c83df01c46e78dc30cb2331403a8dbf1982079c0f8811d0fae20042a3864d12f904760f881ef0d71046e0388cc500ea36fc0398dbb1982019c418896326c6204414690b3214a42bc00a811b023a0f242ad855712cd20460388dd5198220429b1c559051e42cc85783c9002a42924b3c64d0d722002408cdc510221a644b34e0b87be382a390c08f0e414d861468728a6bf1d3416b535d82ce3b7a9adc3e11f0d391e0cd81951c8d4d663198686a6af107c2d653558b8e02ec2295353a64a129a9a8c32706bd4d3e1c18410a69b200c9a2c74d05a14ade95b86529b6336c46d781971b7936c60cd81951b614d069a58df8a673009c00d814d26714cce03b80711ba60f8c6e451cf802e001c8e75325a64a4cca822c63f2089))) (q (q (ReplayFast.packedGroup 6 0x82c5564c9789ea13ac64b54258c4e4782a11c20b1549508609993d08c9f189c327541f8c420c621d8c06107614d36300934ca55f4abc16b5205858e0d4418c505ba0b605ac902541d8c5e0b1c3218624a837058418054198c5a1f4aa0bc20b16290c861638320a82b121c63d52c18b821f4a3efd2c10fbd504e1058a9ca0d3139483450538746414aa08c62b0fa5503e09e8494a81b04f49e853ff8eaa4ffaa05c5bf07464a1aa04c3a10925501e15f923aa80b121494354038746484aa00c4f519254ffe30082d0a7fb04f49dd49d78276275a9fdc6110c2615e29fcc49d1c714e661a29398a7ef44ac712449989321f7a9fac4ef0d0d1f263e48800a18f14bc31a90c6a0cb0cbc83252ada55a0b5a9f9c2c727e3192417e53ef899e1892943c62b250d4fb631593ed102948de91b82d6a7db1eb499152a1a5424c8a4e7c1d503a2273a9f5c63f0d354bee1c992fa9ba3374433553e98c2a1a029f3c323058e0cfc18d53e5827e4eea9f1c2a704e54b9e2c292e6a7774b8c9dd44998f5a12629f0c7530eaa1eb43358605092d4f7e1aa86470d3d4f7631691e0a7b7485424c53d9880a015c2055399a7321a7a9ebc6330c7232da9ead0210a89415e82b9062a7a707540e88a10a7a336f482c53cf8d0e178c28e5349a692298a646c4ef19194f361949222877703dc1dd53cb8d4a4c5a49dc06712750a7614e81c706bd478e0b591e2a76716e49d953c9806a008c0a651f3a3e6194a9e3c03320d54f1631786ab0d01194609e8650a3e7139440187a723e54a36333862d25194f0e24b93c18f5a1f7a833d0cb20ce433a9dfc6450afd4ef60e2812703194eee82c93b990061d343d392fea76f183424a534da69a194a999c34526654ed62c585f4a767162c86953b19006194a10ec7d30faa200c828821d0c994ebe29785830b724a4a9d6d29f09294eae90a8496a66f18e499b53a99d5617ac75253a7a0a20b5a9d2cf630a363d9a9afc13f027a269a6ded35f100507c60f88dbca0a712148ee90530925325627a8c94932b04fc09e8994a72f120c9cb53a3804608629d0c6110d01481e2419206a73b0acc13d53338d524cca911c62f244520864109058a73704fc8315397827e481e31b9206a72b0eac2294d138c160b4a682cd131a0a1a1468c53918c4e18ac5df526b8b9649aa9c6c20705ad267e09e813f133d4e1e2a99072a6df161c2e59072a6ab198c3e98803219d23b603388eca6a7200c326534983a6279a9a1cea50a363a9a94fd29f05ad24d60338934932307644c853338b521a8298fc57f0b294c5e31f869ea60304840a752ff892a1834169430f8cce0c3a388c62b027e1c4296bc6630c664782869d0d30ca54b1631b91e0a587146c6d052958b064d0a8aac0ff22a948d62719234a4e7018c1da50978376425a372c1bb0dc936ee2c28dbaa4c719d494a455d8c721572906c0ff263d47fe0369272a05b03fc816481983822062888c28922211aee07f86baa033025480c51df8b8a4d4a052c0470149257e1f3895ea3931384962519b837a4bfa8b6c4dd25ad431607c916ca0ab01148e4503f81f2466a11ac28904693fc622f881c84530a2c11446ed82d21bb240bc03d102d1d4626f87509eb7115c9b74dc183923eda6acc109266534ae0228dc09a5313949aa4ced89c24b0a4c1c127262d25d62c1926282af01ac0ab48078216201a3f2c0f30fc9253e191903e92831aa49c3493783924c02498c565269120c63528830925f07248db48e18d4a415246cc29b1fe11e662ac86b48f27182425f47518306135239ec08f0122478a39ac475097b0a7c077443988e2475a21bc47b0a39095e44989410b6e024c04680910b8a10dc332825711ae25b44a6820b074609643a8843884af224c12b84371262199c33185c50e6a2504213867d0cde024c0468091099a12f46ac8ced0e7a030c4a78109062a0dda3a8c73f0f3112f64a085b7030634a44a791df11b110de449825709ce18b42db808f012610dc7fa84bc886f224c31685b7218a1714449825709ce2504316867b0cde16dc049808d23be10e421b88d908f214ac3c9893712a223544a68955271a14042c5907312b11cf62db866f0cf6224c4a0808d012610e48ef88d9086e11e42e2852b0f2624dc441895111aa21544aa820b02721d4239ac9410c5a16dc049808d125e171439a866b0fee1cfc3ca920d08723d6c4ba47358b6e250449787350b8a1cf446c8093011a198c33288e1087234ac4c183a312b134ae2808d2b272123863cc87950e7e238490693968e7b477c3cc873f03aa483443647358b8a24bc4a0862d0b6e024c0468735241a25d439e87f70f2a10e47adc3a311a91cf62db86650cce24c446b818323fd1cd627389410c5a16dc0478093011a1cd439e873f0e761edc3cb866b273e12f48ef84390cc623644988d2912da34ae1d1894c9a5314040c1891e9263023c04980911a56168c694492f89ce250431685b7011e024c2e289310e6a1cf439d87b70f2e12f48ef892f11b2140449986630fed095e449939b04ad253e3cc87950e7e4e72498c08d0122233442fc9391261095e12b894f11b11e4e1d1885e84af250433785b708f6477c3c987990f2a201439f85c52742095c34d85a1012602442cf8f5a84af16dc04680910b8a4e5412b8259055a082c498539b912625042db894f11b2) (ReplayFast.packedGroup 6 0x39e22c876681c74cf407380e30a2a22bc03b807500e6219433192b50c4e18cc8fc88011fce549c277868b1c363f347a78ef91d920a3424d8fc1022206fc0b290bd023a09baa93d33d00e601c4a9352b590ca4cf407380e30a2a01cc03892b52a4f373c42c52b5915e01cc27793251c363be4764816510c1219699e807300e2373c43244358b7610d2901c2c125691a5e30e861b0306480c19386968913044424484a2aa4b3b940b38e00a70f0c9c18d5333a666134285fc2c106193f062ac938692c703ec0ee90bf00f9254e457896301ce038c28a8953004e006c430814d095604f4764498787c23f024b1c98709de258a810d0211ba9496692c864caa4701d403986210c320bf2a90cded0ab237e2a8fc49d0ff9547603b807500e61924a7d86210601479619291e4aa3747a4121941ea3d317148f454e78aee5362888c1bb222148360b1920ca8931aa4a2451b9817646e2a4ec4e1293952b626f94aca9731abc9705019839e40628efc32523bd029607b80a4a2db170c8b6505581ea415298bc6a5262d442e26f94b8980f198c60343bb80de0eea853c29122151d9e03590a6889b06d43b3444b889a19ec225520d8366539a8dfc3eb008601f23fec167241a0f9481587fd002a00148df551980aa4172960c62925814f6e31593daa50318a4940551785660ac4077550d8d4e136ca86551580c241040a453178c7e1a6c1529316aa274104a67551180a602122efc6450bbe1a72a87c13f21950d3e2838526869b0d3c1a680eea5bf1a9c1a6869d05324b7aa86c5010a4d51261919448a73b02bc9ce550b80ae021aa84c0970136135aa83c61b0c3a04c2a82c0b1089d009619380970132037406f918f0049540e08380c0aa031bfc36454ff8aea1892a7ec32b238553ee324857ca9f306b40d4812121b153de01c817f289939de27790f08def1bdc73b8dc2a9db0b04a7654f58392068aa79cab9156a0e7455b4c078cca199c60354f1846645ba7aac09701320c7a784c673035939567aa8e551e114f1e9e382489cfb026c73e54ef839e0c6aa76c333061952e60c094b8a9d7145426a54e985260a642d750c5809243129aac1c720d539f61c380389bbf189c9aa4dcf9bbe373c0b38e7ca9cf04440ac4ddf82c605a46ef439387261092882d10505f9329664b8c9109de32929c8c62d2721539615082309983330470e417d82fa134aa71c649297a1892a70c03f00f9537e17e94dd82561892a5ec2c929b93f5e03a80e529793f567eb8fb50d0a3f52a6ec2cb0071536e03388a0a9b30a8c1184fe98c663fa2a6bcf5d1f6a0c2478252b38c664acaa6ac1cb06bd534e05d92baa9a3188c17c430f8c5a0c3a185c33306151b8e03786e2a99f01840a654cd8c86531aa65c4e32789532609181250c49531e16582f8a37313948dc54c5a54a433aa61c6591f0d53060f686e4a97f0ccc93554bd80e6038c1af82f6a97702bc0d4523581de02bc91a54b9891a134aa5bc3331561463612188f086830d048c654b58b8a138c81754b3865a02bc15982768057006c015807100ee0ed420354b185321a72957c20b255d52be238840aa7b3102c9ec900ea68b082c9a254ad8306135aa55c25324a152a67b28fa10bd63eb25bccb7904162f6a5d0c58d1741529e31b864ea94b12142418c1aa9330e8ca4c54a384162a82343c63b219a1a1aa50c6410d561294a4fc5910cb5527635584a50a55526e31d906e86b30c9c1ac817b063552661d08c34a82b1214a0a54978c4e4b12965c629259552560c1831aa0b7121427a905aa19b4334251548d8c521704a46505b900620043dc8fe720b612ea410c6331041524e324941aa923060c9f350dba1b611faa47c62923c21f4ca02853f2761523610591e0a9171dcc369548989ce521e2e486a2a90b18a49d9546ba8d61d2aa3cc6a5262e51e42875483816e07baa40c7db12e951fe1058aaea8fb05ac0d353b7827a1f5480f87a9276d1ce609e8dd084b3082c39c8258a8f70a7c47054798d4a238423a9316a2e300848b8547788da143a13ac07704e94b2e10592caa8eb0e3c1ec5473834e46ac0d447a589061e92a1cc32728713fa682c8fe90d1143b631b90eca8e317242739398a8df191434e52d78c4e4b5aa36c2ad0fe551ae3db84ba985f11f4617546989de4cda5b3c2ad16cd519e1ce9286a8cb0b7c18c5463855a17d2a30c033006e123a950c13d2541517e55382ad15cd517606d8514a8b720243ee855ea8b3139c28e5457827a215a8f3c4e70d3d1f3e3e790589feb3fd493051e1a3ce1d5416886070c024782427c067109d009604b8025289951561668318a8a711ec23e8b96a8a311b42379398a89f0c9c0d350d38c4e434aa26c31b063a0264166544b812e026418e42cd859a0b3c01c501f8c5a407aa24c34506e9511e23e8fe0a3cf20348f354458632510e2d38624a8831aa41a2869ea56b18cc95a50478b96411aa0dc33f058e506aa1fd25b219d4e36099938ca87b172c2c385f2a87711cc1e853a782d612fa39cd3a70e7150e60c19437858e0d5418d54359fba08cca19c2c706aa0c62a18c58b285f082c9a6d34d250550163329404a7d71a949ef53998d4a4faa999c32326661aa49cc5345a19e3fbc401860b268950b63df85bf102936f66de8652a857121c25c4c8d89d63232a14c20b154d0b5682882d4a84f)) (q (ReplayFast.packedGroup 6 0xfa47e248af8216022244fc3b3006e457a43cc021006e0eca43ac06121f1086e954821a90df04fc80f44d99c963a2a190c4e72535086e190821b1302160c4c285d3113d0c86462821b0642038406e851501c200c4457897b131613644b884eb1302255c04d8031003a02648cb8947076a11ec1d18fbe89b3026c04c8097109a136433d861f0b65213607080dd0136025ca75421b86420384018821b07b121263388673257d210e1f783ed1d69086e070803106420f442c092cd04362314467884d003a00b40a68095012e068c421887910de212416088fd03aa21d2424c8e5122e244c9f6884890f3025404b81a30cce33e4672819710f1233e2db9186909b23ac496884d12524cb4485486f812a025c00e802d029a068c421901f11f223d441bd0630c56485210dc21b118a0254016801d012e05340d188ad119e236c0ea886e84370c842c08095012e0074016814d0346092c06f80d30572379c12580e101ba00c4016801d005e19cc40783f9029e0584421821b1b66567441b8e8184a2093c74748c58642038401888c507a252841ec4e7586463d52456c5c5230d22a62e38ffa913f026c04c930a913318743108578912b16f492e486b82ce3b72276c58107ce13b2190c321118920f615d92b0906f02647408e7502ce20da190ce870b02227c190889505b220f445688a911320c9c0e8886a91533a1c19080df01ba0c1c45448ad81be03747aa88a986be160445b954f0b0622f244ac64301be0374822865d06be19cc6f34321812e02641908899112a20f4456932d11513a1e2c092cc9c8f121c25d4de7858e3d526dbc099012e0b1c81a4db59c8e3a1a6d9c095013236d46f38db3049a36da6f3c24f04a2379aacec0950132389c711824d1c51566e711853f1c5d566628a84db09ad565e0cb81deab2b42bc1e255938132025c6f24def8132025c192831c9bcb0c8c18e4db59b6a37941298deeaa9f191429b954eab230c941308297063e071c0775577865a55da11fc3252b2208fca2a559180720624a26558f84860c948ef958d84f2042405f53b58b724ed2ac4ccdd2b123672ac5c46f22b9561eac38bbeaae70f941f595731b1d56261f28d8eab0f0e8c5d8558581fe4702ac1c0ff01fa359aac0d1290af508960f38224aaff11b423a85aca2d3018c8b483b2a85350a4599557d84ce0852abdc60b05a1505ea0b8aa0aaf318bc2cd5577aa2e0ddaabac5b9269950be2e0942eaae736140319126aae3079cab7c281044555b63be8774aad710fc1da55698daa028aab3c5b90a5e4a4aab2c0ff237d2946540813d14a1558e2c18c88887716fc21d55098cee185407095090a1d55863248300aabf1714aaec5370b5d556e18b892f2889556629b85d30b5d555e3338ffeaaab0d740b0555385f20bf40e594df02c14b1e1b285c9258d530ea618fbca6a7484c9a955518c4a0ba42bf554f8ba615e295ed051257955362e98940aa9719943ea55498ba64e623a8c41f0ea153be0e494eeaa8f19142e9857a9bb701a4035806f1bb5551628d81e0aa8701a407e827f01a11d0e1b182830e85550633d867d03514d6601b802f005200841939454a3a707cc8e953458c6617049a250cd89d64d62345c4830c761a2c27790ccaa07136c271818ca61f0dfc209930f074d4fbe02895028a634fbc18f439984a6005c00487230daa1c6c05282110b7214c41cc92929c87066c721553f851a089aa68c61b29a11e662338798aa7b03cc03f553b836a040c37455398d520d3434f4e45832a066c7224e879d0e38c2a9bc02301093a2e71b81971d153a160cb8e849d0f065c7434e43832a390aa9ad5311676160c59f55339676509c5625259a4b217e2a98c58b0b0e2ce276dc04100f91d1e38b87469be737cc0b38edaaa5f04640b9552d865606a2101c203049154ae23684cd260954a60e38315235d549e76383e51d7954060fd856904614e06101904aa6d3192c2cd472785061c9a992c38308be0f12962c03d00f92d7e2de85b916bd3906048808f1c8143860d9877b21c242f23bdc1631c551b763bd86dca56b015410c4a8f865a1714a654a65951e268c0ec8a64a1af1aac2954c278216435a533c05302992986235838d07b128568ed83c513d7004400b907493c7278c0ec81d51339278e4f181d314c1269e4d38c2713d6074c53349a7934e2a4c0e88a14934f07640ea89a6a5070a648909000a44711a422e851ca3cf11a42e851cb883e47628afc0630435446e321865c96c716e45b1507d8b163fde2dc8fcd8c524a0c2fe85fb27a93f0623684249e9f170c91144f989f20342414c7dd10513be621184d09c37041422d907c8cb71aac252865a92a70a049c04925864e0c6c30b89078b863fda482c19f03192406034911a91cf00fc089819501f605cca80807c918f10a49b448af8a6e0f62455c45f07060f0a432c113036205ca422c1c122bd1ae669591cb02ad006e00d88aa89370cbc8f340e381fa01fa00dc0e310ca139c99284ab00361ae4420886109362112432c0e32536038c41c88af10ca076435c8907265a2492432c1d911cd006e0398071004e006c0a68dce90bb18dc24f449b8cce18b47f288030e9a1e9c8648853258a410c2a0885c84df0cc41b2411d8a6e47a2071c0e3023a192c255411d915622bc08e8901120a13bc992411d92a622bc99284ef118d) (ReplayFast.packedGroup 6 0x6bc07d87f507de38d2854c49d078d429e8888e2699af461c71448c781ae03a42b49191057649fc19491828023004471383c90a9a49fa371c15d1c7636bc07d80e903e64c2493b8e310a9a15a471e84672382491c717415d82ba38f46d780fb035e03ac3718e230082426c03d8e210d8e1b240e486f10eee38e466b90bd093a00547188e370aee475c5308e2f1c66231c71a46e382ba38f46d780fb1c5a4c7471883e70dc6020471c86c703921bc4851d0a31c4105760ae8daf01f6495c71081c91c5a38e407d81af21520de4853531d81d215dc93b46e381f606bc06b80e907ce127423286e305060a247148e2724bb097415b5257a4ae36bc92e926588ba38d292ec119011e06bc85052579b5e031c1458291050a389c7168e290396071c70f8e2102ce48fc7118041213548fe1a99264a39f03fc48048238992495a014c1fb1c4e07cc711802f0052473c2bb882324ba38c28e7c1fb1c4e07cc7118037005e00a44b88e31093a38e48c58edb021943e62bb8970880b3d5471642f587ce154c8e742ef82160a54118900f0c92387cad18e3b0076015402b959b1c560b7c7168e2f1c7638d41f4810300d6042c04482ef07f238c422c837d247e1dfc857877728260e9c713931d19f10bbe71a8e3b080a15dc87c41fd9262116414a80ff07ca07f4ad5803b008244e471141fd80de338c36386cb0efa0f142a6927f0462389c01981fd05de0bd43128e2d282606bc0e181bb1c723884265892f26b241aaad5c3e5224d56a622b837f0825569e2d48e26ab4b003485e42238bce38d20aec5e91c51004e0df806b001e42cc85287250026088a007c00d001e0572ad1c1b32b494bd6ad18e1e904715a471d80db01ae036406988231b5e54fc74348238aee38c42b48e3b01e201041f3807f0d8e38d4411845908ba38c42bb8e3c904738d407886f10efa153404892f51c621fac00a882301960a2471682ef1c3e059c85e54dd82525372411c06910461e24ad2ce1f036a568e1778e2ca5eb38d4020856d1c760fbc893854d0d8e426497a8e250aee15b471e959f8bce38ea97ac1e925e94236846807e9db738d4ad180f1021636bcacf8e2501b23b6c71895a504613b6e0858daf02ce06cc04880691c6a03c41f287fd093a3b6c71c86c70d961e24a09828b1c5a45cc71e55a5806e036c1ec55a388ae1164ad0ce3314c238c2acfc167050e443aacec2e11c551e0e0e786990b52566428b415b8f0640ac0ad556b803a026c069821b1c6638ec0428e3507f64ac4718554f8a9a1782a9fc071021603baa80ce2704ba0ad2a75c1b505061e22a09c091051242ca9fcc2e51c4949161c59244a47f0f1491f854d0aa638f471294d90042403a958d30b02060e0c037845701264d74714931b25621e3485981af036a06dc0d981b11c5a38e470f8e2108ae17ac71e841709664ef40c8937b064e470a9aed2ed1c6d424684881e2a563115c1c190af078a1534455810300de024c98d935d1c7206dc28d849d0f12034470f879b0f8e4ac44c185eb01b2036c7108e3d0bc212dc34184fca6bb4d740d981b127ef387c9afc9831c414d7698d806f0126115c08186e10f161e2471b84570126100c81d8e2326be38c49ae851922d6022471780d701b6469c7ad535fa2f615342b693f6a6bb115c3cd916b1c5e497c1ee847ea63709f413f8281050a389c71295011c794c2e1ee8e2f00ae0f6c043500783ce0a0422c806f020a036c23a846f1c7238cc04981b70a364c6c3c485530f3638ec95883dd200e38ba958c45908fe401c92f52a9850225f2613c5eb1c5128b60fd81f304e238d422c806f0496040c613832904f219bc33d81ad145a40d61b58e2a945b07ec713809103fa07940198e2d06320dd481a828903161b845168e20984f07ec0f98c2704e149768c593f8a42b17ac71e51a586fa38ba8c3c5eb1c69457e2f88e28a24f03fc03f50f98bce38f281ac1bf1ff70b9470f4fbf85ca38aa7aac2df1c553b761fa88ce802f01b437490750f1e005c20b4cc58122331275fc105051e1e661f28798930b116471a47f58aa23ad44c2456f9c6a15341408eb5043601e41538ce30dbe116422e845b1c6238f471c8077021a462c71687f51c3e07342b7901c9d6b000c00791a49d17024c22b86de8adf0f3410d856f0a9a01dca9f90990d8e01fc01d81610256538a741ce831c753a1e7148e838be238d2725d27f1c4d390e3ad90be99cf0fcc9b64b49865a02bc0d643e187c238341f28fbc87c30f741f08e169473390c7414a3396360ccc5674a099a6e34cc2188ce6938f23f450449c588a60194272814a931f263c4e28a39027a28ca4e2c13902762d224c7c9c7131e04fc4e2417d89be05f2707c4e50891379e9ae8df69b67497c75a4cf999f23afc2178e3499f310c42148e3299af059c0ad4ae799a6268c66b4a7f88e6539c2bb803707b1293e0888766945b42b411a49d780b2053a4d1c05d070e55aa4c2c28f0dbd260631783051a0125ee4d589b5027e26324b8c47307b1255e3178305199d251e02e9126925b0e1c1d94929802a0f0a48bc9a314fe04f4527490b8392130c0c748fda6be275c52948f991f223f40ec81d3144123f657381d1145923e64dd884d935e07544c645138a26213407748f5825a062a475cab328262ba2472c5bf0fa5236e1f283dd1c1d233e02b8084918b)))) (q (q (q (ReplayFast.packedGroup 6 0x38d41438e27051e38f406780c7006a00cc671904b056647dc16586991db6174c71c812b12e2387ca8f8e30a11f389471a82871c4e0a04714828d1c5a0a3c71e80c704fa043c0098ce308ea38e4847909d06be0b2c1b0836b0b4e146ca6f82f321c2387a84ec28f1c7a11bc71984731c620e0c23a8e39050e389c1468e2d019e043c18383151c4212dc8cd87070f1e105a847c28f0bb238f276dc6952885392e0e182e11c5933960e081bd27ed338624694e2918f00dc4b883d5118e38f253fc1c103864bd2463d59f10470fdc71b400d853203bc15d8475253500260df806b0206059c00488230d8e1b2c3be86f1217a003400a88071c7a29fc71884590fd6504c2a68e4a9047040c67191bf1c5e0e2c03e83db07ca0fbc7188e3b0ada0f52004c1bf00d6040c0018009000a010485e8e230df61bd493d87870a9a1fac71885771c7a201e22e829121651fd67168769837e387c0dd935e83fb004c0b040659c5e38c41be845900de026c1ed8103002611b43b48e3d00ca01c4085953f22521e0414b8e251c4e38b42ac81b52b2a504a032c09b08da1da471e8e311c5e0f6c0098ce31b5e10240fe854d0ab2389493d8295225224c4711806524fe08c47138033006e3b6c41193631c3d07f61be845900de040c8e083c502ce1e1c7158e1f03fa260c71282e11c420a3c716808f2a751da62368e311c5e0f6c00982992a7e1024009846d053254fc6d784590206338c3b4854d2382059c70f80732202007c01a812b0ac2538a3b4c04308b2040c2d491731c4e38b404881b505122402372c56714c11b7e2398013053254fc00e821b100e38ea0acc54d0aa638ec201909c805315340148e25052a0aec2ca83031c5500a60148daf0a9a1164081806f0026156471e8475053240048b986831c5a05643c080ef1c4e025c0f686e51c41056614680731c3e06fc998836102ce0cec3b291090dea56940684029802655ac9588e3308da44a4a9f8e250532156471e401382b200a471a80131c6203ac1f588c71c6d00a671a81030052116c71c86df0ed236ba36fce350052115c71980131c6238dc111c3f9203900a601481599b5e004c71891831c6d00a671a81030052023c001800d1c4207140e38e1f1c5a059c9be91b2805338d40818159005238940d78ce119ca088c71d87690dbe38e414682810a3638b485180810d9a1c5c0f185ed1ffd088e0098e31044638f42b38e2b1c6e0fdc84e42239c6a040c0098e310052389403681af01d61fd414790b30d9646fc717838522cd05662a680131c6205646d7822307a70fe471b4223802638c407583d682b315340098e31035e03ac0ac822307a6486c1c28e331c5e024c021890082b300a4712828d1c5a428c84781588447153471b80131c6206bc1f88e2f008624040498222802738d40148e2500da06bc07580e908b2004c70f81cb038a07347168e211c720a34047851b020603443c491090f3642ac6d783e508fe453471b923f1c7a1ad42a685530bc238ec34183fd1c5e33e4853c5a9214d48fe71a90ab1b5e0f940148e2500da004c70f810308b20714710808f035e072c716828d21661b2c85787f50ab201f400483c4a29b00a471280131c3e072c716828d1c6a040c8558daf07ca116435a8559229a38f28b0d1611c7545360098e1f005238940e581cd01d603a42a685530bc238ec9e58598a157453485551a587ba46128a6ce3508b2004c70f81c51c42023c0d780291c4a01b408181cb1c5a0a3485990af078e38da009ce3508b200a4712806d035e38dc0818013093a38e40e781c91c5a3884925828d011e42cc3b390af02ce36bc85583c787b6100c1ff8e3b229a38ba009ce35020611640148e2500da06bc06b87fd1b5e004c71681c71c42023c8d2923f216642bc1e383db011148fe8d28e35002638b40e78e390a36116408187fd1b5e38dc0148e25051e0a1c1408e3d1c4e38a491f83db07fe0f1c71790af0f3e11fc2d48cf8a47f38d422c81030ffa22bc6d751a59c6a116408187fd1b5e38dc0148e2501ae4692009ce3508b2040c3fe8daf1c6e00a471280d7051a004c8d2c553264238ea855c0d70111423e8478080a147072c83dc1671c3d231e8eb8e2e8ed300a471281af039a073c70f93611c59088e5308e3282b3072c0e390a31c3d00a67df802901ae42ac71d815902bb088c71e415b8ada08c20acce1f01d20564118815b0ad20574371c1671b5d057671d82ef1d0d056606b8021201e00a670f8daf01f6059c3718e3d02b607cc0fd8e231c4e010403d86c70d9e1bc43a480291c5a05743b488c6805306bc0e3802924960562371cdaf02ce03ec0d7926520f6000c00280410ece388c142828b0dc638a491f8e26a0f7059c07d81af20f601ec006927ca0f71fd403481af01f6426c83d8e210522071c716518381d6035c6eec3f91bba0212855c089080638da7fdc2b71c51056e07482310ad238eca738e310a9a06bc06b8e371ff636bc1f390ab1c7211947df8e1f093a056c85450ab839a073c0ae8e1e9ff738ec807916b00aa566c4de48c79c76231c71447f59c6e059c70f8e2b27f203ac93287f51c76059c70f8e2b0cb242ac71880fb035e01a40e58e2d05220714710808f216642bc7fd84ad07b60ff48d283c4a1570fdc2564ffb8a9a15648558e308feb38ac93287f51c4a059c7fd47f5851e) (ReplayFast.packedGroup 6 0x460648e3107ca003c71c80651c4200d40098093000638cc03e846d099a1094368850f084e1e8c28c847e801f003c7128011002e387c0e080c91c6212740328e21025e04b4063810f19c60fcc85280910126389c71985ab05e21892008ce2d019238c408780171c3e211437d87870dea003c71281c1093a01ac06383f3214a504c008400f819238c41e48e3d0ab2005c70f81c1093a031c08783f3001e42921e4c0171c3e07040648e31093a031c08783f301ce42921e3ce37078e021a073c0910126389c2d48e32819f476c4f583c880cb03247188985011e019471280171c3e06e40738e290202033c2a680c72051039e7f58e3d002e387c0dc808f019238c4063810f005a004c14c83f30fd254fc6d78e3502ce039a3f4cfeb1c7a005c70f81b9011e0324718806b018e115423784750dd238cc71c8e350f0e0e0c24e8edb0785033e0648e31130a38a40678e2d02023fac71e80171c3e06e404780c91c62031c08790a5093a05de8b98e38819f05dc0808feb1c7a019471280171c3e06e404780c91c6201ac0638027005a004c7aa86e10dce206c40e878b06f212747138e39019e03bc2d48e330706105c259872f0d060d8c19d417782023fac71e80651c4a005c70f81b9019238c4063810f002603b4152829f1c5a389c18487e9103a05dc23284b31c72176c28b502ba23a38ca7f5c0c91c62119c0328e250ab2005c70f81b9011e031c1f9902880cb00cc0328feb02024cec7144feb9eaa3fac14d82a1052a389c716881d1c513fae032909c9eab03244c28e3080cb3d5403246f98d321cba032c3f30a9a1be471d8569019238c471e8467002e05aca838e1f0372023c03580c7021e1ba48528787093a38e471b8feb1c524bb471a82cb05f636bc32c911d095a38cc1fe80649fd71be471d856919c3461c71e481d802e387c047806b0612113237cce2d019238c44c28017019205ac2c086f907e615c42a68e1f0372023c718806b018e043c01a801f004e00b40098ce30dce1ba406883790f0e40ac4228e3908ea38d41f183c5070638cc853868319c2145a37cd507113215e430f813087a7036c1e840c9806a03242398e351c7a38dc1e983d507ee567a1e9c0c91c6a38dc2398e3d079e38ac2f39160819300d41e8904b20561b341e98daf0192389437c8e291c6e0fc41fb881d1c5d1be60198feb052a423a064c3d31b5e412c81586cd0df242141ed80c70442438471480c91fd543861ed80c7214542ae4118e3aa147001c03f422181c6001e0038220a097005c70f904b019a06e4710812d025e38d47f58e29006a338c1ec91192429412e00b8e1f021e42f41e986e29fd7005c70f806b018e00d47f58295052e0a4c7128e2d1c4e06fc048904b07e642ca7f5c0171c3e031c0878035004e00b40098ce301de54fc0788e351b5e059c0d990bd0ece40ac04780030d9a388403e812d025e0f6c1f78feb1c75423e9328e3d0aee08c2825c72522b2259a40ed1c71c751fa6380872503da088200bc0170fd238f41518e25103a252614f907f1c4d207600b87e91c7a0a8c71281271c420a94716829f1c4e0c240f680c7211d1fa600b91871c520a4c14a8e271c4a1fa4391881d0a9a259a40ec7e90e46005c8c38e29052a38941498e2703da20744a48e30903b005c076803507b11fa60938e21002e461c71482971c5a0a4c7138309052a38940f680c72095118e719854d14c1005e00b959d1c59033e22a847308ea11bc7188e3908c638ca00bcfbf1c4a01b40938e21011e031c0dd80cf07e6005c22a847308ea11bc3748e311c7238cc3c78463896e207200bc0cf07e6049c71081bb1f7e3894047812b0252031c0098ce308c6153488c8e312146389c3f485a91c7238cc23284b7002d428e06381ed0612259c847c723209742b411c47e98b4e16a42e986252b32428a231c0cf07e6049c7108fbf1c4a04ac094803508c61fa48478e328fd300d406787e912e238c41f981271c42023c06381bb1f7e389403681290256118c374878f070601b40098ce3082e12cc85186250b4e412a851c6930a2d1fa606783f3024e388404780c703763efc712806d006a04a409584630dd21e3c71c90a31c6612dc20b83830fd1428e710908f80da16a4825d4c11c4d118e2318e3908ca1fa64b88e3088c7338c4b88e3108c6117c71944638bc216943498624819f033c1f9c1031c69033e71e80cf024e388404780c703763efc712806d08c61ba43c786e70fd200d48258e39211e15642a88e311c7629841ea8e3307e638d425b8f5b1c5d423e34280c723cd412e231803522fa38c47df8e250ab2049c710808f018e06ec814446388ce118cad040cf8c9204ac0948ce30a6e1892063d04b1c7a423c71880c7019e043c0098ce30596428c2a685690ba6175420a8e3b0256123470f85171c72211437d878721520f8c71a50a3818e09f484ec0330461412e148904b1c59423e0638405018e00d414890f91c79412e7aa80c69db70f949858dae9033206470f4707846210562b894fe818f38941438e27051a38b40638315211e0a3c71e8013082a38e434c8783091a145a20ace25050e389c1478e3d0b5238cc1468e2d018e0c547108307211e38d4067810f096e466c383878f082e10541c1925f1c62475c71b40c79c4a0a047148013005a09f4847953f1b5e0a34716802701de)) (q (ReplayFast.packedGroup 6 0x38940f6809108b205646d78017050204040348769210d033e00b80cf0546338208dd0af05b5033e71a8017054e033c8af8e3a819f005c06785692429033e0678e31002e0a9c0098c27046207ec97740cf8ada056a00bc1591b5e38a41108e35020638a40678077002e004c715815d0f02046c22a847108d611cc7118e391c6638f40f3809326260a3c842829320e905767158e35020638a40678077002e057471d81591b5e01a40098e2701220a1c4b38725210a097411480ef08aa11c43738e390527392c97e8e1e8453026c11488bc84bb389c048810302b236bc0348299052e38f471687f5100d08a62b185670b69046e1498e28819f046c7188017002638d41148e33019e389c04c8781225238941e480731c3e05646d781b30d760a3417a40cf9c62005c0ac8daf1c6a08a4719911d0f0a421406789671c49033e11982290236057471d80131262033c2da42299c6238d422c81591b5e040c08d80690026026c8948e2504ba0f2471382bb22620a5c71e8e2d0fea08a21e4c01326621e0212ec11b0026026c8948e251c62005c12e8e3d2b4e11640ac8daf020601a4715836b1c5a1fd4a09872512cd08a6a0987250451046e71880ed0576115400b81591b5e09d471280fb1c6a097471e847508de046c71c8e33215e024c8ff82f5a06a38b212ec28f02b236bc0818798823705646d7846f205638d2004c159001236ba014c11b0d8d005e0ae8e3b002e44c471e82751c4a1564718854d0051005e13a8e250a9a057471d8017232238f42ac8e310053165c0ae90aa802f057471d82f5002e208c718401785ea0f6c0ae82751c4a38d4081824b1c7605646d7800f0026156422c80291c7a38e41e48e270b5209747198e23008201fc363877d1156127400b43c99c72040c0ac8daf00d2024414381ed206a38b40e190c085eb05742a685971c7508460f38041224e084438f86ce82bb05646d7815d04430884712427582b208846d7415d82ba086c00985510aa638f4718829904e905760ae82f511710f1e112833b8082423217ace2b02ba0bd407290fa85eb1604a8e42ed8f0e1b4489342e7a09e08c20aec15d043605646d78013053238d4077810308aa11cc2378e311c6644743c2908505da47440208e2324f60b9c71242ed843638d40ac8daf08de38cc2398e31223a1e1c3688785210a11d471c845507de040c1738e250aea0bb47df907b00f90bb60ac8daf001e338c0028043008238bc71181f3248a0bb440c42e782b20bd46d7415982b2153420283c705ce38a20acc1591c760fcc1e48e3102b238ec2b28e250aa63a1c173c3c91c620cec71e81591c76086c038801305320b9c71a80ef1c66040c22c83e308ea0e0c71c83c50a3642bc3cf847f24be15be02b900e8acb0f24718833b1c7a056471d8013054653642028e35145a17c47fd440582b238ec1f9c10b1d0d0f2619d8e3d0dbe38a41e3c1591d050cee19d8e3485270a4c92e43bd850a42ca19dc1592b3d0bbe0f992b482b30bbc71e81591c620fec9b6829b8046021a0acd35d1c524c6c71a810300ca387c0d9806b08b238dc201833b0ef6542c71783dd114642cc857829b05b60564712433b9c6e100c4d88e351c6e100c1ee950b1c5d0bbe9ae8cd685cf11bc14c953e85b711641ee914a85371164044916b010e0364717802107ba0df4118854d0789089e7188e250536388c113921485370a04037810308aa036c2f58e3d08de11d47198e3901263b6c6728a150dce1e242a990850d8e38ec71b90a3235a36ba113c28108de38cc23a8e391db6024c0818455200e36bc02081b7120107ee71e846f1c6611d471c809300de040c22a81f303f6388c713827f14fe1b9c399924082b7231c0ad42219c6a002671582e505be0b9c16d8e1f001238b20fec2810d961c9411040e785020404034854d1d163ad471987890ade117471d85671c79033e151856925dd03261c28ce6818f171c15b4065801e07f2013c5c504f5005e0b08e1e802306dc93a400f819238c44c28e35004e38f407383f3001e004471280c91c62005c70f806b018e007c0d987fd216636bc85783c6804f032471880111c4a15641f9800f002e387c06381b3019d003e1f980171c3e06cc0328e2d001e38e411380271c7a039c23a86992a9e0a6a032c0c91c62005c70f8e370022389403580c7004e38f407390b30d961c9414d8553077a38ec9b890a300ca388a14dc0c7002240a47124065a07636ba013c227002238940648e31018e156481480c91c62004471285590b92003c71c80651c42009c01680130122024c45d8e271c6611b426680ef0e5e16ac9df4227802238940078e3900ca38840648e31002603b411380910126389c719829f099a38f428b85ab0ab24efc45d42278022389400b8e1f00d6031c8598725044e252471e4227819238c40638559044d00460078e3900220a6c7138091018e0a547148101002e387c03582a11c5a06fc374878f05de1b9c1bc80ed00260d8c0df85170d060cea177c0651c42032471884b3099a3fc471940119c6a005c70f8011079238f417786e287930194710812f025a00cc6718706802338d41f980171c3e031c08780111b5e06cc1778e3d01ce1d9a177c0651c4204bc00b8035003e009c016803319c608c4a71856505de309a008c0171c3e38d41f980c7021e004485081bf0809) (ReplayFast.packedGroup 6 0x375631691e09b5f1994a474ce78c564f82226c101089924e62e0893884b3170412c4025803a0092056c0ad2729339680e844e897b16b42d9847309791b7e26686de99c7017c82e4ce181ea565a1b6c06b037e1b9a1b4c36906da1a021f0c61b26fd0e661f083991f71335e9a08f8e89730e8c9a9442d890a2054a0287bf085a12e24a7c52f0792160c9e087688997188c30d94410996253a662c7150dea055a651c5cb25311036206915b0815323e2c892ce8fd316ec3f44c598606512262ac4e1228930ee92d864c8977121442b84bb10d704cca3e471f8c561c7a2f2c5e506c91c6e2e391f08d6f16f43ea44638276481a1ccc4631f890b164358df4841f3ba40b38e04826b079c0368253008e023439183990daa1c6c35b913f014a083c16285bb026a407a613c64705f2555417e4bff8c5218ac61d48298a5e4cdc414855c973316cc2d68b39853e178257dc091218129fe03083b2945b4ab44ba4a1585f60bf415082e6940b3b5c0b38dec922f18ac8fd46dd80920e9436e80a28fdb18b43fb866b0f961d543f647f18b82082c3ec874d0fdb55ec2a2452d8a5a17f495c85ae8e7318b439c468da54a47e21dec62d276d0c367498e511daa3cac797842b0d7108e611c867515f6281415281cf0d3228545168a7f065606b409084750e5e13348c4814d21b200849ce923c84732bec50282a5039e1a6450a8a2d14fe0cac0d68121026605ac04b832f08ea17242738193067e24dc1de86af22e61a0432485b70b8614a431282bf05d60b641bd82a70216545c11c8581042a0a9c35786810b6e146419f832f0d1a0c34a5089d3029a00ec4638aaf158e2cf41058916861b1604186868da0ee1a32186c5f50fde1fc43ac8805061a2ffc9c58c0c84734b3411c85f50fde1fb43ac8fe70d1a0c3456d4239a45e08e459d8ad724062cf211cc2390b162d0c5928b190cc64fb257dca1514fe0cac99e81ac94ff0a940e78699142a28b423a835f0306145a4e2c9c508491ff622c87fc94bf06cc0ef4a2d835254b49a84a1589be138c9bd4a058d32073c15284752316493c04b918f2a5a4aac26f90c291cf05a447349eb827204f452f45dd8c8a14142ee869a92031aa41ba48c7918e240458449d380c24f241d94985813a093c72a4949871e0f4248bcdeb1efa3b4a482cb9f172e0e8c5cc4901a4f2231c1ce8af8918f4dcc93c48bd922e22f409d813f13a522f65028139177922e635792ea885b10a421690f0914711849294845835201640d3482f8faa180c2a14823824206322c7cca5196916262c785830b122be22c7cafb0b1a2ce20adc58f02b52076281817c9037170c9ab4819806e092414f9366900f015404347f58b8a090c19282788fd311ec2f947998b76377a3c2c62d1ffd1dee9f388f1067e049c93f83008ed30e8c6ea47678c063fba399c67108a51cc619681a68e5316eca33471f827647ea383c13b027a292a0bbc1771cb639441268e568df701ac0378e788dd33b8c75281651bf91b8e64784ef19451b7e0e494768d6b072483545ab858e49222bac61b0c460bea2b2d4d90b5d158e357832b06e9118e1f083eb1c25105e321840593060bea1f9c5c52abe09cc2e492d28793120c1d18492877b073c28a43b98b8a090c2d942f5883e465a149c6650c563fd213ac5c729a50976310861905f108e62c589c08453052c37b422782422412110c101077907f6195837683f7014c8d1417782ee3d5c1288f1082ef094c1278f0a82df19c4784415d8206467a0adcc5918a9056602e8e7c819f178423785b2819b01940034017812a0c9c00b4065821209849334017816e53da009c41b001f170c8e24007802e001c13a8e2480130c54936923d20d6137c5a440079c56019470f81591b5e059c00380f1019a388c0208009051a38b41408e2906d60a1c713800f00260ad412f909b1c420c54936931520d50336004828d1c5a0a04714836b050e540200bc00702b20432004c00900ca387c0ac8daf02ce019470f800701e205646d781b30e5100267128e3502b2001c004810c800f033471a80071c6201dc00b80651c3e06fc0dc81c11c5a388471c809723164852066ce35019a001c7188017019e389414081591b5e04040ad8e2f00860fac4808eb50126118a0adc15d1c4e026406680071c6201dc00b80cf1c4a0a040ac8daf020201a4009838502b642cc0498e3308d603bc14f8e3d02de153475a83db203905be0038e31012638cc23580cf1c4a468445d85511c75056e0038e3102b60f4471a80071c62005c239921482bb38d406680071c62005c0678e25050205646d7810100d2024466290b30a9a1b2c0738e2f070a056c986921482b705646d78017019e38941ed81fc81cf010c1f59126819b38dc0668e3908b638d2066c0071c6210e47178e3502b236bc02180cd000e38c400b80cf1c4a115c1f591271c661b1c0738a60800f38d41dc8017019e389414081591b5e04040098ebf044e0f9422c8e3d0d6a15340ad8e2701320a7c07780731c3e0574417806921662404392800682bb06fc0bb8e2c82b7033c71281591b5e005c140845902020f9435a854d1d7e38f41dc822703da056c71682a502ba05dc70f919d012e026c7108e33070607f4398878d047205bc20b4177838205da0aec0cf1c4a07b4048845902b236bc00b8281020201a4843415b819e))) (q (q (ReplayFast.packedGroup 6 0x103c9d34a69865613947a74a35956a2bd499689b093f3170c76948a58b8e02ec13c489b97fe046c9d9488f9c6e4ec243ec5d92731204631a87e78b72193a2e8c243283e0ee217ac2f5062a472a17ac5c3083e0bd42d8853722e5164e8f587510c3e1f9a08dc6630236181c61f8ba318924a844fc44af88ea1452253c327265d046e2e8889b0a0212bc43e811b182229ac0ea8c388237046c40888e10ba61744447887d1136142c28485010c7e1a9445284af0c0e181451a8593094e29ca51acb8b173a0754521487d913650e444747e789ba107c17a952909a9174608d93eb111d129e00d888f0c0e21f45368a4314e2129c0779295129e28d4103904f14d1164e09f92a2894f181c5218a7116fa4a520adcc3d2932315a08dcb9b094e226c331815b0a9a191429b85d3103636a41d68d831b361174408869d1af219bc14891c50ba240743f3811b1b19056e0ad85931b492fae00d90a71df200e25cdc89b0d4e14049ef888e96fb290c1058a7093e318944ecc01b217125862f483649277174c08e48ed89ba44d2460c35511c122961ab85db0d39226e3328607188230dc4f892a1173520461aa888e895f223c2fd86690cca1aa41918345113612bc28088c118a2191c34e85c90ba6313c2c38961187512be44794490606223c1a288a50d5212bc6d2859320062042460cc59111d22964478345114a1aa43228810914b056c2c084a91061228609f8a689137223c35493de9123510430d84db2665223e3338b7d0cce181c4ec8bed25422faa36dc315031d08d6023825103d2028436d8234907353740b0401b9072006c181888f1072417c00d488fa1f620e21d2c37d074920e6460889110724ff445248678d5e0cac1bd449f827a127a430ce010a3637f242cc5c50b5d213e0b3816319851f5e332864e81cb129482f40d5a7824e0a03bc3270fad01d684c86c701c5019e08c806680e711641e1407189661092033c4b302e500ae24184968037019c450801b109e00ac25288c0805700ac03b80710816536a015c84f118201d444d862f0cae20e4039888f005622a40e8886680e7039406a82bb00e620e2015c02b29b5214e321865a80e7226c0398071055a37ca427c0750c960c12420c32d0176171c13d48338d4e51ba25cc5bf09710f862df852f204101d699c885300ea4ce44204075a672213c1f0889b11da006c0a0813f07b614644308859090601d441980fb00fa1b3449ac717036e077a419c07700e601c46eb849d1bf101d67f2880d0ee220043d886370a32128c03a83650366040466281de80eb01d4039883291db4eec1f0933910c1213e427813307c224ec47693bb1269213e03980710dee213a1f0c07500e60f84a91941d1fae402c87dd0fb2672213a87dc4a5003540de297945a9f9314bc2c185429c2b0b1c90449878c524eba18bd1bb024e0714a0d42038c4a0c5c10148db91b638644c38fc891b740dc46d8e1499cf339c16986070c1a4eaa3f2c42b0fc943e60f784e50cfa114a870d429157d43460cb8195000d430e33981a6a18339c48e68ec6a163066c73250ab8cda19e41bd4e4d9c9a162c9bb4e4da6ea2bf21fac24d1c990f4e1c283f507a523161ef88c49f9f3f0c7e783dd1fa542a6218804907ba0df416d956d074d1d8e264846d07251bce3798777074d10ee1d1843a88cf0df40378467216106ee0dd911106121d8c37f8174982f121c60b50a3a146143a2efc6a70bbd429e246848b007142962e3900c889b024c22650a38a2e1a9c34e50a18bd23d8a84ecaad055a2bb284dc5eb1f65423e08f90d0a10f139c21b507b8cca559a83bc44523a941d61dc846f23d1417602d8218a09f02cc3fa4c0d8cc6199c606504b8b7e0c3a11bc1ed050e08da766c1b103663b3281ac3250486447a815c62d027e374239ac0990e69401e047911291eb071c18988f492a70f944a94ffba80232c27fac32306313fc6a3f8ac69d033a040034cbb9976160c65c4fef9fde068a03dc03f01f605a403d4fefa62a06427f5c06322713f16048827f216512661d184990ed13efe30e86210af53df6227931108913d5e1968a309eab16ec4094f2b8c8e14049bc4f0b8cca199c5c14f098c5216e429a4ee98392063a76dc47b0bf10876313821c9dab103c769c5d323893afe23784249d6b02541384a838b7616e463849c7846249fc14a827091fb23f44e38a8302722f02749c5b90b762fca528c16d28d6432a4e5c57505420f823a3c101055e1d1c0f14993a1fe264c4e549d587b601fa42bd32b10ad26964d28a51027604e45df49a5940e269409f89d49d17199c8694e879dce3b4429f8ede9743162c5d04e838b164d3273cc1390e3e183480f4e5b8c42285272bc62b0c5a2ae25e9c5b9161129ee53d93e518c5276e5e98a4d03aa2e4a4c9c9db14ae04f44c949db827e04e44ed4e4b8b7227fa720c28d05123cca71ecc8727ca2a5a174c6210c3a15ec174869c9c7732946554ce18362338271cc5bd28c538de2df94029053160c414477b85961dea473c1b111cd38d623290a89c6718ec9fa48db87c6236a718c0912a8538be07e80809c5b0cac9ce4e2b88be4d3a714c4292b51389e22c91a49c4b14dcaa34e2381e64b12710c0dd2a11387e01e953c90cb06544324025806200922eec6a70bb9384e0468e40832307140c84df580e254626f5c2cb29bd) (ReplayFast.packedGroup 6 0x4bc46f65113872e34a260ad4a51829444605d91f293ff27fc03b8a0ea213189c3ea49eb88060fdc1fe8df11ec256147af49cf80ee30024d0d2f125ca06b24cac99513d627824c8c9cf132106164d093d326923082016c02d0309140e26d8502a1ff0ca4a5d47678bf61d9a876c3db21d937be0818dee8ffb03ec3fe46db838e1b6a7e4c5b91f91174619285d099431a9c65050fb862a556a20bc303082d20be314882e8013071c004478388ea1e0a61fc095187d0eee02383ba8ecf19a43b34985854e2612878c10129d505760db815ca1db0fbcab950e58b8a563a6f7c1b72a892e8e33392a6847f37bc11f4a4ba8962e8a4d0ca631342076454649919322292a4fdc3a1073e27ea71cc80d0ee2202436082ad258e38e260bc2ad21c9305660b8c14a19b138ca7e81212a59175e1cb85d69c230c9c0d642bd84ce0af2646caa1055a2b825a0d12d26492bc66468b408477061c11d84d50c4653ba11dc18709ad06161928035003e2e8c578823b030a03ba64ad4f50a1d1b8e37184eb192938262e490cc92bf1cbc29344ed89da257c70483e91c2142e63198688a14f052c003505b912a2a622d5c9830b560c02827c97122fa1a6a826cba106520dda818c12b05f5017e02d805f035940860748838a007138c357904c988b31142684d8d8cde36327fac125299d3f5e255840c8a07140c2934f8787ce0f8c6e64565a4fe1592509ca6503a207545094f8589d232ca650c64706ba141c34f45858b0a2cf25a0cffb194116162c28b409e9f187c2684ef986564c5273ec4ef1641397ea118abc9cbb035ca2e4e47a41e20926f9c4d10cee189253dca7b176536a61ad80ee86a70d441a980ee9b4b0e14a1d4d9b84e6417413b4d8d8cf614aa00cc58b0031360e94d8475128135e623a829901dd314633392c0916b081ca1048b3890e294200ccb21003228bc3258b15272e48ba03bc5bb2a95006600c864b164218dc03b8b3d2a1a26f45958b150ca248ba03bcb210c6e01dc58a864b137a48bc42ec651093e2caca488ad680ef2c845748b1510ba3f946bc8ad7065e0b1c193807720b62caa42ec3331af11fe627f842109a1006600c8b328703260c18041eb88ea30ca025c32f00ed0066628864b245e2c8456b82c10cce22d445985871fca2174401874d21922c540258fe510061e9c31b8627090604dc82187f9070207ac00c4c5198a2360c19f8d8d27cd360e6288ae91b36360c59e4d9b864e0d54a1b8d8d80ee05ac59590ed1641360e1638d7923f20cbc4018077270e1ee4595816b164232347234d79a3f220343b889611fd1338e3329496998b198c83740ad815a2d7a62cc11f05f90d261a480ee98af13bc9594c51962a192c91793e5145d313e192951a925b09d4694806312593136270852a98970cb405d84e50351312635781fc94d716e46ef45d789ca29aa2eac5d50bae03ba623c6292525310e1a283230c8e4a6c4a0955b11e130de23d9298982319142e986a297db017491c4b9f82f62e8253ad1b506e929be5378a7194e210ac2148e5c94e33e142188e5e94df39847cc842f1f0d29b614c837694874d54835850726f128d6835952c93f30c9c163835506b25254a3c49f7826648ca4cbc41f13f1229619688a4927744f413949059306069a448c1c7034d129e44884a718b228d2448c89115e51406280864727ce4a6c3bd85070319226e2dc8e78912328d42538891120a046c608889b188e27dc53a85b90e3f120c38f4905868a0c8c35489070b86185c3088ff506b2510434e801b016241a44e981ee912322442588a711137226c5f64891946a129c2808891120a166c72684ad0296265c49d8eca932f29d45218a6d14de265c31b8650920b1aa4483859b1c9a22862568da291232244253859b1c9a2e7c1d684ad02963f0c76583a3114224125cfc4e30d5212b42954891946a129c2808c57173e310c62686370ca227d2280c50111211cd62718c368037006c39a4c458036429a620c01b19c512f600d84bc802f006c00b415980360562006c01b001930fe00d95909867006cabb423f803608fa618c01b29c5144e00d851297ff006ca9c4ba3803651525d0c01b2a2d0d3600d834c972f006c73e434180360d025afc01b29792d7600d9234859b006c1664af1803651323c0c01b0f0129ce00d924e8d87006c361473f8036462a077c01b01dd00e600d8038894f2bcc56e84a70e7e288c0ea8af6939b4a7c991473f894e2e8439f85b9139a07444d849cd8236265c53693ed148524ee09f813b139923061928c328e7f1a943178a35173e1cfc2db85bb16be47c42708c308e7f046c4fa93ed1885129e5d0862f146a1a944838af90b720c9c5ff811b094e205433587ad0e7e23045cb8b5d041650d2460c11b0746261c5d185d31181129e5d0862f146a1a9461f890715f216e42e284a71276162457883a314e650146254c3f974228d419394cb06aa50cc2d088e0987b0e8c4f64c3993b247a2538c3ad186a056c5388c529867090ca194ba197fe304461985b915fa18dc08d93dd1742193a619c11b186530de353852a98674ecc6234c1198ae2fb65cf93fd13e92e8e61983c9188928d65798a3515952e7623d85bb21e12e6e2e3903097170d9411982a725a92df62e393cc94e70e8c2dc92130f9a1fbc21b94710fd129c623d8fbc94d70cb405d91b90356)) (q (ReplayFast.packedGroup 6 0x3bec782811921c638743ff9195034510363cc883312820a641a580190a024a6c19582b7222e0424480840d0b3228d481945998696191c19582c727ce46cc2d5440d8f320d2c00c8501065620cc4a08299056e042c084929b0c96137c7958ef9035206042ca84ab299e10342cc48338f32006428087d786961aa40fe45018f32189c28089410b922f4c419918d0fae1fdc32786c10c6a174c59a87e9161520ce3cc8501065217148f98099003a3f6a3ebc66720dd14063cc8833128217242808b630fae2a0ca178aa715361b049cf4a8396c6189c7e690e115622d9455b47d78f3220cc280929b1282191c325832311e24f9c87d87d71506082c870936503a626a2541cadb1a791f5e55b888f157114063cc834b10663cac5b185010fae50bc5518b53294d1f5e5b18abb0c6e1f5c55e48338f32189c41989410b922a0c5b18b3315ae2c245b2c667186d2b6e2e9859495074a6c4a086470c960c8c47893e721f6052c44084ab1a1d20ce3cc883316c60d2c79587e71cfe2a22419c7990a030d1428087e78ba620ca3e7ca5b23c22fe23ccc0190f9e1e643f38adb13ff199ca4247e7a31a2d923e7c79924262d9454187cf1c5a38f23e7ce8b18151e6631986630fce27fc59987991bbe319431984ef18ae178c3e74e2d8b8a477c3fa8e2d012a02d45cf834120ea18844ec817f241127fe909921513fe18cc91e8b01159a127c4d949ffa42a486c867880524262d9431385c5296a38b430a923505621fe46ef89ff0b7620769fe8c5c8ff34aac27187f9103948d62e290cf10061d641948c4904e60cbc1199234a47b433c4018663245948565b2921b255652d430b86132429486e9098a6b243548e69f28c5ca46b45bc56b522d8b7e506290dc79914f2478462e5213a4262b1a90ac5c51c5a477c3fa9075187e2e7a909c64b245e29ac9094b9f848617446f28c4f08de2e7a5d7c5cb175d484e916879917592d969099215158e0064a178b64a42b2cf4909c01924252db62c58aa896cb2d944478b6ca4272d8c6ef520fa3c22f62903c881131e4b0440142a5854a0dda04bc097013613528edc32b265d31e61939432988b2e5c6224bc5a066006a1c0c2c707020c6a544c64f0c6e18d45e28a8923b631e2901d17323f71d8c2d64e5b8c3e396a866d4c722020bda51ac4e3219a28d2115c22b230547ce357834b1b06328482651f1869624028f3c3fd0a55478609f92e3277219328edc13f04393b6e2dd8edaa39b199486951c78cce2b6a52cc66714b11d1e14183630e8d46fe33f827aa36b17ec9c951b3a4fe51928d6cc61013e2daa85ac4ed0812129a41ed16b2169037e06980df107942d633f867d09e6114a83fc4f3228209da11bd07f216a08da2ccc59918a6129a8d2c4ab27b1468e23d89b2954f2a7c3f48aa6a33f467c55345d98bb61764077506f959e2b5c8378acc857b016c15e51a18b7631aa8cfcaa31fbe2a925e9c5bb17a5466e2de85b915511a3e20f84dd2396135430f868f10350f861d183e096a719943338b52a323320c1d18c6c9b6716e46d9518f8b7a51b28c5d4810fa91036a57840c9977034c042415b9976056a644c8150fee1eb43e585490c1214bc24b8c889d0b191c17d91010d3d39167228e85000d39ee73d933ea31312c46e746a1a6aa41ac0e486a0831f063c0e381c90d3d37660b18dd893db27f44f65187808256aa746ce811d193d361c58f4ca1d7461c18d4fcf8032434a7e1c52f0abd3ee623a8b989c0f16e42de8b549b6716f45b94cab8b86315261ed5271ba52dde3318665195527d61d193c30ed1207640e80ee93e716f42dc8b7693df36cc4f98dd29393381c0b48eae8b3b27bc61e89f4891714f424544d78b7a16e44e4448b93b2167404c8fc28847060c26f848b0846135a70bc7f727b64a1c3e592d899534bc425881f0903314ec40c8ca89967036406d85e08b3b27642d3859d01be385a362c6630d891b8e3718cb2918b3f3c4628fbd07c63ee21e5c38d07962e627edd58d04e532ee65d8fdb190941be2c5888e853f170c8cb829f0b593f6e1ce83a118dd32ee1cf83a118c130d67ed8c348b0b161465d50258b8640327ecc5bb0b7231ba7e9c6ab0cbd392e2dd8e4a9ddf18a49ea4eb3942627a273fc6650cce3002653d0eb194d38ee2e5906e838307047804e178a763f0c81285e0995310748cb4c9d9c06059c7734b638b7a16ec5b146e38dc632a42748c9c99671b8c6594ca59fb2163e652858f1c7613a464f4e0d9dde0f7477a4db382d2059c73f4cf999f236cc7594de1806a0eca629ce0d18a60fa41f58e1c98a7385c1f68fd2986b30d423d8c5293e7058c6f049ed93da11ec4f9518793060bda4fec47d08f227f27cbd1871bd915468c485510aa63e5a8c4cf3b0a9e3d1a8c3cf3b07ca3cfa8c1c0cf0b5d0a7e14f8248a2cf3f0c80080cf0a7640927e1c5af0b62026c4ec4e0d9f863ef41f78e0c9e2b3c541f28f16a2c33c1c72982511e6515ae2b58948a2b7377c58d48db807e00f400344ed89da236a66bccd722b64d6c6fe515fa2f649a49cc515ba6960f746fb5159812a026c225514da68e3e8a2a1c62b0fee1f2c1d085430c124a1a24cc5830a5e12623e4c7c90c99452e1aa8f2aa27f53b40ca90caa27b16fc6ef4fe188f63f8289cc64d105f200c40287d9105d44a609985d6a24f026404a8278a23f) (q (ReplayFast.packedGroup 6 0x1e9c0b190629ba318b46e850058862401416d45658ace49a2115d27f04561592837c4570852207a826c313249124a6378877d093a11944948dbea08f010c07d807c83f351840fc4ca795e2329a81cc38f209d282e4f18a0aa0632a8c1568ae29cef03b48904de1803e37826dace7715d136c614b88e0995f36c465783e51b690f5e1eb83d501b654da7e9c6431fa531668b18f90844b089407995690e45051e808814716be316234dd17b24d21a6a6fbcde90a7e37da7fed14d1c013fe6323834b219a4a6a7d3c5f11f4d38f630d8e3c9d4719c49424e899e7611947a14e499d4a3a841ee8ea2997304c44f841ed80da07b2637c2ad15512bee4d482ad135d0a1e6378cb883db07b41438afa9c8b39146da83dd195f43447248e8899035394a6c88e0863349fca72831896fb13745be49cb93963202637cc6f195d3f863178fe0996f40c43124c6fa7ae31bc64c8fd9196e11ec27790469fc31a94454465d8c861aac32e4b9d8cca13a45ce4fdb89de3f2628e9227266d3ef65c981d913a12a160e88a84880b16f44c7431b858e101418d4fb9846251841734f4f972e113a795d4e922cd3be64e08eef966e074c5184ecf96d604fc51e4eb58b7204f448b93db090a0e5c1d18b2f20922c3274bc20b0e713a2e3318c47a50e18246234e8581660432740c32923e1152631485489cef2b841d08adc9b53441483c927705f603a40b04ca58cc6471a644c0071d02094c74b4c8393660e8c4da4c359b5226a23edc03305923a12258d0b71209056e258815b075a30d47de42d58c5216e43ea87db05aa2de42c18fc92322561c652820b19462dea16ac5b90c520b546449563074640e2503ca071906074c5404417858e0cfc20b93e69ca319bc33e837a9c1f360c287929a8837106c7074e478c8618bc71ec61f0c46554a1f0c62907c138ee31485b90fbd38763318e769c2f391c7194ddf858e4792651c66319451f7e31e85cb1bbd152670b86030c0a1f7c2a440d58c06181408d94090b1a03526efc4ef0d89329623d8b0c991731d41d18c8a97b7143465242d58c521fdc3e5922905aa2f6a6e2c50901dd1a3e2e191eb083e1a3a6d4c20b13552a0e314908885ab18a416a49fb93f62a0a1d5c5d52499025e1208096817302e41d590a499030d7c2ba4c778cc638ea632c0991d690ea62e1841d0752383a1d9c0570765316e27280b72729004e2ea8012986f170c80a85ad232e02c400d431f82fe0c7a347cfb90b5915fe05d832d0b8613944528841246606a411e824102420aec95d92f908a512be2bf832716e2187c257457f8b861394193857f27d22dc22bfc1830d1d025e26f910b012d0f2e2bf83f70af50b563ea82d51ddd0d661e683ca83d74ea474d41c189ca171c94b832b0d524e845cd861703823fe47fe80bb246654b40908c3726aa206c34c91ea83831aa41a28359288207ac34e41bd837a070476741bd837206f47724c438242533a61fd4cf22d930de9d0869f039241ac266844e973f2e7c81a4c1d87fa34a25d5d367249a091c01c434188360d025b8c41f295912be272841f10361d4411d84ae96cb047ca394b61806e4e8a5a9d4b3068121ae865886b217d2d4610a840c952f0e5c2a34a89840e2ee252cc66514b117463e992811e16082c5a942f5883e0ee42e8861f05e92a1e3318a798c52451a509cb81285e2d423e7c3a1260d1dbe3318665166114063b7850114f248e45d6476f881a14043e780190b762a1c4ed876f142618dc326864f0cce20243608a89272e07546404a89951a296c53d8fe114752a1e00c8a63183a2e4c31b864d10061e9c9cd8c18942714045438bc327ca31da3e7c501151200642dd876f152e2d8431b864d0c9e19943338a130d4e191c3e78e7f14f638e45b847cf803214048a587ce96c300645b08bc2952f00646ef8a87152e18dc32786650cce2a2c8a58a5a96c3087409f8c76951314042068b93003210342808a6323c230623e7c7cf170929ee1638bb89427377c6438a1317b129563538ca10c8e176434d93030a0a36a251ac3a3092d1dbe313876d0ede46d43e945018a022a2400c840d16ca29ec52a82c706aa47945b18a3516c22e340ea8baa94ab2a2452a45019512006452a82c70a022d8c51a8ab716c350bc10e813f16c128d651a8a448a031fd4872920923ca477c280801f038e0634a81907509fe10847a74a55803216e452a8c37043a04fc5f786670c9e18dc62d4c3796fe199ca4b8ba694ab3a2c52a4bb9a3ca41948ef4b65803229aa544ca89003216fca178c3716ca0d5416385fd074647945504a89986e2d942df8019081a17f41d18b8f148e0d5400c81d51772452c3f38bb70cca2a2261bc5bf003217f41d18c0b80323a2c5674beb8a6e30c25b2c5bf003217f41d1915a961712cc2884adb84660c2a2fec627227217f42fd9292954f198c3ea4a839bbe2b1a51ad42f146d27362dc89cc93f7377ca3f8fcc8b3b27ec2ce4a13827e087610e85fb0c0e371204fc20b013e39424e6c5bb1759264e09e89cc869f1a9c1a745038d5e140a4a9c6af0a4d2406314907a9067034c826443b8c5610ea3ccc3611425164e62193e6812f025c5f542f585ea164a2d5c45912a516660c989928a03042461f440d8f3255343cc8833003214043258595081a1aa41a58d832536064c1b0929d186647cc0e481cd0956) (ReplayFast.packedGroup 6 0x260c76b46b79a563a52347ca0103aa266a318c6292441168e68a86808b4306ac11991e289b7184c40d44cf93ee4ada263c6591ee912360c0848d2395025e2e2832d04f6452405a8096898b05a488744c3842a0ad478844bd944e2ae409c89b488a31e04759444f94e6006c851444da1e244da21ec6470c4910be3028607254510761978a4a880b060c70a43d98c5a1e1433582a70eaa48cc9c68840867f18b433385bb1eaa19ac3ab833e87770cbc34e83a98b920d8c2fb4371a46604cc865874b0e9a1d5c3b68b8b22dd0dbe3158ce6867f1d54435431981f6424a16acaa1254226a2143cbcb178612147f288030f4e1ee483191292085091e2668fc0848b0dfc21788a32916028a098c61f0c4204c2113c479077507be0f782271c1a3bda113c3df07c63bb20f7cef51de20fa477541878c6a40dc973415b99123a32066d019047102de259850c813f11d4293401398e64cdc63a400f80260064191800f02b6463419f84170b2a085420685c3013e34f478d913511721aa468180190c361864318868f0c9a14344018f310fb21b8c4ba8750813f004c8c68215081a170c20b800f0b2a006419188f1048e0b1c18c815b1cea4f9c19f809f226a22e435480cd05ee0c047a4836f0c3218c4347864d0a1a200c40287b9016e007c0bf812126ca061c4f78189986a26f20c3c595201e32cc2558188816f1a3c2e18627016e06340758b99081e061a0c4cfd50311061e3b786b7233d02de3478595030e02dc2558a651981061e0bd85c30b2a00e45d5841d19664aec1d484bd201e089c8c48ca9136103364c193e6813f004c00c832311e2091c163800f06320cfc6bd8d53051a027c3b2872512f9027e00c833f1af60c1c1b081b50671004e007918d082e004ca9a8595002f0854a998d3c80270c8c4788247058e003c18c815b231a0cfc20b80131bf6191c00b88b91df25244286858f2a6a165410a95331e61005e19f800f064623c412382c70632004c6fd864702b609148c684170cde16842e180170b2a54d41bb8065042a28c459d8aad158a027c5864017867e105ca488187042a1654a9a82870a1a163c5ed8f531e622de47f885591051004e19f8323058e43aa007c15b11e2463419f83230026005c00786750cda0854206837700ca113a007d18d0c9214dc00b8013019a056c4788247058e39d49f383230c4a04bc10a840d0b86003c0c680d71ef9003e00785c3025e05ec16a85d5007202c49e481ee85ab520c05b8ff508a1061e624895f056d005eaa68417019a061a009c0cd2a9a23c412282c71cea463419f8323082e005c16a907b01de0854009840d030d0b569f382c70a6e19243368625025e4bec066848e830f2ddc3bd401791e255342d180cd0a6e19240ad8245048e0b1c8c693e7067e0c8c06b80db030e19b431292fb07263f8c00b901703dd061e47885a9058e39d49f3833f0646105c340821505aa1cbc0c342d581b6035c191817f03fa0194a9f81ad27920534a6789c4830f085406b8823030e006416a8d3f1a7634c467d868511f90b560c393650312198c86792071a0906267f8920f190d061e10a89a5030d0336aa685370c9223c4163918d27ce0cfc20b94910312033420f85a91b82133c31282150a0226940a5818799f634147f88b3a819b19249f38189030e0b54a0d82c71cea23c4a48892f0c2a120429b954d02b609148c6833f0646105c183814b10720c6c066866f0d5e0dc48e284ab0aee0f644d28405110200644fd43d99d923b047568e9d0df63aec232844c819b14dc41c814b0d0244d42db82150a0226941bb91252a7e033429384ab1a22245c6e791ad13350b5632482c70a6e52440ad88f1231a0cfc19184170c4a19d4336821502960ddc032844f0a0226946858d0d000e10ac586415ba7ce0b1c0ad84c3098a131c16a86490a6e37ca16ac677231a056ca48859309b60c8c33888ed082e1654a9a8215029614044d28d1705aa2cea0adc671067e0c8c9f383d906ee23c4122918d056e042c33d867720064494483841702fe41ec163821516c610340ad843d0c9214dcaa6862516ee12041c991c51d6a15a4a0d4eb5882e0cfc191867120f6524c2bb8409072e4a1c58c477b96762c645628eb5138110f6338833f06460ddc0859125082e16547eb43d986460cfc9f3918d0ce241ec33b867b11e209141638e75082e164c9de818d10463f8c00f803517d61dec30c9089056e44940858b9907b21094270843d09560e642038dcf13614226191833f0ce20dda83dd11706ed38ce2e48fe89c2f19ac9ff864e9bc71d343d38de29bf70c8c6814de385a61834a074d03858e46cc1c04cbb865e377a653c62d0a69095644a923b04a9236e1f288da98df31bc5744c9b803a32ea61bc7550ec244fa611c66311fa340a46dc8db00f92dc607d80808e671b5c85782db0a9a16520f3c66f0e6504d60f381352add299653281ac95e343840ec88ea94cb06a40908a668f331004a85478194ca1e640e98c2284f319cc33782b521be1e0413c4adb812a026c22748279bf6380425b8de28f6700647e64751994e2bc464d47298b72462a379d2090c420ee2296c60b15b614b211dc32709be107c5b887510476187c61b44a189061ca20abc4830c7213bc7198e170d0e209441387a70f66418c250804d02ae0efc379507989de120c7198687104a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15ae00181292201132600186210c3a035c6a388391409104625984c8849f000c310861d0c4603646a3824b049e1042264cf5b1e7910461018f32874b37b44978b708323115c79e407b91e23a52001c0031e8100164118efc8007000c79f81911e76104472983a502163cd42648f39000a100c03d40059e7e10c449784a7000913261d283ff02163cd479f81911e7617ac7a385f10e5a3d12002cf3f08b224bc07880d71cba1cbc28c84b308fe1e7437f878b0daa13247158d2b000a3cf474a84cd11e2440c77e8ecd02e50e9620881911e76000c0eece531bda00f479f8459125e03c46a485cf021a099436b87010e2a1e343cf82a71c461b1c1d28f3903ba11fc670842708560cc677e952b1e7907760468f3f08b201bc0788d450a3240cc25984c9085610cc79e84cd1dfa065c0d881dd02ea1e241989556899303c406b8d2b014638ac4af43a59c461b243bb86c70efa00f421891b11c4e34ac1d285bd106d1046001892f020e04246f68f3504ca38bc363877d00060644083826507a63ce40848f351bda3cfc79d845900de24bc2f585f11e8e3d141fe84011e6e45cc2a6911d24323cf2200c32f06c643c41b9892087a7042479a81071bda3cfc79d845900de24bc0788043238201f42a686c70d961dcc2f58f4722e63cdc0da94131c521b947994265905237b20c8c0031e7e036c6a381911e8a099472981090be23cd2132cd4701b6000c0c88f4508723ce479f843104ca3cd40858ded07a6179c7a3840128ea1a4c80044019e723cfc218809d000624bc0788d47223215cc2008f3d08ae11fc28c8e5d0d320be21e9c79f0f3a1b2c36a83d30d6d10062648763204a40ca132c0031e7e351c06d807b03230fdc2b5917a80073cfc7a1851b000501ee2f88f4480073d0c03d8f3b0006394c046806f1e7e116c49780f1036e06440ae90b30f36173c23f8ded084e10ac218810b1e7a3ce479a80570be23d1420092168323099479f845b125e1a546f6810b1e6a0a0c13f8f371e661d943cf879d215e1e2c2d48f3d070610ac45588a30822127477e84b31dae0c540c84765925e3cfc078847f08561b962d48f3c8d2b06dc13285c91e7e116c49780f101b635146a485cf0f3e1f1423f8427085610cc2188f3d1e724c142d484b31c8213f4a4d84fa8b9f01e449780d70d2910f6a678f3884cb3cfc22d892f01e2099479e8383085611fc7a8879c84cb3d1c1328f35021601bc2e7843c8d2b1b2c3c045cf84ca3cd40db810b1bda3cfc22d892f01e2036c2e685cf200a3ce434a879f0f8a11fc27e842709664c1234ac92f01ae42bc3658e351c461d9476b443d811a3cfc49780d702ba1b1c40d42658bd63cfa001c07b1e763d0c79f81091e6a000c13283c38bd63d1a132cf3d020e37b479f8f430786099479c43c3a0de1e743c58e2884cb3cf40db81091e6a041c6f68f3f125e0994799827f0d7615342f88cb31e8a3d041fe84a684cb017479e81091e6a041c6f68f3f07860994209cded230e3c1a1e1c383012601bc79f845b125e035c6a386c70efa43c488e83c31e6e153424e8cb31dae1a542d38838819716a47a34003836e042479a806f1e7e116c49780f1000611fc2f885eb084e3d147a385a91e663f1420990af0195104e1be8f391e8201741fe9216819724bc79f81091e6a17ac7a3845b01e211fc21385a5036e041c6f680db1a8e1fac2a685a919663ccc3418e310f8e13f425983930879000e0838ded00de3cfc22d892f01e21e6c0018109082501ee7a189fb00f63cf40658e5302121b9479a40cb9e8627ec03d8f3d019637b408584139e6a0a1413f88411e8d032e065892f01e2104c74a8169033645dc71144139e7e116c49780f101b60f4c36887a312f90f4e03c892f01ae0f4c711407b9e7e116c49780d708261e7c3ce86cb0f161b5403d8f350212042c7298ded085634ac3b78e2287a742dc502407b925e3cfc141827f1e6e3ccc03d8e5314023ce470f83d31bd928067ad90c5096612dc0c986db1df901ee49781071bda38bc03d8a0522f23a52209c92f1e7e03c423f842b0852394c79c81091e6a0a1420949fb9e7e3d0c0058e53020e04246f68f3513f617ac2f886e51e8e3d1479e80c920de3ce24fdcded00d23cfc22d892f01e21e6c001c003200e25dc502400380d21e7c3cd86cb02ba000c03e46e59e7e17ac2f88f470dca3d124e2d00712ef260c77e44138be23d1c0648f448017023479f8f4308b627143b9815d001625dc79e842b082525de0348ded203a29841fc83fb0a4a3d14809801912ed27164978f3f01e2036c3cd897d88fe10c479c8975a3ae3d02497c92f1e8101ae0358ed692bf3a544788f3c925f3cfc06d892f12be3d141f4897492bf24bc1ed8565125e036c7a3895f12eb475c79c495f9e7e0fac6f6810b0bd63cd2497c3db1e7e03c47cb8f3b0216041c037845907ba0f8c79a8e531e723d14046895f0daa1cb47a382850ea31d44370472d82163cd479f8459020e394c4af86d30ee6015c4ba872d1de63cf2396c10b1e6a16a4799892f0e5a49024bac9751e7d257e02b895f12eb109c21592171e79257e052892fa0763c1a109c24b049e084c79948f18326065c77e81211f6d21062d48f32905328140b491031d29206e6f687819c461dee502876582d21d923b7ca050ecb42dc74a4751836206cc37dcefd0dc7) (ReplayFast.packedGroup 6 0xfc479d83ff1bda0ff408183db00061ff424e84ab1e864114083850d096606cc0c987032a5e310c77e4123819a0fc479d83ff1bda0ff4030810307b600040a49301021e049408f8efd1d9a3b5c3fe849d09563d0c822850d0966048c3818173032e394c8ea843f23b1048e6f68003020f1b3404040dd8206000c0008ded00d2010cab289630d8e1b341b0871703be11dc3c4827d05560aec79a40cd89523d02024c12502460e146a38048814f44346f640a18b9a3d1a041c3f11e81012681383d4800b0fe47a040038002000c6f680051dae058c8868e94808f0004807400988621b72002c983000637b4000800500123d02005c0010013464c8b58f391dfa3a540ca91011e8600241ed83f91e7e3a24081851b00ce13cc729400980020222002c0031bda00040414003800601e47a0826502d23a5450280050012052c0e5819301d63bf47a1811f01f6533c79c804329a20be40be8643279246ac2558e532a82403412284251e79002603c877a800b01e44c18a04800701e47a082651e8605a474a8a05023e03ec6a386230c3a18840028e53007a0bac16382c91e6e533c79c800b008e3cec744902112ee00f47a181b701f6065c1228f3d1e6e00f47a18069001201247998e410005012604682490b52092c7a380a105221af2023c11f1a8e05844c180dd1dfa065c1228f3d071a298480e8c4107963c1c2d482351e65002e08f94cf1e720fac79f4009887a3cdc01e808d00d200048c2877f215e1b5485980a10506092c15b8f34800b01e40b48e9505fe2812001c309011e0cf4184808f02ea06ec38184f88003034c001861d0002394c0838ded000a064c00481691d2a01640a340098002394c0838ded00d2042479a80091e8606dc79f851b0016116c001892f01e2035c0248f33008e092c5b887470d8e1b3479b8717209a078c77e82ab200d012603481b708b63f143658b70808f000472981071bda01a40848f3500123d0c0db8f3f0a36116c00186210c3a188c07880d91a8e0804124820306223bf479b808f06c61c9a002c0010092394a000c0091e863cfc28d845b125e03c404680cd08fe1e743cd87a10daa1c5c0028def01460004023803d02ba3c1c6f691411e6a0aa40534005825a3a5400580d70326065c00240cd9e7e10c40668f38825b3cfc0048f430a36116c49780f1008a066c0338f39019a436c05140cd80163cfc06d842708564c1479e406ba1de46c2005c4b3001601ac77e80cd032e394a066c003096601ac77e800b0326065474a812313ad01ae00581930006035c09682c70315002e0248e531e7e00247a1845b000624bc078851b036e002c79b82eb1dae019c79c806b09f61f143b586f50e3248340ef8e95140a01ee1108f4080d700247a180db093a25d479d40678862436c862400b80123d0c0db8f3f0a360124729800301e2035c00581df1bde0d8c79a810b140a04a40b0400b80123d0c0db8f3f0a36023422d892f01e21c4c38c87c30f4613f423f868508563d1c79e85a91c82002c3c4806f1e75012679f80091e86116c00180f1020e04246f68f3500d201241758f3706c60a0c6f789c50e25012679f80091e86146c08380f11dae281452f87150d960e92004c003125e3cfc078815900123ce40338ded0992411c02186c70d921b3437e86d50e2e01ec77e8049218a258c0ef8e530a3204248198f3509660d8c0b98f3702320542024c06b1ca601ec77e81951d2a000c091804913ad01ee0048f39125e019c2648ded208e1b1c3b9804900063cfc06b812d031a3704208406b80123ce44978067099237b482386c70ee601240018f3f01ae065c03d8efd1e7a04b40c684b31eb5019e0248003020e394c033819703363bf474a812d00a6053a033c0091e723cfc0838e5302163cd4024800302b2431436986fd0bd63d1c03582eb11ea1be476b80671df901ae001861d219901260048f39125e3cfc0358efd03ba042c0838f351ca65504024843120d217ac7a380cd1e6e0dcc1b182831246303c39084591e820fe479d41dd80d63bf40c980091e72000c0ac892f1e7e03c46f684c9208e010c81f86c70d9a258c72986fd0e2e04240ef8f350a320d8c8198f3709660bac0b981191dad01ae0c980091e72000c0ac86210c3a188c4978f3f01e203646a3806b1bda13240349047207e1b2c729810907a602bc0588f3504064bdc7998f3d08ae3f12035c19300123ce400181590c42187479f80f101ae351c08581071e6a394c0248431218a093c36c87170bd63d1c0668f3706c60a0c0f08477107201ac8414009800605644978f3f01e200246f6810b020e015c79a8e53011a3d0421c83ff1e7601bc22c81dd03ee088474a81a3008a093c05086d308021e2479b828504723d1a110c3ff25c907de0048ded00ae041c7298f4103ba0ffc4978a2283bb064c0cb819b1dfa4c0474a4159836a06cc79b815185d63b5a004c0091e8101ee0cd807a801315ac76b81b300f201a40018f3f01e210e479d845903ba042402e8f3503ee1b2c7e28f3304020024049808f1e7a3bf409681588013000c03c84391e7607740848f3500d215ac76b81b31e7e1164078805d03ee1b2c7e28f330402188c06b85731e6e08847a383110f0604b40a8800883ef01e40018f3f082607dc10c457380f210e479d81dd02123cd479f8459099201a487886c70749)) (q (ReplayFast.packedGroup 6 0x11c74a901d00a20f6c1fc83f714c23bf46f688e70966005428c8e250a1901460e4807a805b011c74a802d1dfa06540d88113011e0164028803d1e7e109c02b8f390136000c0008d451a92029c13e80ef039e3cdc14880cb1c81029e1ee845906fa01bc081804d0f1242cc84a86eb0eea42bc0a183a705b60824394402d80b200f422184411e82351c01681a10d02148436f402d80a2000404d8059039203bc2668dc11dd2007c05e802d06ae145a02cc03d1e7e015c79c83dd08b2040c21380471d2a000c7a180a7036e146c0ef847f032a1e7c77e90af0106389a028c03d1e7e015c79c83dd08b2040c21380471d2a000c23684191e86029c0db851b03be11fc0c981950f363bf449493bd1dad00f602b8f39008e3a5400180011e7e040c01e80eb08aa11ac236846f1e763d0c0538f47036e146c0ef8193032a46f405f8efd1bda007cab291c1031a1b1c25987c30b9613f201ec0591e7e3d040238e95010a00f479d8511203a4bdc25983f91dfa239c6f6403d80b23d046a380c31bda46f49f7832d007a148428f83b6807b030c6f693ef237a064c0288f3f08b201bc02c8103008e3a5436f8efd0e62044c26f850f039e3cdc84b8f330b5249bc01e40c39e7e116402b8f3906fa01bc042805909ce040c0238e95009a103c0018d451a9255948e086c70efa1bf4713863d0186146436f8efd011e044c0d881950dda05cc8a186b32856121c16085330ff5030e0018f3f00ae3ce4ab286cd0e2e1164037805902063d0404d80471d2a000406e80ef04fa030c77e86df099a091c2908517006a008c1ca85d90d4247a406040c3811e06c40ca831880b33cfc08180571e72011c74a8003000235146a48f4308b606dc28d80a703be064c0ca91bd017e030c77e8ded00460facab28081084a11fc36384b31eaa1df43e184fd1fce016479d892905b63b5c9358cbb2375016679f80571e723d0402c81c7038a0bda053c0571e723d0400187150d9655946f680a704463cea053c713010a000c02b8f390e2a1b2cab28ded215e3d0c7a080471c4e020c494800b80163b5a042c0571e720f6c1ee901d1e75015e0238e951346012672980458336002201ec3c31e690056238838d0a22109c04d80471d2a000480e917d07b6005406e81c9039e1c4c38c8efd1e6e1e8c0ca81711e7e3ccc2d4847f08ba3d1a00ac53701de143c28b83ab14e6177a004c003001200f403180571bda005479a821324a1005602b80090092092c00a83db1f2e0e1489283d0802b015c6f68009008e3a5400a81131dfa3cfc0228003014e109c2158f3d070e091c0768f4280af002401e8063010900f6004803d00ae0216000808507fe3d0201ec101007a01266f680471d2a00540888ed702263bf40e2810f00120274001881707b63e5c1c283d507a219248928e7728360c5c1968fee802b00547a0403d84960274000810124ce458200acf3f01f2011c74a8045000600546f6803d1e7a495470586d6807b00546f680091e7e03e40238e95008a027400181071e763e5c46d86c70d921bf484581451e7e000c0238e95008a029c2198009072e03b401e8f430a321b7ca0288651df900568b580099e7e02740018f3900120f6c1ee8f3b203a112c02489fc80133cfc79c90c50dae1bbc001903f1bda011c74a80451a923d040048491002a050c0918f3b07f2049602484a88247431436b8779215e1b4c218808d00de0df471382db074e1acc31e82090b0616e41618a82802b011c74a811102261bea004d0c50dae1bbc07c8045001200540a2410787e24072080cded1e0e000ca558f3481db011c74a819b0a3600f2063c101225d020e24e86e28093012479f8385010650ec7a383d108e203b400085eb1e6a041c1d684e1018e3392083c38500ba0ebc2708953057503760238e95000607340e48ed71dfa065452f40498a323cfc0238e9500063ce47a080dd035e041c6f6956501fe028c3668f3d0e2e40741fb804908b63d0c0e48efd032a077a024cf4500063cfc6f695650da21e8c28c80a31e7a207c2f884271e6a0124288410781d600046ee40dd9e823ce428c8f3f000201646f683f901110166001800101463cf404d901d14c20fdc02c8f448147559488a906e80f711c480e8a61099a0fdc712851680b3179c2ea8f468093140c86f40478296028c28c8003032603747298059033e3bf40d880491e723cfc08181df0e2a1b2cab280471bd9012606e8e53033e3bf40d88193014614640018f3f0206077c38a86cb009201ec6f68f9716e1012600080491dba37b2024c0dd1ca6067c77e81b10146146400181931e7e040c0ef87150d9601245b840f3884e10fc0c8847e80930e1406e8e531e7e016404a83db07de3d1402488790071037605184e30326146404e80dd1e72041c6f68f3f007a0f6c0918f970cde0e1467283b0807b03cc0018e23007a1b3449a8f428247138c29592e108723e5a083c0dd00f63ce206ec0f50326028c28c80011e8203740fd95111e7e3cec1ed845900cd03760c980031bda40fc79f40a79c4603cc8cc40a3814e3d0201ec103000600f471186c90d9a1b5438b80a324aa338421383308103040c00180810f3d03366f6800301031b2c04040a79e7e0004053814b0006041c79c8079019a0f6c0c9903f1ca6067c77e808f03620372083c123020e21d476b4107819a) (ReplayFast.packedGroup 6 0x542c2294107a542181c9f6410189064eb207ccea50cb23b12079cd13270503b64c98b1281bb172c2c3943e819b05dc0ad858d1101019e07c80668197265452040c992825534352834b1ff21f6ca6c40c389c21c6a05fc13f06dd02f61a18870814f2d5c5bd833316b5028e7f88b3c81430bc417340858baa0472040c7a5264501f631d84ef0906198c31588371c3a2054362901b036a040c3da845d0522293c2514069934a429a02bc3e91b8d01460ec89aa8053449401440498b7201245dd89cd00a216f45a5814b01760a1c0a5848d187d01462dc8049177627440288a4d08c62f0a028c5b9009227342de9233169501262dc8069009202044608050809301a42dc80570092014403e81331102020c50c93fd190d020e34691f9040e200c03dc75900b1012603482430b72015c0418c870c6647e440687710092229445a807a809322049e8800f058e081c5dc804881074ff49dd8a190266220417a91f9141e200c24287a70f72175c24940818b7201f4099807b110101f600c92b680f7015c919806880e7006432940698b7216f426b93fd16d10166272832d0176168445240578b7616e440e8e4a80a327749fe8bf8809b18d43e4855e80932e4c60c93fd13cd011e05a8276808b13849e2403daa42381201cc2ad156500b6022803d00723fdc016404591d60114156803d0b7200e40168aa3008e338c72f40479fca200c3d382ad008e2a7c1e48aa0808f16e42fe839720910116022803d005a00e455d942f1545011615a8047008a0f6c0168039007a16e431b92591876117415a83051ed2165420183fd07ee15346f88f5f1ec201041be82ed0789011601c82b50b360112023c3051ec900f66378039056a00f42ca8045860a3da201ecc6f00720ad42a683051ed23d942cd83fd07ee100c7af8f611ec637c485484591cb227ac0b481671d360bfc76c4039803200b684e82152a660ad41828f0c80531aa415b834d2961006e76881671bd100563549388801719f43378a751ca100264d48895135d001606c82992b01000e3b98e28800300a47298005000201a488f400180123cfc28d8103002a3cf423081b70126011c74a8003005a057485986e121261c4c37a90ad032606540f18efd001600a4729801b1e72000483b805d017a3cfc00a800909ce35146a4838500723b5c01e8f411e8e475c2f585e301d63cd47ff91af1ab209a420e4039800200a4729801b1e72017405e824b012a049c9de91bb007208fc183831503ca43a4799402d80363ce4002802d1dae01240058da51e8e0a140228f34801700140148e531e76002c9788f968017005479e83830d9642bc79f8103008e3a540018073001653846f640498052394c00d8f3900ba02540048f3f0a36040c0db84e7002a011c74a800300021c540ef81e30326065415580bd20ee3bf479a826104ce049c9de8c45040a1342016c27d00123cfc28d8103036e000c000802d1e6a01147a3803d0dea1c54848403d808e3a54088801b1e72001400480030079011613e80291ca6006c79c805d0002351c148828b1e6e3ccc9378261088e11141b482b8805b3cfc2f5802d1e8d00f66df8da51e7500b60238e950222006c79c80091e7e146c08181b7000617c41558f4503c6032438a8f3b0dea36fa00dc0050052394c0048f3f0a36005479e80030146447a002c0091e7e146c00a8f3d000600b479d801b1e72028c0028dec805b0f6c0168f390037006c7a0402d802a3cf41c180091e7e146c0818461000610a4051847f1bda1e7c00590af00e5006e1ed80291ca6002479f851b020606dc001800107fe033438a879f0036077a005c009008e020c24e800b1e81006e0c980f323a900267a08f43005a002400d8029007a3e5a00dc003008e3a547a180451bda00fc07d807d0d8e1bc400d8ed7022206cc85e401b9e86006c0148e5300ba02540048af5005a3cec00a8f3d08be0e0c00180471d2a01146f6803f01f601f4363877d078a18f403780930002351c6a28d49039a01240d88159036a3bf479b81270e7e0bcc7a3838b0aaa00e40f286b3022a045c30784888093025400a8f3d08be0e0c3be83c500de024c000878904fa03bc23a80a0808b006c0048001119d00a602380451d29006e00a8f3d005a3cec22f838300123ce4024801b00520f1403780931e7e040c3a8854d04fa17347a38475094e1782024cf390012005479e802d1e76117c0238e950006146479f81030852028c23f8ded0f3a1b54695803da5e2394a014c009002a3cf40168f3b08be1dfc857879f0036146479f8103085211fa00dc0151e7a3cfc3c58f5b0966129c286400980120f6c00a8f3d005a3cec1c1845f00de011c74a800300020ffc1fe8f3f1bda3d14081803f00fa086c06686c70efa1bc41e285510e7e3cdc0da94131e66006c0e481cd1dfa3b5c08990bc80133ce400a8f3d005a3cec1c1845f00063cfc2148009080600a2004cf391e7e0f6c79d8f4500123bf40e4821b000217c42f38f351af23d1a004c0151e7a3cfc21480471d2a013422f81950012394c01e8f070a7e4c3a01ec0010be2179c79a8f4705324352016c0151e7a000c21c8f3906fe3cfc22b8429024a0fe4014cded0052559200ac0471d2a012401e8f3f002a3d0c28d845b005a3cec08184271e82021480e847f07f202046f64015805a3cec79f81031e82))) (q (q (ReplayFast.packedGroup 6 0x23c046873d0ebe1c3c8f681d310a90b0e20b8876828b095c0a242a990fe2df443641458c5e1aa48ed82a9028a21b2154c08f011a0b0c0ce82a90e190b0e09c813f10a90aa63d4905105a6183424a814511a906de31786a90656095c99741b1836206dc780423d8c9600b204bc097047a02bc2858dc480a31704a18805105720aa42e08bc914a62f047f294971006199433387a717a22e241e484af17650ae62e092d680a352342c58050825b17cca44851c80a3194c4018c5105921cdc16185c10bfa434c1cb86650bf601445c18b9105722ea43238c79046638e40968172857312e45db40518b82434c2fd85fd072e0b0c8248051171a12e45c7405180a20ae2164c2a90b820b242fe87b3072e081c82485008593473452442c38032194c4a085c905720064a17880310121b0400785c10fd2201431385fd0faa31441cb8f0b20922dfa15cd48d157d0aa600c85c1285e0aa42fe83970032081c0c9850121a619948248abc855300642e08fcc8517343467f85eb1a31059674d8ed902ca37c2143c347069109a62de8b4a82b3056455f4241a1fa09ea01bc0370b8a14f4120826884fb2e8472842698b5e3afc2d94267957e26ac4c881d31481049e093869c84cb407c1608ad884b701ec0c4424f9a021a02124c733236109160f9905c847f0fec758423ba2ea11c48be8591101d08e60a5823589e62992111c7690c1228d2110cf271e420f7479642139b9e0022102c5370ace14442d641f183e2542c1eb88c483e307c48388c52840713cc8a7827a83374e1486c415789de172c0cd8fc908f638ec0ab42018b7a041a0fdc647064a50dc1aa943327be07245e2869c82b3432c56a40ad8c8e1a9c62684e1069e056430b862110721294a9a859503f60c1416c8b9b1bf6206467685c3015a29520fdcea91dce058c0044159a93a138435381590cf240e433e8adb069e0f6c28c95350b2a07ec100839704063b1c75e8ea900de1164182909f06ce250474f8eaf040a14ac2ec883d0219081621384f3087e374c76180ff01261132101c9a5117a22040248dba8403403427990b483f719e433e832d200600b20acccab09c21a9c0ac85050a4d0566270867515b607ec1a7820101b219d435395350b2a168c6ba8305069605641bb82152a7e34f466e81690311080635380ef2a6a16546ba8305069629b44a041fb8c5e32aa0fbc2991b61078e4f7800883c339ec1f783e91bb2371a0efc68f13c1077609e836e8377432456a41af88fa046a0d2c59125990686320949e822f18b43c28ba30cd60a9c103876129e209ca03dc4bd027604f450e404591020f6c1cf83a10b3a29dc09c8ba48013045c4de8009136616fc31480451386190c0d0819f00f626ea0d0c045138626f400489b30b7e26d46418e8a808b045c352862f008a26f400489b30b7e26d4641897b280a15244dc818909be051e19683b6822f26f400489b31382162c44789b480f7468c70e89b6808b26f400489b30b7e26ac4da8c8306dd00264d589bd0012270400c942f1352011405d84cf135a01ec0998dbd040e1fd203dc009138226f400c89ab285e26a49198045801227044de8019135625ec2dc821c801301144d789ab137a18a4317800913761384355807b1386198c08b871b135a0ccc1b8898d186e069208bc07b1386198c00489bb0d5618bc4d589bd0c5226a40c485c117461f544d69051120e25ec16b407b801226ec355862f135626f403d81a1131901ee00489bb2a1a26e4270863f0d5618bc4d5807b0e3626b40a389b480f700244dd950d1372199402289af1356045c4de400980f6002208bc11713510026022884d137a16e44e18663008a26bc4d589bd0c521f543fb90510e7606bc4d68327001232ec1ec4009935e26ac4de8629135206240048fdd280e0b420d7c66313560ccc5d183d9031101ee31789ab137a1a9403d81a1920e3f844d689a90312068203dc0450a3223e2022c1af138201144e1807b028a26a203dc1af138201144e181bb135a18bc03d8592837726ac4de820b034317045d14045835e27044de8045135206242e089ab082e0682022c1af13822df44dc83290b8e01ec4c68045136a25ec4dd848509d626ac20b8a51135906be4de8019035e29ac4e141af803226f4007954d135a26fc333881080f726ac4de8a691382006403d942f135101ee53489c1001e26b400c89ab0382270c86794c520ce200c103813300f506865d189ac833f16042c6865b0235066e23e8fda818f06d40634047865a011a0cbc3db0b1105d630c817482b31abc0ac4195aa1a290a0c8c23b095d062e331883682fb187c90141778b0624020bac6131cb505ce2de91ee82e314ec1ac415d8a6e122a0adc063113d056606b8832828f04fc242816d14a2126c721411b956a26c408d8acb15ea4cb4579411b9362051c20b8add02b6051c55a8159064e2bd408d94cb0b6e4fb4579415b83b22bda0acc9b1144605640e88adc82b3051c55a8af315ea26c4996841715950546199852c829f16ec0a4c6271c2d051e57c84a715fe2bf47268a6a80eb010403a92a8828b0c0c74041439e2a37a2096c09d03cd049e1aa82c7288a46dca1b41258b724682091c62d0b7a205208bc1170b82082c156825b0c5a1d3c0cd82d6822f082c2e0938e822b0ab4577411393de0b844e441119d8e0fac75b410fa5e2) (ReplayFast.packedGroup 6 0x116c7e541c19f8e11747e841b79caa26141288f0c833b51cc0a5419187b64232069c1690011004600c89a4800f001c008406d84824ad2008c4f3065222bc4038e5104f5001e96684f3002201b415991410ade403c029922f0652086c00480d306ea06447488ea1000e3a9429f85e708623aac584873f214a4d0c5994191801204f40c8840d163106462e38c5b00f5034e35781e702de1404777406d8022086c0c884f306520dec1b98e5104f642ac10186a905de01540b9852929f638f41e68c30802306442a684f30652092c1b08e6501ea067406980d701b60acc13e837b1ed209ec13b8fa50d521abc17785eb00023ecc03682810b520abc7cf87411cba00447d7419d89e639942b7900f1f1a014c75490551f561b5c1fc90af1f4a0b6c7ca4191801213cc1258361032239940ce82b3201e007c0298ea902c642c482a8ee70db2440438b8fa51bde3eba0cec19106520dec7b48e5104061aa4659909b1f490646966953482e705cc7d38f6a82e7179c850415d9f5e154c7c9414f932e1652091c1d9162502f6195834302f602f40d381a9124a49c46f24093a90e17da048c13300b1023e315866a811b19f42239541188606b202dc05b011a200c039408d8122023402d8093118247e40479058812702343ac805b20b218dc47b873d1229024645387910e6e02441648172811f18dc4b4408d8eb2053c048808d127a0b3448882f5011a053c048880d0ee2253447987b90e9a023c0498123040e0b4430684be811b053c048880d0ee21ee43a6870b011e024c04691dd033a081c0e0815d036e47b416b89f7110d057610382f503220bd420f87590e9a1f6402d82d102ba0b0c30591b900322a5a0e0c093011e1ee48ee87590e16023449f88ef0e7a47b4487840510fd0676049808f0f7247743ac805b033a140449f8405121e1cf4477419d833a048e0918a7b0551067620f82f5032209d40ae4191838223fa048c8a7033a1cdc0468091032224e4449419191a22324049808f0f72477446b87590e16023439e91ed11960644436419d8e6e05ce091808d012205ca0a7c73702460234048819d029e05ce0b988dc829f024c04787b912a24774213875905ce081c0a742e780b614044b684050585053e47f805b00321d341688607029d06763c882c9084e016c00c82e711e62564a17819d11822352173c05b003244f2091c05b024601ca166c73d11e50b26049808d0b7e48420aec7590e16023c046873d02b90b0e47f873d12350aa63dc8759011e024c0db82c30e7a0aa2161c7b90eb2244439e81b68553477448c41b7811e024c161415da3da21da091c123100605743ac800f036e070678488e2836f1cf444b415d90061d6447f873d001e246a091c8e902ba23342de808d0122048c401873710bd05760ae805b1182377c499832f1fd217242e581c082bb048c401875902b9048e02d80190c9a18dc495405b855206dc02d82a902461c343d488e9124e4e6c49542c391f6477447942a98246074441d4123824621a20dbc12300b6023c046887b11d247b449341239186016c09181b684b3190c6814257827a2c4a0dbc89d1162076441d419d811e024449e8911209623ca0aec9090e7a23a20a2c15d077104e605780b5017610140bd817f0486477c042803702ba3caa091ca8f00b6051419388a7024623a446488e30cce18ac046809102e616f427b4123827204f40db8123119504e60468091109620fc423873d0eba1cec0b94123811a024409e8259036e246a02dc05b1186048c4798855033a220c09c81b70591048e449812304ae067441a4257824604f40db82c3033b0cac0a2c2572995048e091870d20a21ea40a2813f25fd05164d592c911ed048e047808d23da067409d89aa811717141218b5280b7016c045812310c6022c02d812312de240c4aa813d23f9048e0a282a911e6048c3e087610e7a0b2620b8910855347f415489ab027621cc1648a6911dd0b26049808f20a623fa154c093011e47743e087610f7a1e543dd87a923fa1ab4317808d28ae04fc39e8847106a241c8fa8850828b05144ad41b78eb61cf20a2c85b11f6253499684171231048e047809323ba3f7c4a5408b80b625e44b5895d090e023c04984bf157e1f043b0873d082e2b5202dc14500b6105c356862f0116247c33181231222238c047808d0e22095c8ed8876824716f42dd88cb16fa243a045c6ad0c5e022c12b91db1126023c04680910e7a1d743af87950e1e47b4445920b061e16f4154408b9626224c39e875d0f2a482c39e87570cce023c048893d061e18c45be85bd11b9016e48181b7111a05144c489790cc6022c1648423030606444a2920b0f2e048c46f82431c5a4824709805b05990b264bf8903028a247439e87571312198c31841b7836e240a0e0c11d117506de0a289890cc6023c04681b703821c444aa41c18b7a237a0dbc1451312198c4aa808f011a47b438887090eae1cf448e82f5128a16fc4bf4145811e02344588145120606dc48e873d0ebe1c3c0e0888d23da25520e0c903036e247439e875d0f2a1cec046809112fe24e446f81c1241625120dbc6a906460d142658965036e22340c194ad0d2e0c742d4869c836f240c047808d12aa04fc82b91ec828b224c0a2824b036e21a4164814b082e02442cc83031ff2236474c42d38ad25362164c1b710d2)) (q (ReplayFast.packedGroup 6 0x30444cb84e722a209420a7c0970052298c01b8a8d00e620243608019288d012604b80490a0208540398803012e01242808207118205260a4866906fd052603988030f6606d40db404980e6200c1ed8683132e07ec332862700921f4a09bcabf22de2b5204bc0290c96025c06ec8c10059025e04b80731006006409b8149029e03745fc414f8e9a199c53c8bbb13ee432a0a4c0731006006431381490cce1f4c53c85bd16d104de04b803700e6200c313814f026e09a43e98667170a01445a241378b86006409b86050bfe0124327414f812e13949dd8133029e0cb491841378032444204bc07310061d3404b820703b604dc1be8dd4826f2dfc4e6813683b70a9404b82070032223c0dac0190b7604dc03e8b84812f0a9401b8096826f199c7e74097812e199c03988030c4e1f4c4e693fd1c95025e0148ad505860cb42e29127036a025c15382d1026e41f45f941b580e6201400c8627036a223c4e741b596fe2fcc5f88e931b5d04de03988090d8200641688be116fe24345f98e930bea076c35f821d041208342fe839b0bf2117414881b5026e0cc2168c07310121b0400c8eda85872b5403988090d82200c00c862716c61f4c30182d117e60b0c76d42d180e6200c3ec801900a21da45a742c396aa0ab45f242a5806e01cc40486c110061d3400c8b13054a1994333860717ee244c5c08bef05a23b6c10382a70292025e1969149012e009a152c0731006189c3e985bb0b723172096c5b90c8e4b6c589847d025900de01b814f065a22144608ca12a1a0b0c52a414f805208f201bc04900e6200ca868627006e1f4c3328251179500de01b801900e6200c353950d0c4e053c2e4930306aa174213ecf0b0fa5053e014880310121b0431386830fa620bc33281fb074217d45b38ae0806f543400c80731006230413e80370a02081c4a182a4806f295406d950d04fa00dc28086a70c8e17143258b61043249cc21280551da616540a742bd947229bc114899884fb33b42e28a5501664054806838700521a9ca868073101a1dc440187a70c960af419787e70d4e313413e84ac857b0e5c62682bd06ca0a9c74283ff07650af65708c1509250a9631387d300fa3c2a130c4e3028d07c61d681eb85da13b20dbcbf3194e2eb20c7ce55036e0fd472c414fa09e42d208cc14b001201ec0f540d1a70a1032014c1190656053c35486471b060d2c94d894101a24aac624800f19420a945d0802916a103460c7811925360d2c6c18647029e1aa494e81fd18660724625840d270a436415e80d0831f4a6c08c89410696360c323832b029e1aa45a8800f09ca4afc0fe82a500531394195911700521b0c05890e70d690466aa6864b0b2a07c41c1838500e6200c3a68805001e053c34183db03f6189c08c82f32a9609a470384d703a64d948644119a536053c70781cd0c8e1aa41a58427031e0064325836106520ddc0a584ab02323bec76582610d7239ca1c2d54d04f90e0e0398803001e053c34181f107b607ec332837f8a02081c3a686270fa627341bed0c91d250bce87081ba854b0a6415241f1aa9a4da4253932903e10a265d082b305e5046600c8fb51df63c14a6b8f5d02322b54004828903a643da179c50717fd053ea86864b06fa006417984dd173612ac0a78da285e70d2c1be832905e64a6c28585090d5214049478ba106ed0df60078b5120920e5c024807310061e9c00c86270fa620bc333860509262fe21a6c04928490bce26f832b2536142c284837d05e61aa42e29297274217641a6869c85e74a6c1798b5086fb4a6c179837d0b8a2d421bed29b0d520bcc1be81fd0d32137ca8691db0c2616b436f90ff16a10df61598b5085e7137c195850b0a12543435482f3083e170c89a85db1c42541407743739356291409d8ba486db2c4c9968ad486cf3ae46e483ef1d7906ee0dd8abe81bb16e488985fc809b172c2c1852f0b7201cc026936f01ba431c7f4880925521f7436087250aba50f422c8105062d0d6680f860d122d034664a869e818f06d414180c70e2e0342134c5b904d105265098bf880fb05242fd86072175016e02d807c86af016c849434980b6119a1a3c05b06d90d1602d90f08687016c8e7433d80b654ea198c05b21290c8e02d8e1a8633016c895431780b647fa068c05b01a10c4602d86e6861f016c81443098dee002208ac115155d070623281c0860f098475142ff8a0a113a179c4db11d90bc62e087ec81ab1a0c06a42ef838e07249e542ed8cb2335a175c4c71eed0b9e9968ad281ab2c440fd83a10b7216341ed80d5188d0b365e78c91180a31fc996800884fb052c056425198fa4f9454541fb9662094413e81fa8593162caba42c381b2036c5ae42a98b76509213ecabd04fa230473f8c0118fa4f9454582a918d216ec7e742a98032133a13ecabd0b72162c4ff88c1043a04cc5fb888f27ca2fc4a42923314b107ee59881fb165d09465988abd03f62cbc59585b91cbe3a0a0fdcabd094e07ec004863f162204f40ec8b292942196c5968581165628b42dc8e5f11822b4c33382c107c221bc5828fe1145507ee2538201094e27940fd84a520be2b920fdc1fb0402306a0fdcb1103f608061a592cd0606164412041fba65a1a945f181fb04022d62120c6a50c7e1a7c3ed8c812199086e0ff822a84070c9ca6541e7827a378a0e0c1c108d2) (q (ReplayFast.packedGroup 6 0x1465e8009060a12ac00c82df18922c6473c8328817300146ae80a58b02153405285e90be2367c2bb8d8907ce046c2048feb000a560c33c862f0cea34dc02091d11b26268c677827b04a62db4a9940a58be2336203cc00f0059014669e80051ad619e4317867504f633c4016953316a2109c052402b8056334c0278cc8805f366c10a401196c20f42003c2811f06038a002c0070022001431788af1c9a3372008c00500a2407433b8675005e0044672402f800e00141d6802e80d3166c6ce4051800a55e4002862f1142001408d862f07ce12b46c5402f800a046c31784ad1b020fb46d1402b808601046994011928e1122003d579000b001400e8099005e0254931928a800b19dc33c8079046a01e40158005199200240038364800b001403c862f00220144a99800900d2001403c862f2a660c1405c8fd90b2a00ac2c082a70cee184c33c8675017a2efc5d88e370fde3b6c2fa83f3157e172403285ad297206a41048246817b18bc7ec8b19027a4a340078ad8817318bc64c8c8517ae4cb40078c0880a300ac3178011060a00241b58037081a01a402880a30c662b0442e8b1480a300dc05186330b020144a0b93450ca2127ca1194911535014603988010f62200c3dc87a70cee184430b86790cda19d430a8abb15722a64241805123ce52e483484e7094612ec0a98abd06020a543fc4069983a48cc66d806902ce3492008c011001100ae33b86792afa53e2008c02b002101e60028079029618bc05c89a51986042c9908d0e8173052c33b8675001201ec661810b228213cc2b784530a0101e603c8009029619dc33c866d0cea05a4127816705ca33d203cc00900f2052c31780bd017212ac0b48d0e817b184430b862f0dee43cc18240b9800a19dc336814b0a560fdc29391e70c5e19d40e69101002200cc00f8219060a02e414c847522662e84084900d081a269410e40b98c261844317931e80d319dc33c898316c900ae66786770cf219b433a823302d20714127811f0339004633b86790cda19d4667823302d242dc1274005800a00440158005003201a4317830506d635ec33b86790cda19d41728161216e354c00f93850b460a3481e8d3d19ba03ec262402b800a00dc15386770cf219b433a90df00220dac00c80731af62024360802b0296168c44088fd00d207346d58685276900ae00c86770cf200aca3981c500d3349c15280088057006486f80d1270a05e40af8c4b1a7a349c1528188802300646ba40078cee19e40b482c319f607140af819c800b004413490df00120bb433c866d000a00ac0038375039608ca015c62f16320024917813d2a6a437c33b86170cf219b41b5816d2ac201a411c814b05a202f419890cb0ea61eb459d8b250a7e00aa034c62f16320024917813d0cee19e467a884f1a1e1ffc807856f14ca12ac03480b91a0e3434218832282db18bc58c8009245e04f433b86110cf2185417281c5039a057c1c0947309a62b640a5832919ee05b416642698c5e002433b86790cda19d41528d27038a057ca39814b134a168a008c62f05da19dc33680112a6609a407782bb1b0609f4a9a83111b560bcc293858e84fb0bb433b866d0c5e0f3c9fd809f234900461a6801104d318bc14a82b1060a09a2008c62f00120bb433b867901de0d4c86e9385229e4364a7c81610022269413e43538cee19b43178d3d1a7254d425583cf013e4fea1a6c00505db18bc06b80db021604241a682b305da0d4c004953319920d961618169216e33ea1a9c6770cea103422983530312006433b86790cda19d466e816902ce168c43a8d2686a7006469e434d8216035c004862f060a255c0b48233216e2602198c62f15b10ca63178a30800b184c308862f222e449415b8017000a54d2191c62f16190c4630986752afd0bce30986110c2e18542108df285db4a3c5d0821485a30b0c6638cc923a6213a161c16902ce33d40cd8d1a846708cc68f42a58cee19e4336867502ce058c66e91950b4509f60b38cc2802318bc693801119e909a63088617220d005e31780168467059c667421daa6633ea106cd9d19ba046cac4915307d63612104d3c90359076e2e08e96836f421418841b58b9618e45538cc514f24a6436287e10fde070c7e185f5051a0c8a0a7d4bf186e20b20a4c0af016a377c1638353241241d40bf89d8825b0ccc43541278d4e0d549ef8ca10c8e049a07bc08b0a6e41d206ec0f704a60aba04bcc3d1f0e0d9a024c14b1e2601147484037825a2c540968049012e037401b93e514b500de03988030e9a04b40248097006e199ca878a950c6a0d32096c07310063c240968acf01bb00a432580dc825b01249f2809700e6200c3258029005a23047848a1e80932b0432580372a6200a401680970c4e16e403988c10bfa200c0248397209209f2024c501040e01cc0a48802806f01242538097003201cc40187d90f4e053c0da803707421f3c8f084930c12151c1038501132e28aa01bc1b5005200dc5708b1300e6202c3e888090d82200c00c80970b7204b4653835503aa295a0dac037012e00a455f81b515c2075452341b580e64b74401414f806e025c01481b5029e276a0dac029006e025c5898ae103aa29f20a7c07310061ee43ac874d012e174c29b8049094e4eec09f814f1476171446088591da6296c119840f219245bc103832f0a02) (ReplayFast.packedGroup 6 0x30a015c02b005e2f2a015c02b00772cbc039880300522a1c598402f80560944597402b882e002458e8abd05ce2c42003c74b0e9a3f9c3b689610d110016015802f005618bc01d800727f654d401580051b5a35ac2f58d9c800f001c20195788077001c31783f9095900be0028da71ad217ac6cc402b800e19e433a802b00aa085410c81f520fd00ae017802b000e001433b86790c5e19d401d83ff09e609ec229953314120c8a01dc02b000e001433c862f0cea34e4a9984f304f500be0158007000a19dc33c862f0cea201c97889a104f626940a5821c805700dc2e4802b09ce00bc00c9073007623f2017c02f000e19dc33c8675100e26840878500805f014401d802e80a3001c20180510076052a028c0050cda19d433b867919fe34342f885a2805700ac01dc0070cee19e411a402b805618bc255803a807f2c4c4cf8abe807700ac01b85c9000a00bc6b48da11b32041422d92c316262afc383813f11122a4c0638fe8805f052c687402b8cee19b4293401788e64592003c02b000a18bc017854d000e005c6668d571a86560c4b390990d8e00ec1ed93750b3635aa01dc005235201fc697803b007e4e140a68cfe802f18bc003802f0a9a00ac00286790cea014410a93850496366c01081e5002e560c03a8d51050255bc39290990e8a1b1c157836100d60f6c9ba806880eb0014ac186750cf208546cd81e50042092c9c2854d0cee19b42f88075014a0d8405c807f007e053467e85a3051616ac2b38d0881731b1c36790990e9255bc157827f1a81029603a862f0cea001433c82151b36079401093850a9a01ac36390992ade0c1400040758c5e0f6c2cd90ec80d701fc01f814d1301005e0038675000a19e402882151b36079413b862f005e15340158cd9199617c42f5956f19ba337c395859b0ace1e1c1ed80bc800f005c87a81f50432018c01d8215049600bc015862f00d6001c66c8cbf19a617c42f591b119ba337c399856719a9001e33a867708a6153403a8d511afe231c1ed800680eb15342f885eb00ea36146a58d870b56159c6be40758a9a039c36386c90efa1b5416d91b119e233cc2b38cea80d700146b38ccd19d2358403580e6802f00bc01580050c26184431780511ace33346978d43014a15f400b8d6b049639349ba82110a7e01d46b040a5800a0144697802b1a863334ac1862f005e15342cd83db078d0146317802b005e153400286790cea02e40288cd9199617c42f5957119ba337c395859b014a159c3c383db04f602f666a932505b62b9a028c02f0c5e00ac05c854d000a19e433a958300a235442f885eb1aa635542cd80a50ace0f6c13d8d4d23521b1c3be911d05b6353c4d18d4a80a300bc31780b900821534ab8872321321b5436380e307b64dd407f859b1b3a014407389471b0902e62a6802b199234b469b85ab0be217ac69a8d3d0ace34fa052c02f0a9a18bc2cd83db014a00ac00280b9199a34bc6a19583078d02e62c0854d0bd602e46648d2d1a7e16ac2b38d34817304143179533006e028c3f190730506116c0e18319199601041a140a58056001466c8d510172359a00bc02f0a9a00ac00286130c2218bc2bd857d002e4dd405285f119b2354405ccd372b060cecab840a58c5e393401680050cee19d4697953316a216a4224807587e235a200bc6130c2200ac017857b0b9200142a68cdd1ad636746a98d3d002e560cab880370e4a028c3f1907308b60c5a017c02b000a18bc2ca953519ba35ac6ce8d530bd636b410683db00ea16a46ca802f042a43d41258cf11c3e43bc3f240758c5e54d42ca80052b0619dc33c866d0cea356c03a9157007e066c2d14075800a35ac017c0751a7900ae00286790c5e19d410f802b0b2a54d493f8d6b1b3a02940178d3d04e654cc5558aa90bd6061a017c0050cf219d40f9802e814b092c10a80051ad634f41268d5a805702e405280d1014a057c07f80bd0172037401540ff8c5e0f6c2cd958881bb18bc01682150a9a03742e485691b3a363c00b8d3d08b200dc20680410146109c8168c5722a9037608d862f005a0d8410a854d0c2618442bc83fd01ba17ac6d340dd9b3e362469b82850082038c36386cf0efa1d2499280dd1b26268c677402b8c5e057c05e8215017202942a6816d0ad2166c01583db01fe36220b6d5890812046a015c02b0a9a184c308862f0af2166c1ed85eb1b2205b46c3415f817202942b685771b3a17ac6d640bd8172029405e80d199ba33642b485eb19bd02f605c80a5017a36246c785690bd6364205ec0b9014a153400286790cea03442b48d9d2b12046c2048feb04f634f44d1804101c602f46ca40d18172153430986110c5e15e42cd83db01a203fc0af8d87008605b616d87870da2038a0afc5eb017103fe00295831b3e35fc14283491ade0b7c1728d77037e348a068c0050cf219d47f5827b1346034469b8d9300822d0407140d18bd634fc6cb804101c602f6896911c817302942a680051ad6359c666856d0ad203fc6b18d6d07ca02e46748d5d05be0b946af8d1d052206fc1a486bb01a2358205cc0051ad6359c05c8d2f07ca046c33b86790c5e19d404e827b005a54cc206845307fa35a205cc0050c5e3fac12282151ac233a41258248814b00140528ccd1ace0fbc08d85810bce35b42bb840b017a02e2068c9a31ac902f6317922f0bda))))) (q (q (q (ReplayFast.packedGroup 6 0xa040db92a880cf0b646f08232806b18fc00284a5273200849bc8031023654340f5803500c20b640638087003e123a030c005094a046c31f9379273200c40f592f1001a1aac9ef90451c9240ec9768055031e4b844c7405591b2391c0cd4035800a129408d863f26f24e64018829b03d500c631f85652876411416c80e68043046c9e481492876533c53381ea800b402c4188005194218fc01088e1006242dc0b0820d05ba007c01a856102da02b41da40458ad2093a018c831000a1e6435580091b9e019c0a54021a01620c400287990c7e0b8416c80d50012373c0308044800b0014418900b0d56008427080310a46015403d803500460b640a688e10aca159c0564021a01600842e488e12732001416c803100f718fc073805480431aac010806789c614aa010ce57000a20c42c0905f001a543401586650062144401080c50a4a008c02a40218296018c67c8a9f231e2b7a00bcf1d04a6399a002c005047e20c2008d50d0c7e0bbca8181951c220632002c6ab189a435c33f84e30a4a004400693ef0296001448584d8802300349b2800d27de004428c822126ca3c847278f271e5a11640334011842a00360108011001a20c45b08055002e4e62031c07b12f50156355823a804300440108031001a018c10c950d0c7e07e2022c6ab189a0ed2018c399080e046a010c00d2a1a18fc02a81f90431004600684a5100e0034252802122be17740084021801a129408d86ab0042037427081f080430034a86863f03f2129408d81eb075a018c6f084e10b8e3d3a00ec63f19420832006c6ab0042003406b810b0212007401884e1030e171c80680452ab2052c252811b032e165c6f0816103c500c600e84a500420034084810b01b6035c31f803122be458c80e81d707a2460401a93c9013e138c5a4409faa1a063404f86590579027e2e9827c80630074252811b0042003408581f0803b008400681090216036c06b863f0d561cd4626801d0342027c827840722764bcc018409f806a4044018c161042500766c686ab189a00748af91630409007608d90d70d563134a86802b0cca0e6482095152a0605846578dcf1332266c250899c801b00840fb800d20be0aea006c021003a19ec33f851f224e4e6401880eb001900c633d867f224e07dc31f8bff21be03ba00ec01d01c2141404f401d894a046c0fb80ab003a00c464d83d1021a0ebc0f5410d83f60aea055c1f70c7e03bc14490de813f4c5c04f834f01dd027e9cc86ab013d0116131825f037d008631f80ab04e20084022887d18ca02ac13b827100420d3c13f4045aa1a141c17f4021815609dc355852b004202ac0864021894a046c06d80d7015609dc125950d25ca542c0438eb11692008400f802302c20634087842502223b4c4e381970b2e07bc860830d02520f740228ebc82533c0c0598fbb1cd63d2c0dc8226822302ac33e8026821f171c08740b39ee20f8c7b640ab822202cc33d867f04e6319465080ab04fe141429240ab822231940598ca10cf6138433f827309c646f413d863f0156052c0be88e104d20584094812b0b4e031a134c0b309c2138c8de81110296084a0bec5252016543431f86db02fa0b84805417d85b205f4134427f81de29cca3d427ba9420eb4102d4a1023620c4a8682050731044605984e309c20444252811b237a18fc355869b03e10446059851f2a91015e088884300ae3732088c1111ba502ce632827b0166295213dd0d7151e129497886ab069e149c28283ad023607ac8c0811b03d6457c31f81d704f60ba408cc659023109f635582e884f7052c08d863f04f6159c0f0c1e303c2002213dc11b0b2e1a6c27642778cf646fa136c1a31bc21ad2048d0c92196081c0484127aa1a00aa002c005024d09860028260828f00140a340a1800a02820fcc00503f109a60028cb884a3001465b424f800a3ee2124c00517d5091e00291da848b00144f84235800a32aa119c0051e99087e00292fa843b001489a4211800a400a106c005107108260028c5483f700145cd41f5800a241a0f9c0050e3507960028a1483b700141b441d7800a25220e6c0051171070e0028414837f00148a241a9800a14c20cec0052aa1066e0029380830f0014454416d800a45fa0afc0051be905560028dea82930014a6440ff800a40ba073c005071d038e002853881bb001413640d5800a0e2a068c0050d01031e00286248187166452b813d147d02e626e802a81030014a5a403b99ae046a015cb2b0076020401592cd0b02105c08d80d50b72301c2a18b10810300ec04084a520be00ae0158ae4810300241ed81fb0056020458e80b909de307a040cb1d07b607ec01580b9183e2e44570863b20f24c8c040813d265a1e9c0aa92250f9a0a44911833903ae0de41a340b987b607ec01d84170606323c58880b920f20db455f40b981724cb42e58bcc8173172c601402b957a2cac004802b0172198c0ed8b10817b05243fa402b80562ca40ec800880572a94002803b0d56098401540b99662035459540a5865e38ca01dcb2b007600b40528207165e00ec015857f006e2cc4597866300e6200c55e922d1609029655e82c9165d00ee01d8b2a80ff1704965407588f2046a015c02b001101ae1d0811a80d3198c3138803100220343e98fe70ee2179485c402b805628ac0e88ae480a318e463b402f800a) (ReplayFast.packedGroup 6 0x2f211ec5c3083502164568084847700144fc41f7864e07da11ac5b91d1508ce0a58c22844b010411242278c521ca2050c2a1014108861658250843b564c5cf421988f62afa109c5b9003100562e98645002908262c6811a840b187c8fd420385aa2a8a0fdc483031907e62e38208818f4b4406341f7859e0c7a098c13113b106060c0802a83bb0cd419b832f090a064c9c3816b05264774260868506c617dc19e81030f1e0d5c71481dc8033006459d41f180320992053c019014d07be00c8b3e8027006400941eb8032322a0f1c0191d9d078600c942683af006450341cd80323f620dfc01913e506f600c8c0c837300644d241b780323d5a0d5c019282906a600c8c96833700644c54197803231ea0cac01917f9063600c8bc682fb00645f4416d803230920b2c01918c1056e00c8bb0829b00646334145803231b20a1c019146104b600c8a908257006451e412980322e1a08ec019177d046600c8b36822300645a1410d803222fa082c01916d503fe00c8b7481cf00645ad40e3803230b2070c01918e9037600c8c9e81b3006465a40d580322d5a066c01917f5031e00c8bde818b006452e40b380322b62056c019161902ae00c8b6e814b0064592409780322d32048c0191559020e00c8ac480fb0064576407b80322c6203bc019150101b63ea881320a21d5c0484069827a4a32033c3150539012e885802a806f4bc4804806c806313840e64029818e41d41dc8393064a0ee412181a8803300c400c802900d2019c0148e7d006e00ac03b804b104100de8fc880b0fa200a40188b0900ce13ac21b4031805200dc59e91f9100a198c8848029006201a601b8b3c806347e4014803115d201dc034919a806320047f38029116e01dc033919b05ea00c4704802a80ef00a403b8ad7006e2c5459e93e527764b5c517813300f6020c8cd407b805200dc59e8ad70c66199c1548b0880ef00a4560407380f62872033c06700522b04517807700e6003c56b407380e6200c3a6802900f901de0338029145e2b0403988030e9a01dc56b807daa1e2c5203bc02916662ba403b84e10c9600b42e38325037e2cf4034c073197601a203bc067003300a456080190a02081c5e9807c80cf01cc40187590e9a2014014864b0c4e019c2718ac1012e2ba4016832d014a2c2403b802b2a1a2cf4096840515ad0296039880d0ee2200c3ac874d0052024405d8ad7013f40d48328dde812f019c357808100422d42033c02916650136071824880530064026888f009a00a42dc866300e650444014029806e027c4ff804d00e620343b888030032019c2dc8bf5012e0b1ca08802915121d9a04fc04d00ce27fc0078019006e223c5fa809f040e18cc5bf940d0011027e033840c812f00dc026801900ce223c609404d812e019c0268bef0b7201cc4018ca71749013601b8c63009a317c0148ddf014a047204bc097013e0b1c0148db70b7200dc03988030f721f6400c85c5001e482405e840502d6005c103802b081e1e4c2a2409f8b72302a04bc0670a02081c00c876700e6200c31388e480cf00dc039880320fa081c0338ca514f101ee8658a1e80cf00a42e380118486003c0084061848e00aa014c23d0b7200a403988030c4e003c29a8a9a80af13440154029857208f4039801910061fc40148ac680930aac1374045873a046a01ad2ab050d00c662782430b8a16c4921834080471aa4010c4e50656087200ed3350055005e0bf8243028a0ee42d880470a6e4a0a008c325240a24ea006c5c709c203fa002c005094a046c018800d03d600340188005003a141428384a522ea46049e4801103c2046a008c005003a12948ba93c90a0e14148c0800d0cb20c22006c01d0a0a141c00284a5193600340fb953e801b001425292f10062008400e851f0a0e046c006950d0022196481d823f002e0224972818f01b23924011825b0091008e97889a103460c9c9e34017800a004432c8005094a4bc4018811b001a021c9728e49003e00d44c74011800a1294978803100420074282811b001a54348228807008a005c04392e5003e008c0088425034639144c78cf9146d011600284a51d61005e022801707d20f747378f2904a60baa00bc0b3002e0f8c73582531e450116022805707be3dbc78f82531cd1015e7bd8f2f04a639c2022ce6d1ee6094c79240358022068a018c005004212941d64021800a008406c84a523922952010c005094a472400e851f0a0a141ca8680ef004202c4018808d04064aec1c38a7f04d900c62e190688043001425291c9003a141c28280ef0062001432c801d0a0a129408d800d004200d48eb901d0aca112c0848118806b08540a5814304b6372a018c00502960074252811b004200c421c8063012d00c60a5806300ad008641e8234803b4e6431f9379000a129408d800d0d5600c400e85a70042196401a81eb25e24b944578807010e007c97080111c8a033450d40358c7e4de401080050cb2007431084a5273200c435593df023645ac4e983ad1bc205b404b84e1032a01742d290150cfa06ac0314021a62e4e64a86863f208a011400e862119420014252863f05fa309c85b8de100c1007600284a50c7e4de49cc80310d564f7c1a58ca1262e0034a86801d004200d40339045023645ac0ad82b51bb63ff40a1804505fa00049248009037a1ba40b2845b020a)) (q (ReplayFast.packedGroup 6 0x4946d980b9279900c6935832f0cc652fc56a8ddf1b664384815402d84d23e3a015cae10246077a012c17112e1008e75390b72a4900560749060802718ec9159062801f1fdc3ea87cb0f52088a006c083002a003c009808b001a0092007c00f00450056009821303724a32009c023002a004c012811100460084109807b023202cc034805b014900960de821303e1008e012802302850096041807b042604fc1ac813f085d008e0118025022201f401680130cc6008c012804704264e44018804901aa041404b80a70582023c90f8785203e1f4c5d1833f0ee21d843e582ab0282209433e94ed02a245bc01580f50ed217c421d4049802602cc0238083065a00c403e8333067d00c601180ac805b01f4009802d0426198c1568785066602ca016c0130252047460b87710cc6084c047402b81ce012438e830a8047004c059808304264e44016866700d90066097825e801b0034052401580460092006c009003200342dc8106801b00340eb85b9004a004c0668667251a2e8c3188133040e03043ab8059020900360938665004a1a9c004800d030e07d43168019037e041c3ea8105257a0332006c6a7004a138429384e7024e19940dc802b001a00c40f8801500c900ae0dc8009005601e403b807f83a22b8203cc1270cca06fc41b402b8d4e0094270852709ce049c0d581f303f206dc52881d102f900960e6939100f2199c3e987cd005600940ad402b801201e40e6806900f5009606e8025064210da012c0ad005603749c88025173a065a012c09300f2199c9c881cd01ba02ac160901f005611ec3fb86c10c8e006403f80250cde19ec33e85c507760cfc0f1409395c201e43339391039a03743ea9051015643240158019004a082c2e280e6805701e40e6866727221f543d4802b15c22b8c1e48018805701e405582c10cce4e440e6866b0ee2204c3ab87d520a20274015916f203e4324024889510ca07a48918704805700ac06e847b012502760e680790cce02ac06e802b08f64e444098757217e024e1978079039a199c06e8519272220543e887f70d82191c0ea83630152024a015c0dd00f207343339391102a1f4484381cd0056037423d807901560b04333939110261d5c3fb86c10f2a191c80f8133013a05ac85f832f07521a8a04ec253081e47d404e81a2815701e4333815b023a07ec05540dd823203742e286a7024e038432285d30fce14dc9748ed3040a2c2c0ce40e1810601e40f78127039a0b0433380a50c7a121c7f9801881bb00b408c954d00c901e606e80790165009633283a3004a10d476a81ee81bb230405940d9964613d47c240d181a2099408d8dfc81a306a470140c784520022062c7a304e1030e05c8251089103061058082815f398477f81991d4902ae08e940b003102a6a2c812c8117031409f80cc808f084c015c07b09c608fc023939100560464332842c810b11ec589404789ca02b2015c02b09c608fc2728047028a13a40a640478b7619c427386470d3e0cbc9c884e3047e199433d80130cfe011c04284e902da2b5408b8abe810b08fc332867b002619fc0c68195022e2b8a023c6650cd61d544098757008e13a40b68137037603fc1268ffe808f063457180ab055a1e12015c4e301ba08fa014c23f005500961d18176802f0ab412a401380f2230419380130102138c0128e15030605fc6ef80670626171400b802906a2017c4ec91830c92013410f825e8053171401281390fe9004e009823f03060c9c12186f3028e0c7404d824f01161ac2009ce15023200640098029008e198c314942c805305ac0239201081e17140078016802705ac02380c1058e13ac0b292610f7e20ac00986490a6e00a2023c047047e02143588146810b02149f340478cca021400c80c101c216fc02383270b8a090c904831d057e0cbc07b80c70106038c10393e30f090216060804702f6060c12185370b8a021483a85b3015e01c45b087f4808f006406080e10b7e07bc29780d9033602a42c280470fde1f640f59382808f090c0fb85c50be63b6c2e482a7008e30e2060c2430b8a02ec27281f525aa1ac40ed821c815311ec06c409184f63e62032c065001a07bc00c802101060784516406580320734a9a806503de14bc01080ad0122049c03d848513e90246086824b0c5207bc1b081110cc606d2032c021003207bc29781cd2a6a006404892af010500c601085b7006216f409580d5116602aa010c02100c500d6061800880431abc27185270266138c19581a70d5e53f4010810903fa0dec3eb80a901b60724955800f05c60b6449b824504c60602010c13309c60cac0d394fd0102072435780350492003c12d801f0042030201ac03501021abc1958377056e04cc27181a70392449410880d105320a54a7e80651306098c123826b0c3216d2135c1330656069c0e48377224a098c1238065060218842da40d18c8e4b7a005c37b01a20424135800a84fb058c771427b9f4612dc77f42778b02214ca9a41a984de3e9206ec1a901b213a406e427387b60e9a138c3db08fd046e1f1811a84df0f9408d426d87d6046a134c3ef023509961f3811a84c712cc28b425f8966123a12dc4b320d500ae269802a84a713540154251883e00aa127c4210055092627f802a848f13340154183830600aa11fc4df005503de45680f681eb03d41c840bd9b6e) (ReplayFast.packedGroup 6 0x37a0b8d11b001905b60058af082d7002c2284165848200320adc25900190556005903080cf002c033415180164a420a7c00b19190536005945e828b002c133414380162bea01cc00b0071050686b800c827f002c13c41398016130a09bc00b1b6904c60058e76825f002c86f412d8016272a095c00b141504a632e800c824f002c7de4123801615fa090c00b0309047e11d800c823b002c898411b801623aa08cc00b2505045e547800c822b002c4d341118016278a086d00b0019042632d800c820b527400640ffa996003207ed451001903ee9cc800c81f3507400640f7801647da07ad045001903c6005869081d3404c00640e7894a0032072c6570019038e355800c81c3195400640dd8c82003206dc00b17c1035e0058ae881ab002c57040d180162b7a066c00b171903260058a20818b002c1af40c380163082060c00b057502f600589de8177002c4f340b980162e52059c00b13d102be0058c28815b164400640ab80160ad2054c00b15d5029e32c800c814b198400640a38cbe0032050c00b168d027e0058a9c813b002c615409780162b22049c00b17c902460058be6808303f402081912551023e00588f88113002c6374061811e022403085b914f902260478089162616e400684e30d5616f40a38b68811f2c54006808916260084321800d0d56022c271819f011b18b433192890016022c2fc81471919022e0308a2681130024040c00b011100860108081135502260ec8ae0810f0764041c00b15c5020600581d915650086005800d003e2afc4d5807f00422ae40328081143a2a3c15a8a99055a3de432c8f7a8043003425286ab034209dc72b8ac100422b0a040c00d032604ec0a580f91d8d01fe0058ab280fb0184523407b8b86030a036c643001900ce006800b059600cc321823105fa5354a664053865a08fca394037806e085200fc0090016007c6fe8169264e3a9408f917921b246ac02990b71efe3c5c730819321be1d0c7b14053803e37f40a581691d49007e7d0800d003e01ec279916b0806411403e827d1d4a014c53393c90296403c090954101b641a472e806d009501f6005807b09e6423c4c18ea5034602bc02c81d9019501ee0068079094a007e972808701123a9400f80d702c209f203ccfd3001901de00582150146045415a8f0e80e32cf456380090b722c9c0838b1a80c30024005807e80ab002c0918ae0807b002c1978ae11bbe28ca005c00d0606002a010c5b91945002e0058063001201540058233001a105c010803d0b720d649468ace80ab0324006401380b2172c00940498c7218ec591403d80422c5456b932d164100ee23d8c2e80170034005905f00760204254403b801a1ab4195837506f60a5c836800d001601841d6832b0d5a0dec89283752102417c01d84a907a24f248e140198032060a005c00d00160124195929d01ca0184356837506f60a5c0c98361222e449415b953f01e20424a9681a3047e4f248b89179234e01c410b882701220024a92801b0082275436687171bdd002e006804906561ab401e800b2a5900f60068201007a003411f832b0d5a4b341ba819322f2002400680e5016e417c1fe840306c201dca928de70a36040c6f7845b16263fec38c83a3018900f600680e5047e02dc33d905f06561ab41bd92cd07ee100c159824b00924a746478375052e068c18380b5230604c449881cb233a000422a80090046036402a88272b1600f202ac169036203ec0f68e988047008c0b48e008093003420b800d04020034356832b06ea0dec14b8983038e323c0ba8055056e003432185c5045601240aa825a80ab0034356832b06ea0dec14b905f259a100c1fb8c8f130605d432181c702d60394197802101e20acc0848e5d1966015410a91830b6a19ec9b581ad014204cc0008e4300122b54a92801b041e0704051828f09e2172c187406194d20032024c00d0d5a0182010c07d001a01e40418ba5009200844d580e5157e01ec5d99079191e2eba041c00d00420804006808d01160084966859101062f72046c00d0092022c01080e5157e11ec2778fdb086e1f343d383c9034a2f52045c00d0042039455f847b0092022c5e040778b02100c03b408b9fb606945de4083801a00840728abf08f601247ed894f17b101ee0068201004101265da8079174e01241d18bc28093003401080e5157e01e45d3847b20be4b3400683fd298500860068303001a01240a5905f0952008403d8ea100f253ca03dc0790759012600689ab20be12a403c86ad0656138c4d0807d10ce158c9e292e1039e01ec01d9513009101ee238917523024f2437b4079801a29a4560807900f6287203ec303001901ee00689ab01ca074c55f4079841201e40358ab880f3003482f84a9001a001455c8235158d01de00693270cb238640b38ef680db01c4048406584122b0202cc257157d00b60688df901a200b47ca4049835a02345f64047801a011c356841715aa215c94685b700c1011e610804715aa4a34199812506e236ca023cc210c56198c4b982c7008e36cc5b987f71026407c44a86c11fce1edc300832f03ba060c9c34047858e30843158663008e19ac6e887711511011e6108125017602f404f8207246d00c6331813f008e30840a7803115aa209441682c70e9a50443b882d7151236ca023c00d082e2b541ac88570b6e))) (q (q (ReplayFast.packedGroup 6 0x94414f4013804a039c03580090252160409e84970f561ebc3e5875501e5003672b8025001204a42c080e701c62c3c5908abb027a16e4035800f0a962c0c0c38aa28017198c004808b00162c8455d889b1451002e01280630296039c09480a31d22022c3318e57001216040718483001616e4035800f0e3e125c51293650f5e00bc3aa807280170024001ca2f03a2035a000c08f014a0024000800d015a01b4005801313060bec44c83cf000605c442483cd16be00540978515041e5494162868500e100560b886730ce2017c00a80c102e6327200ac0b5004d004e00080ad02e2002c339867100da51cc02382cb05f50036000801f001a19cc1968171015a06bc075400d8016004c17b800d0002009425480ad008e05c2009c00d0002002c03685690ae205c4110867128e500360008003001600340e2817905ee15a42bb802d00621022006c001001601b400685610ad2083417b400d80160004009822d0019004e03682f704ba0832006c1710ce20004001800b001a01b411785770ae200b4204822102c2533c12d857500262e5c02b8e5d08ea144a009c67100ba06b2006c06d0635002e0018001014a02b40b886710ce600342588013058e4fcc116800b038615dc0158409289e0e2400c400b8002029405681710cde002c033955c8017000405280ad02e219cc338800d0962004ca398fed0015004e0b880c501e208bc7df93f0801b000405280ad02e221243398671038e51cc42282cb1fda0132005c53701f1000e000800b001a4bc4012916b25ca007c87c89ed00063a840228037160d003605680dd02e1002e11981210b72002c0a28115001a004c1ac813d00b5004e01f8358801b020c09581111509000e02c80f7003e04f401d400180da00540008b61251e4e146d490d90c46057c1844001804a0294001806d001a005400e801f08060fdc2c081750c52006c6eb8d211dc23b7c76880130a82002411486f7032645c40a491ab138e38fc0008431044a01042ac87f280370294001800d002a00240d9802500da007400f810308060fdc6ed858102ea18a40b386f71bce006c6688df922e2052402780130a8211648d5824b138e36e4000843121060a0414787f2803b05c4743800902ce007406e808e803b37dc7014015811e008c05b80152202440c00e80328047260c047804300460364025816100a604bc07580792749008e052808f003e010c5918153001a3e2c011802900e1011e338867316ca011a011c0250206179c22e85eb1f5e3d9c20183f7025e38047c980232381010e4c18043009205fc0478133034613cc004816910c20162024c08f0266068c0c084f301a63812023c6712185010e00185830b7218a403885cb00862afc4d581d9010641e406a40438cc6012402183591625010e2e58ca30a361b12006c0a5004a000c1cb83fd02e219c4339800d10ea2414119898702d5003601280a507fa05c4339867107fe0e5c00180431fea0e242ba800d1122069c00c812c801b08cc11489870019010e052802507fe010c1658030808701b40f24031a99e0c22009c16d1869000e0018083141a07646494003800602bc2738043002651a441287a7024e00c40ab8a0280634c8c0404003815e000c03884ef157e2c4c50880590062011c54640038006010e50c8cb103b20272001c0af0006004e58980131421000e05780a501fe3e4c1e083bf00de009403b840307fa380400f8f8b0086000c7ce85cb08f63ec4139811908de45743ba8f67068a3e02014cee513061a1c24084870051000e02183bf085209cc001877480ef02bc05280ff1f2605c40ae8faf0cde00042a780771f6103fe0128e5707ee29841f881711f5e3e7400f8f8b0cde19c4214844918e231ac2f687de815f32b405781d9142d03dea29801e81d702ac10a90e1029a3c32074d23304ea34a41c38a7e81c324b410a40dd89e605ec0b740cf95462a64550919b020d030610a818902863c32054c06b0b720dba052c4a90049028e40391691b863a84042c26d003d01e655582ad0151009603c8024806f06bc00f4025806e52a401280e9015a03740518131003e0214085900925e204fa042c0ff18b2021201bc02501d202b42b38f91006e047400f810b01fd00de01280e90ace3e442b4800101ba028c339866f015a16042a68f65006e03fc00f40379ae635c497880371cc604d478c4025821a00947d48e5d002a05fc06094a8804b04340128b2300e213bc59a407784365362012c10d030604647b28077014a3e440129268814b02947d58183021a04647b280cf000206140c680e10ce2155c2ad80eb02aa13bc0a640eb8002043408c8f6509ce35cc6b8824b046e3d6459c85a9048603ac7cd80f7003e534417c85ef00ae0afc25a418d821a01c203bc4e7021a19bc33d85c50b3e028c03b81550c3613d402b40cf821a49fc16982a300da07fc067866f0145061603680a283073eb408681818b9601c2052c581014905fe00a921c810b3e241368dfe808b011404240ff84de37fa052c06d0149025e19680fe80ab015403f808783b22afa02ac005012e0b0404392a100a9025e002809682fb199c3038ad1159e4a845584097812e076456a417b8ce219cc11c4087810e2c7a0bbc16d031100ae05694e703863fd4204400b801600aa065c00b019500360058eb2800b001400640df8016) (ReplayFast.packedGroup 5 0xb498c803480674e1c5584027800a001c0138071157e076406a808302c61a2a013c00b000a009c038402d801a263a013c6631cae416c03f400b800e045c0314007800e01fc00381d9157e074400581171439002e00580070156019454c8ab9158200e40358f7113a63a7a005c007000a01b4084808701aa020c05080b90b7a062a003c02701c601b4084800701aa020c24180190cc6002c06a80d7026e16e4a0580bf01a2061c064400b800e002c06a4027800e035401380190056079c97187cd104a4f3c2778082804f001c016802701a900b62dc80c2800f001c01981d90032198c0168b1f01da4cb4103801115a9009e0838b1e800f00cc003802716c600aa013c027000e00340674027800e038c01981f5005616f454d82c10405001e08b800703a228a2003c0e30066006431d806d0212009c27081d1000d009e015932d132616ec56682070021001e0a581f3021e01cc50f8333000e009a019c1d9162601b408480310b8a07645898097011500c60a78b152946082409c402da85236cc6e8402b885e0d62014c02b00522b52015d28d0c5a2b440ec8b9d01b500a686590510c5a0494aa540118b8a0042000c15b0001009e0898000804b0b74000402381ca000200fc0a7000100760358234803708fc0a34019800a01c200ac00511fa00d409d83330195004e0408058800b00240028055000a047c047400d8296092c031800d001202ac15681d1042a4d94747400d80c6035403f824b0017020c08d81008003003404a800101ea002c056816506b60d7400a80ef000203d4005802507fa0014047823d002500560068001000a023c0588012801b009400080f50016007c1fe800d0132026c8ac928f02a2037c538818f11a50036006801397a6004c004800101ea002c056816506aa05f2009c0090026000407a800b015a05941aa8e57000a1f5482881d900b20562009c00101ea002c056808301aa004c05d80bd129e02ca009c00b01aa020c00080f5015a05941aa801301b64cb406640138002007c002821900160354041800101ea02b40b28355265a04f404984990121003600080f5001602b4012816506b60d7400283fd080601b422580fd01de00348d380fb0b861694834820d018d003600080f5001600941fe807a8017000400280a480030004094802501ce01c42cb800901c6002c271800d162a2b0409e8147004a039c05580891d364b944e98df1010a3d7a006c0e30016138c0948581004a039c2dc800d1572023403a8b0101c203a4055814f29463c32006c5b90cc6038c005800d004a039c241806b002601fca059405156e061c0fa80ab15320ab47af88790a6e)) (q (ReplayFast.packedGroup 4 0x4c002800300e2198c004919b00160ef4a51400ba336002a001c00500e2000c00a800f160201d4030400f801204f45e9802a8017198c1de8b148007001c00580ad000a01c40048e57000604f458b803d00a1000e00a8013040e0044003800b000a01c40048e5700461604001801b04c200a2001c6630116000c034800f1599005600982070022002c00280710cc60024091808b002a01a450f40158e3e01a4568400b8012004c10385b917a6035c091800a8027001403886630026001c2c0801515422ae41788b14802b01c433180130c560024012801516c61ce454c80710cc6003444a8021064e0b1c00b402580fe027c09e85bd1ba10056003801300e2002400a8a9913262a8a00ac663003e00342de84e50282076439c8abe8027004c33180188027001c2c0801315722b041139023158602b403540138026002400380230b0200542dc8bd3030e048200ac7ed0e722c52009c0070046098400480631ba22f4c082808b0152000a005c1d1145d001e0048007002a04f40368013021200c40058013800e005409e8012804301c4a5b807e802b01fc043801500da0424032401580da042400c80e3004e001c0998025004201d4019807d005a0dcc01780148067542c27990f9156d009603f8019004e0ccc1978007026627bc4c180250066) (q (ReplayFast.packedGroup 1 0x1454c8ab90b022b0400080ad003900063418ac300120cbc0108325000100262e586390b72395c66240058026001c1258177003e0504271800c8007) (ReplayFast.packedGroup 0 0xc80070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30010 : (runProg 6 (evenMask 217) (s30010,get4 s30010 0) p30010).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h20 h28 h30 h44 h46 h56 h64 h76 h84 h90 h91 h104 h106 h107 h114 h117 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u27 := (R u91 Z1341 91)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s30010 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3858,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z854 65),(R (R Z4861 u76 76) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1860,(R Z5560 u114 114),Z1860,Z1860⟩,⟨(R u57 Z2941 57),(R Z6845 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z166 u20 20),(R Z4082 u106 106),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1135 7),(R Z5019 u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,(R (R Z5768 u106 106) u114 114),Z2083,Z2083⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7056,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z4306 u90 90),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R u91 Z1393 91),(R (R (R Z5138 u20 20) u84 84) u106 106),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2430,(R Z6130 u28 28),Z2430,Z2430⟩,⟨Z3445,(R Z7359 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z632,(R Z4688 u114 114),Z632,Z632⟩,⟨(R u1 Z1669 1),(R (R Z5330 u90 90) u106 106),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2666,(R Z6614 u44 44),Z2666,Z2666⟩,⟨Z3645,(R Z7738 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3880,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z938 u20 20) u27 27),(R (R Z4908 u20 20) u84 84),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R u117 Z1911 117),(R Z5632 u114 114),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2962 121),Z6885,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z268,(R (R Z4142 u20 20) u84 84),Z268,Z268⟩,⟨(R u71 Z1172 71),(R (R (R Z5063 u20 20) u84 84) u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2210 u44 44),(R Z5817 u114 114),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3261 u125 125),(R Z7129 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u65 Z418 65),Z4423,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1499 u125 125),(R (R (R (R Z5159 u20 20) u84 84) u107 107) u114 114),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2486,(R Z6195 u28 28),Z2486,Z2486⟩,⟨Z3498,(R Z7542 u44 44),Z3498,Z3498⟩⟩,⟨⟨Z686,(R (R Z4745 u76 76) u114 114),Z686,Z686⟩,⟨Z1726,(R Z5361 u90 90),Z1726,Z1726⟩,⟨(R u117 Z2749 117),(R Z6690 u44 44),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3692,(R (R (R Z7759 u28 28) u44 44) u104 104),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3986 u76 76) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u117 Z1056 117),(R Z4939 u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1959,(R Z5672 u107 107),Z1959,Z1959⟩,⟨(R u121 Z3046 121),Z6920,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z296,(R (R Z4182 u20 20) u84 84),Z296,Z296⟩,⟨(R u57 Z1242 57),(R (R (R (R Z5082 u20 20) u84 84) u90 90) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2321,Z5957,Z2321,Z2321⟩,⟨Z3335,(R Z7159 u44 44),Z3335,Z3335⟩⟩,⟨⟨Z460,(R Z4531 u114 114),Z460,Z460⟩,⟨Z1581,(R (R Z5186 u20 20) u84 84),Z1581,Z1581⟩,⟨Z2579,Z6402,Z2579,Z2579⟩,⟨Z3545,(R (R Z7593 u28 28) u44 44),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1782,(R (R Z5381 u90 90) u106 106),Z1782,Z1782⟩,⟨(R u62 Z2790 62),Z6737,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3741,(R Z7810 u104 104),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4042 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1105,(R Z4982 u107 107),Z1105,Z1105⟩,⟨(R u7 Z1992 7),(R Z5715 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3121,(R (R Z6996 u28 28) u104 104),Z3121,Z3121⟩⟩,⟨⟨(R u71 Z326 71),Z4251,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u91 Z1373 91),(R (R (R Z5117 u20 20) u84 84) u106 106),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u126 Z2388 126),Z6029,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3384,(R Z7250 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4599 u107 107) u114 114),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1606,(R Z5258 u106 106),Z1606,Z1606⟩,⟨Z2640,Z6502,Z2640,Z2640⟩,⟨Z3596,(R Z7690 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u16 Z782 16),(R (R Z4828 u76 76) u106 106),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1822,Z5510,Z1822,Z1822⟩,⟨(R Z2876 u120 120),Z6762,(R Z2876 u120 120),(R Z2876 u120 120)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3862,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z873,(R (R Z4867 u76 76) u106 106),Z873,Z873⟩,⟨(R Z1867 u104 104),(R Z5575 u114 114),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u57 Z2945 57),Z6856,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4093,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1143 7),(R Z5024 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2099 57),(R Z5781 u106 106),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z3233 u64 64),(R Z7063 u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4371,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1461,(R (R (R Z5142 u20 20) u84 84) u114 114),Z1461,Z1461⟩,⟨Z2441,Z6142,Z2441,Z2441⟩,⟨Z3451,(R Z7502 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z644,Z4731,Z644,Z644⟩,⟨(R u65 Z1694 65),(R Z5339 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 Z2672 56),(R Z6634 u104 104),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3661,(R (R Z7744 u28 28) u44 44),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3884,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z943 u27 27),(R (R (R Z4912 u20 20) u84 84) u107 107),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1925,(R Z5638 u114 114),Z1925,Z1925⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6890,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z284,(R (R (R Z4152 u20 20) u84 84) u106 106),Z284,Z284⟩,⟨Z1184,(R (R (R Z5067 u20 20) u84 84) u114 114),Z1184,Z1184⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z5831,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3294 126),(R Z7135 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4432 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 Z1541 126),(R (R Z5165 u20 20) u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2505 u80 80) u104 104),Z6247,(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3505,Z7550,Z3505,Z3505⟩⟩,⟨⟨(R Z702 u80 80),(R (R (R Z4751 u20 20) u76 76) u84 84),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1739,(R Z5365 u90 90),Z1739,Z1739⟩,⟨(R u117 Z2761 117),(R Z6699 u44 44),(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3710,(R (R Z7763 u28 28) u44 44),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3996 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1070,(R Z4944 u90 90),Z1070,Z1070⟩,⟨(R Z1971 u104 104),(R Z5679 u107 107),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z6927 u104 104),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4191 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5102 u20 20) u84 84),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2332,Z5974,Z2332,Z2332⟩,⟨Z3352,(R Z7167 u44 44),Z3352,Z3352⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z4554 u106 106) u107 107),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u91 Z1585 91),(R (R Z5198 u90 90) u106 106),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2585,(R Z6411 u28 28),Z2585,Z2585⟩,⟨Z3550,Z7605,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4778 u76 76) u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1791,(R (R Z5389 u90 90) u107 107),Z1791,Z1791⟩,⟨Z2825,Z6741,Z2825,Z2825⟩,⟨Z3756,(R Z7825 u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4051 u20 20) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1116,Z4991,Z1116,Z1116⟩,⟨(R u7 Z1997 7),(R Z5726 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z3181 62),(R Z7011 u104 104),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4263 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 Z1378 91),(R (R (R Z5121 u20 20) u84 84) u114 114),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2402,Z6058,Z2402,Z2402⟩,⟨Z3390,(R Z7256 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u16 Z557 16),(R Z4619 u107 107),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨Z1634,(R (R Z5271 u106 106) u114 114),Z1634,Z1634⟩,⟨Z2646,(R Z6518 u44 44),Z2646,Z2646⟩,⟨Z3611,(R Z7695 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u1 Z817 1),(R Z4833 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1830,Z5519,Z1830,Z1830⟩,⟨(R u56 Z2885 56),(R Z6796 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3868,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z887 u20 20),(R (R Z4883 u76 76) u114 114),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1893,(R Z5588 u106 106),Z1893,Z1893⟩,⟨(R u121 Z2949 121),(R Z6864 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4126 u20 20) u84 84) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1149 7),Z5040,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2145,(R Z5794 u107 107),Z2145,Z2145⟩,⟨Z3246,(R Z7085 u28 28),Z3246,Z3246⟩⟩,⟨⟨(R u1 Z389 1),(R Z4383 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1484,(R (R (R Z5149 u20 20) u84 84) u106 106),Z1484,Z1484⟩,⟨(R Z2450 u107 107),(R Z6155 u44 44),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3458,Z7520,Z3458,Z3458⟩⟩,⟨⟨Z651,(R (R Z4735 u76 76) u90 90),Z651,Z651⟩,⟨(R u65 Z1701 65),(R Z5344 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2700,Z6650,Z2700,Z2700⟩,⟨Z3672,(R (R Z7750 u28 28) u44 44),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3939 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z966 u84 84),(R (R Z4919 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1937,(R Z5657 u114 114),Z1937,Z1937⟩,⟨Z3018,Z6894,Z3018,Z3018⟩⟩,⟨⟨Z288,(R (R Z4163 u20 20) u84 84),Z288,Z288⟩,⟨Z1210,(R (R (R Z5074 u20 20) u84 84) u90 90),Z1210,Z1210⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5842 u114 114),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R Z3315 u120 120),Z7145,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z436,(R Z4447 u114 114),Z436,Z436⟩,⟨Z1555,(R (R Z5171 u20 20) u84 84),Z1555,Z1555⟩,⟨(R u57 Z2515 57),Z6366,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3521,Z7564,Z3521,Z3521⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R Z1761 u114 114),(R Z5371 u90 90),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6715,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,⟨Z3716,(R Z7767 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4007 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1082,(R Z4950 u90 90),Z1082,Z1082⟩,⟨Z1975,Z5685,Z1975,Z1975⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6957,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4211,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5106 u20 20) u84 84) u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2342 u125 125),(R Z5991 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3359,(R Z7205 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R Z4567 u106 106) u114 114),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R u91 Z1590 91),(R Z5225 u106 106),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2620,(R Z6430 u104 104),Z2620,Z2620⟩,⟨Z3568,(R Z7628 u44 44),Z3568,Z3568⟩⟩,⟨⟨(R u16 Z770 16),(R (R (R Z4793 u76 76) u90 90) u114 114),(R u16 Z770 16),(R u16 Z770 16)⟩,⟨(R Z1813 u107 107),(R Z5396 u90 90),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2851 u53 53),Z6745,(R Z2851 u53 53),(R Z2851 u53 53)⟩,⟨Z3762,Z7831,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4058 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1123,(R Z4996 u114 114),Z1123,Z1123⟩,⟨(R u71 Z2021 71),(R Z5742 u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3202 126),(R Z7029 u104 104),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z334,(R (R Z4274 u90 90) u106 106),Z334,Z334⟩,⟨(R u91 Z1385 91),(R (R Z5127 u20 20) u84 84),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2411,Z6094,Z2411,Z2411⟩,⟨Z3422,(R Z7273 u104 104),Z3422,Z3422⟩⟩,⟨⟨Z620,Z4644,Z620,Z620⟩,⟨Z1650,(R Z5286 u114 114),Z1650,Z1650⟩,⟨Z2652,(R (R Z6553 u28 28) u44 44),Z2652,Z2652⟩,⟨Z3619,Z7710,Z3619,Z3619⟩⟩,⟨⟨(R u1 Z827 1),(R Z4841 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1846,Z5534,Z1846,Z1846⟩,⟨(R u56 Z2897 56),(R Z6829 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3876,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z4893 u76 76) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1899,(R (R Z5611 u106 106) u114 114),Z1899,Z1899⟩,⟨(R u121 Z2955 121),(R Z6876 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4136 u20 20) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2162 u44 44) u46 46),(R (R Z5805 u107 107) u114 114),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3257,(R Z7108 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u1 Z398 1),Z4391,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1495 u125 125),(R (R (R Z5155 u20 20) u84 84) u106 106),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2454,Z6166,Z2454,Z2454⟩,⟨Z3475,(R (R Z7527 u28 28) u44 44),Z3475,Z3475⟩⟩,⟨⟨Z657,(R Z4740 u76 76),Z657,Z657⟩,⟨Z1718,(R (R Z5353 u90 90) u106 106),Z1718,Z1718⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z6674 u44 44) u104 104),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3679,(R (R Z7754 u28 28) u104 104),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z3978 u20 20) u76 76) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1049 u53 53),(R Z4927 u106 106),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1949 u46 46),(R Z5665 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z3029 57),Z6898,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z292,(R (R Z4170 u20 20) u84 84),Z292,Z292⟩,⟨(R Z1232 u120 120),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2316 u46 46),(R Z5862 u114 114),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3325,(R Z7153 u104 104),Z3325,Z3325⟩⟩,⟨⟨Z452,(R Z4491 u114 114),Z452,Z452⟩,⟨(R Z1574 u27 27),(R (R (R Z5178 u20 20) u84 84) u114 114),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u121 Z2547 121),(R Z6386 u44 44),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3530,(R Z7589 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4760 u20 20) u76 76) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1765,(R (R Z5375 u90 90) u106 106),Z1765,Z1765⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6721 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3735,(R Z7799 u44 44),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4014 u76 76) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1101 u30 30),Z4971,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1984 7),Z5700,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3117,(R Z6982 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u71 Z321 71),Z4227,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u91 Z1368 91),(R (R Z5113 u20 20) u84 84),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2347 u125 125),(R Z6010 u104 104),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3376,(R Z7238 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z515,(R Z4587 u106 106),Z515,Z515⟩,⟨Z1595,Z5239,Z1595,Z1595⟩,⟨Z2632,Z6471,Z2632,Z2632⟩,⟨Z3591,(R (R Z7648 u28 28) u44 44),Z3591,Z3591⟩⟩,⟨⟨(R u16 Z777 16),(R Z4814 u76 76),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨(R Z1817 u107 107),(R (R Z5407 u90 90) u114 114),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2865 117),Z6756,(R u117 Z2865 117),(R u117 Z2865 117)⟩,⟨Z3776,Z7852,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z141,Z4068,Z141,Z141⟩,⟨Z1127,(R Z5006 u114 114),Z1127,Z1127⟩,⟨(R u56 Z2042 56),(R (R Z5756 u106 106) u107 107),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z3206 126),Z7046,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4280 u90 90) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1389 91),(R (R (R Z5132 u20 20) u84 84) u114 114),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2418,Z6107,Z2418,Z2418⟩,⟨Z3428,(R Z7287 u44 44),Z3428,Z3428⟩⟩,⟨⟨Z626,Z4667,Z626,Z626⟩,⟨(R Z1657 u80 80),Z5305,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2660,(R Z6587 u44 44),Z2660,Z2660⟩,⟨Z3635,(R (R Z7723 u44 44) u104 104),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z847 65),(R Z4848 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1853,(R (R Z5545 u106 106) u114 114),Z1853,Z1853⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z6841 u28 28),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3859,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z856 65),(R (R (R Z4862 u76 76) u106 106) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1864,Z5561,Z1864,Z1864⟩,⟨(R u57 Z2942 57),(R Z6846 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4083 u106 106),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1137 7),(R Z5020 u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2086 57),(R Z5772 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3211,(R Z7058 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z4307 u90 90),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R u91 Z1427 91),(R (R (R Z5139 u20 20) u84 84) u107 107),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2431,(R Z6131 u28 28),Z2431,Z2431⟩,⟨Z3446,Z7375,Z3446,Z3446⟩⟩,⟨⟨Z635,(R Z4691 u114 114),Z635,Z635⟩,⟨(R u1 Z1672 1),(R Z5332 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 Z2667 56),(R Z6615 u44 44),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3647,(R Z7741 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3881,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z940 u20 20),(R (R Z4909 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u117 Z1914 117),Z5633,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2963 121),Z6887,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z269,(R (R Z4143 u20 20) u84 84),Z269,Z269⟩,⟨(R u71 Z1174 71),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2212 u44 44),Z5818,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3263 u125 125),(R Z7130 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u65 Z421 65),Z4425,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1530 126),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2501 u104 104),(R Z6214 u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3500,Z7544,Z3500,Z3500⟩⟩,⟨⟨(R Z699 u80 80),(R Z4746 u76 76),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1729,(R Z5362 u90 90),Z1729,Z1729⟩,⟨(R u117 Z2755 117),(R Z6694 u44 44),(R u117 Z2755 117),(R u117 Z2755 117)⟩,⟨Z3696,(R (R Z7760 u28 28) u104 104),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3988 u76 76) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u117 Z1058 117),(R Z4940 u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1960,(R (R Z5674 u107 107) u114 114),Z1960,Z1960⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z6922 u28 28),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z297,(R (R Z4183 u20 20) u84 84),Z297,Z297⟩,⟨(R u57 Z1244 57),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2325,Z5958,Z2325,Z2325⟩,⟨Z3337,Z7161,Z3337,Z3337⟩⟩,⟨⟨Z461,(R Z4532 u114 114),Z461,Z461⟩,⟨Z1582,(R (R Z5192 u20 20) u84 84),Z1582,Z1582⟩,⟨Z2581,Z6406,Z2581,Z2581⟩,⟨Z3546,(R Z7594 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4767 u20 20) u76 76) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1787,(R (R (R Z5384 u90 90) u107 107) u114 114),Z1787,Z1787⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z6738 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,⟨Z3750,(R Z7813 u44 44),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4043 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1106,(R Z4985 u114 114),Z1106,Z1106⟩,⟨(R u7 Z1993 7),(R Z5716 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z6997 u28 28) u44 44),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4259 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u91 Z1374 91),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u126 Z2390 126),Z6030,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3385,(R (R Z7252 u28 28) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u16 Z547 16),(R Z4614 u107 107),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R u16 Z1614 16),(R Z5262 u114 114),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2642,Z6506,Z2642,Z2642⟩,⟨Z3608,(R (R Z7692 u28 28) u104 104),Z3608,Z3608⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4829 u76 76) u107 107),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1824,Z5513,Z1824,Z1824⟩,⟨(R u56 Z2881 56),(R Z6769 u28 28),(R u56 Z2881 56),(R u56 Z2881 56)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3863,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z882,(R (R Z4869 u76 76) u107 107),Z882,Z882⟩,⟨(R Z1869 u104 104),(R Z5576 u114 114),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u57 Z2946 57),(R Z6858 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z194,Z4095,Z194,Z194⟩,⟨(R u7 Z1145 7),(R Z5030 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2126 121),(R Z5788 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3234 u64 64),(R Z7064 u44 44),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z366 71),Z4372,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1469 u30 30),(R (R Z5143 u20 20) u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2443,Z6146,Z2443,Z2443⟩,⟨Z3452,Z7510,Z3452,Z3452⟩⟩,⟨⟨Z646,Z4732,Z646,Z646⟩,⟨(R u65 Z1695 65),(R Z5340 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 Z2677 56),(R Z6638 u44 44),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3663,(R Z7745 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3885,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z954 91),(R (R Z4913 u20 20) u84 84),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1928,(R Z5642 u114 114),Z1928,Z1928⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6891 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z285,(R (R (R Z4154 u20 20) u84 84) u107 107),Z285,Z285⟩,⟨(R u56 Z1191 56),(R (R Z5068 u20 20) u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z5837,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3302 126),(R Z7136 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4435 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1542 126),(R (R (R Z5166 u20 20) u84 84) u114 114),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2506 u80 80) u104 104),Z6271,(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,⟨Z3506,Z7555,Z3506,Z3506⟩⟩,⟨⟨Z703,(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),Z703,Z703⟩,⟨Z1751,(R Z5366 u90 90),Z1751,Z1751⟩,⟨(R u117 Z2764 117),Z6702,(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3712,(R (R Z7764 u28 28) u44 44),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3999 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1076,(R Z4945 u90 90),Z1076,Z1076⟩,⟨(R Z1972 u104 104),Z5680,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3071,(R Z6928 u44 44),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z314 7),Z4199,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5103 u20 20) u84 84),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2334,Z5978,Z2334,Z2334⟩,⟨Z3353,(R Z7168 u44 44),Z3353,Z3353⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R Z4555 u106 106) u107 107),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R u91 Z1586 91),(R (R Z5202 u90 90) u114 114),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2586,Z6418,Z2586,Z2586⟩,⟨Z3563,Z7610,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4785 u76 76) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1792,(R (R Z5391 u90 90) u114 114),Z1792,Z1792⟩,⟨(R u56 Z2830 56),Z6742,(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3757,(R Z7826 u104 104),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4052 u20 20) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1118,(R Z4992 u106 106),Z1118,Z1118⟩,⟨(R u71 Z2016 71),(R Z5732 u114 114),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7014,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4264 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1379 91),(R (R Z5122 u20 20) u84 84),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2404,Z6074,Z2404,Z2404⟩,⟨Z3412,Z7265,Z3412,Z3412⟩⟩,⟨⟨Z599,Z4623,Z599,Z599⟩,⟨Z1637,(R Z5275 u106 106),Z1637,Z1637⟩,⟨Z2647,Z6526,Z2647,Z2647⟩,⟨Z3613,(R Z7696 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z821 1),(R Z4837 u76 76),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1831,(R Z5522 u106 106),Z1831,Z1831⟩,⟨(R u56 Z2888 56),Z6798,(R u56 Z2888 56),(R u56 Z2888 56)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3873,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4884 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1894 u53 53),Z5607,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 Z2951 121),(R Z6865 u44 44),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4127 u20 20) u84 84) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1158 71),Z5041,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R Z5796 u107 107) u114 114),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3254,Z7093,Z3254,Z3254⟩⟩,⟨⟨(R u1 Z392 1),(R Z4384 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1485,(R (R (R Z5150 u20 20) u84 84) u106 106),Z1485,Z1485⟩,⟨Z2451,Z6158,Z2451,Z2451⟩,⟨Z3469,(R Z7523 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z652,(R Z4737 u76 76),Z652,Z652⟩,⟨(R u65 Z1703 65),(R (R Z5346 u90 90) u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z6654 u104 104),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3674,(R Z7751 u28 28),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3974 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,(R Z4921 u90 90),Z1023,Z1023⟩,⟨Z1940,Z5658,Z1940,Z1940⟩,⟨(R u57 Z3019 57),Z6895,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z289,(R (R (R Z4165 u20 20) u84 84) u114 114),Z289,Z289⟩,⟨Z1222,(R (R (R Z5075 u20 20) u84 84) u90 90),Z1222,Z1222⟩,⟨Z2295,Z5846,Z2295,Z2295⟩,⟨Z3317,Z7146,Z3317,Z3317⟩⟩,⟨⟨Z440,Z4467,Z440,Z440⟩,⟨Z1557,(R (R (R Z5172 u20 20) u84 84) u114 114),Z1557,Z1557⟩,⟨(R u57 Z2522 57),Z6370,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3524,(R Z7568 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5372 u90 90),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R (R u117 Z2770 117) u125 125),Z6717,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,⟨Z3719,(R Z7768 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4010 u76 76) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1088,(R Z4951 u90 90),Z1088,Z1088⟩,⟨(R Z1976 u104 104),Z5691,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z6961 u28 28),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4212,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5107 u20 20) u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2344 u125 125),Z5998,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3372,Z7207,Z3372,Z3372⟩⟩,⟨⟨Z493,(R Z4582 u106 106),Z493,Z493⟩,⟨(R u91 Z1591 91),Z5227,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2623,Z6442,Z2623,Z2623⟩,⟨Z3569,Z7630,Z3569,Z3569⟩⟩,⟨⟨(R u16 Z771 16),(R (R Z4794 u76 76) u90 90),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨Z1814,(R (R Z5397 u90 90) u114 114),Z1814,Z1814⟩,⟨(R u117 Z2862 117),Z6746,(R u117 Z2862 117),(R u117 Z2862 117)⟩,⟨Z3763,(R (R Z7844 u44 44) u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4059 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1124,Z4997,Z1124,Z1124⟩,⟨(R u71 Z2022 71),Z5745,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3203 126),(R Z7032 u44 44),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4275 u90 90) u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u91 Z1386 91),(R (R (R Z5128 u20 20) u84 84) u106 106),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2412,Z6098,Z2412,Z2412⟩,⟨Z3424,(R Z7274 u44 44),Z3424,Z3424⟩⟩,⟨⟨Z621,(R Z4649 u114 114),Z621,Z621⟩,⟨(R Z1653 u80 80),(R Z5292 u114 114),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2656,(R (R Z6555 u28 28) u44 44),Z2656,Z2656⟩,⟨Z3620,(R Z7713 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z840 65),(R Z4842 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1847,(R Z5536 u114 114),Z1847,Z1847⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z6835 u44 44),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3877,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z915 u90 90) u114 114),(R (R Z4904 u20 20) u84 84),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u117 Z1900 117),(R Z5617 u107 107),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2956 121),(R Z6878 u44 44),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4138 u20 20) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5059 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2204,(R (R Z5806 u107 107) u114 114),Z2204,Z2204⟩,⟨(R Z3258 u125 125),(R Z7118 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4399 u114 114),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1496 u125 125),(R (R (R Z5156 u20 20) u84 84) u106 106),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u16 Z2463 16),Z6178,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3489,(R Z7529 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u16 Z663 16),(R (R Z4741 u76 76) u106 106),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1720,(R Z5355 u90 90),Z1720,Z1720⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R Z6675 u44 44) u104 104),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,⟨Z3689,(R (R Z7755 u28 28) u44 44),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z3979 u20 20) u76 76) u84 84),Z35,Z35⟩,⟨Z1051,(R Z4931 u114 114),Z1051,Z1051⟩,⟨(R Z1950 u46 46),(R (R Z5666 u106 106) u114 114),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z3030 57),Z6899,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z293,(R (R Z4171 u20 20) u84 84),Z293,Z293⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2318 u46 46),Z5868,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3326,(R Z7154 u44 44),Z3326,Z3326⟩⟩,⟨⟨Z453,Z4506,Z453,Z453⟩,⟨(R Z1578 u27 27),(R (R (R Z5181 u20 20) u84 84) u114 114),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6390,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3531,(R Z7590 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1771,(R (R (R Z5376 u90 90) u106 106) u114 114),Z1771,Z1771⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6731,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3737,Z7801,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4019 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1102 u30 30),(R Z4973 u114 114),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1986 7),(R (R Z5708 u106 106) u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3118,Z6990,Z3118,Z3118⟩⟩,⟨⟨(R u71 Z322 71),Z4228,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 Z1369 91),(R (R Z5114 u20 20) u84 84),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u126 Z2377 126),(R Z6014 u44 44),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3378,(R Z7244 u44 44),Z3378,Z3378⟩⟩,⟨⟨(R Z518 u27 27),(R Z4591 u107 107),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u91 Z1597 91),Z5245,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2633,Z6486,Z2633,Z2633⟩,⟨Z3593,(R Z7673 u104 104),Z3593,Z3593⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4816 u76 76) u106 106),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1818,(R Z5410 u90 90),Z1818,Z1818⟩,⟨(R u117 Z2866 117),Z6757,(R u117 Z2866 117),(R u117 Z2866 117)⟩,Z3778⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4071,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1128,Z5011,Z1128,Z1128⟩,⟨(R u56 Z2044 56),(R (R Z5759 u106 106) u107 107),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3207 126),(R Z7048 u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z4283 u90 90),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R u91 Z1390 91),(R (R Z5133 u20 20) u84 84),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2423,Z6114,Z2423,Z2423⟩,⟨Z3430,(R Z7288 u44 44),Z3430,Z3430⟩⟩,⟨⟨Z628,Z4668,Z628,Z628⟩,⟨(R Z1658 u80 80),Z5312,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2661,Z6594,Z2661,Z2661⟩,⟨Z3641,(R Z7725 u104 104),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4849 u76 76) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1854,(R Z5549 u106 106),Z1854,Z1854⟩,⟨(R u57 Z2938 57),(R Z6842 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3860,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z859,(R (R Z4863 u76 76) u106 106),Z859,Z859⟩,⟨(R Z1865 u104 104),Z5564,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u57 Z2943 57),(R Z6847 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4084 u106 106),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1139 7),(R Z5022 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),(R (R Z5777 u106 106) u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3231,Z7060,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z344 7),(R Z4310 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5140 u20 20) u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2435,Z6134,Z2435,Z2435⟩,⟨Z3447,(R Z7393 u44 44),Z3447,Z3447⟩⟩,⟨⟨Z637,Z4704,Z637,Z637⟩,⟨(R u65 Z1689 65),(R (R Z5334 u90 90) u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2668,Z6622,Z2668,Z2668⟩,⟨Z3649,(R Z7742 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3882,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z941 u20 20) u27 27),(R (R Z4910 u20 20) u84 84),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1919,Z5636,Z1919,Z1919⟩,⟨(R (R u121 Z2964 121) u125 125),Z6888,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z270,(R (R (R Z4150 u20 20) u84 84) u106 106),Z270,Z270⟩,⟨(R u71 Z1175 71),(R (R Z5065 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2285,Z5821,Z2285,Z2285⟩,⟨(R u126 Z3291 126),(R (R Z7132 u28 28) u104 104),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4430 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1535 126),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2502 u80 80) u104 104),(R Z6218 u44 44),(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3501,(R Z7547 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R Z700 u80 80),(R Z4749 u76 76),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1734,(R (R Z5363 u90 90) u106 106),Z1734,Z1734⟩,⟨(R u117 Z2757 117),(R Z6695 u44 44),(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3707,(R (R Z7761 u28 28) u104 104),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3994 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u117 Z1064 117),(R Z4941 u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1968,(R Z5675 u107 107),Z1968,Z1968⟩,⟨(R u121 Z3055 121),Z6924,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z298,(R (R Z4184 u20 20) u84 84),Z298,Z298⟩,⟨(R u57 Z1245 57),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2328,Z5959,Z2328,Z2328⟩,⟨Z3341,(R (R Z7163 u44 44) u104 104),Z3341,Z3341⟩⟩,⟨⟨Z462,Z4547,Z462,Z462⟩,⟨Z1583,(R Z5194 u90 90),Z1583,Z1583⟩,⟨Z2582,(R Z6409 u28 28),Z2582,Z2582⟩,⟨Z3547,(R Z7595 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4768 u76 76) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1788,(R (R Z5385 u90 90) u107 107),Z1788,Z1788⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6739,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,⟨Z3753,(R (R Z7823 u44 44) u104 104),Z3753,Z3753⟩⟩⟩,⟨⟨⟨Z87,(R Z4046 u76 76),Z87,Z87⟩,⟨Z1108,Z4986,Z1108,Z1108⟩,⟨(R u7 Z1995 7),(R (R Z5719 u107 107) u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6999 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4260 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u91 Z1375 91),(R (R Z5119 u20 20) u84 84),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u126 Z2394 126),Z6031,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3386,(R Z7254 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z548,(R Z4615 u107 107),Z548,Z548⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5267,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2643,Z6510,Z2643,Z2643⟩,⟨Z3609,(R (R Z7693 u28 28) u44 44),Z3609,Z3609⟩⟩,⟨⟨Z811,(R Z4830 u76 76),Z811,Z811⟩,⟨Z1825,(R Z5515 u114 114),Z1825,Z1825⟩,⟨(R u56 Z2882 56),Z6794,(R u56 Z2882 56),(R u56 Z2882 56)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3864,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z884,(R (R (R Z4870 u76 76) u107 107) u114 114),Z884,Z884⟩,⟨(R Z1870 u104 104),Z5586,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u57 Z2947 57),(R Z6859 u44 44),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4115,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5036 u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2128 121),(R (R Z5790 u107 107) u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3235 u64 64),Z7083,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4377,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R Z1470 u30 30),(R (R Z5146 u20 20) u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2448 u107 107),(R Z6150 u104 104),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3454,(R Z7512 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z647,(R (R (R Z4733 u20 20) u76 76) u84 84),Z647,Z647⟩,⟨(R u65 Z1698 65),(R Z5341 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 Z2678 56),(R Z6639 u44 44),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3665,(R Z7746 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3886,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z958 91),(R (R Z4914 u20 20) u84 84),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1930,Z5652,Z1930,Z1930⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6892,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z286,(R (R (R Z4156 u20 20) u84 84) u107 107),Z286,Z286⟩,⟨(R u56 Z1197 56),(R (R Z5071 u20 20) u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z5838 u114 114),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3303 126),(R Z7141 u44 44),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4436 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1546 126),(R (R Z5167 u20 20) u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2507,Z6350,Z2507,Z2507⟩,⟨Z3517,(R (R Z7557 u44 44) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R Z704 u80 80),(R (R (R Z4754 u20 20) u76 76) u84 84),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R (R Z1759 u106 106) u114 114),(R (R Z5367 u90 90) u114 114),(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6710,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,⟨Z3713,(R (R Z7765 u28 28) u44 44),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4000 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1077,(R (R Z4946 u90 90) u114 114),Z1077,Z1077⟩,⟨(R Z1973 u104 104),(R Z5681 u114 114),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z6949 u28 28),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),Z4203,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1279 121),(R (R Z5104 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2336,Z5986,Z2336,Z2336⟩,⟨Z3355,Z7175,Z3355,Z3355⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4559 u106 106),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1588,(R Z5206 u90 90),Z1588,Z1588⟩,⟨Z2613,Z6422,Z2613,Z2613⟩,⟨Z3564,(R Z7613 u104 104),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4787 u76 76) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1794,(R Z5392 u90 90),Z1794,Z1794⟩,⟨(R u56 Z2832 56),(R Z6743 u104 104),(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z3759,(R Z7827 u44 44),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4055,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1119,(R Z4993 u107 107),Z1119,Z1119⟩,⟨(R u71 Z2018 71),Z5736,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3200 126),(R Z7017 u104 104),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4266 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1381 91),(R (R Z5125 u20 20) u84 84),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2406,Z6079,Z2406,Z2406⟩,⟨Z3413,(R Z7267 u104 104),Z3413,Z3413⟩⟩,⟨⟨Z609,(R Z4627 u114 114),Z609,Z609⟩,⟨Z1641,(R Z5276 u106 106),Z1641,Z1641⟩,⟨Z2649,Z6530,Z2649,Z2649⟩,⟨Z3615,Z7705,Z3615,Z3615⟩⟩,⟨⟨(R u1 Z823 1),(R Z4838 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1834,(R Z5523 u107 107),Z1834,Z1834⟩,⟨(R u56 Z2890 56),(R Z6808 u28 28),(R u56 Z2890 56),(R u56 Z2890 56)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3874,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z4888 u76 76),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R Z1895 u53 53),(R (R Z5608 u106 106) u107 107),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u121 Z2952 121),Z6867,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4128 u20 20) u84 84) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5042 u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5797 u107 107),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3255,(R Z7097 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u1 Z395 1),(R Z4387 u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1487,(R (R (R (R Z5151 u20 20) u84 84) u106 106) u114 114),Z1487,Z1487⟩,⟨(R Z2452 u107 107),Z6162,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3471,(R Z7524 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u16 Z653 16),(R Z4738 u76 76),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R u65 Z1704 65),(R Z5351 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6666,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3675,(R Z7752 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3975 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1044,Z4925,Z1044,Z1044⟩,⟨(R Z1945 u46 46),Z5661,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z3020 57),(R Z6896 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z290,(R (R (R Z4167 u20 20) u84 84) u114 114),Z290,Z290⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5076 u20 20) u84 84) u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2306,Z5852,Z2306,Z2306⟩,⟨Z3318,(R Z7147 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z446,(R Z4474 u106 106),Z446,Z446⟩,⟨Z1562,(R (R Z5173 u20 20) u84 84),Z1562,Z1562⟩,⟨(R Z2530 u53 53),Z6374,(R Z2530 u53 53),(R Z2530 u53 53)⟩,⟨Z3527,(R Z7578 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R (R (R (R Z4758 u20 20) u76 76) u84 84) u106 106),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨(R (R Z1763 u106 106) u114 114),(R (R (R Z5373 u90 90) u106 106) u107 107),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6719,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,⟨Z3722,(R Z7792 u44 44),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4011 u76 76) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1098 u30 30),Z4968,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1977,(R Z5693 u114 114),Z1977,Z1977⟩,⟨Z3102,(R Z6972 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R u71 Z319 71),(R Z4215 u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1312 u28 28),(R (R Z5108 u20 20) u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2345 u125 125),Z6002,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3373,Z7213,Z3373,Z3373⟩⟩,⟨⟨Z500,(R Z4583 u106 106),Z500,Z500⟩,⟨(R u91 Z1592 91),(R Z5229 u114 114),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2625,Z6446,Z2625,Z2625⟩,⟨Z3570,(R Z7633 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u16 Z774 16),(R (R Z4797 u76 76) u90 90),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨(R Z1815 u107 107),(R (R Z5403 u90 90) u114 114),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2863 117),Z6747,(R u117 Z2863 117),(R u117 Z2863 117)⟩,⟨Z3773,(R Z7849 u44 44),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4060 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1125,Z5000,Z1125,Z1125⟩,⟨(R u71 Z2023 71),Z5752,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3204 126),Z7041,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R (R Z4276 u90 90) u106 106),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u91 Z1387 91),(R (R (R Z5129 u20 20) u84 84) u107 107),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2413,Z6102,Z2413,Z2413⟩,⟨Z3425,Z7276,Z3425,Z3425⟩⟩,⟨⟨Z623,(R Z4651 u114 114),Z623,Z623⟩,⟨(R Z1655 u80 80),Z5296,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2657,(R Z6562 u28 28),Z2657,Z2657⟩,⟨Z3632,(R Z7714 u44 44),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4843 u76 76) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1848,Z5541,Z1848,Z1848⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z6839 u28 28),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3878,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z4905 u20 20) u84 84) u90 90),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u117 Z1903 117),(R (R Z5619 u107 107) u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2957 121),(R Z6879 u44 44),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z247,(R (R Z4139 u20 20) u84 84),Z247,Z247⟩,⟨(R u71 Z1169 71),(R (R Z5060 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2207,(R Z5810 u107 107),Z2207,Z2207⟩,⟨(R Z3259 u125 125),(R Z7124 u44 44),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u1 Z402 1),Z4415,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1497 u125 125),(R (R (R Z5157 u20 20) u84 84) u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6190,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3491,Z7539,Z3491,Z3491⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4742 u76 76) u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1723,(R Z5356 u90 90),Z1723,Z1723⟩,⟨(R u117 Z2746 117),(R Z6682 u104 104),(R u117 Z2746 117),(R u117 Z2746 117)⟩,⟨Z3690,(R Z7756 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z3980 u20 20) u76 76) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u117 Z1053 117),Z4935,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1955,(R Z5670 u106 106),Z1955,Z1955⟩,⟨(R u57 Z3032 57),Z6900,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z294,(R (R Z4172 u20 20) u84 84),Z294,Z294⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5080 u20 20) u84 84) u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2319 u46 46),Z5911,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3328,Z7156,Z3328,Z3328⟩⟩,⟨⟨Z456,(R Z4515 u106 106),Z456,Z456⟩,⟨(R Z1579 u27 27),(R (R (R Z5182 u20 20) u84 84) u114 114),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6394,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3533,(R Z7591 u28 28),Z3533,Z3533⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R (R Z4762 u20 20) u76 76) u84 84) u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1773,(R (R Z5377 u90 90) u106 106),Z1773,Z1773⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6732,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3738,(R (R Z7808 u44 44) u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4026 u76 76) u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1103,Z4977,Z1103,Z1103⟩,⟨(R u7 Z1987 7),(R (R Z5711 u106 106) u114 114),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3119,(R Z6993 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R u71 Z324 71),(R Z4231 u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u91 Z1370 91),(R (R Z5115 u20 20) u84 84),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u126 Z2382 126),Z6022,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3380,(R Z7248 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R Z519 u27 27),(R Z4595 u107 107),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1598 91),Z5247,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2634,(R Z6494 u28 28),Z2634,Z2634⟩,⟨Z3594,(R Z7683 u44 44),Z3594,Z3594⟩⟩,⟨⟨(R u16 Z779 16),(R (R Z4820 u76 76) u114 114),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1819,(R Z5411 u90 90),Z1819,Z1819⟩,⟨Z2868,(R Z6759 u104 104),Z2868,Z2868⟩,Z3780⟩⟩,⟨⟨⟨Z163,Z4076,Z163,Z163⟩,⟨Z1129,(R (R Z5015 u106 106) u114 114),Z1129,Z1129⟩,⟨(R u56 Z2047 56),(R (R Z5762 u106 106) u114 114),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3208 126),(R Z7049 u44 44),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4288 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u91 Z1391 91),(R (R Z5136 u20 20) u84 84),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2425,Z6118,Z2425,Z2425⟩,⟨Z3441,(R Z7322 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z629,(R Z4686 u114 114),Z629,Z629⟩,⟨(R u1 Z1663 1),(R Z5328 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2663,Z6602,Z2663,Z2663⟩,⟨Z3642,(R Z7728 u44 44),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z851 65),(R Z4852 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1858,(R Z5557 u107 107),Z1858,Z1858⟩,⟨(R u57 Z2939 57),(R (R Z6843 u28 28) u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3861,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z864,(R (R Z4866 u76 76) u106 106),Z864,Z864⟩,⟨(R Z1866 u104 104),Z5565,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u57 Z2944 57),Z6854,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4091,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1141 7),(R (R Z5023 u107 107) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2095 57),(R (R Z5778 u106 106) u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3232 u64 64),Z7061,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4370,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1447,(R (R Z5141 u20 20) u84 84),Z1447,Z1447⟩,⟨Z2437,Z6138,Z2437,Z2437⟩,⟨Z3449,(R Z7491 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z641,Z4730,Z641,Z641⟩,⟨(R u65 Z1692 65),(R Z5338 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 Z2671 56),Z6626,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3651,(R (R Z7743 u28 28) u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z942 u20 20) u27 27),(R (R (R Z4911 u20 20) u84 84) u106 106),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1924,Z5637,Z1924,Z1924⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6889,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z271,(R (R (R Z4151 u20 20) u84 84) u106 106),Z271,Z271⟩,⟨Z1182,(R (R Z5066 u20 20) u84 84),Z1182,Z1182⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z5827 u114 114),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨(R u126 Z3293 126),(R Z7134 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4431 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1536 126),(R (R (R Z5164 u20 20) u84 84) u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2504 u80 80) u104 104),Z6226,(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3503,(R Z7548 u44 44),Z3503,Z3503⟩⟩,⟨⟨(R Z701 u80 80),(R Z4750 u76 76),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1735,(R (R Z5364 u90 90) u107 107),Z1735,Z1735⟩,⟨(R u117 Z2758 117),(R Z6698 u44 44),(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3708,(R (R Z7762 u28 28) u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3995 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u117 Z1067 117),(R (R Z4942 u90 90) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1969,(R Z5678 u107 107),Z1969,Z1969⟩,⟨(R u121 (R u91 Z3057 91) 121),Z6925,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4186 u20 20) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z5087 u20 20) u84 84) u90 90),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2330,Z5962,Z2330,Z2330⟩,⟨Z3351,(R Z7165 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4548,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u91 Z1584 91),(R Z5195 u90 90),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2584,(R Z6410 u28 28),Z2584,Z2584⟩,⟨Z3548,(R Z7596 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4774 u76 76) u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1790,(R (R Z5388 u90 90) u107 107),Z1790,Z1790⟩,⟨(R u126 Z2818 126),Z6740,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3754,(R Z7824 u104 104),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4050 u20 20) u84 84),Z88,Z88⟩,⟨Z1114,Z4990,Z1114,Z1114⟩,⟨(R u7 Z1996 7),(R Z5723 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7009,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4262 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u91 Z1376 91),(R (R Z5120 u20 20) u84 84),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2401,Z6046,Z2401,Z2401⟩,⟨Z3388,(R Z7255 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u16 Z551 16),(R Z4618 u107 107),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨Z1633,(R Z5269 u106 106),Z1633,Z1633⟩,⟨Z2645,(R Z6514 u104 104),Z2645,Z2645⟩,⟨Z3610,(R Z7694 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4832 u76 76) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1828,Z5516,Z1828,Z1828⟩,⟨(R u56 Z2884 56),Z6795,(R u56 Z2884 56),(R u56 Z2884 56)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3866,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z885 u20 20),(R (R Z4877 u76 76) u114 114),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1871,Z5587,Z1871,Z1871⟩,⟨(R u57 Z2948 57),Z6861,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4122 u20 20) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),Z5037,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5791 u107 107),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3245,Z7084,Z3245,Z3245⟩⟩,⟨⟨Z387,Z4379,Z387,Z387⟩,⟨(R Z1472 u30 30),(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2449 u107 107),(R Z6154 u44 44),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3456,(R Z7518 u44 44),Z3456,Z3456⟩⟩,⟨⟨Z649,(R Z4734 u76 76),Z649,Z649⟩,⟨(R u65 Z1700 65),(R (R Z5342 u90 90) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 Z2683 56),Z6646,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3670,(R (R Z7749 u28 28) u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3903 u20 20) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z961 91),(R (R (R Z4915 u20 20) u84 84) u114 114),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1931,(R Z5653 u106 106),Z1931,Z1931⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6893,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z287,(R (R Z4162 u20 20) u84 84),Z287,Z287⟩,⟨(R Z1203 u20 20),(R (R Z5072 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z5841 u114 114),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R u126 Z3306 126),Z7143,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4439,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1553,(R (R Z5170 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u57 Z2509 57),Z6358,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3519,(R Z7559 u104 104),Z3519,Z3519⟩⟩,⟨⟨Z705,(R (R (R Z4755 u20 20) u76 76) u84 84),Z705,Z705⟩,⟨(R Z1760 u106 106),(R Z5368 u90 90),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6713,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,⟨Z3715,(R Z7766 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4002 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1079,(R Z4947 u90 90),Z1079,Z1079⟩,⟨(R Z1974 u104 104),Z5682,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6955 u44 44),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z4204,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1280 121),(R (R (R Z5105 u20 20) u84 84) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2339,(R Z5990 u28 28),Z2339,Z2339⟩,⟨Z3357,(R Z7178 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4563 u106 106),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1589,Z5224,Z1589,Z1589⟩,⟨Z2619,Z6426,Z2619,Z2619⟩,⟨Z3566,(R Z7627 u44 44),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4792 u76 76) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1797,(R Z5395 u90 90),Z1797,Z1797⟩,⟨(R u56 Z2834 56),(R Z6744 u44 44),(R u56 Z2834 56),(R u56 Z2834 56)⟩,⟨Z3760,(R Z7828 u44 44),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4056,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1121,Z4994,Z1121,Z1121⟩,⟨(R u71 Z2019 71),(R Z5741 u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3201 126),Z7020,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4271 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u91 Z1384 91),(R (R Z5126 u20 20) u84 84),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2407,(R Z6082 u104 104),Z2407,Z2407⟩,⟨Z3415,Z7270,Z3415,Z3415⟩⟩,⟨⟨Z615,Z4643,Z615,Z615⟩,⟨Z1643,(R Z5283 u107 107),Z1643,Z1643⟩,⟨Z2651,(R (R Z6550 u28 28) u104 104),Z2651,Z2651⟩,⟨Z3616,(R Z7707 u104 104),Z3616,Z3616⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4839 u76 76) u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1837,(R Z5532 u106 106),Z1837,Z1837⟩,⟨(R u56 Z2894 56),Z6818,(R u56 Z2894 56),(R u56 Z2894 56)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3875,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z913 u84 84) u114 114),(R (R Z4889 u76 76) u114 114),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R Z1897 u53 53),(R Z5609 u106 106),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2953 121),(R (R Z6874 u44 44) u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4135 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5046 u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2161 u46 46),(R Z5800 u107 107),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3256,Z7107,Z3256,Z3256⟩⟩,⟨⟨(R u1 Z396 1),(R Z4388 u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1490,(R (R (R Z5152 u20 20) u84 84) u106 106),Z1490,Z1490⟩,⟨(R Z2453 u107 107),Z6163,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3472,(R (R Z7526 u28 28) u104 104),Z3472,Z3472⟩⟩,⟨⟨(R u16 Z654 16),(R Z4739 u76 76),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1712,(R Z5352 u90 90),Z1712,Z1712⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6670,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,⟨Z3677,(R Z7753 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3976 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1046 u53 53),Z4926,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1948 u46 46),(R Z5664 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z3021 57),(R Z6897 u44 44),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z291,(R (R (R Z4168 u20 20) u84 84) u114 114),Z291,Z291⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5077 u20 20) u84 84) u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2310,(R Z5855 u114 114),Z2310,Z2310⟩,⟨Z3319,Z7150,Z3319,Z3319⟩⟩,⟨⟨Z450,(R Z4475 u106 106),Z450,Z450⟩,⟨Z1563,(R (R Z5176 u20 20) u84 84),Z1563,Z1563⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6382 u104 104),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3528,(R Z7588 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨(R (R Z1764 u106 106) u114 114),(R (R Z5374 u90 90) u106 106),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2772,Z6720,Z2772,Z2772⟩,⟨Z3733,(R Z7798 u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4012 u76 76) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1100 u30 30),(R Z4969 u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1981 7),(R Z5696 u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3115,Z6980,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z320 71),Z4223,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5109 u20 20) u84 84) u114 114),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2346 u125 125),Z6006,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3375,(R Z7217 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z514 u27 27),(R Z4584 u106 106),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1594,Z5233,Z1594,Z1594⟩,⟨Z2629,Z6450,Z2629,Z2629⟩,⟨Z3589,Z7641,Z3589,Z3589⟩⟩,⟨⟨(R u16 Z776 16),(R (R Z4798 u76 76) u90 90),(R u16 Z776 16),(R u16 Z776 16)⟩,⟨(R Z1816 u107 107),(R (R Z5406 u90 90) u114 114),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u117 Z2864 117),(R Z6754 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩,⟨Z3775,(R Z7851 u44 44),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4067,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1126,(R Z5002 u106 106),Z1126,Z1126⟩,⟨(R u56 Z2038 56),(R (R (R Z5755 u106 106) u107 107) u114 114),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u126 Z3205 126),(R Z7043 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4279 u90 90) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 Z1388 91),(R (R Z5131 u20 20) u84 84),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2415,Z6106,Z2415,Z2415⟩,⟨Z3427,(R Z7285 u104 104),Z3427,Z3427⟩⟩,⟨⟨Z625,Z4665,Z625,Z625⟩,⟨(R Z1656 u80 80),(R Z5301 u114 114),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2658,(R Z6582 u104 104),Z2658,Z2658⟩,⟨Z3633,Z7716,Z3633,Z3633⟩⟩,⟨⟨(R u65 Z845 65),(R Z4847 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1852,(R Z5543 u106 106),Z1852,Z1852⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z6840 u28 28),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,(R (R Z4907 u20 20) u84 84),Z917,Z917⟩,⟨(R u117 Z1905 117),Z5625,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2961 121),Z6884,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z267,(R (R Z4140 u20 20) u84 84),Z267,Z267⟩,⟨(R u71 Z1171 71),(R (R Z5062 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2209,(R Z5816 u107 107),Z2209,Z2209⟩,⟨(R Z3260 u125 125),Z7126,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u65 Z415 65),Z4419,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1498 u125 125),(R (R (R Z5158 u20 20) u84 84) u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2481,(R Z6194 u28 28),Z2481,Z2481⟩,⟨Z3495,(R Z7541 u104 104),Z3495,Z3495⟩⟩,⟨⟨Z683,(R Z4744 u76 76),Z683,Z683⟩,⟨Z1724,(R (R Z5357 u90 90) u114 114),Z1724,Z1724⟩,⟨(R u117 Z2748 117),(R Z6686 u104 104),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3691,(R Z7757 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3983 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1054,(R Z4938 u90 90),Z1054,Z1054⟩,⟨Z1957,(R Z5671 u106 106),Z1957,Z1957⟩,⟨(R u121 Z3045 121),(R Z6907 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z295,(R (R Z4181 u20 20) u84 84),Z295,Z295⟩,⟨Z1235,(R (R (R Z5081 u20 20) u84 84) u90 90),Z1235,Z1235⟩,⟨(R Z2320 u46 46),Z5954,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3333,(R Z7158 u104 104),Z3333,Z3333⟩⟩,⟨⟨Z459,Z4523,Z459,Z459⟩,⟨(R u91 Z1580 91),(R (R Z5185 u20 20) u84 84),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2576,Z6398,Z2576,Z2576⟩,⟨Z3534,(R (R Z7592 u28 28) u104 104),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1779,(R (R Z5380 u90 90) u106 106),Z1779,Z1779⟩,⟨(R u62 Z2789 62),Z6735,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3739,(R Z7809 u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4027 u76 76) u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1104,(R Z4981 u106 106),Z1104,Z1104⟩,⟨(R u7 Z1990 7),(R Z5712 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3120,(R Z6995 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R u71 Z325 71),Z4247,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u91 Z1372 91),(R (R Z5116 u20 20) u84 84),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u126 Z2384 126),Z6026,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3382,(R Z7249 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u91 Z531 91),(R (R Z4598 u107 107) u114 114),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1603,(R Z5252 u114 114),Z1603,Z1603⟩,⟨Z2635,Z6498,Z2635,Z2635⟩,⟨Z3595,(R Z7689 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u16 Z780 16),(R Z4827 u76 76),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1821,(R Z5417 u90 90),Z1821,Z1821⟩,⟨Z2869,(R Z6760 u44 44),Z2869,Z2869⟩,Z3782⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4079,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1132 7),(R Z5016 u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2052,(R Z5766 u106 106),Z2052,Z2052⟩,⟨(R u126 Z3209 126),Z7051,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4291 u90 90) u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u91 Z1392 91),(R (R Z5137 u20 20) u84 84),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2429,Z6126,Z2429,Z2429⟩,⟨Z3443,(R (R Z7357 u28 28) u104 104),Z3443,Z3443⟩⟩,⟨⟨Z631,(R Z4687 u114 114),Z631,Z631⟩,⟨(R u1 Z1666 1),(R Z5329 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2665,(R Z6610 u104 104),Z2665,Z2665⟩,⟨Z3644,(R (R Z7736 u28 28) u104 104),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4853 u76 76) u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1859,(R Z5558 u107 107),Z1859,Z1859⟩,⟨(R u57 Z2940 57),(R (R Z6844 u28 28) u44 44),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30010 ok30010)
