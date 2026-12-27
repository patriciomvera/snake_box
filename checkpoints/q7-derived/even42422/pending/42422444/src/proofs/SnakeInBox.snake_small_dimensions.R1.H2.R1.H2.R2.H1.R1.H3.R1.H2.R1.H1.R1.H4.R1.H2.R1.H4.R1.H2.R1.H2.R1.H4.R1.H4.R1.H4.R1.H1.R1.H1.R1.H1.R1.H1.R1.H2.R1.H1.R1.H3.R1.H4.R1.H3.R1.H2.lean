import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s29349 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9060171828) (lf 90117) (lf 90117)) (node (lf 2617548835) (lf 5771837480) (lf 2617548835) (lf 2617548835)) (node (lf 44535388872717) (lf 936849886690279432) (lf 44535388872717) (lf 44535388872717)) (lf 14093884496544365527102)) (node (node (lf 1138699) (lf 1117004866834595916) (lf 1138699) (lf 1138699)) (node (lf 97318390292621) (lf 981879282807259180) (lf 97318390292621) (lf 97318390292621)) (node (lf 16711884953) (lf 6125057704176870785044) (lf 16711884953) (lf 16711884953)) (lf 3440925)) (node (node (lf 1204243) (lf 7527046284777389129752) (lf 1204243) (lf 1204243)) (node (lf 12819259543) (lf 1008918473160097850) (lf 12819259543) (lf 12819259543)) (node (lf 1900708) (lf 118759605190694) (lf 1900708) (lf 1900708)) (lf 3244369)) (node (node (lf 711654513434574986) (lf 774704903452196892) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 14161584323) (lf 139646433149012) (lf 14161584323) (lf 14161584323)) (lf 1657385143260479568) (lf 83566373568523))) (node (node (node (lf 1335429) (lf 126452897726516) (lf 1335429) (lf 1335429)) (node (lf 11611185315) (lf 119852807913512) (lf 11611185315) (lf 11611185315)) (node (lf 6376005711) (lf 7674512144379207122956) (lf 6376005711) (lf 6376005711)) (lf 17249018081)) (node (node (lf 112710479126669) (lf 126452897726550) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243499) (lf 123151745237044) (lf 4228243499) (lf 4228243499)) (node (lf 999920078253867162) (lf 8560181044298291658772) (lf 999920078253867162) (lf 999920078253867162)) (lf 3309867)) (node (node (lf 29139004497941) (lf 918817891968040984) (lf 29139004497941) (lf 29139004497941)) (node (lf 11585104751532957909018) (lf 1144034160575987770) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 131407143297191) (lf 7674701315354766327856) (lf 131407143297191) (lf 131407143297191)) (lf 3277151)) (node (node (lf 86322065875085) (lf 981870486714007580) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027736550504854511622) (lf 1144037459110920278) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 2023603) (lf 774704906874748956))) (node (node (node (lf 2483134469) (lf 5771837451) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241189) (lf 1144037459110920232) (lf 57727112241189) (lf 57727112241189)) (node (lf 16040845519) (lf 7453178237092054122508) (lf 16040845519) (lf 16040845519)) (lf 3383707)) (node (node (lf 647199) (lf 1117015862219309152) (lf 647199) (lf 647199)) (node (lf 26941189365801) (lf 1035940071326974004) (lf 26941189365801) (lf 26941189365801)) (node (lf 53332690001951) (lf 8781695096670051434518) (lf 53332690001951) (lf 53332690001951)) (lf 3522875)) (node (node (lf 10256777027746147745798) (lf 9150503878454858579992) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 17114341567) (lf 1035933474257289280) (lf 17114341567) (lf 17114341567)) (node (lf 16040681643) (lf 1044949475108126800) (lf 16040681643) (lf 16040681643)) (lf 3359091)) (node (node (lf 1302679) (lf 981870486714236956) (lf 1302679) (lf 1302679)) (node (lf 14027366537) (lf 999876090942701580) (lf 14027366537) (lf 14027366537)) (lf 17114783975) (lf 1116978478555529244))) (node (node (node (lf 188423) (lf 981890280943468608) (lf 188423) (lf 188423)) (node (lf 11745468587) (lf 981879282807029804) (lf 11745468587) (lf 11745468587)) (node (lf 6107603027) (lf 118759604977676) (lf 6107603027) (lf 6107603027)) (lf 3293455)) (node (node (lf 1187857) (lf 9371648634557661675544) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 1117012562409111604) (lf 1466419) (lf 1466419)) (node (lf 193520556818512) (lf 8560036937906308562980) (lf 193520556818512) (lf 193520556818512)) (lf 3227975)) (node (node (lf 12416393365) (lf 9371954879332323426328) (lf 12416393365) (lf 12416393365)) (node (lf 12953575601) (lf 1144026463994544204) (lf 12953575601) (lf 12953575601)) (node (lf 16040911023) (lf 1071984269159415912) (lf 16040911023) (lf 16040911023)) (lf 3506557)) (node (node (lf 12953297049) (lf 981879282806915112) (lf 12953297049) (lf 12953297049)) (node (lf 12175202411205714526218) (lf 6124985639985762959368) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 1153058409375531192) (lf 126452897726504)))) (node (node (node (node (lf 155655) (lf 105557411659787) (lf 155655) (lf 155655)) (node (lf 6644097059) (lf 918839882200645672) (lf 6644097059) (lf 6644097059)) (node (lf 114912724082829) (lf 999917873659625480) (lf 114912724082829) (lf 114912724082829)) (lf 141304358756543)) (node (node (lf 614411) (lf 5772050443) (lf 614411) (lf 614411)) (node (lf 103915460010125) (lf 8265123224305089069100) (lf 103915460010125) (lf 103915460010125)) (node (lf 12765696389844703002698) (lf 972868788909555732) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3227941)) (node (node (lf 10134659219) (lf 9371720692151699734552) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974287270054) (lf 119852807913530) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 61029942616135) (lf 8191246172719034187814) (lf 61029942616135) (lf 61029942616135)) (lf 3424597)) (node (node (lf 981871590588432522) (lf 864776894657495068) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 945866985711370435) (lf 1035951066443415636) (lf 945866985711370435) (lf 945866985711370435)) (lf 1657384043480219696) (lf 918817895927611416))) (node (node (node (lf 1597575) (lf 136347495333899) (lf 1597575) (lf 1597575)) (node (lf 56628003282983) (lf 139646433132584) (lf 56628003282983) (lf 56628003282983)) (node (lf 7449731147) (lf 8781316788803793485836) (lf 7449731147) (lf 7449731147)) (lf 3162371)) (node (node (lf 112711552966797) (lf 139646433148939) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449600047) (lf 918839882200645684) (lf 7449600047) (lf 7449600047)) (node (lf 15101305051) (lf 999917874464931860) (lf 15101305051) (lf 15101305051)) (lf 3178801)) (node (node (lf 46732801122309) (lf 1008889885857628184) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953559197) (lf 918839882737614912) (lf 12953559197) (lf 12953559197)) (node (lf 1108013067185733798) (lf 8781541988576371720240) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3440993)) (node (node (lf 14832345237) (lf 864776895999770652) (lf 14832345237) (lf 14832345237)) (node (lf 15503843527) (lf 9150593986731289870426) (lf 15503843527) (lf 15503843527)) (lf 958549) (lf 85770967138332))) (node (node (node (lf 9463472261) (lf 136348502523962) (lf 9463472261) (lf 9463472261)) (node (lf 26940786647049) (lf 94561892728876) (lf 26940786647049) (lf 26940786647049)) (node (lf 6510223377) (lf 828753600296828940) (lf 6510223377) (lf 6510223377)) (lf 3260681)) (node (node (lf 1187975) (lf 1117019159478976523) (lf 1187975) (lf 1187975)) (node (lf 3288703017) (lf 119852807913524) (lf 3288703017) (lf 3288703017)) (node (lf 123710025195727) (lf 7674638252865355120666) (lf 123710025195727) (lf 123710025195727)) (lf 3375425)) (node (node (lf 711652314142883974) (lf 1035911484024717336) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1144019871287591070) (lf 8486484164185122619456) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15973564586) (lf 1044957171689521246) (lf 15973564586) (lf 15973564586)) (lf 3424633)) (node (node (lf 12819095707) (lf 8265123215508996046876) (lf 12819095707) (lf 12819095707)) (node (lf 15638143185) (lf 1044931878828441648) (lf 15638143185) (lf 15638143185)) (lf 1693419988264583272) (lf 3489988619))) (node (node (node (lf 1237127) (lf 1035933476472012864) (lf 1237127) (lf 1237127)) (node (lf 26941055131685) (lf 864785692092792876) (lf 26941055131685) (lf 26941055131685)) (node (lf 119860928987282) (lf 8191210129628363997196) (lf 119860928987282) (lf 119860928987282)) (lf 3227927)) (node (node (lf 3288473609) (lf 864774695634141208) (lf 3288473609) (lf 3288473609)) (node (lf 1387172460461703204) (lf 1144037459110920244) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 123710025179345) (lf 936849888569327652) (lf 123710025179345) (lf 123710025179345)) (lf 3162443)) (node (node (lf 14564139161) (lf 85765799608348) (lf 14564139161) (lf 14564139161)) (node (lf 12953559217) (lf 1117004865827684428) (lf 12953559217) (lf 12953559217)) (lf 140203773452463) (lf 3408255)) (node (node (lf 15101075613) (lf 105557411659816) (lf 15101075613) (lf 15101075613)) (node (lf 120410282221763) (lf 6125057697579801018376) (lf 120410282221763) (lf 120410282221763)) (lf 1007725) (lf 136347495235595)))) (node (node (node (node (lf 548875) (lf 9060384820) (lf 548875) (lf 548875)) (node (lf 12013838499) (lf 1035933474257109032) (lf 12013838499) (lf 12013838499)) (node (lf 990906280989769924) (lf 6124985642184786214924) (lf 990906280989769924) (lf 990906280989769924)) (lf 1153061708850118878)) (node (node (lf 1663115) (lf 136348502523988) (lf 1663115) (lf 1663115)) (node (lf 846771849111306380) (lf 9150593961442522431532) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 122610379350227) (lf 8560081965106489327636) (lf 122610379350227) (lf 122610379350227)) (lf 3227943)) (node (node (lf 10403111059) (lf 83568521281560) (lf 10403111059) (lf 10403111059)) (node (lf 1107989973884518550) (lf 139646433132602) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 108203214782563847118798918) (lf 118759605223466) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359063)) (node (node (lf 156132597514260) (lf 1008892084880834588) (lf 156132597514260) (lf 156132597514260)) (node (lf 13758931139) (lf 1144040757645852756) (lf 13758931139) (lf 13758931139)) (lf 974931) (lf 1008889888475185176))) (node (node (node (lf 1597587) (lf 139647305891892) (lf 1597587) (lf 1597587)) (node (lf 10847144907794660253702) (lf 136347495612456) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14027448519) (lf 8191029985643268849676) (lf 14027448519) (lf 14027448519)) (lf 3252619)) (node (node (lf 7527046286980775231620) (lf 1117012562409111563) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040468655) (lf 1008911876090232884) (lf 16040468655) (lf 16040468655)) (node (lf 15101304989) (lf 972874286601994262) (lf 15101304989) (lf 15101304989)) (lf 3473717)) (node (node (lf 702645114753925252) (lf 7527136356769936703512) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 35738356244527) (lf 9371864829330008408128) (lf 35738356244527) (lf 35738356244527)) (node (lf 8121032807) (lf 1071975470382039088) (lf 8121032807) (lf 8121032807)) (lf 3359079)) (node (node (lf 1302559) (lf 9371810766343270563868) (lf 1302559) (lf 1302559)) (node (lf 15637995717) (lf 9150621011627589025888) (lf 15637995717) (lf 15637995717)) (lf 8121147495) (lf 85770967351324))) (node (node (node (lf 10000375941) (lf 139646432919563) (lf 10000375941) (lf 10000375941)) (node (lf 10920940892388331929636) (lf 94563771777068) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 15101206735) (lf 7305676342096147333132) (lf 15101206735) (lf 15101206735)) (lf 3195149)) (node (node (lf 1433739) (lf 702645107438092312) (lf 1433739) (lf 1433739)) (node (lf 91880723694654925561987088) (lf 139646433132596) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 140202833862815) (lf 7674701303260138422298) (lf 140202833862815) (lf 140202833862815)) (lf 3506497)) (node (node (lf 10268893333) (lf 1008889885857857560) (lf 10268893333) (lf 10268893333)) (node (lf 175926223028272) (lf 9371954901322555981888) (lf 175926223028272) (lf 175926223028272)) (node (lf 1957999) (lf 1044953874094161990) (lf 1957999) (lf 1957999)) (lf 3539321)) (node (node (lf 14966841503) (lf 9150620974244193681436) (lf 14966841503) (lf 14966841503)) (node (lf 1044953874766020804) (lf 936859781019861066) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 141303956299993) (lf 105562176487464))) (node (node (node (lf 22541666164741) (lf 1144019867529101376) (lf 22541666164741) (lf 22541666164741)) (node (lf 26941055082509) (lf 918828887621337132) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531287650685190164) (lf 8781541968785162420236) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3408153)) (node (node (lf 1187981) (lf 981868287690604568) (lf 1187981) (lf 1187981)) (node (lf 12819308723) (lf 105558753935418) (lf 12819308723) (lf 12819308723)) (node (lf 15101305049) (lf 828759099599880230) (lf 15101305049) (lf 15101305049)) (lf 3342667)) (node (node (lf 50031738740763) (lf 981870486713860124) (lf 50031738740763) (lf 50031738740763)) (node (lf 17248559281) (lf 9371927886321861476428) (lf 17248559281) (lf 17248559281)) (lf 7449976881) (lf 9060171787)) (node (node (lf 15101075601) (lf 119852807651368) (lf 15101075601) (lf 15101075601)) (node (lf 14698504387) (lf 8560027915313891016712) (lf 14698504387) (lf 14698504387)) (lf 2105533) (lf 94561892663307)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119852807651339) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 801734203301724323) (lf 112155958018088) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 990906280989720716) (lf 7010429357724455305228) (lf 990906280989720716) (lf 990906280989720716)) (lf 1148553160883421374)) (node (node (lf 80999653353768227677749252) (lf 119855827861590) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719399) (lf 112155286782004) (lf 3288719399) (lf 3288719399)) (node (lf 122610245066907) (lf 999900282278887444) (lf 122610245066907) (lf 122610245066907)) (lf 3457321)) (node (node (lf 14161240211) (lf 1035911484024455192) (lf 14161240211) (lf 14161240211)) (node (lf 136902151184537) (lf 136347495612474) (lf 136902151184537) (lf 136902151184537)) (node (lf 131407277777063) (lf 936849889374634032) (lf 131407277777063) (lf 131407277777063)) (lf 3440987)) (node (node (lf 10537361557) (lf 864776894657544220) (lf 10537361557) (lf 10537361557)) (node (lf 1630279) (lf 1117012562409111638) (lf 1630279) (lf 1630279)) (lf 811059) (lf 1143997877296545816))) (node (node (node (lf 1409359877) (lf 112159514787898) (lf 1409359877) (lf 1409359877)) (node (lf 15503581351) (lf 1117012562409111592) (lf 15503581351) (lf 15503581351)) (node (lf 14966972619) (lf 6493947545257412608012) (lf 14966972619) (lf 14966972619)) (lf 3350935)) (node (node (lf 90119) (lf 1144034160575987723) (lf 90119) (lf 90119)) (node (lf 12819226791) (lf 112155823800372) (lf 12819226791) (lf 12819226791)) (node (lf 53332690034775) (lf 1044936278686892054) (lf 53332690034775) (lf 53332690034775)) (lf 3391803)) (node (node (lf 85772108734596) (lf 9150449835259330035736) (lf 85772108734596) (lf 85772108734596)) (node (lf 11732696719620923834398) (lf 1035933474257272896) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 16712016103) (lf 999907981276201030) (lf 16712016103) (lf 16712016103)) (lf 3408241)) (node (node (lf 4228112407) (lf 981870486714220572) (lf 4228112407) (lf 4228112407)) (node (lf 15638143175) (lf 118756383612936) (lf 15638143175) (lf 15638143175)) (lf 7986798679) (lf 981870486713761803))) (node (node (node (lf 13221666949) (lf 105558753935371) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 1144008871808237612) (lf 1400875) (lf 1400875)) (node (lf 15101206673) (lf 7453277316283856453644) (lf 15101206673) (lf 15101206673)) (lf 3162383)) (node (node (lf 1433759) (lf 7084252369413516525592) (lf 1433759) (lf 1433759)) (node (lf 105564995961004) (lf 136347495612468) (lf 105564995961004) (lf 105564995961004)) (node (lf 9371954918371161129118) (lf 1044953871141371930) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3195205)) (node (node (lf 12416393367) (lf 8265123213309972791320) (lf 12416393367) (lf 12416393367)) (node (lf 12953575613) (lf 981896874993287244) (lf 12953575613) (lf 12953575613)) (node (lf 8523735087) (lf 1044953874765250640) (lf 8523735087) (lf 8523735087)) (lf 3391869)) (node (node (lf 12953313433) (lf 864785690750451752) (lf 12953313433) (lf 12953313433)) (node (lf 1044953874766020744) (lf 122060287156318) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 1153058410315186392) (lf 9060401192))) (node (node (node (lf 9740061028098481635332) (lf 981896874993221643) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11068532859376786292748) (lf 981879282807242796) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12618104422856248672278) (lf 8781559983183671934988) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3277083)) (node (node (lf 11879456905) (lf 1143997876691861528) (lf 11879456905) (lf 11879456905)) (node (lf 12416508055) (lf 1116998268757737530) (lf 12416508055) (lf 12416508055)) (node (lf 17248821457) (lf 882806693175001126) (lf 17248821457) (lf 17248821457)) (lf 3457357)) (node (node (lf 87421711769747) (lf 1144000075715117084) (lf 87421711769747) (lf 87421711769747)) (node (lf 5033730115) (lf 119852807929940) (lf 5033730115) (lf 5033730115)) (lf 7315726417) (lf 702645106632753163)) (node (node (lf 1008911880251736208) (lf 139646432870440) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 44535388921869) (lf 8560036922513145774088) (lf 44535388921869) (lf 44535388921869)) (lf 69826438225983) (lf 1008900883591462956))))) (node (node (node (node (node (lf 155653) (lf 3892740107) (lf 155653) (lf 155653)) (node (lf 2885984291) (lf 119852807700520) (lf 2885984291) (lf 2885984291)) (node (lf 12249124497688531386436) (lf 118759604944904) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 141304358953199)) (node (node (lf 106507) (lf 1117004865827602443) (lf 106507) (lf 106507)) (node (lf 103915460059301) (lf 1035922479141011500) (lf 103915460059301) (lf 103915460059301)) (node (lf 136354476007576) (lf 6493992585651732906004) (lf 136354476007576) (lf 136354476007576)) (lf 3473693)) (node (node (lf 1543675923) (lf 774702704428941336) (lf 1543675923) (lf 1543675923)) (node (lf 12819161239) (lf 1117004865827602490) (lf 12819161239) (lf 12819161239)) (node (lf 1605796) (lf 999900283486847014) (lf 1605796) (lf 1605796)) (lf 3342673)) (node (node (lf 8043492070650799079562) (lf 9150359765465805717532) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13624729795) (lf 1035947767908483156) (lf 13624729795) (lf 13624729795)) (lf 1657385143260479536) (lf 83571943882776))) (node (node (node (lf 1597573) (lf 126450682724363) (lf 1597573) (lf 1597573)) (node (lf 11611185285) (lf 123151745450024) (lf 11611185285) (lf 11611185285)) (node (lf 7449747535) (lf 972858892767887372) (lf 7449747535) (lf 7449747535)) (lf 17249018049)) (node (node (lf 112711552868493) (lf 126450683002891) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468971) (lf 126450682773556) (lf 7449468971) (lf 7449468971)) (node (lf 999920078253801626) (lf 7674755343157132083220) (lf 999920078253801626) (lf 999920078253801626)) (lf 3391789)) (node (node (lf 46731190542357) (lf 83568521330712) (lf 46731190542357) (lf 46731190542357)) (node (lf 11585104751532957843482) (lf 1117015860944044090) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1108016365787996358) (lf 972886382974910512) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3318163)) (node (node (lf 103914386186381) (lf 1008892084880883740) (lf 103914386186381) (lf 103914386186381)) (node (lf 98531217821735768159698950) (lf 1117019159478976598) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1728691) (lf 774704900767711243))) (node (node (node (lf 4630618117) (lf 119852807700491) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663433) (lf 1117019159478976552) (lf 26940786663433) (lf 26940786663433)) (node (lf 1712209) (lf 7674539165976971395084) (lf 1712209) (lf 1712209)) (lf 3178761)) (node (node (lf 647215) (lf 1144037459715145824) (lf 647215) (lf 647215)) (node (lf 3288719401) (lf 1117004865827602484) (lf 3288719401) (lf 3288719401)) (node (lf 69825364451415) (lf 828753601236353050) (lf 69825364451415) (lf 69825364451415)) (lf 3277119)) (node (node (lf 10256777031044682629126) (lf 9371864807339775852568) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 140200686117039) (lf 1116998268757917760) (lf 140200686117039) (lf 140200686117039)) (node (lf 1949898) (lf 122060287705182) (lf 1949898) (lf 1949898)) (lf 3252619)) (node (node (lf 1564831) (lf 1035913683047989276) (lf 1564831) (lf 1564831)) (node (lf 15638143173) (lf 118757188919316) (lf 15638143173) (lf 15638143173)) (lf 2089207) (lf 1116978477548142603))) (node (node (node (lf 319495) (lf 981890277923356683) (lf 319495) (lf 319495)) (node (lf 11611234467) (lf 1008900880973905964) (lf 11611234467) (lf 11611234467)) (node (lf 6107619411) (lf 1044936278015803404) (lf 6107619411) (lf 6107619411)) (lf 3326223)) (node (node (lf 1140957193) (lf 774702701744554008) (lf 1140957193) (lf 1140957193)) (node (lf 3959857203) (lf 1144034160575987764) (lf 3959857203) (lf 3959857203)) (node (lf 23623114846) (lf 828759099465662500) (lf 23623114846) (lf 23623114846)) (lf 3260743)) (node (node (lf 14563877013) (lf 9150620972045170425880) (lf 14563877013) (lf 14563877013)) (node (lf 17248559295) (lf 981896874993303628) (lf 17248559295) (lf 17248559295)) (lf 17114718415) (lf 3539325)) (node (node (lf 15100780697) (lf 1116987273641295912) (lf 15100780697) (lf 15100780697)) (node (lf 12175256455500754599946) (lf 6493920521460625080328) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1040507) (lf 126450682626059)))) (node (node (node (node (lf 548871) (lf 105562444922932) (lf 548871) (lf 548871)) (node (lf 3422904355) (lf 105558753935400) (lf 3422904355) (lf 3422904355)) (node (lf 121509793849541) (lf 5534689831825006821388) (lf 121509793849541) (lf 121509793849541)) (lf 140204310388959)) (node (node (lf 1155211) (lf 119852807913483) (lf 1155211) (lf 1155211)) (node (lf 846773498580123812) (lf 8486484153190006341676) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12765696389844703002650) (lf 8560036929110215540756) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3309861)) (node (node (lf 10403094675) (lf 83566776451096) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974287270038) (lf 123151745450042) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 61029942616103) (lf 999917875672891430) (lf 61029942616103) (lf 61029942616103)) (lf 3473749)) (node (node (lf 1286173) (lf 918820090991247388) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 1117015860944044116) (lf 1613893) (lf 1613893)) (lf 958547) (lf 83571944095768))) (node (node (node (lf 1204363) (lf 136348770959412) (lf 1204363) (lf 1204363)) (node (lf 10846892702916925472774) (lf 119852807929896) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 6375989319) (lf 6272568601973985820684) (lf 6375989319) (lf 6375989319)) (lf 3187075)) (node (node (lf 6346382602072256233604) (lf 1008926169741606923) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702699) (lf 105558753935412) (lf 11879702699) (lf 11879702699)) (node (lf 14832853197) (lf 828753600967917590) (lf 14832853197) (lf 14832853197)) (lf 3375413)) (node (node (lf 86321931657363) (lf 1035911484024504344) (lf 86321931657363) (lf 86321931657363)) (node (lf 12684992669) (lf 918839882871832640) (lf 12684992669) (lf 12684992669)) (node (lf 9076870068535266164902) (lf 972891880533131312) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490145)) (node (node (lf 12684861581) (lf 864776896133988380) (lf 12684861581) (lf 12684861581)) (node (lf 1035941177349128326) (lf 9371954915616207143002) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 958517) (lf 85765799510027))) (node (node (node (lf 10000343173) (lf 136347495383051) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128485) (lf 864785690750517292) (lf 57727649128485) (lf 57727649128485)) (node (lf 12396644407632502292496) (lf 7453232280287582666764) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3293449)) (node (node (lf 1302673) (lf 1117019160754192486) (lf 1302673) (lf 1302673)) (node (lf 4362477613) (lf 123151745450036) (lf 4362477613) (lf 4362477613)) (node (lf 140202833862875) (lf 936849887898239002) (lf 140202833862875) (lf 140202833862875)) (lf 3408193)) (node (node (lf 1253401) (lf 1116976278525345816) (lf 1253401) (lf 1253401)) (node (lf 1581121) (lf 9150566950839874437184) (lf 1581121) (lf 1581121)) (node (lf 893005) (lf 8560181067388035842110) (lf 893005) (lf 893005)) (lf 3449251)) (node (node (lf 14966579355) (lf 9150566931048665137180) (lf 14966579355) (lf 14966579355)) (node (lf 14564335753) (lf 14497022075) (lf 14564335753) (lf 14564335753)) (lf 1693419988264583272) (lf 9328558120))) (node (node (node (lf 1368199) (lf 1035933474257109003) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 864785692227010604) (lf 26941055131661) (lf 26941055131661)) (node (lf 1531287650685304900) (lf 8191237151226128269324) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3277079)) (node (node (lf 5435957257) (lf 918817891967893528) (lf 5435957257) (lf 5435957257)) (node (lf 1387172460461703188) (lf 1117019159478976564) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15101321433) (lf 118759605174308) (lf 15101321433) (lf 15101321433)) (lf 3195211)) (node (node (lf 7969822186296669536392) (lf 918820090991149084) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953526449) (lf 1144026463994560588) (lf 12953526449) (lf 12953526449)) (lf 1144045712428351662) (lf 3506559)) (node (node (lf 12953264273) (lf 112155286732840) (lf 12953264273) (lf 12953264273)) (node (lf 13758980291) (lf 6493992579054663139336) (lf 13758980291) (lf 13758980291)) (lf 958573) (lf 139647037456424)))) (node (node (node (node (lf 286739) (lf 5637570571) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 1116998268757737512) (lf 11476983971) (lf 11476983971)) (node (lf 936861435992506508) (lf 6272559594774731063308) (lf 936861435992506508) (lf 936861435992506508)) (lf 1153061708850118846)) (node (node (lf 1155085) (lf 136347495596043) (lf 1155085) (lf 1155085)) (node (lf 846773498580074636) (lf 9150620983040286703660) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122610379350219) (lf 891813891221798932) (lf 122610379350219) (lf 122610379350219)) (lf 3260711)) (node (node (lf 12013723795) (lf 83568655499288) (lf 12013723795) (lf 12013723795)) (node (lf 12953526425) (lf 119852807929914) (lf 12953526425) (lf 12953526425)) (node (lf 108203214782563847118798886) (lf 8560181056392919564330) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424599)) (node (node (lf 156132597514252) (lf 1035913683047710748) (lf 156132597514252) (lf 156132597514252)) (node (lf 1679557) (lf 1144050653250650196) (lf 1679557) (lf 1679557)) (lf 974899) (lf 1035911486239457304))) (node (node (node (lf 1597603) (lf 105562176487482) (lf 1597603) (lf 1597603)) (node (lf 10847144907794593103878) (lf 139646433148968) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14966989007) (lf 8781325796003048243212) (lf 14966989007) (lf 14966989007)) (lf 3260675)) (node (node (lf 139275) (lf 1117012563684425818) (lf 139275) (lf 139275)) (node (lf 11745452199) (lf 1035933474257109044) (lf 11745452199) (lf 11745452199)) (node (lf 14832738461) (lf 8781442895090918227990) (lf 14832738461) (lf 14832738461)) (lf 3506485)) (node (node (lf 85772108734610) (lf 864774696976515096) (lf 85772108734610) (lf 85772108734610)) (node (lf 69823350956091) (lf 105558888316992) (lf 69823350956091) (lf 69823350956091)) (node (lf 7047274537) (lf 936853188446388286) (lf 7047274537) (lf 7047274537)) (lf 3457383)) (node (node (lf 2080595991) (lf 918820091528314908) (lf 2080595991) (lf 2080595991)) (node (lf 13356277897) (lf 9372063005305799114848) (lf 13356277897) (lf 13356277897)) (lf 8121147479) (lf 85767544340491))) (node (node (node (lf 11074117765) (lf 918839886160166976) (lf 11074117765) (lf 11074117765)) (node (lf 10920940888539839889416) (lf 981879282806980652) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 15101206733) (lf 7453250294686092181516) (lf 15101206733) (lf 15101206733)) (lf 3244301)) (node (node (lf 1302663) (lf 6346382606463792283672) (lf 1302663) (lf 1302663)) (node (lf 106114751783085) (lf 119852807929908) (lf 106114751783085) (lf 106114751783085)) (node (lf 1144037465621479630) (lf 7674755346455666966554) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3522881)) (node (node (lf 84122774184073) (lf 1035911484024733720) (lf 84122774184073) (lf 84122774184073)) (node (lf 175926223028272) (lf 9150620994035402981440) (lf 175926223028272) (lf 175926223028272)) (node (lf 8523735143) (lf 1071975471858434118) (lf 8523735143) (lf 8523735143)) (lf 3187075)) (node (node (lf 10671595673) (lf 9372062967922403770396) (lf 10671595673) (lf 10671595673)) (node (lf 972891882010476680) (lf 999910175803162698) (lf 972891882010476680) (lf 972891882010476680)) (lf 136905775325369) (lf 112159246352424))) (node (node (node (lf 79790579942186610048679940) (lf 1144019866924613643) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11068262641749675245580) (lf 918828887755554860) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 47834326425623) (lf 972888579582279692) (lf 47834326425623) (lf 47834326425623)) (lf 3162395)) (node (node (lf 11879456909) (lf 1008889885857480728) (lf 11879456909) (lf 11879456909)) (node (lf 12416606375) (lf 105558888153146) (lf 12416606375) (lf 12416606375)) (node (lf 15101305041) (lf 972874287675736102) (lf 15101305041) (lf 15101305041)) (lf 3375437)) (node (node (lf 85231410240267290920763402) (lf 1008892084880736284) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9445602264933595545776) (lf 9150593979034708475980) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 7449944145) (lf 126452897726475)) (node (node (lf 864778000343957648) (lf 123151745187880) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 8043708269824413548682) (lf 6494001586253917896712) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1810621) (lf 864785695515344940)))) (node (node (node (node (lf 1106053) (lf 119856096297012) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 981896874993221672) (lf 1351717) (lf 1351717)) (node (lf 1695823) (lf 7231790286609372577804) (lf 1695823) (lf 1695823)) (lf 17249067257)) (node (node (lf 81000833945388945089052676) (lf 119852807929867) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228259887) (lf 5637619764) (lf 4228259887) (lf 4228259887)) (node (lf 122610245001371) (lf 1044936278552674324) (lf 122610245001371) (lf 122610245001371)) (lf 3162411)) (node (node (lf 7748434236364146507923) (lf 1116976278525083672) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136352328261784) (lf 1008926169741606970) (lf 136352328261784) (lf 136352328261784)) (node (lf 128108608413863) (lf 118759605272624) (lf 128108608413863) (lf 128108608413863)) (lf 3473755)) (node (node (lf 10537361549) (lf 918820090991296540) (lf 10537361549) (lf 10537361549)) (node (lf 56630687883331) (lf 1144034160575987798) (lf 56630687883331) (lf 56630687883331)) (lf 679987) (lf 1143997877564981272))) (node (node (node (lf 2483101701) (lf 9060384826) (lf 2483101701) (lf 2483101701)) (node (lf 1035923583015338118) (lf 1144034160575987752) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714443) (lf 828747003226963980) (lf 16040714443) (lf 16040714443)) (lf 3449251)) (node (node (lf 253963) (lf 1035951068658057312) (lf 253963) (lf 253963)) (node (lf 16040452263) (lf 112155958018100) (lf 16040452263) (lf 16040452263)) (node (lf 69825498701915) (lf 999917874599149590) (lf 69825498701915) (lf 69825498701915)) (lf 3440955)) (node (node (lf 47830836387863) (lf 9371810764144247308312) (lf 47830836387863) (lf 47830836387863)) (node (lf 11732696719070832476190) (lf 1116998268757901376) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1908967) (lf 1071965575314260038) (lf 1908967) (lf 1908967)) (lf 3457393)) (node (node (lf 6375596055) (lf 1008892084881096732) (lf 6375596055) (lf 6375596055)) (node (lf 14564253833) (lf 792710508083281932) (lf 14564253833) (lf 14564253833)) (lf 17114800375) (lf 1008892087498440732))) (node (node (node (lf 13221798021) (lf 105562445086784) (lf 13221798021) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 918828887084318764) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1008921229322190992) (lf 7674638245168773726220) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3211535)) (node (node (lf 1695903) (lf 8043483061248158040088) (lf 1695903) (lf 1695903)) (node (lf 97318457409680) (lf 139646433148980) (lf 97318457409680) (lf 97318457409680)) (node (lf 1144037465621381278) (lf 6494001601647080685604) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3227973)) (node (node (lf 14563877015) (lf 9150566928849641881624) (lf 14563877015) (lf 14563877015)) (node (lf 106115691389105) (lf 1008918473160163404) (lf 106115691389105) (lf 106115691389105)) (node (lf 13503584176538181550126) (lf 1071975472529522768) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3416479)) (node (node (lf 15100797081) (lf 918828887084204072) (lf 15100797081) (lf 15100797081)) (node (lf 1044953874766004360) (lf 5460866824533992112136) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 1153058410315186360) (lf 5771689995))) (node (node (node (lf 9740061028098951421958) (lf 1008918475777507404) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 11068532857727317475340) (lf 1008900880974118956) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16711950553) (lf 828744804740546580) (lf 16711950553) (lf 16711950553)) (lf 3293467)) (node (node (lf 1450129) (lf 774702702281457688) (lf 1450129) (lf 1450129)) (node (lf 16577405095) (lf 112155823800378) (lf 16577405095) (lf 16577405095)) (node (lf 9445746397716005191888) (lf 891813892429758502) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3490125)) (node (node (lf 120407194837147) (lf 774704901304713244) (lf 120407194837147) (lf 120407194837147)) (node (lf 5033746499) (lf 123151745466452) (lf 5033746499) (lf 5033746499)) (lf 7315726385) (lf 83571943735320)) (node (node (lf 1008911880251703440) (lf 105557411708968) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 59928551710789) (lf 828759097586614280) (lf 59928551710789) (lf 59928551710789)) (lf 14093884496544902529118) (lf 1035922479140667403))))) (node (node (node (node (node (lf 286725) (lf 9328607284) (lf 286725) (lf 286725)) (node (lf 2886000675) (lf 136347495383080) (lf 2886000675) (lf 2886000675)) (node (lf 12249124497688531386380) (lf 1044936277747367944) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 141304358887647)) (node (node (lf 221195) (lf 1144026463994478603) (lf 221195) (lf 221195)) (node (lf 95119232770189) (lf 1116987273641639980) (lf 95119232770189) (lf 95119232770189)) (node (lf 1794139) (lf 6494001592850987663380) (lf 1794139) (lf 1794139)) (lf 3490077)) (node (node (lf 1812111379) (lf 8043555118842196099096) (lf 1812111379) (lf 1812111379)) (node (lf 16577454247) (lf 1144026463994478650) (lf 16577454247) (lf 16577454247)) (node (lf 15570862244) (lf 1044936279760633894) (lf 15570862244) (lf 15570862244)) (lf 3375445)) (node (node (lf 981871590655615114) (lf 9371720694350722990108) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 14161600707) (lf 1117012562409111636) (lf 14161600707) (lf 14161600707)) (lf 1657385143260282928) (lf 864774700399067160))) (node (node (node (lf 1204359) (lf 126453166161972) (lf 1204359) (lf 1204359)) (node (lf 94569074278532) (lf 126450682986536) (lf 94569074278532) (lf 94569074278532)) (node (lf 5302214727) (lf 8191020978444014092300) (lf 5302214727) (lf 5302214727)) (lf 17248821441)) (node (node (lf 95118293049477) (lf 136348502523990) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243495) (lf 136347495383092) (lf 4228243495) (lf 4228243495)) (node (lf 990912328639266970) (lf 972888580119150612) (lf 990912328639266970) (lf 990912328639266970)) (lf 3440941)) (node (node (lf 46732801155093) (lf 83568655548440) (lf 46732801155093) (lf 46732801155093)) (node (lf 11585104749883086422042) (lf 1117019159478976570) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1108016365787996326) (lf 8191246178216592326704) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3375457)) (node (node (lf 121506572230797) (lf 1116978477548388380) (lf 121506572230797) (lf 121506572230797)) (node (lf 13893165251) (lf 1144040757645852758) (lf 13893165251) (lf 13893165251)) (lf 16510501042) (lf 85770967089180))) (node (node (node (lf 2483200005) (lf 123154362794042) (lf 2483200005) (lf 2483200005)) (node (lf 57727649128487) (lf 1144040757645852712) (lf 57727649128487) (lf 57727649128487)) (node (lf 6510223439) (lf 8191048000041778364428) (lf 6510223439) (lf 6510223439)) (lf 3211529)) (node (node (lf 81605370723245044590002182) (lf 1144037459110920203) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4362477615) (lf 1144026463994478644) (lf 4362477615) (lf 4362477615)) (node (lf 69825364451407) (lf 828755800259641370) (lf 69825364451407) (lf 69825364451407)) (lf 3309887)) (node (node (lf 10268893331) (lf 981868287690965016) (lf 10268893331) (lf 10268893331)) (node (lf 17114325167) (lf 1144019866924793920) (lf 17114325167) (lf 17114325167)) (node (lf 1949866) (lf 127557845844072) (lf 1949866) (lf 1949866)) (lf 3375481)) (node (node (lf 1826975) (lf 1116978477548617756) (lf 1826975) (lf 1826975)) (node (lf 14564237449) (lf 765696606900404250) (lf 14564237449) (lf 14564237449)) (lf 2023655) (lf 1144000076319801372))) (node (node (node (lf 581639) (lf 1008911878707740736) (lf 581639) (lf 581639)) (node (lf 783720904639398026) (lf 1035922479140782124) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14698569923) (lf 7305766414088694906892) (lf 14698569923) (lf 14698569923)) (lf 3162391)) (node (node (lf 3288473613) (lf 83566373699608) (lf 3288473613) (lf 3288473613)) (node (lf 1466531) (lf 1035951066443415604) (lf 1466531) (lf 1466531)) (node (lf 193520556818512) (lf 972874287541518372) (lf 193520556818512) (lf 193520556818512)) (lf 3293511)) (node (node (lf 12416393353) (lf 9372062965723380514840) (lf 12416393353) (lf 12416393353)) (node (lf 106115557171377) (lf 1008918473160179788) (lf 106115557171377) (lf 106115557171377)) (lf 17114718383) (lf 3359103)) (node (node (lf 12953297041) (lf 1144008871808172072) (lf 12953297041) (lf 12953297041)) (node (lf 120410416455883) (lf 972858892499451912) (lf 120410416455883) (lf 120410416455883)) (lf 1007707) (lf 126453166161960)))) (node (node (node (node (lf 155659) (lf 112159246352436) (lf 155659) (lf 155659)) (node (lf 11208532131) (lf 981890277923356712) (lf 11208532131) (lf 11208532131)) (node (lf 112713566560397) (lf 5682263784414951669772) (lf 112713566560397) (lf 112713566560397)) (lf 140204310388927)) (node (node (lf 1269899) (lf 123154362794068) (lf 1269899) (lf 1269899)) (node (lf 792728653582860428) (lf 9150566939844758159404) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12765696389844702937114) (lf 828759098391920660) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3162407)) (node (node (lf 12013707411) (lf 864774695634239512) (lf 12013707411) (lf 12013707411)) (node (lf 1107986675349635222) (lf 126450682986554) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 57731273252903) (lf 1071975469710950438) (lf 57731273252903) (lf 57731273252903)) (lf 3490133)) (node (node (lf 15944730714125) (lf 85767678754844) (lf 15944730714125) (lf 15944730714125)) (node (lf 1459208065340948484) (lf 1144037459110920276) (lf 1459208065340948484) (lf 1459208065340948484)) (lf 958515) (lf 83568521052171))) (node (node (node (lf 1335435) (lf 139647037456436) (lf 1335435) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 123151745466408) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449731143) (lf 7010438364923710062604) (lf 7449731143) (lf 7449731143)) (lf 3195139)) (node (node (lf 7526974222789667537028) (lf 1035947767908483083) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702695) (lf 105558888153140) (lf 11879702695) (lf 11879702695)) (node (lf 14832853149) (lf 972868789043773462) (lf 14832853149) (lf 14832853149)) (lf 3391797)) (node (node (lf 86321931657349) (lf 1116976278525132824) (lf 86321931657349) (lf 86321931657349)) (node (lf 105565801250972) (lf 8486421113790339317824) (lf 105565801250972) (lf 105565801250972)) (node (lf 1108016365720617126) (lf 999917876343980080) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3514795)) (node (node (lf 14832345229) (lf 8043645193033766928412) (lf 14832345229) (lf 14832345229)) (node (lf 14027382981) (lf 9150621008329054142554) (lf 14027382981) (lf 14027382981)) (lf 2023543) (lf 864776894657298443))) (node (node (node (lf 11074084997) (lf 136348770959418) (lf 11074084997) (lf 11074084997)) (node (lf 57727112224777) (lf 918828887084269612) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027448525) (lf 828755799320117260) (lf 14027448525) (lf 14027448525)) (lf 3326217)) (node (node (lf 1433745) (lf 1144040757645852683) (lf 1433745) (lf 1433745)) (node (lf 4362477609) (lf 126450682986548) (lf 4362477609) (lf 4362477609)) (node (lf 123710025195679) (lf 118759605092378) (lf 123710025195679) (lf 123710025195679)) (lf 3440961)) (node (node (lf 13745439023113) (lf 1143997876692221976) (lf 13745439023113) (lf 13745439023113)) (node (lf 175926223028272) (lf 9371927879724791709760) (lf 175926223028272) (lf 175926223028272)) (node (lf 892973) (lf 1044953873557291070) (lf 892973) (lf 892973)) (lf 3473785)) (node (node (lf 12819095703) (lf 9371927859933582409756) (lf 12819095703) (lf 12819095703)) (node (lf 15638077577) (lf 936857581996605510) (lf 15638077577) (lf 15638077577)) (lf 206716307161204) (lf 9060171816))) (node (node (node (lf 1630343) (lf 1116998269764829248) (lf 1630343) (lf 1630343)) (node (lf 24741897609229) (lf 8043645201829859950636) (lf 24741897609229) (lf 24741897609229)) (node (lf 1531287650685304852) (lf 7453376395475658784780) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3293463)) (node (node (lf 5436219409) (lf 83568521183256) (lf 5436219409) (lf 5436219409)) (node (lf 11363716796102272647188) (lf 1144040757645852724) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101321425) (lf 1044936279626416164) (lf 15101321425) (lf 15101321425)) (lf 3244363)) (node (node (lf 1269787) (lf 85767544438812) (lf 1269787) (lf 1269787)) (node (lf 141300197695665) (lf 8265123241897275113548) (lf 141300197695665) (lf 141300197695665)) (lf 7449976937) (lf 3539327)) (node (node (lf 15100747921) (lf 5637570600) (lf 15100747921) (lf 15100747921)) (node (lf 14698520779) (lf 828752500516749320) (lf 14698520779) (lf 14698520779)) (lf 208915397509228) (lf 139646432772107)))) (node (node (node (node (lf 548883) (lf 9060401204) (lf 548883) (lf 548883)) (node (lf 12013854883) (lf 1144019866924613672) (lf 12013854883) (lf 12013854883)) (node (lf 990906280989769868) (lf 6493920523659648335884) (lf 990906280989769868) (lf 990906280989769868)) (lf 1153061708849987774)) (node (node (lf 42333143965709) (lf 139647037456468) (lf 42333143965709) (lf 42333143965709)) (node (lf 1433647) (lf 9372062976718496792620) (lf 1433647) (lf 1433647)) (node (lf 121510733439179) (lf 936849887495585812) (lf 121510733439179) (lf 121510733439179)) (lf 3309863)) (node (node (lf 14161207443) (lf 981868287690702872) (lf 14161207443) (lf 14161207443)) (node (lf 16711688377) (lf 123151745466426) (lf 16711688377) (lf 16711688377)) (node (lf 135805726957799) (lf 1044953872215113770) (lf 135805726957799) (lf 135805726957799)) (lf 3359067)) (node (node (lf 1279038238836817932) (lf 1116978477548339228) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1613957) (lf 1008926169741606998) (lf 1613957) (lf 1613957)) (lf 1007699) (lf 1035911484024225803))) (node (node (node (lf 7158066364012550996100) (lf 105557411708939) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745419427) (lf 1008926169741606952) (lf 11745419427) (lf 11745419427)) (node (lf 16040730831) (lf 6125012663782550487052) (lf 16040730831) (lf 16040730831)) (lf 3285391)) (node (node (lf 253969) (lf 1144034160575987719) (lf 253969) (lf 253969)) (node (lf 12819226795) (lf 1116998268757737524) (lf 12819226795) (lf 12819226795)) (node (lf 1008927827197264028) (lf 936849887629803542) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 3522869)) (node (node (lf 83572884127876) (lf 8043645190834743672856) (lf 83572884127876) (lf 83572884127876)) (node (lf 69823216705567) (lf 981890277923520576) (lf 69823216705567) (lf 69823216705567)) (node (lf 66527500754985) (lf 118760007991358) (lf 66527500754985) (lf 66527500754985)) (lf 3285391)) (node (node (lf 4228112411) (lf 918820091662532636) (lf 4228112411) (lf 4228112411)) (node (lf 14564335815) (lf 9372063008604333998182) (lf 14564335815) (lf 14564335815)) (lf 8523800679) (lf 85770967367708))) (node (node (node (lf 13221601413) (lf 918839882200645643) (lf 13221601413) (lf 13221601413)) (node (lf 10920940892388331929608) (lf 1008900880973856812) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 14027432081) (lf 8191120057635816423436) (lf 14027432081) (lf 14027432081)) (lf 3260685)) (node (node (lf 1433735) (lf 702645108243398680) (lf 1433735) (lf 1433735)) (node (lf 106114751766673) (lf 123151745466420) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008928926708908190) (lf 8560226083593100328986) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3547567)) (node (node (lf 119307280507029) (lf 1116976278525362200) (lf 119307280507029) (lf 119307280507029)) (node (lf 21475369008) (lf 9372062987713613070400) (lf 21475369008) (lf 21475369008)) (node (lf 7449927727) (lf 8781695123058330501190) (lf 7449927727) (lf 7449927727)) (lf 3219847)) (node (node (lf 12953313437) (lf 94561490010152) (lf 12953313437) (lf 12953313437)) (node (lf 1044949476048404616) (lf 118761215451216) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 141303956185273) (lf 9060384808))) (node (node (node (lf 9739988966106397196292) (lf 112155823800331) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11068532859376786292772) (lf 8043699245025388494892) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 52232641372183) (lf 8191264172823892541452) (lf 52232641372183) (lf 52232641372183)) (lf 3195163)) (node (node (lf 14026940557) (lf 1035911484024356888) (lf 14026940557) (lf 14026940557)) (node (lf 12819308711) (lf 981890277923356730) (lf 12819308711) (lf 12819308711)) (node (lf 15101272273) (lf 8560081975002093977638) (lf 15101272273) (lf 15101272273)) (lf 3391821)) (node (node (lf 85232590831888008332066826) (lf 1035913683047612444) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1597507) (lf 9150621000632472748108) (lf 1597507) (lf 1597507)) (lf 7449944113) (lf 136348502523915)) (node (node (lf 1008893188419813520) (lf 126450682724392) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 1679437) (lf 828753600028393480) (lf 1679437) (lf 1679437)) (lf 17181671612) (lf 864785690750451723)))) (node (node (node (node (lf 1138821) (lf 123154362794036) (lf 1138821) (lf 1138821)) (node (lf 29140078370853) (lf 1117004865827602472) (lf 29140078370853) (lf 29140078370853)) (node (lf 5436465227) (lf 7305577262904345001996) (lf 5436465227) (lf 5436465227)) (lf 17249067233)) (node (node (lf 81000834017446539126980612) (lf 123154362794070) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449485359) (lf 5771837492) (lf 7449485359) (lf 7449485359)) (node (lf 120410684874907) (lf 1071957876316946452) (lf 120410684874907) (lf 120410684874907)) (lf 3195179)) (node (node (lf 1220629) (lf 1143997876691959832) (lf 1220629) (lf 1220629)) (node (lf 34638576050203) (lf 1035947767908483130) (lf 34638576050203) (lf 34638576050203)) (node (lf 135805726941383) (lf 999900284157935664) (lf 135805726941383) (lf 135805726941383)) (lf 3490139)) (node (node (lf 12684861595) (lf 85767544586268) (lf 12684861595) (lf 12684861595)) (node (lf 12027664488512300269574) (lf 1035951066443415638) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 111830139851395718072385586) (lf 85770966990876))) (node (node (node (lf 4630585349) (lf 5637619723) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663461) (lf 1035951066443415592) (lf 26940786663461) (lf 26940786663461)) (node (lf 14966972615) (lf 7010456379322219577356) (lf 14966972615) (lf 14966972615)) (lf 3482023)) (node (node (lf 385035) (lf 1035951066443415563) (lf 385035) (lf 385035)) (node (lf 16040583343) (lf 981896874993221684) (lf 16040583343) (lf 16040583343)) (node (lf 53332690034719) (lf 1044953870872936470) (lf 53332690034719) (lf 53332690034719)) (lf 3473723)) (node (node (lf 10256524826167014998022) (lf 918817892505059352) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12953575599) (lf 1144019866924777536) (lf 12953575599) (lf 12953575599)) (node (lf 16712016103) (lf 118761215950928) (lf 16712016103) (lf 16712016103)) (lf 3482023)) (node (node (lf 6375858207) (lf 1035913683047972892) (lf 6375858207) (lf 6375858207)) (node (lf 14564335813) (lf 792710508485935116) (lf 14564335813) (lf 14564335813)) (lf 16712130791) (lf 1008892084880637963))) (node (node (node (lf 1105927) (lf 105562176667712) (lf 1105927) (lf 1105927)) (node (lf 10994466657705893576714) (lf 94563637608492) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1728595) (lf 909828289194442764) (lf 1728595) (lf 1728595)) (lf 3244303)) (node (node (lf 1695919) (lf 8486204919017992585240) (lf 1695919) (lf 1695919)) (node (lf 105564995960976) (lf 1008926169741606964) (lf 105564995960976) (lf 105564995960976)) (node (lf 1144036915530023070) (lf 828753601907441700) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3162439)) (node (node (lf 119309428007063) (lf 9371927857734559154200) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953575609) (lf 1035940071327039564) (lf 12953575609) (lf 12953575609)) (node (lf 17114718439) (lf 8781650092559614853200) (lf 17114718439) (lf 17114718439)) (lf 3441021)) (node (node (lf 15101075615) (lf 94563637493800) (lf 15101075615) (lf 15101075615)) (node (lf 1663051) (lf 7453115184498247565320) (lf 1663051) (lf 1663051)) (lf 1153058410315055288) (lf 123154362794024))) (node (node (node (lf 10268844169) (lf 1008918473160097803) (lf 10268844169) (lf 10268844169)) (node (lf 11068532859376786243596) (lf 1116987273641623596) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 15101272217) (lf 972859992816402452) (lf 15101272217) (lf 15101272217)) (lf 3375389)) (node (node (lf 1712273) (lf 774702702684110872) (lf 1712273) (lf 1712273)) (node (lf 16577405079) (lf 112155958018106) (lf 16577405079) (lf 16577405079)) (node (lf 15637979301) (lf 909828290939273254) (lf 15637979301) (lf 15637979301)) (lf 3178833)) (node (node (lf 120407060603027) (lf 774704901707366428) (lf 120407060603027) (lf 120407060603027)) (node (lf 13356277955) (lf 126450683002964) (lf 13356277955) (lf 13356277955)) (lf 7315529777) (lf 83566373568519)) (node (node (lf 1008911880117485712) (lf 112155286781992) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 42336231399437) (lf 972874285662470152) (lf 42336231399437) (lf 42336231399437)) (lf 14093884496544902529086) (lf 1116987273641295883))))) (node (node (node (node (node (lf 548869) (lf 105562176487476) (lf 548869) (lf 548869)) (node (lf 3422871587) (lf 139646432919592) (lf 3422871587) (lf 3422871587)) (node (lf 114912724082885) (lf 8191246156226359771144) (lf 114912724082885) (lf 114912724082885)) (lf 141304358887615)) (node (node (lf 352267) (lf 9060401236) (lf 352267) (lf 352267)) (node (lf 97318390243469) (lf 1144008871808516140) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232909840411) (lf 828753600833699860) (lf 52232909840411) (lf 52232909840411)) (lf 3522845)) (node (node (lf 1812127763) (lf 9150359763266782461976) (lf 1812127763) (lf 1812127763)) (node (lf 855785096216887446) (lf 5772050490) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1892455) (lf 1071957877524906022) (lf 1892455) (lf 1892455)) (lf 3391829)) (node (node (lf 981870491076804746) (lf 85765799706652) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 14161633475) (lf 1144034160575987796) (lf 14161633475) (lf 14161633475)) (lf 1657385142991847472) (lf 864774700667502616))) (node (node (node (lf 1335431) (lf 136348502523956) (lf 1335431) (lf 1335431)) (node (lf 56627600613411) (lf 136347495596072) (lf 56627600613411) (lf 56627600613411)) (node (lf 6375989323) (lf 8559955859918876213260) (lf 6375989323) (lf 6375989323)) (lf 1157564758855778496)) (node (node (lf 112710479093893) (lf 139647037456470) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449468967) (lf 139646432919604) (lf 7449468967) (lf 7449468967)) (node (lf 999919527894007962) (lf 972891878654083092) (lf 999919527894007962) (lf 999919527894007962)) (lf 3457325)) (node (node (lf 46732801187861) (lf 981868287690752024) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953559213) (lf 1144050653250650170) (lf 12953559213) (lf 12953559213)) (node (lf 1071984270166769830) (lf 8560181059691454447664) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3408225)) (node (node (lf 10537312397) (lf 1144000075715264540) (lf 10537312397) (lf 10537312397)) (node (lf 15503777987) (lf 1144050653250650198) (lf 15503777987) (lf 15503777987)) (lf 991349) (lf 85765396856843))) (node (node (node (lf 4630683653) (lf 126450682773515) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241161) (lf 1144050653250650152) (lf 57727112241161) (lf 57727112241161)) (node (lf 6510223437) (lf 8781343810401557757964) (lf 6510223437) (lf 6510223437)) (lf 3227913)) (node (node (lf 1187979) (lf 1117019160485757030) (lf 1187979) (lf 1187979)) (node (lf 35737416605737) (lf 5772050484) (lf 35737416605737) (lf 35737416605737)) (node (lf 105785658223678075989245982) (lf 7674611231267590848538) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3350935)) (node (node (lf 10671546515) (lf 1008889885857841176) (lf 10671546515) (lf 10671546515)) (node (lf 17114325151) (lf 8265123235300205346880) (lf 17114325151) (lf 17114325151)) (node (lf 1654954) (lf 130856380727406) (lf 1654954) (lf 1654954)) (lf 3408249)) (node (node (lf 10671579287) (lf 1144000075715493916) (lf 10671579287) (lf 10671579287)) (node (lf 15637979273) (lf 909811794976522266) (lf 15637979273) (lf 15637979273)) (lf 2039929) (lf 9060122664))) (node (node (node (lf 1122439) (lf 1008911876090232843) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 1116987273641410604) (lf 1417261) (lf 1417261)) (node (lf 14698569875) (lf 7453340366678639755276) (lf 14698569875) (lf 14698569875)) (lf 3211543)) (node (node (lf 5435957261) (lf 83566776352792) (lf 5435957261) (lf 5435957261)) (node (lf 1466515) (lf 1117015860944044084) (lf 1466515) (lf 1466515)) (node (lf 23623114832) (lf 8560081973902582349860) (lf 23623114832) (lf 23623114832)) (lf 3342663)) (node (node (lf 14563877001) (lf 85765396955164) (lf 14563877001) (lf 14563877001)) (node (lf 12953559225) (lf 1035940071327055948) (lf 12953559225) (lf 12953559225)) (lf 140203773452495) (lf 3383707)) (node (node (lf 15100780689) (lf 3892740136) (lf 15100780689) (lf 15100780689)) (node (lf 13893214411) (lf 8559955857719852957704) (lf 13893214411) (lf 13893214411)) (lf 1007675) (lf 136348502523944)))) (node (node (node (node (lf 286731) (lf 112155286732811) (lf 286731) (lf 286731)) (node (lf 11476967587) (lf 1008911876090232872) (lf 11476967587) (lf 11476967587)) (node (lf 114912724033677) (lf 6051198665889813790732) (lf 114912724033677) (lf 114912724033677)) (lf 140203773386943)) (node (node (lf 1400971) (lf 126450682986507) (lf 1400971) (lf 1400971)) (node (lf 846773498580123788) (lf 9371927868729675431980) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12765696388194831515674) (lf 972874286467776532) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3211559)) (node (node (lf 14161191059) (lf 918817891967991832) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974287171734) (lf 136347495596090) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 61029808136231) (lf 936849888971980842) (lf 61029808136231) (lf 61029808136231)) (lf 3539285)) (node (node (lf 1279038238836817932) (lf 981870486713958428) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1614019) (lf 1117019159478976596) (lf 1614019) (lf 1614019)) (lf 1007735) (lf 83571944112152))) (node (node (node (lf 1335443) (lf 139646432870411) (lf 1335443) (lf 1335443)) (node (lf 10847144904496058220550) (lf 126450683002920) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14027448523) (lf 7453160222693544607756) (lf 14027448523) (lf 14027448523)) (lf 3219847)) (node (node (lf 7527046280383705464964) (lf 1117012563415990362) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819243183) (lf 981890277923356724) (lf 12819243183) (lf 12819243183)) (node (lf 15101305037) (lf 8191102048734865047574) (lf 15101305037) (lf 15101305037)) (lf 3424565)) (node (node (lf 702645114753925252) (lf 1143997876692008984) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1564735) (lf 9150503900445091135552) (lf 1564735) (lf 1564735)) (node (lf 1908841) (lf 1044953872617766960) (lf 1908841) (lf 1908841)) (lf 3539297)) (node (node (lf 8117414155484147122316) (lf 9150449837458353291292) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14564253893) (lf 9372063002007264231514) (lf 14564253893) (lf 14564253893)) (lf 8523817079) (lf 918820090991050763))) (node (node (node (lf 13221568645) (lf 139647037456442) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128457) (lf 94563637559340) (lf 57727649128457) (lf 57727649128457)) (node (lf 123709085573325) (lf 7010528436916257636364) (lf 123709085573325) (lf 123709085573325)) (lf 3178765)) (node (node (lf 1695889) (lf 1144050653854679160) (lf 1695889) (lf 1695889)) (node (lf 3288670225) (lf 136347495596084) (lf 3288670225) (lf 3288670225)) (node (lf 140202833862863) (lf 1044936278955327514) (lf 140202833862863) (lf 140202833862863)) (lf 3473729)) (node (node (lf 153933305790484) (lf 981868287690981400) (lf 153933305790484) (lf 153933305790484)) (node (lf 21475369022) (lf 9150593972437638709312) (lf 21475369022) (lf 21475369022)) (node (lf 7315497005) (lf 999917877820375110) (lf 7315497005) (lf 7315497005)) (lf 3506553)) (node (node (lf 14966579351) (lf 9150593952646429409308) (lf 14966579351) (lf 14966579351)) (node (lf 15638143113) (lf 999907976779907142) (lf 15638143113) (lf 15638143113)) (lf 206716307144808) (lf 3892641803))) (node (node (node (lf 1122313) (lf 1116998268757737483) (lf 1122313) (lf 1122313)) (node (lf 59926403964965) (lf 9150449846254446313516) (lf 59926403964965) (lf 59926403964965)) (node (lf 12544308434414017740820) (lf 8191246158425383026700) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3326231)) (node (node (lf 9731940489) (lf 83568655400984) (lf 9731940489) (lf 9731940489)) (node (lf 1387172460461588500) (lf 1144050653250650164) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 17248821471) (lf 828755801064947750) (lf 17248821471) (lf 17248821471)) (lf 3260747)) (node (node (lf 50031738724379) (lf 85767678656540) (lf 50031738724379) (lf 50031738724379)) (node (lf 17248559289) (lf 9150566957436944203852) (lf 17248559289) (lf 17248559289)) (lf 7449976913) (lf 9060024331)) (node (node (lf 15101075609) (lf 5771788328) (lf 15101075609) (lf 15101075609)) (node (lf 14698537163) (lf 972867688592605192) (lf 14698537163) (lf 14698537163)) (lf 2105565) (lf 94561490010123)))) (node (node (node (node (lf 548899) (lf 5771788299) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 112155823800360) (lf 12013887651) (lf 12013887651)) (node (lf 990904631520952460) (lf 828743704692031500) (lf 990904631520952460) (lf 990904631520952460)) (lf 1153061708313116862)) (node (node (lf 42334217805837) (lf 139646433132555) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719403) (lf 105557411708980) (lf 3288719403) (lf 3288719403)) (node (lf 122610245066955) (lf 118759605043220) (lf 122610245066955) (lf 122610245066955)) (lf 3326247)) (node (node (lf 12013756563) (lf 1008889885857579032) (lf 12013756563) (lf 12013756563)) (node (lf 16711622809) (lf 126450683002938) (lf 16711622809) (lf 16711622809)) (node (lf 131407277777095) (lf 891813893100847152) (lf 131407277777095) (lf 131407277777095)) (lf 3391835)) (node (node (lf 156132597465100) (lf 1144000075715215388) (lf 156132597465100) (lf 156132597465100)) (node (lf 13758931077) (lf 1035947767908483158) (lf 13758931077) (lf 13758931077)) (lf 1007667) (lf 1116976279532273688))) (node (node (node (lf 872488965) (lf 112155286781963) (lf 872488965) (lf 872488965)) (node (lf 15503515811) (lf 1035947767908483112) (lf 15503515811) (lf 15503515811)) (node (lf 13893198023) (lf 6272586616372495335436) (lf 13893198023) (lf 13893198023)) (lf 3318163)) (node (node (lf 647185) (lf 1144034161180262490) (lf 647185) (lf 647185)) (node (lf 16040452267) (lf 1144019866924613684) (lf 16040452267) (lf 16040452267)) (node (lf 1826911) (lf 118759605059606) (lf 1826911) (lf 1826911)) (lf 3359035)) (node (node (lf 85771907383428) (lf 8265006119719660945432) (lf 85771907383428) (lf 85771907383428)) (node (lf 11732417495893935505438) (lf 1008911876090396736) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 8121032745) (lf 118760544862278) (lf 8121032745) (lf 8121032745)) (lf 3309935)) (node (node (lf 6375596059) (lf 9150503880653881835548) (lf 6375596059) (lf 6375596059)) (node (lf 15638077639) (lf 101164197568520) (lf 15638077639) (lf 15638077639)) (lf 8523800663) (lf 85767678558219))) (node (node (node (lf 11074183301) (lf 105562176651328) (lf 11074183301) (lf 11074183301)) (node (lf 10920940892388331913224) (lf 1116987273641361452) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 123709085556881) (lf 8781415867995595816972) (lf 123709085556881) (lf 123709085556881)) (lf 3326221)) (node (node (lf 1695879) (lf 702645108646051864) (lf 1695879) (lf 1695879)) (node (lf 864788446912544912) (lf 126450683002932) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1144037465621479582) (lf 8781587012478017601562) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3178821)) (node (node (lf 10268893321) (lf 1143997876692238360) (lf 10268893321) (lf 10268893321)) (node (lf 106115691421881) (lf 112155958083660) (lf 106115691421881) (lf 106115691421881)) (node (lf 8523735119) (lf 1044953874362597450) (lf 8523735119) (lf 8523735119)) (lf 3375485)) (node (node (lf 15100797085) (lf 94561892663336) (lf 15100797085) (lf 15100797085)) (node (lf 1044953874094915720) (lf 999913474338046032) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 136904835801273) (lf 5637472267))) (node (node (node (lf 9740061023700435124228) (lf 112155958018059) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 90673421184014633310388236) (lf 9150503889449974857772) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12618104422856248672326) (lf 8560199054298754662412) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3244315)) (node (node (lf 1187977) (lf 1116976278524985368) (lf 1187977) (lf 1187977)) (node (lf 12819308695) (lf 1008911876090232890) (lf 12819308695) (lf 12819308695)) (node (lf 17248821465) (lf 855785095410728998) (lf 17248821465) (lf 17248821465)) (lf 3440973)) (node (node (lf 85232590957989897410068490) (lf 1116978477548240924) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4765294659) (lf 9372062994310682837068) (lf 4765294659) (lf 4765294659)) (lf 7449747505) (lf 702645113813434392)) (node (node (lf 1008911880251736216) (lf 136347495333928) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 44535388921925) (lf 972868788104249352) (lf 44535388921925) (lf 44535388921925)) (lf 2089087) (lf 94563637493771)))) (node (node (node (node (lf 1204357) (lf 123154631229492) (lf 1204357) (lf 1204357)) (node (lf 10773096719422698307588) (lf 1144026463994478632) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5436465223) (lf 7453151215494289850380) (lf 5436465223) (lf 5436465223)) (lf 17249067201)) (node (node (lf 95118293082253) (lf 123151745466379) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154468903) (lf 119852807700532) (lf 3154468903) (lf 3154468903)) (node (lf 999920078253867210) (lf 972881983049285652) (lf 999920078253867210) (lf 999920078253867210)) (lf 3244331)) (node (node (lf 46731190509587) (lf 864774695634288664) (lf 46731190509587) (lf 46731190509587)) (node (lf 11585104751532957909034) (lf 1117012562409111610) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 135805726941351) (lf 1044936280431722544) (lf 135805726941351) (lf 135805726941351)) (lf 3539291)) (node (node (lf 14832345243) (lf 85767678803996) (lf 14832345243) (lf 14832345243)) (node (lf 12027736546106338197510) (lf 1117015860944044118) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2023635) (lf 85764591550475))) (node (node (node (lf 1409392645) (lf 9060401210) (lf 1409392645) (lf 1409392645)) (node (lf 22542605918217) (lf 1117015860944044072) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040714439) (lf 7305604284502109274124) (lf 16040714439) (lf 16040714439)) (lf 3514795)) (node (node (lf 647179) (lf 1117015861950873696) (lf 647179) (lf 647179)) (node (lf 1450033) (lf 1008918473160097844) (lf 1450033) (lf 1450033)) (node (lf 69825498701911) (lf 1071975468637208598) (lf 69825498701911) (lf 69825498701911)) (lf 3506491)) (node (node (lf 84023517438318590189256710) (lf 8043699234030272217112) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953575583) (lf 981890277923536960) (lf 12953575583) (lf 12953575583)) (node (lf 2040041) (lf 999913478834339920) (lf 2040041) (lf 2040041)) (lf 3506545)) (node (node (lf 1302683) (lf 1116978477548601372) (lf 1302683) (lf 1302683)) (node (lf 15638077637) (lf 101164466003980) (lf 15638077637) (lf 15638077637)) (lf 2040055) (lf 1035913683047514123))) (node (node (node (lf 73735) (lf 105558888153099) (lf 73735) (lf 73735)) (node (lf 10994520702000933650442) (lf 94563771826220) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5839167571) (lf 936849886958714892) (lf 5839167571) (lf 5839167571)) (lf 3260687)) (node (node (lf 7600842271574581133446) (lf 9150287705672744402968) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105564995944592) (lf 1035947767908483124) (lf 105564995944592) (lf 105564995944592)) (node (lf 1843297) (lf 972868789983297572) (lf 1843297) (lf 1843297)) (lf 3211591)) (node (node (lf 10268876937) (lf 9150593950447406153752) (lf 10268876937) (lf 10268876937)) (node (lf 141300197744825) (lf 1117004865827668044) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040911055) (lf 1044957173837004894) (lf 16040911055) (lf 16040911055)) (lf 3473789)) (node (node (lf 10537345169) (lf 94563771711528) (lf 10537345169) (lf 10537345169)) (node (lf 99739700883462732043010058) (lf 6051198663690790535176) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1121531562716496056) (lf 123151745089547))) (node (node (node (lf 684626317392527492) (lf 1035940071326973963) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 97318390292645) (lf 1144008871808499756) (lf 97318390292645) (lf 97318390292645)) (node (lf 136904298930329) (lf 8559964871516177481748) (lf 136904298930329) (lf 136904298930329)) (lf 3391773)) (node (node (lf 14027202705) (lf 7084324427007554584600) (lf 14027202705) (lf 14027202705)) (node (lf 12819259559) (lf 981896874993221690) (lf 12819259559) (lf 12819259559)) (node (lf 1900740) (lf 936849888703545382) (lf 1900740) (lf 1900740)) (lf 3211601)) (node (node (lf 120407194820755) (lf 7084324429206577840156) (lf 120407194820755) (lf 120407194820755)) (node (lf 13624713411) (lf 136347495612500) (lf 13624713411) (lf 13624713411)) (lf 7047094321) (lf 83571943833624)) (node (node (lf 1335331) (lf 5637619752) (lf 1335331) (lf 1335331)) (node (lf 59928820162629) (lf 8560081958509419560968) (lf 59928820162629) (lf 59928820162629)) (lf 14093884496544902398014) (lf 1144008871808172043))))))
set_option maxRecDepth 524288 in
private def p29349 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2340c14181811a06020c3c08d030d3b0630e85f49d7f1ac4353c73d0d4d385602480ef00ce38526cdc4ed1b353af60d3805102713aee0e284eb03e93ae627581f6875701b41d54eb789d63ad60e284da9b5736ac26d46c58e461b12759c1b90d291bc636386f080ff012c03f4eb18c9e19ce3a986729d5f0a4407982dc9d5b070406f465f8196033c26e40c58cbe03120b2c04d02c93aae07f843101bd3aa607f8ea78866037a346c68d0139054e0ab80690292007c71e407f82a601fa752c0df00560522751c2b105b93a862fc8a449d3f27644eb833313c93a760438e1c9cff040473f4e9b8c6a190a74cc05f011218dc7434e978daa1b4c1aa4e9586f60f8a354c29f0d513a4e36f86eb8eaa1baa748c08f0556037a32cc05f018a19643a9864300ee001473c4e8f81f607d2746c06b055a037a71dc1b5010a38ea745c0cf01ba0b6a744c0370139386e70d80c49d0303a42128e809d0f107402f837b073d1976062865d0c8e01da331c66301893a160658e8381b20b6a740c24f0c63017c3184e7f88ea387273ec659018939ee18e833a9cf3380c1164e23865e0c42706c05f007a01d234ac05f1c461c8c34a822b002600147064e2380be192c3368e229c37386c1184e778bf20ce2361c7350d851a8639186a09ceb01a40a481cd0611073e03481cf029139ce091812115351b6e3a186da9ce3083c14746e78d8e1b9a737c10902691a3634680c49cdb014c1428e6b841e089232dc65b018939a672583549ccf0d6c1884e6580be038c04c80751cc7191c329425b863a096a730c4630972122a72fc1c91cbb0abc1a44e5381b2394a72dc6990e9939162d38e449cb30b1c1aa4e5786660d3272ac7690d731d6c35c4e5381960b72728c0fb05b9393e38186c70cad393602b81349c5f022c07982871c5d392e3a486cc8b97172c724c5ed0e8e1d6c3ac46998e7a1a6231fc63f0e19391e6dc84e29c8b16bc2e54e438ed21c5e3ad87168d6f1adc3b386c91c830b341a64de19bc21ada3a4c74b0e91198633080c48e0f1d6c3834e3f8b560b8c1754de59bca1ada2ffc5b7097e17fa6ffc2e305d137be0788dfe8ecb1d9c3b28dee9c7b03dc0ab807e9c77041c70e469d886a037a31cc0ef0c7118be12e80c50c5e1a7234dc7530d3538e6102850f04651a463a186908c8f1d0c323413d80c204f270ec061018a38740a14e378ece1ada71ac0fd09ea07ea719c5ab05d237b42e546518eaa1942718c6410bfd38be02980aa9c4f1d5434e4e1b9c361a4270bc0631c4d1a3632c87530c9d18e60458049015518de37380c50c72198a315c68d0d2a18ac31b86430dca385a370c65d018918c606286590cba18ac31886430dc2385e70b80769c5b03141cf865d1c571d0c3704e298d2a1c8c3724e27840a08b2712c37b08ea0e8a711c073000604f2710c0911c3f10bc06f4e199c320312334c7430cd138763348e1b8e86197270cc65f1b4e04f270bc007073d37fe04581a71bfd19963a986649c2b052c03f4e01818a380432146798e6a19e2703ce0701893826704868c9c2706cc09e46ef8ea61a3236ec06700fd19d63aa86748c6b1d4c36e462f8eaa196a005c1750cea19e431786350cb61bbc062800b07bd38461b083489c0f381c3304185811a0612707c0cb05ad19ae33587350d25383609e80731c171994704c7530c85381e1158e058c6e1a52701c695018a18dc3304189811a0622354c20504550626088818885a30b4406286a91c031d4c32c4dff80a202aa6fec06b0572083411d473b8b0618f631e873a9bf716bc2fe8df99ae217226fbc02300660892320c7650c821d5e3ab85ec9beb02340c44dd59baa1ada10ac2150b4918fe31f874e9be7028420c4df182de06426f7c5af1bad371e6e386b69bdb1d1c356c75b0d5918ee3a4863b0d9a0d326f5c5a908be11b26ecc5ed09ca37643ac4de98b7e188c18a85dc9bcf368c01a4de58c821b226f1c4e30b52117c394870908d9378632086c9069d377e1668d849bbb13846edc7071bb31d6c3934dd78bc617fa357c6af069e18ec3664dd58ece1aaa6e9c2eb1b4b17b46d286ae8b9b169c2e64dd18d021c263a587088e2b1c543b3867c9b9f16ec3094dcd8e3a1cb435f4dcb8ece1c526e4c7151b8f1d9c3a2471188ee1c143b387109b8b1a046e1c74b0d5d370619485f49b7f0ad41324dbd89560fb42084dbb89c236e63a4874b0e5136de30d85da9b6b16a422f846a9b67083c14182649b0f0e0c6c34db18196033c26a4daf8c3e36b619385f49b57033c06d81f49b531b8c6d3c7350cd536963a5875c9b4708442d24da18b76134a6cfc44101bd367625784149b3710cc6ccc1c509a9365e31185e09b2b16f42ef416581ee019c0b2807e9b270544084813083fb12bc20c41f783fa032c0fb4d9188f617826c7c5bb0bb9363607d8d8b86d60b726c4c2b10ad5361e048843707e513ce27c84f30be9135e048837f1b0d134e26b80db09a5361e203842f07e536162f6834d0eb21d6c3654d838966360619585f49aff0ca46bec4b30be935ee24485ed0e2a1d9c3ab4d79842609926bbc2751aeb17b4353873d0ebd35ce25785f488b3114422c80de9ae31d146b7c7670ec935b62d385b30b9935ae2d385cd0b260ba26b4c54d059616226b3c5e50972118c2444d658a96100a6b1c2cb0a9a09d22e4c5a70b91) (q (ReplayFast.packedGroup 6 0x1c7479846f79e5e187445e8f250e9e1cac37b8f21115a12dc2708443088e21fc1c98dbc9e4b3cbc30d87e311911bde37b88ad1e433c842e185a5010a021c1708f389e433cbc30e88bd0bca186c46485a70bde0214044845d091e1c6438f871d0e2e1c24343875d0e4e3c9c2a5854d0f7e21fc3fd80a9111e11ac1c584190886139a37bcf2f0c3623242f7877301023d3c22e88a3111e16cc37b887f07da128c2a38543056e158c79086811e4e1efc0bd80df0142115420a4f219e5e186c79088c88def3cbc30d88c90c3a22f40448083088e152c79286f708093d3e797861b1192169c30e88bd0bde0224041849f07da21fc223854b080a1be479e87409e9b16cc2e68f4b9c960d3a0ebc1e703ae037a7a4c083010e0ca4195886b0ff63d1e16582789e83049c0ca4f3d8bce211a3f1c7e30b9216cc45147e38a6e1f8a79ac3ed093d3cc604280891e613cbe04280891e6a3cf479786bf0e3a3d1a797cf3d1e6a3cbc3df84b31e813d1e2a5887f09563cc44564f45865e0d3a797cf3d1e6a170c04280891e5e185425b8f450cfa372c24688ad09563d027a2c08501063d0e0ca8823024e223a7a0c54b10fd3cf64238f3d0f7e0214043882305c63c9c1928f3f9c6e19f279ecf350bea0cac2a687fa9e771c742474f39864a211a79bc5ed0b1e173279ac085010e211c2f388230b563cce3ab82e31c6e0c92797c085010e0cbc7974f319e3e223a797c323108d1c6e37c871a9e5b0b8c1924f298112020c7944f2b9c921732794c44708093c9e042808303253c963a487090b9211ac2978f23871613fa790c7490b993c7e230848e9e3b018c3728e2b1c0a1b84007822c9e37022c07880de9e33007c1124f178956129278ac05501591b7e32886de98b703ac07180e918b53c4e1bd8ea7873e3a6c03b4da9838a03f4753475380c211d43a98da902853c4601e80e9049e01da787c03d073e3a6c03a4f0d838e04440c04f0b837204f2784c0e70086100404e4f078302061408c849e861f0a7c1874f0583820d840fd4f03890a1352780c43309b5147628e85a49dff170c3084385870a169277ece0904593bee1b883690be90c3e102831d061e097a77cc2af01f60d8416b4e2988c21222117ce29045d3bde07f82dc9deb01a40e680de9cfb13b40fd473780ae39f439b436586ca17d2779c037080201d4778ce6301353bbe15882da9d5b01a47564eed86c20abc7284eeb85461b82774c31d054219cc34d81730026097a0b9c31d036a05ca773c35b055e0b726cfc1d11b3d1906101825d0c82087a772c37707393b862208ee09dc710f41d54d9f857a367a714ce2907413b863078ecc9dbf00bc09a4edd85c60c7a76dc40101353b6633582328033369c00c4ed7851217d21afc35f0be93b5671b87569da71ba433186430dce01dc768c00707393b3e23a81429d9b0af42b54ecb831604da304c6090be90df61be83aa9d93009c1124ec78a0e0eaa762c64700ed3b0e32186ef04553aae02686dc861f0c3c34f4e998a1a3a561bb839e9d1310fc06f4607857a181c1a44e818d56372c2444e7d805e04da73cc66501dd39962f686d3069d0e061c085a49c7706dc3744d8f8c36363a320c6890d3d057e32085fa809703dc0af804b0db938e639584e09c631bec3ae4e2582120522187c6910d510c1e18385a1061d386e1188e29073d002e044800a8d1b020c3464dfb80c639e26b2c0631c351d9e2f18e308ec702247404761884a3a62315c0650c55096e043825a8ebf03ac225475b81123a523acc2a51c751d560328e388ea7109c712474b810639923a1c06d1d551cf60418e888e6f015c11247358bc637ea03bc05f00ed01ce02f807280f3017c03c407580be01d203dc05f00f512362f2848c891317942444173810a05ca115c06304550276041809c84bb021c12e4175810a05d20bbc08502ed0e7e032839e8133020c04c43e181120f821cec06507390e8e03283a2874301941d0422f80c608ba119c063046508b6031822c8463018c118414380c2050a09fc061027d0506030814087bf02241ef409b8106026a399c4471ac90bb62d582ec85d716ac17542ef8b560bba238c5a908e111be2d4846e88db16a423642e98b560ba212fc08704bd0f8e04483e28bf7178c2fd431f8bce0c7a247c5e5091d122e2f2848a864b179c19243238bce0c8a190c5e70641173e2d385ce88d716a423545fd8bc617f2300c5e30c0101fe034807e8e271d2c389472d8eb61d6237ac75b0de91a8e3ad86a28cff1d6c33f46898e861a22374c7531cf918a63a986288dab1d4c37446d38daa1b4a360c6d50d811ad636a86b48d0f1b54343472b8e5a1caa38ec72d0e391c36396870c8df71cb437d46858e5a1a12398c73d0e651be639e86f88b3b1d9c2ce47038ece1cc2363c6c70e051c8e39187368d171c8c34547218e6a1c82316c7550c591b663aa86d88bdb1d8c2f6475d8ec217b23acc7590bd91d063af85ec8c671d742f6459d8e82167200cc633003118b631680188c5318a400c4e13863a06d415083368d53018c35440ef820e0184709404981de012436e4dff8b5637fa730c5e51cc117fe2f185fe9c7b019c71e4dbf811e36fa6d9c08f1b650fce04883f28163022c05840af811602ba11dc06b0475099604782649af3023c6bc40ad811602b2055c08b0155052603481488307) (ReplayFast.packedGroup 6 0x34c064904ea0ab16bc2fd505387da150a828c0a90831413e0b481faa09b0dec1ef4fe39fc6173a295c53f0a55410e3578e3e9d4f005c0028ea68a57034c82480c90a56052c0fd452b8a5636de82187898b7636da295c3170a561e44036806708860f541c984470f11412e01e80750db30e3436c8644a09314fc7f746df8dbe026a7f7c5bf062a3fba814c2cd06a93c3e1bb8f0e8a5714ac18b902897fb08f411f8bfca053034c81483150a55411e0338c088a5714ac6a180d701a6411c30d84daa08f035c06985dd0b76136a815c2330cd6050a6aec0d301921e4e0fd832903e914ae069902b01ae136c3c990431aba14aa822c0d3029640a26aec14b20611e4e2eb83c91a7d14ae81580d701aa034c29587930a0e0f24240856b09b61e642a98d5c8f2714ac240853d0f2514ae2958317208921ae4358724a08b40ac8214d3980da34e2295d02b0a56410e06a80d300d601a418385bf1fde0d22820ce391bad174e2a985fa8a5740ac3cc85d30a5538e671c876aa07f0d3481ec6d30ed914ae29583150f0940ee11e8bfe8a571dec29583330f0514ae036806b059a0d343648d6f1bae18042da85510a561e4a81cc6ad05d540ae81584812061403606a80c905b91ec63d8900c992312b42fa4be399222f8c1238c84a06f086c2825035824a18ac819cfc91c7d40c606980c9205f0c540fd502b89021924815502d848608fc671502b81a640a606481faa03701b403585288c9301ac0348341060d18ae0928dea800f1924371839d000e01d2116c62b04593ac607381b7031a121c76d8eb12035409e10082a704593b162258ec50e01409636d86eca047146c7d150218abe148a80fc40d203b0dfc1f9501b820a06340ba50198b86184a24cc4991be9405e0d981070285405603081bb0cc105460a88148a027126c6c35011853e08ca807cf4b0b9d40363bb878b024e1dfa3d8d00d0f4a04943d8500d824604844084ea580d23a92016c06b047600b406f500b8e2a064a804c5c10c21401e2d885c8a00b18946d650038b22164c7e64fc58b860d047e2500183863dba7b6c5471eda150a7ffc3ed082d3ff613085449ff717bc1f384149ff312ec2444e319c621cca7fbc32b01520a3a7fac38f072a00d27f9c055016136962d58da49fe316f47f7c6230bb53bf677e80769fdb048c6f54feb8a7613fa7f4c32f0c253f9e7b884e29fcb12cc20a4fd989523f627f1c7470d5a38fa7f0c2eb1fbf1ad43a885cc9ecb3d942f64da59b4a37fa7eec7470d5a37fa7edc7511fa93f5e2d38fd69fb3024404684cb09453f5e7248fd58a6e17227e9c52f0a013f4609282eb1f923f3e230846c9f9b11b47e5c2eb1f931ad43874fc7803a00b41124fc58c3e18527e1c7410c7a16027e0c73b0e813efe14780d1018e0b72789c4251e253ef63a0863d0b093eee048808f0a8d3ee62f3872c9f6f152c3ae4fb585c6374a7d9c03700ea398c39e4fb18c7e11b27d7c63d0e813cf679e86329f5b3d842354fab8566084c11d4e0b9c1a382c09e4fa9855a3e8a7d3c055015d3e9610b85a49f47083411d4fa189b63e7e065845a9f3b10941bd83a31d273a4c1f14f9b81f60dac16b4f9988520dec28783a29f2f093c6824f95839206027c9c5b50bf93e4607d8f8f8386037a7c6c0fb1f17071406f4f8985560b6a7c3c2ab04fe3e1610782649d5703dc7554f83869e35ae36586cd0d5a1d246b547658eca1d127c0c46109153dfe1658d849efb160c7bdc63d0e99390e721848a9ef305346584f7781fa03c46104f75806e0fe404d4f739cc602627b8c72b0eb93dbe04782b501bd3d26081810718193d0e08b8df4919b18b432248c980b600d245ec61d0c2122b62e285a484070a5c101826904b9228e2168509073d0b7e07980ae85b30b7c06682d8911f370c366487f835217d2435cd6f0bf5211e25f87e38bfe1efe27187958e561daa09cc6230be904ce09c801f02651bde37b868501061e543df80851e851bde37b88cd0bc6223c2d4875d0fc6152c42347fb872613fa3f1c7e30a7e23223cac7fb117a1f8c46486210f2a208e29f85bf0bb11fee3fd882311591e563fd88ad0f2a22f4411c6f7119a12ec04480851ea21c5c39384e28f2b1f8c46487fb115a11fc3ca888f1e9e0494411484789fe0e4c43f47fb895a1fec2fa88470fc62324311886b0c4222f437b88cd010a021c19983230d821db42ff88a28ff70214043832b0ff6208c42382e3064a1af4353854d1e913db615b8db29ed703d422d4f698c460c642ee4f679cda151a7b2c68703293d8e3a0863d0b113d86386875c9ebb12ec2714f3188be1c1c23547e38dee23343f187470e8a1c1c38b8d6f1eba21fc79888ad111e3d641f6845d0a8e150c15b856b086a11ac1c58dbc9ebf0ccc1914f5d8fc61d2437b88cd0b4e178c7adc54b0c653ca62a58f289eb312ac2d783ed093e150c2a884b70bf53d5e35d8dc31c7d3cd62558f349eab1c9c2704f538ae617ea7a8c4bb09193d3e04280891e3e118438c8f3d8e1211b279cc59b06493cbe2d785cc9e4b0e4c20c4773856a0d2237bcf2f0c3a22f404480830dee1af437c877310fe3c86223854b08091dce79786f70d7e1a1479387bf1c6e186c46485a70bde1dcc04080850112020c79e87570a9a1fec0548f21115a0fb42a384171882098c1c8839702fa00d2790c6f70d7e))) (q (q (ReplayFast.packedGroup 6 0xb242c150a38592428a8e8c2cb1f813ef61658fbc9bbb372c2454d979bba420a18cc4810632365a8e7c4bf0ba5473616591cb859a27728e4c32f2265471e2238584a38b3fd427f51c38716420a8d2d1a5094947061658582a37f00bc0198468a2ab04948aa51bd819e136a8ddc1251f9d46e610e8a388c5318a436b838ca36f12dc30a51b58df21c2a6ddcdbb0b9902be0d780f1015d3cde2c88fac9e573cdc35a82e90b2e164c79551b38b2e0ba28d8c3910a05437625980a721b946be1648274a35b16c457651ab858e0d32759c45f1f5937ce07e8df29a6b32dc6808c031a36325c69a82a5029a3aca8d4c149060d469e21c843b22a1469621c84daa347468c57184b915b5468e25f84bb15a5468655e84b9157539262d38e48a33f11046cc519d811a022c0d74dd38b56374a8cdc1af01e207ea79bc7511e6d466625c91291acd465e25f8e3920a9465681f85fca32708741745191898641528c7cf7d1c8946362a985310b01462e26185faa313368c112518782da123a89bc463226d461688582eca2d317948b451838e5a1b2c1aa4405888e025c20251518c364542871d0e30b1e165c7f05057a0ae173a8c0c463091145fe26184bb173d438e2d390e2a2fb169c795517b99fe090c60051458b5e45128bcc5af0b662e6a8bbc5b10b662e922e5c5a70b9545d672385cca2e7025c0c950e3a27a18cc2c990e2a2e316fc2d2463b8c7617228b7cdbb1c8945b62318b7e9be712cc6f9516b824a11b28b3c6b522cd45a62308faca2cf164c1745165824a44428b1c2590521458607880aa9f973f2c238515f897e17ea8aec45f22151c0e3818744a2b71b4c72c5159843614027d6c5a91f59455e2d4875d0e1a18aa8aacfcb0c55454e15f8d84a2a316ec308514f8b5e178c89e514d80a602c28a5c3870b49417e82f85ec9aeb35d413d5149824e44428a3c053015944468019110a28b16cc5a25143824e400c89c514184360ba289fc6b30d6a1c342f6859508dd4316862846ea27b16ac7954de3897e378a1e8c4bf1fcd013e1e8804f07b144ee0938f4ea273415c2e651378986122289ac327027144ce30d90caa263169c2d58826a25f05bc796512d83920d22895d07306a944a638b8f5488ab115406f51278c4217d2892c2bf06a939a673485cca247074c06f51218e3a1dac2fd511f8c3e18426eacdd51db93ed62f385ab1f69371e1998e451b8e3b7288ece3f1bda391288dc5c3061144662e0852ca22f083c28050a58aa24292803c531200d44561c98feaa227154c29887348307071c0888182a2231734887c7470d5a1c1c863510d8b3611b2885cfc908d9442610d91078716140a882c45309f543f629c90fca19f433c2365103824e0bba880c53909fd43fe7b0846e8ba716d42e950fd8b7a148a64ecc9d0aee325282bd0570e8d43ee2308ff89b9311847fc85af1b9143e6093812511b143de4478354a1eb0d5472585c89b9337242e450f385aa0a4a878c0d903f536e66dc85cea1df3cb46ea8dfea1db15f41aa47658eca17323f1c4bf06661f8a875c1271bd543a609390811bd5439e1c98502a1cb0e5c1118502a1c7370c17550e18b4e16a45674f938aa63e4a86fc1bf01bd43761cb8418a1b714346fc50d98a62154c6fc50d78bc61cb43a38e44a1ab0b347b150d385560b72868c471219f3f2417750cd87920ed429350cb8b761852864c1bf03f1431e23690c58b360baa799c5e71e653d962d481271ec9430e2f185af1e55392672485cea183154c85fc4bf1bf142f62d98f2a9d8b03ac76245118b6a1442003c0eb000d3e862198fa08ea706ec3a94e7b854239ea3b0c0eb0ec13c1607d8f04a0c301048304fff89563ffa76dc0e71db53e461578f909de7039c779425b8542096a85dc4250eb51d5615187548e9700dc3a54f73883a3dca26cc1cb09b141ee0e5907aa0a312cc82850b9856236320a8c1c102a11cf6071873c9b2318846c850a78c3e429a24cc1cb093136ce15a8db2a0b7186c82d4dcf8c36373a6bcc2b31af142de287822ca16b02140438f2ca167110415b80dea163111c27050af8b56179c3a0463f8c7e35b2856c7490b9142ae29c85db05ea1492854cd7504f1429e1a09018a14b0cbc80c50a38b123dec2e750a181d208b284fc5a3061908b6753822ca0230814808509d8c3a185284dc057026d42662dc85b30b6e2ed284bc5c50a4501ce01b80728933046424c4df98b5e37e42fd4f7386f20fdc1ef407381c63dcc0395095823212746fa44d98872126c26c509387d6150a848c2ad0475423e02a80aaa11b0ddc20f840100863c243468653027638ac1ce508b83ea40140f950898daa0f82344c6530d12087a843c19b0159421622e846aa107118423550818e0e1c9c273507f8bf635c42e64f719ee2139a83ec4e91e0541ee24d81828f3b1f543ce81270f8d41e623485a4a0ef1cac2735075824e221a839c72b0da141c60dd8475027d41be1978306a0db13c48024eb381d23aca835c2cb06a941a627884f720cf06ac2fa506589561052764c01b1d91418e14280aa9d63011c758506184e202721b6c6eb07c10d961b683648a23154c288505f8d6a0bba82ec4751139385e14f8e16a0b716ec2ec4fdf84ca151a2cec55d0c2508267ef8e3e840f0824103859ca07717142964bf9a0762fe282cc6eb0d1d415e35682eea09f) (ReplayFast.packedGroup 6 0x149a659ccb31a5222ec95f90a711854afe2d88fd50e8a35bc3a386ad00d601a47c9832f108a0c1c18992bd903a1e4471f8125111932ce6598d2980d601b481d4cb390ca032406a82dd117632cc95d88be99670b3403680690a5612dc8a888c30aa634a482e8cb2a57716c495ccfd5256f1d4495ac6d320514ace2909256800f107c0034e7b836a39ea90ec0a9243941860729060a197186c865522d895a48b2954c5e3250105460848150a1ef16fc310831725514236030908c9c33018470c487f865221fa855c5bd21550b5687b8e3e85a70b5416980dea19716ec30882bd21954ac62e085690c254abe231816f09154ab62a5872ca557049c71f52a988fe1772953c0fd0d3937c66f88dc59b8a38fa1a8c2cb06a14a9617181211fc148ae298922aa5470ac47c651eba3d649a2950cc971806053465b50f3813e43ca94fc5451af214b294ed27905b54a6e04680910949046e2cf85a102354a6633a8644a41b16bc906451f8a3e169294bc46108dd4a560e88348a5271714294529183861dca947c2210a0143c606690f0a51b06fc6fa52259c4618ea84cd09924494a2e565908315b94a2625f8dd8a50f0bf42d2528585c649ea941c5e7154d4a062f285e7164149fe12c8edca4fb070c92d81faa4e30244938527b86660c82780cf01094548b60be922ca4f30aac1588544a4ef43747355275838e052292cc50124b249ce02d84fe9c1f03647074edb80863b6a8efc21123bd3c660e48df49a5b00bc78c4c099812342c1218d2ca4e30dfc01a50d78b4e435a937c103027d0e1e1c383f29ceb39d418646af8d5e0ba2936cc031a36090c68050e18b564382906d099241949ae15c823a82f305e40e0811aa4d30ccc1a7526787e2150a932c5c524a61692816c21d21dd2fee5fd8bed205a3372931c21d1bfd498659d8333161d497e186925d822a169292dc0cd01960d2292cc5471cd61402929c2e524b148c603580d524612fee9298bfa9a4334842a2525985ce00d292bc2bb047535c62d78d70a0ff16bc83f52559a0233ac11f8c02a4a7092411e8bf4916f230c45b84b9114d49466028d1f04863412927c1af03a637d2926cb111bfe2b42925c5a3061149262a58f338b563cca923c333063d47b68f6895909862542922c95d248712e44ab4bfb99e240b45fd524180b204d272ac333063e3954300523f960e130c584523d8b7e488a91dc4b1224d48e62a58afaa46f2afc2a58faca46b043408785a4a46704946f15229819e036c0fd4f2589663c92911c2e70611448e0ef9122a43f070c1a45219a43233c41238bfaa43b12cc20b521b895a127a90ac3170611484e6ff83331ba946b61999129908a12fc41f50fb9fba3912690cd210a02088427f805b0a8e0dfc90f843b01220cac89484ad243617d431390fb095a16f42b0901b0b4a00d40868117035e12840e28f1aa1f7487c2a38d2109fe140402d8221225212b41bf921b087602442b580d501b200d40be90faa2530dfc21d83f31fee0ac47284d21a43a13f47f58547087615ac1118221243e151c21d80910aa2035406680d905620af469084ad07e200d40be846721f7136c2504d219fee116c2a38ff70a5e0f7429f8d2096bb2bec5ae8dc986663e4a690c21b1a4216ac6e4921521f637fc1748b23163e2c0c2cd84bb088e44a287dc5e30d561ad46e585ed0a962dcc5b790fb16bd37262d58dc90b2e164c17185c90e8e46b43968df90a962bf42618afea35b281c90b8b049b930ba435a875122ed34866e49215154a484c55a8ac315ce0ccc2238d209b9346b46e492290e8e0b3438b89f313e227e487d89ec9b932ac455b8aaf1b922aaa90fc5470876024419584b10bea48741108223243e488c91985c50ac2406c0eb523389fe0dfc21d83f3243612c4048856b01aa00d40be9220a447151c21d921d09fa488c7f5856aa46301a40698349060d48be2a585eca45b119c25052298e9a1d4431e86d30b06152c1a68ac506662a62911c54708760cac25885f5243a487c1118221224e035406c82bb057a488c9145215975e179490a522b8a96172a914c3f30062078c913c31b235145de2e48e4522ed48962d88ba4a44712c404883f1006a05f4233922189de12828d6c5c91c8a46b290fcff70562079c16e521d86560a44145809f1d45486e21d80910b3e119c01a80d5203615aa90cc245049e2fd290bc54b1fad48565c98b7716aa291c2d4854b1f830b347e05213956a0b344fb521189624012027c3d9009e1b72907c27100e548362da8ba2a41713ec26781d6a413171429252078b66172a902c46108be2cfa901c5bd0c4211ec29e85d8a2db11848b6520188ae113c06f51ff9c8e35b285ec5a7217947f6382846c8ecb16bc3b251fb8d461b2a8fcce4f089547de25b85510c3147d67e4846e9bbb377435551f38732148a721c5b708c6130c7218dd6a3e3111c7b8510d824a18cc6e987092219417e092905ea3df1cb4365906a90d721ac27151ed897612fc4a751eb911e0baa76fc0211dbd47a621c84d488ab113422a4e8980da3a227b1c4471ec5479e6e58d66a3cb12e427151e3870a0eaa8f0c2c90b0d434609290d0a3bf13fc02d8224a3bb12048edc53f20b5476622384e69ae317346b885fc8d9f18f436751d78b82184a8eac0fd03f6036c22d50c38b4e430a894d1290911456e8ad85eca3a7)) (q (ReplayFast.packedGroup 6 0x12822edc5bf0bb532c621c83f2995f154439a4ca987e2127a650c05b24e131fe2048f6a980f1c9c3b48f5309c12f66310847b0bb12ee63968fe70d9612dc8e4834e976f1ccc8da8db48ff31fe479748cd8532428245fc1bf011a03f470f48bb837e0602453c1ad20cd22760e18e108cbb017c32e489982ea4a6403a4895884a0dec1ce488d822241ea427c36306b217d2422c1bb1d9d20fe1898648905b34e436547c5a2ba38fa3dac32f236d1d96074807682c3034c06481fb02c2034c06b84d50eca00623bac32919211d9630f80d30192357464881f48a5b44cc2414331843632ba0b0c01901a603247e281fa80bb0cc41a640198ed61e44036806b00ba05846b687451ade006441684bf20fe154429685d3104114ae29d87ba841314ac6b64019803201740b085c7090605a4104452b897e391a190c6db0719082691887911ada1d1c38385c70f8a35b43a28d6f00d601a4104416180ba0584453885d1e5e1d443698321069e46b442e4321976e1d920b0c01900ba20542e38483110e3304888405d80ba229400c816109021e3a0b0c05d102a301c02e88a50a56226440a88a701ae034c26d876b029614ac06980c9205e052c06980c900d601a4183830d03ea211419785a3095a44a4250816d1eae0c8202ec79100ba209c41684bf0a55017602e814b0ed622fc0a580d701a6136c064852b113207ec3c8852b097e052c06980c9062a07d425681610d761c2463f416180d601a4183830d065e168c250884f02da32ca02ec05d003205a402e879102c22234467806b00d2138c3928d6f041341bc2ff41618902006202ec2090f21006606b80d309b61e440b0801900b908263cb889d0a550176034806702d64a8444e8d428033058406b80d309b61e44036806b00d222542f180190b4e16bc79787451ade017425f85ff208e353c6858cbb19520a9423988cd020606e40a6813d040e3b6202ec019112a16bc40a888700ba1e3c0928209107d01764438f2f0ea21b4c88890750f6a078442e9269107d006644a816101ae034c26d8019114a0c5c81840198f2201b4035806900ba12fc29590471a9e342c65d8ca917b21dd401c814d0206224423985b7097e178c27187270e4a1c1c6b782071b6a17fc1bb80191e1522563b580d5019201b4034882d114e2ee444a88cf0a563da443882dd0fd60b3465884751a452256453879100da019c6b687470e9e1c1c39588bb11292ee645380d301921e640fd83151942233a461c54b1c6105860b088a7023a1e44012801b112a04d46f5870d0e0e1d3c3938bb91186138a5dcc8a71ada0c5c467416181ae034c26d8791004a006c09a8bb9097e05846a14bb9804a006c09a81370f22047406b80d309b61dac40a8887196e2ee4888888d062e12b403580690332427c2504cb791322ee629591111149211617191288ee340f4934476b8b8632dc5dc852b0ee2211403580690ed6233c3c88847065e413c183476b81ae034c26d852b119e1e443b58890996f1dc45dc852b11492ee62df87710f22170c44648c380da01a469b8475196d1dc642287711a521e4442e84bf0b8621c245dcdb51186139a3b8cd29117621143b84bb7866620fa3b8c5ad0f2217343a886d3069e0d5414d81bd0e8e1ae43b8874f0e56169c033805d09ce108407686e90c8615f41668f2b227a438c0228077176e413c5dc48bb9a521e442e188bb102934a63c885ad22e922de0768354908b1e4445b88450b8634a44228791116e47fc83f85c50aa6228269cc6b9196534a68ff88a69a4b169c7dc4d0982de3982422c5c310891dc685a877099670b8c1904845908a1e4445b85ad1966229c89482e31a1222746038fe09a130b8c2d68fe1198341d40f087b499671e4425f88b7108a35b43a386ad0e0e213c6ff821b112a32be8838db4994335b43a3870718ff18ac44a47c5890622546f5812703c21f12603c125110d21162e18791102a035c069806d00d6019c26d882d097e21146038d091a721f1c1b582431a4921163c88815105a12fc06b80d309b622dc2e38c7f194201ac0348caf102a0c4c4224ca18f22205441684bf00d6035c06984db0906342a63fc8cd0b8a2082466c50f21b522de3c888b7104e205429585bb117712fc41648b78b8622da3b5c45f00da01ac0338d0b1a9e22ec3b4876b0e0e1cac23584e111870e2c22183d2917f1e4444680d701a6136c448802500361e5c09a8483024a32a245bc7910b7e233c44680d701a6136c036806b116e342c6a787bf117716b42fd850f0b8a231a45bc7910b7e223445288910906138c39387071bd6049c0f087c091331e4445b84bf0976226244ec799097e1e3a446c8cf097e229243dc6b9063d21967bd85c8908b01b40358cfb08ea340a3eec8cd00ed1e463c887dc903b3ec42e447f99e621d1a3ddc06d00d64a4a3c8c7910ff214ec3dd47f98b8a1e423ddd01b0f23230c06b80d50ad61eec45f88bb0a662074295806d00d2009400d91dd0a7e1e4444e888d026a0494650847518fd1eee45d8533118615442d88fd50e9a18f44228865059a160c2c3854d0a96110c3fc887b0726414428187bb043620748a1888c908b230c06b80d5117616c42b58fd50e8e1ab43248313257a2112461ccb3117e34a445d85330a5612dc8a888c31a5222ec2a9806d00d214fc660905d1aa934a6036806b0a7a) (ReplayFast.packedGroup 6 0x1d62117c22f25f22f6a117c22f1c37309c1e48c22845f0e84608931d0382302c0e28c250386306498d82470a1a11d470d8017045d4c7e15281c318314c760e28c2508564c6e9768c1ca567348c60f502f81d23e6e9288bda874348641d04f498a3608ea1d0c3a11b1630a21d0cc0b01b20e849598c1d182e06fc0e281c3181a3d246128c191f3621121d0c20d0426304c1d080cb037e070c6068c19182e0c748178c13181e3054146826913ad3e6e333866f1c4e1b9c98d81ff041a084c6078c1304b6099c1348f9b18294c6e11d92b30a0e3074777c42b25b90e8697380d924a22f6c6c58c291dde06fc0e2820d1f463d2461292b30a0e30744228475085619bc37383a0a63319bc37392dca62f07146124eef981e09341248c271dde305298ac3b518414c4e0e08c0a9b17305c6c58c22a5bb11d41d04d8b9b164b7461353119cf6304a96ec0d91b1a30542bb83c91841362e06580d90aea362c60a4eef8196036428c8eef05ba3eac96e40118022304c1d185071f554c3e13f82daa61b0eb460d530b81d61972984c52117d94c167dd9305260f411c60c530585360aa460a8c2901fe10d4746530382d2308a980c1b9061d4bfe07d8eaca5fb10741bc83e0a5f70dec1cf52f98796308a96ac5731841494661192d5184e0f2c9288c20a5ef037406c85f70bf2309497584daa5eb0ab460a82bb25b1004e0dc806120561b8470e8691002608ca815c00d001e40aa80bc2330cd6405a979d2f318154976089925ca5e70c0c60c52f18ae6309a977cee118514bb61da8c22a5d713a4611430f810e0a8437040b7816e030420f841d0842108c60e8c1f184a30a40488d2320ea0c3c60a52e982b6073a464c38111914b9e17c8c16a5cb15fc61352e382220522970c57718294b7e01d92c8a5bb0c9c14852db86d6305a96cc57718514b5e2bb8c2082a707040a952d5879e308a928d25125a715fc60a52c981d601da928cc1724a20ac407b8d8aa4a315cc61442f985f2302a90cc2f9182d411e17a8c16a02715d461343cd848a090c6138bdb0aee0f346104efd81da0a9c12190308ad3308428382990816196420f842308423074614830f1849102e000800f1df90c3e28381c5087a01b429085171822309c14c82451f76102c6d480df184203dc5ed8569061e307a2b4c089083a1962187c517184e03dc5ed852118220914283856918320c3c60d90471c123c422b4c0f70a2e10f43078eb7061e0f6a205c517184e15a40e2843d09b613b49284407816a06e46058d390296055c03d8bda861f14846088517184e01b47dd9075182a091420584072026150490c830e880f01b428b8c271f7641d460a840724a315fc6105219838a0af4307884f0691057660b815d18453ece2878377085a0e8a28ac5150b4926068d5888f232525ee514833313fd240e59d89af024e2ad2469c8d312062604092897a920704840918a4e91a7240c469812711f533b62598410994733b465183fd184133b620083f7183d336e1bb88a2875710fc959852100660eaa645c087259132160718fb297e7016409b4bf191ca23b409388d097db10fc1d549bd9f563ea41484015802a0e724c9c24119da341411f8c048483264c123824117d9264e66e824d17e9237646e89bd024a264a5f3d21924a12f8e27480fd02d20d9c0e281fa97c32f8c5f08be70486322a5f5c11703012f86642824517c12fa65f88bf319b62fa45f88bf319b62faa5f9cbf1049609341208bf297d309145f4427b8a9e09ea7b4d12b09c5102e20584931ed139be02c8e6ea2530ccc89452d1824e374a967c461024611b2966c4b11d814b2e25b8fc4a5930a8470c4c85848e093c6424f619bd616a47b052c78b42148a7bfc54d1efd47ae17191eaa58b0a7c6b24cdb848e093c1268cdaa587179c8c152c18b4214a285bc5c1216d132601884651e2e3b3c24f43e587ca132424f52bf852203cc05652bd9f561512951c43b1d994a664af8447128149d624d8d988283040c0a04e9b9d362252925ce9b00f1491631a86d6a3db03ec1494e0d81d638328e4c20f194146de4e78127171546d64df812513290ce63628338a35b47b49228960a337171418851758aba1512894c5e71b090736184830d039a497c0a44fe9869a15447f450db8aa2160285bc55d0a4542ae2ae90a6a1431794319507f8c3642ac6e7507b8aa2429a83ac4412545339e2ae915099c3110421c854297f317042ae852497e333845fc8bf099c33384121823f19cd3386670824919e9415625d9054a0cf0de41f09025a04a0e32388cdb508be1c4282ec5a90b562442823c2a5046140fe2cf924a9c3714341528e1aa06310b485b502f86d63a8a36cc03d06f20ff436c8ce381c601da432c86519da347c11e8d0490cb2194125824119e12196671824519b91a26432858880830104138868920c1406e11d82fb042904fe01b8098820f041c09f4fe1a46a04ba7d8c10702e93e960a581489f273e941324f7b8872126c80e4f6b890a3da621c901c9ea73e946df4f0b86f610941cf4ed9806e01d2767c1cb0301391e0438085186d0c3e60c8c0d18220c3c6094e31865648ea70fc917122612fc48e4e1181ee07040fd4d5d8a7214026a7c1c1233534e608892749a5303dc0fd4d23886e0e0c1d54d0b9e3a0e7c660c011002e37ea65dcf93059a40fa65bc4a90996)))) (q (q (q (ReplayFast.packedGroup 6 0x5dc608802f002240bc60a82ad0e46141c11d40119832004432c8c1d0202147c60581bb08ea05cc6068117018638741d18c290616170c2fc88a88023196460e81010a3e302c422866f0dce19a40bb8c11037611d403080c3048a38741878010848b05cc6068119205e3054156901b0a0e1c8a0bbc177182a196460e82451852143c2ad851f181606ec23a80c302021c8c8158e1c8ab7196460e851f181604041558c130cd621121adc0131832305c1ad8e50848b05dc60a851f181606ec32c8c1d08ea030c08082b1113a0e8c70e41778a3e302c0dd8659183a0184061902f048a2f6c0bb8c2907463a620bbd02f0a3e302c0dd8659183a11d4061850f079a05da122d02f0a3e302c0dd8659183a11d4061824302ee143c61482450747021c0448c130a82307a122c51f1816030c0dd86591cfe30720bbcf1d19820e8a0b9c02b0cea30540bb8025045e40bc34780df0cb230740b9841f1eed05ce042855b1822147c60581b30cea305481781730a0e030c6b28243048a308c98d8bda8ceb19d46148025005608bc158889d1d8e1a3e33a8c290a3e302c0d980850cb2307403080c3083610ec2208663183e3094373837b08ea0e720b9cc1502ee196460e8025005608bc9918c1502e6306481786751852147c60581b3010a196460e80c30202387423a825b9dc230920b9c177205e19d4614855b1822147c60581b3010a196460e8061018608bc12d865b0eb205cc375847518263094611875b0a82307c1bd83e3090a13ac26a425b8cb23074012802b045e4c8a0bbd02f0cea30a42ad8c110a3e302c0d98659183a030c080822f01ba0af415b8c1918260c7412d817302ee10ac2428c250aca137233ac675182a40bc73d46759c26037432c8c1d0ab6304428f8c0b0366040411782ab055e304c60c8205063a405c3aa8e7b184a308c3478f9b0cea308483e81769cf7196460e842d0a3e302c0d980c3010a018433186e70cc238142ad8c110a1e08ca709c659183a10b42ad8c110a1e147c60581b3010a018406187230ea719843318e050dce08ce1198017073d1c8e32c8c1d0a3e302c0808025005608bc0708f9b01be3084219842f184a1d4c60f455b805e156c391902f21223052391c7231c260acc15c8c1302e63062709c55b26551c8e32c8c1d004a00ac117842d083e30a461082bb254d156e823851f02da046c2ad8f9b205e308460a82ad1dee0b9c1b5830a8ab7141c60c9311184e146432c8c1d185210b428f8c0b0366021403080c302020094015822f0cc2198c70e86c50dce11d46128c231cf6156c60a8ea9079e30845ed8e87183e0f0c787455b8a3e302c2839311184e146461480610cb2307421681b30186021433081011c3a308c23a8c250e4633842ad822f0bee15dc26d84e9184105ce32c8c1d0a3e302c04281b30202030c70e8c2308ea309470c814b00c21984362865b0cea05cc709818b06963ae273dc2b325ea304c61092f71cf54c4660c816d0cb2307428f8025005608bc297932f05764c44991c41b083e3ddc06f53118a3e19640b6852f265e0aec44e8507181606cc0428c1d00c2030c0808031003e0094015822f0cc2198c06286c50dce369c4228c2508820e7c1bd8c1f262217dc99184dca65f046c29152ef8862308233dc57725dd196633d8431087e1964610532da61201da98cc2430eca4c26002822a8cf7009461183b50772308461380b70cf64b4a976c2470816359233dc51f18160184061803126120ab415782ab1822306460981b9010e19ec3708f9b25da3082335c66b20214c26012802b045e3b1e07d80de8cf71a44763901084b719ec36286a10cee1a44102825b04560b1c7095307983e141c691475b883610fc220843b183a309460f84870eb54a1e30585a4913b0094015822f01c23e6c06f84351841147e9438c1681874c246149307183a22740618101045e0b9c99685070aba157c28f811508ce302c26e8c2526322112996c89d052a4cae017823aa6130aa49958c18a60f2274983889d00620aa49848c28a657411c44e5329875e308a44ecc1105323054015889d054a30640128f90913b304414c8c15054a306414a889d054e158c614460d8c1a1692993c1bd05ee3062992c1bb036e302c6068111045e05740a4532388ce4992990c03317da196632c8c28a5e706ec0de92f28cb319649785017854e11d42879016a63f108c15486e0a62f30640dc8c0b036a3034088822f02b205223b2c2430ec94ace28392b29e1f024421c90b91852307420f8c1b1f36110c117925101f62f6c1e98e8d09d630442878f0f02964b6c0fd528785ce045494353138a2e348a34ec2b10d394be60ad8e3485470a8c12e49bd8a0e4be460882ad05ba0b6c19389bca5f3143c61490b9a172305a959c50f1f5630421d0ce05202108be1178c210742108498b4d8b983a19661dc8c22874308bc6108f9b25660e8460881b124a206fc0e18bdb181a306404282a50cb2090c60b8d8b182a42e46144f9b81d63e6a959d2f9183a4acc5ed83bb18454ace95983a1263e3042959c50718464be460e83a1182206c41dc83af184e306c123803d0cba022495952f9a5f24c4a988c54126213a663708e2b1d32308a98ecbdb1d330f3c1e28c271d32306a98dc3cf184d4be61178c21083e0e846089251037e07140e18bdb181a309460c80eb08ea) (ReplayFast.packedGroup 6 0xd6c02f822f01223a3460892db09b2304c16e8ea3182e0abc6148c19262e135a26cc22f201a3a4226bc30f0d221d521adc0dd25b60b72181c44319460de496482f9a112190a126c3611831087e0018c27137a362a0a1c43b0a8d01be11f820100764b2410f868b0c95000e9288bdb1f76000c283824d00de30441ad8fa909d2303c01d8143183a14246148077087611043218c1f184a18d444a8c1708ea0be20a1c2ad07364bba037c0031f7608bc285850d185230741588e88800749445ed800300d6304412387e1000614bc3dd4003a4a22f6c00182471822305c1568d8c800742e46148fbb24a22f6c117806f00063042037c4d7217230a47dd852f045e3a3420d84d9183a4b1c26e8c21085e10cc9828c1f184a49445ed837b11461b8c3618089055a4bcc318806f0606050c72844dda4a22f6c7dd80111f361374607820d0b8a232460d83a3007a1b9c32692c889b30ab47dd822f09b1135e7dd822f09ae30441ad82ad1f52303c27484dd183a1d0c1cd8c2089d349445ed921900dd085610a823a89bb49445ed803b08363c4c03b8c1f0c8610e431a8c2525ba4b9a26bd0b918523eec9288bdb045e000e15384d71d22037c60980031c2e1bbc32184dd183a10b411644dda4a22f6c03b803d2652306a26bc2a71f7649445ed822f01ba106c26b822d183a13663a192d489af49445ed80c300dd09369288bdb048e09346088fa9181d10a660a8c0f079b0aac98742a385b6099c15143a3883e3a52113cc1d18220a640328f9b083615dc614843b0882307c6128089264a342c33086e90a1a38143218c27044e308a1d0cc290876307c2208c25011201947cd841b041a084c6078c13052e4bcc33086a104050e6e1cd843f18524bc41cfd3211e910e6e07d822f00590d6e11780fb1d1908ce14c86470d224c620c1c443048640bc2b44177984e145c61441738292302a0aec2bb0a3200b20a1cc19069639da037c39b0286302c7dd902f182a3e6c610822f00de000c3a18c1d01c2057473e81fb184a11d43c7845882bb40bc96d8c14828740bc60a8f9b184208bc0a58c2325b638d207fcc1b077a308a001cbdb0006030e0ae8011045e0522001d02f182a3e6c610822f1816305c1b58003029638d46114003a05e30541568c11048e0ac4614850b0556304c70b86ef0c861a4c6d380b5027a000c03c407186f610a431a839f0a1e304428380650daa1a6c0448011045e01c460990bb090a030c60a82ad047607fc12f831d1bea3032061c69b002208bc81782030dd2303c0dc81bd036a3e8c6058c25181a03740a4818303c61352038c37b085218d4959839e802703fc34e40118cb230740b98c0d022e0464008842d0856109420f8c29184a307c61085a50c164bac26c40118cb230742ad8c11005600940a18c290022309483a8c15046649445ed88cd0a0e147c60580c300c201c4009817707463b4c0dc8ee1183108ce0a18c290ab630440088c25004a00ac928907517b6090c60a4143802600446128143182a01c428f8c0b0ab630440bb80c30cb23074287835a8287196460e855b182200446128013004a00ac9288da917b63bf4610401380e2156c6088659183a147c60580c30466050c26e8c290a1e004c60c82af056a305460983cd0aee385c61086970dce3e647d98c1f09ae306a0a1c0710ab6304432c8c1d0a3e302c08080b5205e305415882ab028630a4609866d0a1e0e8226ec0710a3e302c0618101057a0adc60c8c1303723a72119c071002230940b98c0d0a3e302c06181010936307c044823309ba30a415e8c190372387226ec173181a0044612849b183e1214038855b1822196460e850f1f3908ce0388011184a147c6058101016a050c33386eb0cd501c62ad8c110022309432c8c1d045e308c0388f9b205e05dc6108c1501ba13a415882ab09aa30a4609850f2022416433540718cb2307428f8c0b1846156c6088011184a05cc6068025005601c40dc8c1924a213ac1828bdb185208cc6d48c211dfa30547c6836124520e6e9818c16846713ac06680dd1d6e36641a1817d219101c632c8c1d0a3e302c611855b18220184061810109ba30a41d186e10cb6386471586470d2208cc286839b184e01c4113d32d0cbd01c62ad8c110cb2307428f8c0b00c20404113862d00e24c72119c51f1816030c03086e10d2238ac2ad8c110cb208cc60e465f879e2f6a26ec4dd0ab6304432c8c1d0a3e302c03080c30a1e1d4c32c8c1d0ab630442878551002230940b98c0d004a00ac11780890dee307c21c849b01be446432f44dd8ab630440088c2502e6303432c8c1d045e037434780870112304c60f82b7093630a426e850f22321bda347c68f182a03342ad8c110a3e302c03080c30202007c3708e190d22052c3918c29056e304c35482430dba2f6a391c659183a030c28783cd04611a3e2ad8c110cb2307428f8c0b00c2030c15882ab1852304c28780870ceb380c808466b82e6303432c8c1d090a126c85d8c1e8ab7156c1598c13010e030c1568c15205e147c6058061057230640dc86630de203740088c2502e6303432c8c1d184613ac1228d99183e121485d455b82e6303408c8031003e0094015802f24ca08ea182c4410c1e3ada122c43924e905de012802b045e03847cd80df08663082008c177182200440b98c0d0232045c18285a48023)) (q (ReplayFast.packedGroup 6 0x14964400f800249445ed80c31816305c1ae800d0006038402f80110dde003c37481b303761aa46068c2518263e546d9819f0c12496a007c00f045500b6000802d06ba305a016c071182a003400080c31816000c066925117b608bc016807b037630947bb80ff183a3bf4614860f069103fe00180c318163ddc0dd8c25000215fc2bb81770cf501ee006800301c249445ed805f0dd2190c03d402d8186302c00180e124a22f6c05d8694801b000c9288bdb0486060a000cc19005a304407f815d183600440438c130426022460f8003019232846078085181a003400080c3181601c460a8c23045a190c33283af183a2114612823189d60912116d25117b6092410fc00301c201da0aec00302ba060e07d8c1482bb03fc0438c1300063ddc0ae863525ca084c00180cd1f563d240c1415da4a22f6c3218f11184e05747d540ff8186302c0dc800301c203349288bdb00be1ba437086431c5605cc03880ff182a306c0b88f110492309c60790231f46060e60e8507074505ce7bb800281ff030c60581b924a22f6c00180e10192031c0088071182a305c17982fb0182303c01d82490cb9030610688c880e303ec001402d8186302c60c81b9000603849288bdb01f63054121821f0002003c7618764800701c460e8173000610f49928c24800705cc07f8c2100e230740368003005a302c0dc81b3037630646068c25011a367c96c402d81fe30840608071183a000c0168c11053249445ed8243002208bc0a4814b0306190c377822b046200142838d2306fa307c1818c1a830749445ed8003005a3044121902f00f505ce0608071183a000c0168c11053249445ed8243205e05cc60d803d0cba102c044930682e7060c609808f018201c460e806d000600b4608829924a22f6c121902f00be08bc0b986e10112307c21b80df056e30a41168507081508b60388c1d005a30441d886f70a16309a0c1c0c1000600b4608829924a22f6c817805f010e1b840b9d25117b6000c0168233182105c601e92c881ff03040388c1d00da000c0168c11053249445ed902f00be08bc21880ff1c363eec06f82b71826021c0b886e10c8e3c44986417181fe01c460e806d086208bc7dd80df057a306415b8c1324a22f6c001802d1822090c0da8c0d0d52382420340ff985201c460e8003076e404a060cc2300e2307498a925117b603040388c1d000600b4608841d183e060c691407180e2030407f407180e230849288bdb000640bc0168c110532090c0b8822c8277052c008822f027605ca113c15b029105c62868e1a81ff01c46108003005a304414c925117b6090c8178c1701fe141c70d822d0ec610ac60f8c2500e230842768d9b048a308c2498be302d206bc75d40ff800600b4608829924a22f6c121902f01fe30a4287842d0dee359207fc0711842000c0168c11053249445ed82431c3614343b18c1f0a82304c70b86ef0c863c4407f40718732000c0168c11053249445ed8243205e08bc77e8227083e30a4116850700e2304c04782b701be01a460581710ede087e02f86e10cba1a4498441718372093460c4071805a30449288bdb0006090c14c841f205e08b42838efd18520e64113820500e2306415e821f049a302c77a808d0122303460f837b04661a7c376825f02e20f8a126c1bb04b5087e0168c11040a021c20f925117b6000c14c8243205e017c7034071805a30441028087083e49445ed80030532090c817805f1c0e49445ed8003005a304414c8243205e004411781b9181608ac37786431f4a01ea016c003005a0aec61492d7005a000c9288bdb05460acc60980870572306415d8c29052a40bc9288bdb0aea309c1db83bf183a306c216803d00ee197432181bd036a01c46128c0d183e13b4122402d80d608bc0168c211c42307c126821f18390a8e1278e1a849b00b4610806b045e10c4126421f805a3084035822f043e3094219824d9f76037a10fc02d184201ac70d800324a22f6c1178fbb01be10d46148509053a4c943b1402d80060afc01692d3184d00b6001802d02bb146496c402d82ba307400182bf045e4b8411d83a10059057628d839e800730540018c2702ba0934610821f18220ab428d839a843f09346108c1502ba01b411782a3043e108c20e8c29183e0ac404880de843f0d6c1578c13053e021c9288bdb049a30847cd8c15043e017c33a435b982e3054773931685470abc6098205053e49445ed8c17049a30847cd8c1502ba017c06e841b087a10fc6128c2905464c9c0dd8c0a8547021c33086a105450abe9288bdb055e08fc21442af849a30847cd8c1502ba01b410f822f182e0abc748835b083610f421b843f181e309460f8c290402022481382a71c0a13646fd42af982e09346108f9b182a0574036821f0006309c9288bdb00be08bc6098087053e385c3488e05055e135c06f841b087a198461284d9a64e405460544d78122135c3f242af9826021c7cd925117b6017c15882af1852306498b931e89af145c2a4435b879a3052126cc150006309c1db815d8006386c1ad8c1d043e08bc61084d7183e0574609808f1d223a3460884d900d2302c9288bdb09ba1d84152824c89bb06e4126415d983a087c9288bdb1842135c60f8e870dca38140ae90111821057612c84d706b6000c613822f02ba152226bcc1d1842107c9288bdb1f36) (ReplayFast.packedGroup 6 0x34ae24d8df49883020c0448c409a4f16941c3c49708720e1a68ac16f1c85336620e83f90896393c04e407d99b201f427f442d80ca10b47164d1388c62cd266cc20d0a76322e92b92bc87831694068c46708ca00d203eceab041a0f1c068807d0782495c84883c51a560f14645413d850a151a03ec3c700ce3eec03e813d0b8a01341d99097071e494c0b2830b0abe0032645c57f0ae634c209ecfbb041a019c0a28ff481db278c1658a1281a301341e280d11c7a32f2068c3c5078235641e283b3041a01340338cd921223eac11d926b24ae034406686dd02963fd4080813d1aaa349c6898d4b084603b40dc8c8a827b345409e81b91a99345620f866900c234bc68a8d4d01da4c0266cc3c500ce141c11c8e1d19b219bc3738d571dde357c07b815c99b30f14026820d00ce388470d8cd89c4303bc0a58eaa9c3b0f141d98d509c370e3c0468ff5023249926abc41f25f6355a70cc10f1159385e2a584470b0a15448a88e13896e42c2708c53f0ff538260e284fa9c0f30842ad462d8c3a427431684fa97e7426c5f985029c0b178c2f38b269c07179c3474dfb84c615126f3c08f216537760428e3a9b9b07245f54dc581c640c26dccae909862b526d9cfdd0b91356e1888313039d34ae6ad85751a5536ae16c8d189b53021c14b86e09b1b3b9401e924a98a3021c0418c50882b105484784109b170cac4ca8d8b136e0e4c4d289c50be617c4281821b1dae3db40088dff02860f744e586ab23ce273a6c5c32b132a26942f385ab064e26bc2a585ed0da640a44bb4d75843637fa6b2c43b203934d62a587569a17170c265909c99c705b4416421984c6086266dc5e50bce2a7a660cdcd1ea1162622385889947164c81c45358b6214d42e44c958a7614023dac7270d960d3c3da84e2982b039c60a482d905a0d3a63fc43b07e530a615e8348984f0b344bb4c25869e392c7224c1998320bba09bc01b004a019c09b4c2382de06460938190984315842a14c1fa51e471260dc16f183530762a592d09837377471f4c19954e269c0938b10826f04dc0b5417382e625140938914982f39cc4dec9bd121530561fc841d0d19304e8198fce982330448da812302422b3a608c94b11be049c48d4c0f8666178c3ab87671c6e164c93d4c0d948e0b345aa4c0b8aa6097a5f1c5a90b562aaa5edc5a90b5627b2515c2e7238906466e28190937b26f44ce812511ad26f609381211245266628183b10a010a8615282a119dd25268a4899885db3f2417648dd8a9a4702316c0fd0c5918de2578636899316dc8af43e987d21322466c32921e522761218f9690d71094826484587ee4bf2126c3170499207620f8ee48fcb10f475b47bb83824be2113c1c1044d0f9625483e48edf038c76c4765806e338a0abc1571c211d8e2178c7e8ec317dc90647238b8e1c8a203c61d080d042e0cc810a838f020c7234189838e06223add26d1a691d66173925e8eab16ac79547538a9a3ef23a1c5a9227d1c8e2d790988ddf0b9445646e58b4e16ac57046df81e2421a354c0571bcd041e0d98106827f09ac09f469d83923dba34bc59f213d1a56257845307261042349cdb909c50e6e230875d22d21c741cd84888d231384244844307ba33b2347c5b124551a2e25f90408cf7068c83243738c3e0dca1bec3db06fa0f6233ac53d1fe119b60e28daa84bf152c12f466b8b6e0ccc72b903d1bad197e2578ec08cb33df42e441838b52060a325c38b1fd518de23e91048c6315c41a6462f8a9a18ca316c4350019183e2a691ae8c13049c2384191824e06422b4c4ab07d20e4420b45678aba150a2adc5470a86152615b856a8a3f021c317451b81f607ea28cc2e305d913a62d48f3c86e70dcc30a44dd8b56417a26ccfdd1e5d135e2d5910c854701941514429866617fa20dc45f0b662072205c121024a26a2008c02d0a063ffc02982850021101e2e084cf0ace18421fdc3930a090dce30f837320ea184a0c3c181030e072c24f43a181ce00dc36f8e86873f23741cf8123024e24621cfc94902422b321cdc3f707f637621adc0db1f3d042e08581868607014405642fb897621aa15cc547052210ec80f42af8066099415b90928547336c21686368533179c8be425f888e160212dc54b21ad094e2d58d84849b1204119c5bf0bbd08be29b8fd51cb6094a116c12105a908062d98b9502ef45e40bb85b30b2616b430e8613065e0d045898b3f04020b341a686cb0d720c7c115c2590a8905de0bb9178843f16cc2d88b96840316cc515418382463cf20bbc5b30b6215745cb417382e226e40908ac882e3048c092898e82bb024421c8f8a8287114c0fe413b996a32540a68c0081ff167c2d1830a818301ac06040f5824e030e8198470816f153c04b8d7481573afc174407b8aa21512038c6b5007715342f6402d87da151a008c0ab01ea36f2007c421037a1ba2006c2bd1f1d001602a92708007050c2b54001800603ec60a80010536306414c90471821000600081730006032405b4001800a30448238000800b00340028c0f04023b0c0028c0f24a22f6c01d800d043d00160068003019249445ed8011005a3ddc007864302e2306c00286970d221b9c03880870112304c8e48c1e80e349445ed80031eee05c460d8c2301c2017c370813b075e307476892c8800b00340018f77001e190c115925117b6))) (q (q (ReplayFast.packedGroup 6 0xc4c0358069003600943d8401b81aa032416d801b004b07a4036401b804e006c11280250f4204bc3d2821d05ad01ae25887c10f4a1ea43d885371fc501a6802806c80cf01b43128067064e17d40338137005212c4034877680cf0354064806b00ce006c01382db044a2fea014c0d700520b7400d818b00da0c9c0649005095e02b41b5829285bb035c0368313031600a410d90050f6212bc16e88491076452440042dd8bce0b74413880d0a6e152c72442dd8bce36942a588810a6e415a06bc06d026e035c10d864905ba1e5c3c187990a6e43ec3bf42dd826e00a40c58069803601b40348067004a04bc83692a081af1fcc035806d00d20d84183402981aa0324035806705b63b245fd806d0c4a00a41b385f48053035406b8029004e12a425783f31fbd0b5e035806719022f7c1218c82847f11ec6f440d39ef2323a036c06d047e1a5c29f831a80db009c00d80d300da01ac03380c901aa0b5c1128be881a708fc34b831b047e034c06481fb1c6207ca036c23f02c20b74036847b0fcd01b616e806d0a7e1f9a036c2dd0fce01b403383d707260f6406480d708b614ae2df8bd885bb1a5c2e3831b047f0b7411f85c301aa14ac06b876b08fa15ac31b87e10fd61f6486c8553197d18de16e823f0b5a4ae431b42dd8d2e08fc3b5847d0b8614ac18b87e7118e233c295863701aa032416682dd0eb508fe31b87cd047e1ab43659028847f08fc3e88697062e209c17188488fa318dc34b8317047e209c3e6913105d2086c81486cb0a0621241c985e7255a220211fc7cd047e14bc29586370fa24adc2e485b311411f4e195828a8fa318dc95d87cd847e14bc2958697062e1f9c3e387e10b6217243a386ad0fa2086c6ff87cc8fa31f342f385030d1e0e4c3e9423f847e456434b83170fce14ac3f085b10fa120462a587548fa31f1c2e68fdd0f9908fe280821b047e1a5c18b84ff0716209c45287d10e1e1ad46ff88488fa336d44484791871636d211fc06b00d208fc197831105c21e44280821b05d21ad43a885350a560354064806b00ce22842d985cd0e8e1ab417482dd04362fa23c8c52b104220042f384ff07261a3c406423f8c6e14ac11f88210a6a1d44369834d059a18da11fc637059a18dc1a686cb0d5a18dc06a80c900d6019c29b82dd17fe33d43c8823f05d11e46035806905c2164c912478f865602a41494353a0e60d4a05ac0b500e91e2e30e91d68c7f18fc6da475b81ae03542fb85530ad634c234bc8570d2e1e2c34b86370eb604dc408876b0f1d1d6e42986978fa21a5c3ad8826826f11f409b475b80d201ac183832f0d2e18dc7a688148d2f215c3e8863710ba1d6c3b586970f1f01ac0348067060e0c3419782e1069e1abc80786cd043609043a48d6d0fb11a5e31b87d110ae21743ad879100d21e3c25b80d3019207e403588a5097222bc25683070d2e0cbc2508ce310911e3e035806909c621a4397475b823a1d6c23e87970f1e35b43a886d310da0d3a3adce210f2e1d6c3c7486d80d601a4837475b8b6635b43a886d300d601a40338e69069e0afc197875a826f01a409b485d8fa2444445287c51091215e3e8863700da01a403380250036052c42b813525424114275885d104e22940928c7b192611d464c485da2ca01a4035885c90af18dc035806910a6215c44348698da641bc1a7485d902a215e1838d6d065e3d2a429c7d1112104de0f181368fa348c43e88d8e906712b46c047d1890211ec0b046378c6e1f4443688078a7e36da3e8c80710a621a431b80d5019201ac03387d105ba14d45fd874704361ab46ff883290a714ec31b80d5019201ac03387d105ba2f9a3f9c06b00ce2fea31bc7d10c6e1fcc429886d10ba47fc3c8485390a6035406482dd0c6e01ac0338cbd08fa3022429c7f310da14dc42e85b30b921d1c38388531c6a21c442b4cbd8fe60c6a438c06d00ce36d41c584ed07a5214e3f9886d0a6e18dc06b80d309aa1e44436885d0b6617243a7872b2162214c3a3870710ae36d46dd838b088636f2430c47b23b518de31b886d0fe732f443891db08f6413a31bccbd10e218dc434806d00d61e162ae91188c6f12dc65e88710c6e15443c28d0d0f211e1631b85510b6214c442e84b910c2414c2e487470b4e214c2a58fb9106518de42e85b10a6217243a6863d0e8e1c1c25b87f30f2218dc3c288570c56201a3f9c25f0972214c43083ed0a8e215c6da838b1ffe36f422185810a9a1fcc1428502997f01b40348cbe8c6f01b442e85b10a6217243a6863d0e8e1c1c65e887100ce187423e863710a6152c2c084431aa20f4a686c61d1dfd32f6716885d197a343471a4cbd9a1a21b42d785cd0e8e1c1c2fb80d701aa01b40348d611c7632f428385530ad632fe6a98475197d38ee03680670a5e0f5c6a8c38b1b6a215a65ec06d00d238ec65e84751aa138ee29d886897ef09245fb4d619a1a21b42d785cd0e8a35bc036806b0ba638ec2fd4d0d8bee035c06a806d00d6480c23d88690ad6154c6a98d0d0a1a14fc6b04e3b8aa240ec4344e3588fa0c6a716c5f700313886033806902d538762a18547056e3e4a70dc55d20fd1d0e3a182eb0b2e166c87f4df5841a14026dcc3f90e79357e0b78f329ab3023486f4d57a34636e456e4d55895211a26a6c609024e0bb26a5c5e70a963692697c40100860ddc1d192450719) (ReplayFast.packedGroup 6 0x76e0018544801b14dc00687231fa6086c24a87a50a5e13fc1c585cd0e8e1ab438380ff85d2166c235400d9fa63fac02d8fbb071e1f8429780ff001a171c0ed831b0c4a091c1c5821b101a401422e84b11b6e3cbc3a3870708d627b426c89fe848f3fac1c7805b0b8a34b41128df500ce14a41d683af0a3a35542349259092e13ea0edc5c51fa63fac02d8fbb071e1f8400681db07821f64112852f1ab23fac7dd838f0fc20e2c2e280ff0a5e203491a8759022a08e418581c308b20aec95083d911f223b44788247073216bc26187108577070c27b84f10bea4014195925b03e5076e7dd8feb071e016c3f085c50a5e37d40e6400d9f763fac1c78fd300b61f8429785c51ab203fc23e856103b6003484b852907b20aec403400d83da17147dd852f0752037c11c852503da056400683108ac303fc23e8fbb1fd60e3c02d87e10a5e15846a9883a8ac33eec7f5838f00b61f842e2852f044a37d40338dc518f60c22087c10f248103fe29b80ff0ac11e9629889f485fb0bf40a380288c7f14c447a456d8a6228422b0c7230a62291451e8a2f0bc615b224ac53114490eae11d82ad05150d5e06680dd08b5091e29b88ee81ff17142978de7048e36ec7dd8de7072a0e3c3f080ff0b8e14bc1d585c5039a203418d8357107604541ae831086af17142e384831f760e541c787e1039a0c6c297850107b20ea4406911524b234b41f9849506ae466c0e08148875736ec2e380ff090614bc1ec83ab222a17146f383951f760e3c3f0823707820d7e6c3854281ff379c2e2852f01fe091e6ac850081ff3eec6f38395071e1f842e2852f06be14a429285511fa6086c2b08247251e0f0407f8cbd0626487a123c52f0b8a0d7c29285611bce0e547dd838f0fc23f4c10d85290a3a15441d4838b222a496473583f3092e127412383130f4a0cbc6b887f3136218fa3d2cde7072a3eec1c787e106be3f4c735852f0b8a14a41d4911524b20fcc292851d092e127412381592335091e29785c506be14942b08de71b760e547dd838f0fc214a428e83af0752141c186903f1dea03846018d3d199a350c6808d11010a06dc210824725890d7e7dd8de7072a0e3c3f08dbb222a1714297823707820d7c1ec8d870756150a1afcde7046e14bc1d790970aa2140410d816901ff17146f38395071e3eec01a880d222a1f841e0814501fe0cbc1af8d710f4a3e0c29b89f88f4b2d145a687a516a10d7e42781e109690d5e1ab835e9bcf14bc27f4dc58b8a37d4033843f0a5126c66b88f83136136ee2978dbb222a36f607e845a9b7710c421a90969b6f27e4514897901ea281a6cfcaa106662ac26bdcfbb0a5e1f6427f4d6b8476495c7fe4d618bce2c426acc3b300fa14a26a9c1450b8a0c3403e8e1902d518fe568863f15b526c659e89b122862ada614c1c9185135468ef850089a3170c1a384d10c29353e25485f49a6303fc10a4d0d819646f267ac5c506120c2c11c81471d4932fe7988768997b1714188851d028a11a2654c60913dd32861a280de9933136c0e584a49927267c26189a0990707c406f4c819f8a11048534c7b83da003260fc463183522960ed88a4854f12a41534c098b8a0ac4292488f9bfe223c72b462d8c3a18b2603c54b21412ffe11b9292915f0d04457456d897e169c2b64be99ad60d325efc20f01a12f2e14d800e94572f2c89e456d980e1cb42bc856d232d0cfe19f80de919f117c09391849193086c8b1477f89661dfa463c46123ea38fa3b5c4b30ed5157e2af856101bd22fe2af9021086e150a45ed00b091d22be2e1831306e522960f680de8c5b18b430848a18b82157430c4891831a1d2a443d28d035d220630a919f0c2521c62a8901890db1cb43da48698b7618b48a8485da24a1e3a42bc32b0152493a3adc32b0eb5214e757828a909334e46a7418388be060a3cec4b10f39006600c8de6907f00646ac43c180320f02068c01901a118b600c862c8d530064354483b8032307a413c01914551a7600c869c86e700641b9415d80320572002c0190009208600c88c8902b006465040138032004a006c0190019203600c926485a70064169480780324a9a400c01920e91fce00c91228fd7006493847e7803248023f0c01924a5115600c84548fb300647fa47d5803240023e8c0191d211f3600c8f8c8f8f00647c847c180323c6a0ebc01903ad1ec600c8d9e81bf006406f44598032116201ac01900691ea61668e168f4b12e48ff47a18a9647c23cec0190c3a482a3ccc12120851e5e223854b1bb11e0e78384a28eff00640549051243a22fc0d7477b869a096415f8ff68eef3eb42c8917c85db118409282ed22d51dae19580a9243a06bc1ee918682730ca425981388eb702a414846cfa16e361c2b3469782de025c0ca46498a9645a231bc56322a10f5e71b8d34816302c47f980530a050b76254912685af00640688ca900690a9e00c84cb1fb218b40b0c4cb117904de25585f4825f41ac36788dc81af096403d40d589963f12064c55d201101b60508fe480d717946bd406981f6434a033c237241100a692e8148803301b400c8315100e0062013c2a71b89006600c80290fce01b40f08026805300643f387c70ef645943ea40278faa1f1c3ce9110804b42c412f84b70aa2447a00dcda7000d006600d806d004a20fc00c402582c2006e03680670052)) (q (ReplayFast.packedGroup 6 0x1f8428083c7192a0f0c4b787d906de0d9c2fa8e470b863f1424885a49c8f140c1c5800d1ccd25be7dd8503071e0e543f08c950a020e2c006802f19160f0472385c312dd399e4b782fd848635e474841f18a060e2c0068ee7074a173a0c2c1f1214d046e7dd8eaf19060c9c2818e8d0572099c280811b078e0f0c64a83bf19d634f460182bb00de340208dc247062604cc75783270a063a3415c8fbb192a0e541c787d905762fdc3f082fd019e036c78a81850526046c7334eaf9f763abc641d0a7190213442b28c829d5f3afc2f98eaf048e140c1c58501001a25bc1e183c71df63b9a75fceaf048e3eec7468ca906e70d042e183729d5f0d9c18982470a063eec7468395071e32a43f083ab0682170c26880291af20c42654c5010a0632541c5800d17ee03740ed8d791dfe32a24b7c5cf1dc61d1c383896e8f0b3abc3c24a358b921d1c3838ebf0e66288c8418a349ddf1d1c383928b0e663bba783c9eb0e6627ca1d2ce350e921d1c38385a7074929ce2a58a729c9738d47254b1b8e8e1c1c58d873315fe420c57d4b1b9636420c5854eff97ee0f0c1e38e8b04851cce3a6863d0e8e1bd43994efd824e400c88785c896b32d6457d912f13653bde7dc8a9a9deb101c2ae85c10ace058480e4eef9572420c55e45898a9616226f6cded0a6929362a5854d14993b9e6758c030492346a771d0d71c923b662f38a069da711042a14ed183b207ac73f41f183ba07c473f478387da414c255855b0882036c3c14ec987da414c0168263006a034478b8f35022e4a1a763cceb1a0234f40378c029d872bec6da8afc9953169c2e787470e921c1c1d28ca91d8615344ee4ec3a10618244f84ca992e2420c4b6496f9d8636d4654896e9d8727742a78a169d7f285c8418a1a9d4b163c85645258a4a1cb2539ca710a9a36d453947338e66097c429c3dd1d4908d67d5823510a53ae61318d209d5f145c1af4ea98abe36ea752c5510a853a8e2f392169d3b17d474cc1e30c4d3a567d58c8b1d2308d40ed4caf995e1512746c6251a9d3a2625484a09d0f15142a1826501ba4072739c54d0a96296a5ead1bf04c9051e2e181468573098c15c40ed9ce603b2499c5e712662f52741c5b30b6228ba73fcfbb1cf5051e1a38147062139f622388ea9ce70b347394273a3f609ca13bc2c904ed38f62a68e3c9cf715942b180de9cef14cc5d8428780a60a1a1d4c5c12012184c29181d1075129c62a6854b14e10d0e30f8343256139ce1648a6e9cd3096472dc3dd0a8d124e2e0855d0ace124c6d74e4f942e152c725c5c90b961d1c2f385950e0e11ac4ff4e478a060f0c1e382429c870fb47b64e3d85921962249c493223d38ee2a6854b14ed24062a6854b120138d62a6854b13b538b62a691d09b3b17942f389268fcf1f9c6ce43818702140a710cdeb173138661cb8502995b32b406e8bf6892b11f424a4389871200d270bc5470a8615947c24df58b860c2c0e786149bcf0eac1bf85469b8b29f45af8097137d367e6cf8afe9b83158c2a14381870241e21c4c0d1071136ee2a2808f24ce00d26a3c00d1c9134ee220855a9a232c2c8ec8afa8823344420843a58c6615ec1d24d37812e42a25fec0d109410abe1578bfc99e70334067856a82bf178c0af43a58bc617945c3438987e20e221c1c383074a156a672d2bf05150ade2a382b70a85177631085dc99bf17942f38b1e995b09940ed4c61a34a12825fec3eb0a8d2fde80e855a804f34046308d37004e351a285d30b0cba038c62f45098a12142c2868d3a8a1333ec2848d0697df03ec94e42b7856e0992121cbf717fa2fbc1218ce497ef33cc5fb8cde81a732b412180d2995b32240a68cac84db3374624826d19dd36de74181f49b4b00e401b8000861b49ac18642a78b860a9a381c7030b91367e57e84b91601356e2e181609aab023c0458fbe9aa743d46a1c57d09cd344e142841287a711f488a83930d2a114c0a18d230c720f4a688cd2307a50b7e90282de999b1f64281469189721a4265ec2cd1cad31061648a6a98131e3c034875a92672bec2238b0a881743e4205893297d3367c57442ad855a302209fc0e3027d197e2d0865e96a307240c243e989560fa2268c61d09a129160428c408353058c0d4813285730ae42a247dd80be1f7251ec0e721190e861fc83a0944b179c6d244058a9e1012508cdb514bd197e2d1865f196d26c63a886d30e9a18f41658fe911b925d61658e5685bf344c5994287850e0b7a452c5310a6e25d243dcdb512dd0ea61d484d48f4b3cbc5a24777824e3f2a32fc4cb1b9a427231fc87b0ed118b62d785fc8af714943bb456d82660002292c59508d514762d985b115ad0eb65f68ee30c210eae2a285470ac60fca15dcfab075505661c9865f0512050a006c00d02b20d041978fd30436147415d430984361d5215dc45905762fa42bd875482b3147422c800d0b863eec2978159251e209c6bd83ad028a35ac18841599fa6149400685c30b8e3eec6968df7044a1f841068309062215b40ac831a8adb170c1848d5b1f89158608a830a8a4b14bc939451d9f7600347e98de700b60e3c3f091150b8614bc28e928f07821b3a28ecfbb001a3f4c6f3805b071e1f8429785c31a5a03045fc44d9864e22ba24ac8a5099e18b222cc5370f490eb629b849522ca18fa15dc5370ad9091e25886251b81) (ReplayFast.packedGroup 6 0xf1a6acd26b24ae373a144c5f30512105a6a9c0e9209535362f19207217e15bc8b74d3b895644d2698cf5d1bb63f3a688d0e51d9115862b085a499eb186c6c1463f8c7e17f2676c5e509721e5a26ac54d14ad125e24b84d48af729f454289830af6299a66cc54d0a66154c66c4ceb8a7e0932672c54d19b33ebc8e94cbf897e1e5627087950ba508361068c8a996716fc0178c8b0eb132be25b922d1aad08ee2a688d2842b08ec8df8214995b0e441cb87e099530a1420b4ca187e226cc16b4c9d971e049c4e84c8d94fa049c4c14373864e0dca185ce751bfa3e8c18580d9029132062f18ed8982f16fc698830691a323b44688d4d11c907c60f88b5c97ef178c1e842e5805e0b946fa4bf39c4a21225eac16f15c12e460b78cb296d7320426a8fc496bb48f48d4444f9a72318220ac0cf07ce113c20a4b598b7e168c0e6415f8b6e130c0af43eb87d6487258dc5e3251129ce65f84c8949316e42a984bf02bd28d670f89172162243a4e3c26305ad0f96257929b07ca037a4dac2630eb526ce69d854285af12b491682d692df0f9c21a8cec87070e9c1c14933993a323246dc3c307924142466c74f0e5647621d4c55d075121ee82a88531ff1215e12c8546904f1d443cec6d324d11e2e30e84ce892b18742e18495019a133e26885c31cf6184480c84cf19411dfe2d386cb0d9a3a94396468b890a361a304c5e30c6516b65248987012e2a622bdc2e3119d1496195877e828f0b9c0a3449185ce33d2238d19d0fe50f1e2598856877f0f1c6ac42d7828a0b5a1c0c0dd1c0d0d662db868a85fb062c60b42bb85ca209a159cfb9153108d62ae878a8433164c39c86ad2325051604680910945046e1978de11db901be64a850302360aec17e832b0b8e003415985cf06b20e541c7838b0b861d1c35c85011f7601bc3f085a5046a086406887d91bce3bbc58d814504b2388c76e42bb8a0600342e787470e0e14041e183bf05660e2c53985a71c920dac499406f84ce0f0c1e383bf063633ac6018d3d00de340411ac23505750d960738cd885670bf408d85c708e20d942e185031f7614041e183bf071e0e5418d82a70f3a1f840e682b31bcd0d962e382fd08e2140c280811b06ca099c75c83c3077e0f1c18d8d6b1d8d0d9608d850308e200342e7874707161ae41c08a71149a39cc8b282e30a9a24241b288fe88e3078c17e435982360bf4281800d0716173c3a387070e8a35bc1ac83818b4e0e9486b8d610e590d665398d2104b20d642a58b611b6a2daa1acc54b06b23b0c6da83811b8e2ae21d2c5a706d61d1c2e4858f1e6d0dae383852485fb0dac17e800d074a173c3a7872b0e8e169c7248ef70bca179c8718b09133a34441d58c16874b046c17e800d0b9e1d3c39587470d72140c1b58381074a16cc2a589b315722bec952893d08e20eac6a98b5a88e3379c12c8b58875711f415343a58a962d5a1b5c00d0a060e2c2e787470e0e36d42bd854b06d50d661ac854b16ce372457e43598a962caa17ec723001a17243a387070d720e9408d800d0a060e2c2358db50b360bf41ac8365138e452456d43a582361c8c00685c90e8a35bc1d28b111722380c5b043a5a1860e042a58b5c8703152c594436b957645244da4365a48e0ccc12c8cae86b3267c77e8a9c85fb2ab477e89aa82e311c4841817102e705cc46d42b99dc20e1c2a14237846e0c42121d23517e507c60e0830682f3488c0e783068237140c7dd8c95072a0e3c3f081f1064e0bf4466817904860ae43ec8c8b0236429c0a38e7a823705e40f883270a06140464a82fd04860ae464583c70786046c1c5800d0e460d6451a4243864e0dc4648417983e20bf41938503072a3eec1c787e10a020f1c64a83c302360e2c006828b04c63eac3ec824302f23a0c51a41799f7612b406883c102fa36bc2d68c610b9205e43a3811d0e0e11c472742fd83e20c9c28183950a020f1c64a83c302360e2c0068ce51f560dac25a8daf0e460bf4121836524a90dae28183951f760e3c3f081f1064e33941318c951f56046c28083c707860e2c00683c10b5a0bf4121835986d6495217ec5c90e8e1c1c7838e4f0c1221ea0f8cc9502360bf493c82db03e20d641c041f185fa1404745850303e20ca41e38c9507860e2c00684ad19220d9430f87231b12392c95e925485fb140c0f8838f192a0bf41c090a71f8a0eac0f281c500310e06281838b0a0200345fb80dd03b63eac1d242fd83e20ca42818501078e32541e1811b07163eec0068c9103aa187c391838105fa392a1c0c4ad072a1f64068817d18c107c65f781f086b336c47e241f18922140c1ca8fbb071e1f8464a81f106b225bc5ea802f1952170c1c04ca98a06140464a83951f760e3c3f0849103e20d644b78bd5078e0f0c7234bd59916446c656496f83e20d642f884910a060e547dd838f0fc214041e38c95078625bc0178e47214e3b446fa496f8a060e547dd838f0fc214041e38c9507860e2c0068bd483e312442818501078e0f0c08d896f096a17d430f81f092df140c1ca8fbb071e1f8428083c7192a0f0c1c5800d12de00bc5eacc8b0782090c2d68e4a92df140c1ca838f1f7612443f08501078e32541e187d91c8e187c1a088af1be912465f784910a060e547dd838f0fc232a42e190a7075616942b28bd4874b173c77f83a48923140c1ca8fbb071e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bac32883b1076703ec67843b181fa33fc14d8cf701e231244658cf9076222741d98bf491973dcc76d8485090e062c5a88cc2913b22743b240f381fa33fc070844b07f20fdc6248cf901e6232c678407780ee03c462447d39a72330a33dc0fd19fe15dc2bf8d072626341203bc0fd19fe340c21080e1010601dc655806103761ba43e94077810603f467f8d030842038406780cd018e03dc97f8bf519e2017c01b80771bba003c6618cf70cf63b142008cf9119715fc1d88d048cf704445fa803719e203f467f80e1113a236c3b786450ca2232c33d48db829634e203bc03701fa33fc07086430dfa01dc225889d119710041d88cf886cb2fd401b8cf101fa33fc21080cd07f20d94762826704d62fec416cf8519dd1f4e37e844b08021dee67c83af1a011d6e2a08cee8d6f0ed4680467b8136062c7ca460387da414c4d9855b094610d433d85f48bfb149428041cf8b8644cc18883c7039d14961f6844c87d716dc2d78a84878f16fc90a43b78442088c1e04397875a07ea13fc32b05260a2c05289c6826b0344406412b802200b41318f59072e0342013c96d13da048447640238b2a12cc19585f500460f1c91a80271a42180c2a2402780460f1c91a859502562a4c0548541026a3aac13f8e4f0726414427f911511b60edc1068c0324da009a1e3c3c721ca3eec72989b500690f1e1c883ea804717f429283c70045149619584b3015206bc0df8fbb0bfa43942fa85950a4a189c76488871e8604642e185a48bfb3eec259832b0bea165405492cd09e634847fd826103ad149619584b3015206bc7dd85fd0232045c8b841358b2a3022011c5950062008c1c88df303f6036409a85248bfb16547298c088b2b12cc6d780a9065617d47dd91151df607940ea8ff704c2037c1f38ffb1bea150a148c5950b2e3f320c8c191164909be2d585e70a963992115c32f0c2a12dc6ec409f8656027c8f6419184de08ac0c8832f15d616ac2f38a250bda086c360927f0521133e267811d1c7e1aac3568e370d961dec76e44cf896602a41958ce3035d09be115826f176a06441a2832f15d6258c5a987d304b21adc521422b83220cbc76889d115d61d6c2678b91175906460c885fd045620b22fec26f176a064480c861d1762170c30c84b712c62d4c2fe8aeb0b56179c4658a250bda086c369885d0f2e2dd2465c26f176a064480c861d0b8618642a58b750a860f9c8298d98832309bc5da85fd0aca064441688cb0a961f4c5ba854115270e4c90e48cb8bfa09bc5da85650ac615444b18b5315d616ac2f388cb144a17b47dc821b0da61ce442e81d716ea2ec47e9825e905b2bac17185e713a2133c796816f175a38e43adc5fd04de2ed4465854b16ea0fa468844cf95d61aec6e18c9d1c7d06461378bb50aca258c5a98aeb0b56179c12c8191099e2744732854b105a2dd40b7802d1759133e57587d310f60a462fe832b15d616ac4b18b530bce454c145419184b209bc5da85650aa217f457588cb063a064419587d3144a1d6c10d8bb10522187404f84ce8fa717f44b1854b16ea1d867288ff68eb717f41958aeb0b5628947dc821b0e721d6c1458b75057e471a0c8caeb13a206445c745fd95262bac2a68ed884df2bac4b18b530bce09bc15f87d31bfe484c35a82590ec22dd42fe8ff717451f4e137896316a617f43e98ba385962a4a3e9c96316a60ccc3e98edd04de38dc10d82bf0b56179c3c78d3516e91f4e10d826f057e09641348a930fa617f2137c96316a60ccc1a686d30b56258c5a983330bee179c1a6888f0d961ae476e82590bda09bc5498d210bf91d8657585ab245d17f64b18b530666179c57585ab0f3a1db464e8e3f0d5a1b2c72b85ed0ec215c42fe47438b521d0a4b1c96303c23b8a4b1caeb164a0b8c5c7896322aa2e8a76cced914493b8e7718b750a962c94768ced115d53b8e5928aeb17462744771838b01ea2e3a771c9d10a06004410d8bad1bfe05bc23186ab21de372c72dc2591cb6123a770c21d0c1d3b6610e8a429da327442f382e31c734b445c7455f9f76157a434ca1d1586087453b44c988f621a224dc4bf1c7213221bec49b19610d5e1ab837c9d8f2ac41658a549d87021c7754ebf890a134a646cc8d14ad3ae64d9849e9d5f3cfc7a04d7d8652187c6be4ea587160042748c54d23a53a2e2f691670b9537566ea8e3e8bff0d3c81e85fe9d0704943da8e678d5a1c1c7334e7b865248ea733c2eb0b3645aa72ec12705a91ade35b8edc9c7b16ac7dc42198a9a38f410c91d2846f168c2cf82369ca7088c11080349c9f16fc18d4da59b4a01d2335c4bf0cd5392e47b88e71b662392723c05b1f4e451c11082d69c4b0ddc1c6482388f6208a672cce501ae35da711c2cd111d25be3b68428889b151c1c08f8480a70e4c28191150ab6151c2a180cf089a25bc209805320c51efe25f87bf099136a63128d7290f7086c512442b8e8e1d1438b8d6f10f503960728da8802b199431a8475085600548384e0785920b3447f43ad838607148994385870a0eb2620c2cd1881146e729851a9c07452c1f945dd8b7e17726fec5f10bde06bc0df8d289beb10d42b54de18b860d040bc8fc49bb712b46304d6199f610ac681420580c608121c4c7731cba0a3a1c1c38307110a7e47182cb11d10816102829f0a3d15a6148806905250f1e01880a90ad2) (ReplayFast.packedGroup 6 0x4b24322865101ce026c762818b09be07d2007cc4908020e2c221801d0082003c776804c801f02745fa805f0802052c776800f04ce3c2432b86c70ebe137c28d837106d2023c74781c1195634040a68c87035217d2047c36906e2099c784864f19ee02740ea82d3011e0aa468385f510fe200421d819f190e340c67e8eb11985023e67b80e70106052c37481b9036a1f4c655400f9dda33dc04e8bf500be039c0418003011e062c76d864f0daa0b6c74282950dd2003c0dc81b51a0621146558cc319fa0444695408f82963bb467b809d17ea017c20080e70106000c04786ff0dfa1bac16d82950dd2003c0dc81b51a0621146558cc3111a33f2047c75f09be36da026ccf7011a023c0488cc319de104c18e8838808300745fa8c4919e2013436d801d17ea33c46248041009b100432986ed0e7a15dc1358d0719de150497e8cfc808333c45fa84010086191c44e8e2519f60ee4680401d9892100402180c7003a007c0268cdd01ca34140858cf110ca41840208653002e0c82085c3010802010c1cc83771a5e0e3468085090dae200431a8d03103a11d4079c227195503961e78d00818f052c03b409d8846108468388011a0501de36e80038006033c06580cd0f8203ec6248cf103fe01dc32980cb019a033c3e08c4901ee2fd401b80e501fa33fc0708f091b72027467c8cfd07ea407203bc077190e032c06680cf0f82312407b8bf50006191c3b7814d1956044c68040778196033406787c1189203dc5fa803701f6039403b8d03000616842d180fd19fe031c086810b198606dc079827104221aa41ba826517ce089427e826719f210041d98f0884cb000c13882110196033406787c11892020c07b8bf5006e03ec67880fd19fe01dc68184210eca142c322829d052e19446838cef04ca15041338db919f909c606580cd019e1f04624808301ee2fd401b80fb19e203f467f80771a0610845fd8cdd0eca142c1388645053a0a5c3288d0719de36e446d40f381f633c406580cd019e1f0462480f717ea03f467f805700b22fec66e8cf90eca09c47318f0881cb01dc00185a301fa33fc24280e501e6330c25085f3095603c4624818d190e03dc07d8cf10582015c02c8bfb19ba0a4c67c82710802276a160c003090a03940798cc301e231240c68c87021a3b2a079c0e50316000c0658bea81cb03f467f80771a06108400180e101e2312404180f701f62fd4678805f006e3404079811319560b047d88cc301ca0d9404c8cf71796193a160c03700be020c33b86790c8e19540628765058202621b2c0fb19e203dc5fa80031b9a03940cc874b029a321a089c113044d03ce03b8d03000606ec0de80f2860b10048fc8eda86033404161c3bb19f5080e5fa80f9878a3402079ccf7060232aa03bc0cf01e633e403b814b1a023adc275848307861e2203bc0f319f2031c06780cd0f9a33c406587c1189203dc5fa80030b42168c07e8cff0ede190c34d807707ea0fe467e837f06fa330c072874b031a321c0868059006a1aa410b8cdd040633ba079c0c7019e03343e68cf101961f0462480f717ea000c2d085a301fa33fc070840101e6330c07c8ef3190a06341388c8719ba04343548375209503e60798cc30196033406787c1189203f467f80f717ea031c3e68cf1000616840a58029195634040d985771a0e0c1467b829b01f207fe133827104d63374677821104c903e607e8cff0802017c2bb8d0700061684065814b005232ac01b873d147a30543298cfb19fa191c6918517113903ce06580cd019e1f0462480fd19fe100406387cd19e203dc5fa80e50e7a193c68086d509d636c4122848501e5039600185a10b460334133826b01c903ce7b98cfc81cb3e4c6774077990a09c466e84fd01e5000e680800301f233c407e8cff0afe0f3c682400381e2312407e8cff01ca33ec03b80cf019a031c5fa87cd19e2000c07982c303fe00dc1bb836507670c843294365818e033c06687cd19e21cf4133826b10590b0e6788cdd0cf6398c830400380ee031c06780cd0f9a33c41fa80f1189203f467f807707f233f41c380cd0afe15dc6828d070a8214542d2860b000509762bf8cf081cb09741d9407780ee340407d8cf101ca33ec12ec3b901e703f467f857f1a09039607e8cff1a06111c0728cfd0196033406780fd19fe1f0462480fb19e2097413580f284bb032c06680cf01fa33fc3e08c4901ee2fd401b805f01f633c421080e10e7a194c7158647113a1d9433d82c30d1a130440e81ff89fa33e2072c0fd19fe03ec67880cb019a033c3e08c4901ee2fd4210837b07f203946dc86530c9e38ac36a889509720f7a072c0fd19fe0fe41f086ed0c8e0b243b240779a0601dc67d80f1189203dc07d80e506ca33f2072c0f717ea03ec678870101fa33fc21080e101ca112c37f86510e7a09ac3ad40e581f633c407b8bf50106019407e8cff0842038406584010a8233e4677829701ca1a7c71386a10c8e196c80a876f036e32ac0a592e319850396135829700ca097410181ff19ba20544b680e5036e06ec6618111195525b632384fd1139258e0a88caa91b7150467e47019a0e1c041d948cb890a4072380c0fd0aee33fa33dcbf517f64b7c66e43b1829600a2079c577076101de68180f300ed0ec63ad8d0681e703cc67e867b076503ce07e8cff084203cc38086ff0c8e)) (q (ReplayFast.packedGroup 6 0x6c5f3807304ce01fa00dc0e509fa00f2004c0e3018e099c5fa80e5007a016c0078c8700360414661808d020632ac004810119fe039c01f800b000601443b783f507f2191c67e837f0fd60df41078d0319de10840268ef91a0e33dc0de8ec281c703e4072403d81ca03e401e80c797ea002c3a5401b8036340203fc26b1cd633ba01ec2670126000c0718f8904d9006e67f800f190e00fc00580e917ea006c67e83f900a1006e0748bf501ca33fc073800f190e00fc049800b075e33ec6d280510e96190c1fa82670cca111c00d8d0320e232ac0ad82271a7200bc08a807f1d12031a00dc00f0016039c04983af19f6369432686c7083e0dfc04884eb0036091401e40e9878a039667f8cf900163bcc5fa800f190e00fc68082c31db6194c36d84011c4900f6242803d1985038e5fa8cdd001633c45fd920e818f3594743403d801e321c0c681050c8619143398651007a05d2057c00f190e330c0c68bf50016000c67c8ef319fe3404217808b89ea116a01ec00f190e063400181b7036a340c67b84390faa1f1c01e407f8382003c00181490f2607d40fd801f015e3784256808e80870ab40068be711ed006e21c8cb1203e0fd462480e70895003e680800f003611f4099401b8036069c624403d99de04fc678401b803606646618963003a2fd400586430edd00760058e788037006c07c8cf88037006c07180e48037062c00784df1a02006c1e583bb19fe33ec20f83048037062c0058bf51de613d467f40138c8e1dba007c00b0036031c67c800f0026062c01e83f508123124021801d00a31dbc0718ef0807b006c045800e8027003c00d800300261024181401381ca312400d800f085e004c005801b001e10bc001845b07ea3214133873680273124005876f0c8a19440018cdd08b60fd4642906104ce09b46788e850fa1003e0638cf90036000c67e800f021201fc5fa8d010792055401e813100a2015c0098c48807b031c67c8003001e01fc5fa803d19fa002c0c581a718921dbc07183fd1de1003e00d800f07923402007ccab19fa003c680401393261b62007c0c719f2006c00583cb076a2fd467d842501d2003c44a8d8d18921b8c5f389931b4e004c71740e980360ed467d84751a0610cc0b18eb50f12120a03ccbf5001601e43b78be7132638bc62440c78036026e1de8d0080270684009401b8036340202cc44101bd006e0b18cff0016000c0638cf900b20f141d78bf519f6026c75d81311b26340c0808cab08ea006c838409b99fe2fd40758cfb0016062c0d381991892330c01b876f0c861914339865101363dd41fa8cfd248239bc0808cab036600540ba8f6b1a05031e06380e580962fd2063c1330016062c0d38ef31891022e001808a811f002c26991ad1a05022e217845a808310cc22d4013820e330a007ce9b0edd002e680800b1892042c5fa80e300be020c0078cff0296000c27a801303ea3aec0d881c30382340c67b8cab07920ed41de8d0519f6358467c847506ee0e7471586e70dc2193414d82a10eca33c41e682408027003c67f83bd19f20ed467d8377079234147dd818b09ea002c624810b17ea038c041814b0006022c44e876519e2090428d8eed00820f340ea8cf719860a840098199033e341c64382a3029a06f465580c71a05022e0058c4902162fd401b80e3001e33fc00186430c8a18d432888a30136341c1fa843508b501067dd8cfb001631240858bf501c6020c0078cff0296146c77681d519ee004c0da8d070a120aa4216400b801e33fc005801d811e2fd2005c00f19fe022c2048cfd07ea010400e819b1986069c6438105035a062c0a5814d195634043dd80e5018e213c77d8d0319ee33c42138487053603a4005408b829600740d681a7190e042c5fa814d19563404020800f19fe1eec0638d03076a070404583c91a0a0434009836106e20a1c68386170a12433467b89931d4104360078cff003a069c643810b17ea34041da8cfb077a33e41bb83c91a0a052c0d6814d195601043dd80c71ac2066c66180e5038200e40428105011633c45f380e90fba19747538295100e1422085c00f19fe023e1e58d008083003c0208cfe803b003c67f814b000600740fa804189ea340200ece15003a2fd2007c14b001e01040248bf48083023c020814b0006042c0fa84f11a01042e007801d8296070400e8caa811f052c00180410216023c0f9410b801e052c02481c1195601040a58bf5029a04cc643408f811e0104007814b000607740858bf5021a37bc8b08c87003e05340a48caa821b000c0a58041011e0774845410ba11618e2047c00f02960124001814b008207d40e08cab001e2fd400ec14d00390106007814b0006069c643804117ea05346558d010382023c0fd810b03e2120a085c1ad03560d8c2fa40c783824ba408a8de1018d03960a58003038207ec0db81b51a0633dc9748341022a031e22784d2811f003c8348d0080ef10ec2aa8d0680833854007401d9d7a321a007c00f00823bb4183400f803a003c5fa402b8ae6341a00ec14b0382052400f8076801f023c67d8151190e31240a58d391986063402081c1029200ac04e800f19f2000c68083c31a0a003400e8cfd009a142429381911b223c145ae401d87f20e84299801c811f003c3bd404d856210ec7564041801e33e4678857f1a0a0f0c680401d806e) (ReplayFast.packedGroup 6 0x44473a830b04260a341968d4e82230c6c186410d8ac6356a085c47b054d040e1c981fc802f01dc1fa8103002e246a081ce1100ef042c48d810d121e040c82d854b1fde243423d8076821b042c29f891a8217244c2d9890f0a960a644854107859a44a2081c107123a14fc2958102820f246c083853711c9041e48e891b0b5e041c487854b0bc6172a083c10712360fd400b4107923a041c08141098c061e0a083c4af2406114c23d853f07f60e4c20881651b21040e0818913122e445448c81058aa61efa081c911122617dc70f8917121e28d422387270f2a1c1c48c81018c9636d2023c315214e42ac30d83411bc20b9492b4017921e040488a89190b6217243a6863d11ca027400b802311f6153474890a30aa2110c93b8544802f243c1c991151232027410d88e5002224542f2890f020216c42e488d50e9a1a643a387170e0e1d143c0877d122205c42308fcf008e047c00b862906f23c7c0b782fc802f169c00b8207045e354c12841018a62445448c40f98f3a17b2079ca5714fa32343a140eb824e1d0a074d2730a01039e2a7863281cb299c54a833314dd038e271801a818f178c2d483d0816b086c46740af982215b2056c8b709cd01e62ae83430b8201e204ed0e700dd026e25b82d681231184215408f949a435a045c4c308c64644429848880ff3bd427f4079a2ea4a7c7c2899880ef242c48b905d0bce1d5c6b78077122610a45dc891c80ef246c0068e49123501d625f8d4c80ab00342e7404d8b621c0c289403f801a00fa00dcacb003629ec01e8a230b56013459b8055062e251c58585e700ea0b343cc8d851376152c2678b5a80eb01dc03a8b8880ef00f42df8b0b009a2cdc1998b8d0c360cbc2ce4075807a16fc585804d166e0ccc5c6861b065e184c2a88055062e251c00d8a7b14460b34299822d1376360c5ad854b00e71cec8574055961601545c6803d009a2cdc5118e230666086c65d8d5d1711015601e80518a7e1e22026d0490079010e6ff80418436439a01fcd711c8a1d443698630807b2c2c2f38b8b001a00f45c485b10b92172c3a3854b0d5a2d6c8738d75159500f65c5803d0a9644545ad403d8bce00342e585b316f500762a685ab043a339200dcb0b0a9a2b2c512821d1445005616582c913d1004e0eb800f8996058415e909c8017143468b4009937a0bba002c8e31efe23a2001cd0100122fd4001800519fa002c1da83af19fe00fc67c40099a020eec001cd01002600240028cfd001e321c0058003044e056c01e81151d76330c68184a7090e05ca009c0090382001467e800f190e002c0c5801317ea00e4680822702b6014401e81151986005427584f51a0633fc0db848701d6226200ac00303f637846ed808e8027054c004ccfb000632ac009801508ea340c68081671d76062c0248c490796002200ac01b000a33f467d837b084a0054655800f190e002c0a04013995633ec0028cfd001e321c0058bf50072004c0218894802b0db43334013802a2fd400d8cab19f611d46818d01001e321c01c800519fa33ec1bd84250016004c67f80eb05f201d2009ccfb000a33f40058d9b003a1214207886b1892004c3764015801e321c5fa8039003632ac081800519fa33ec1bd8425001633e400a8d03008233fc6cd8485204a21aa020c00519fa002c01fce0d0c861b54422401d89d6000c020401b801e321c6558103000a33f467d84250016000c1fa801d19fe00fc67c80151a0610cc00d40438dc61b9c6d3864d016a49ba01fccab003a026c67f401d87ea001467e83f907ee312467c80550dbe330c00e80eb040500760078c87001634041e28bf5007201d400e86428057326426940059a02000c01f8c49000a10bc204808a800b001467c8d010122002c0018cff009a2fd4075805100e633ec21b8d23077234140218cab0056037c0d88e0a8057000c00580911a0233fc026807319f610dc69183b91a0a010c655800519f22fd4706864701b233fc5fa80eb00be000c0158cf7037201dc04e87d1061e33ba03bcd0504ba33fa015cd0519fe0af40154043844e056c7568043092211ec33a839724f901ce005800519f201345fa8e0d0c8618d432380eb00be340400183a300e632ac01e81c11986021403b81b7036a340c67b843902ba0d1475b4077883e024400186e1052a01dc06f4073883e3404028800b000a33e40268bf51c1a190c332864701d6017c00190711a0613ac122815d19860a5404281b30dc101460078c870202040c079404d807e31246808167009100fe0078d01000a321c01f8cc3031a00241e58bf519f2011c005805107ea02ba01fc00519f234040078c87001600f465581030462340c01f86b719f6358400a403f9a0200f465582311a0606ec0078c8702060184041800519f2011c005800319fe0024073818b007e108467d8437107e0eec1dc82951c0201e201fc41f002b41c423a866f0dce3b92002cd01001e321c005800518920ebc67d809b19fe0024073818d19860f145fa8da50c8600f465580150462340a01ec111044d00160028d0107860ef467f8d05087600aa002cd010786000c2068fa7251e0014005800f190e03e45fa8039077a33fc07580750c860154056901f245a05f40c58cc30122000c0ae826119de3ba467b87b10a89006e276845a8013002c072803d00b6038c5fa800919e2))) (q (q (ReplayFast.packedGroup 6 0x2a3201dccdf21c200ea0cdcacf161e066c53e4059838a0162120c0171baa039a118c2fd130d08be2f18cd8845b38fc085413f8bce04fa0ccc19902650416223820720ee1cfa077cdff0215025625f85e3020a1e5c2fb84df045a134c242810507ea3e842c58447093615642ab85b7097e062c27287270e521c9475a866d0cfe1bd43898d6f087210f40a58f291bae2f445e6833500ca0dec1f186ed0de219a4331809501de11e2116c10507ea111c24d85570aa6137c25f8bd709ca36f43938431085e1c5c5e78bd31a120dec7498f0a820b08b4708822d222a08240828190821312ac69d8108845b08bc082822d20921f8c596422d845e08b4423833320922ca2117c209020a06445af822d897e16dc11687270ed213842fd856f018d08b63838100844f111c2a585a904563612073c21301ce042a109c009047e0024108c47b0c4214fc2ec8e4f0bc104262fe85390211039e492800901ce384449040e79246111c2a580e7001214fc27f838b1b6a2edc38583dd0c7a436c2a140e7800a14bc27f838b12460024299892b1c22386c9018925124224bc0858447176e214c24d4009925a084c49680e711fa08443a28d6f0e8e1c1c49281ff125e0274113821b0442088c49585530ba6464425b892705ae0022073c2110e8e1c1c0ff892f044e24ac2a980e6844f24947f587911245039e49681ff04ce089c10887451ade1d24492892f0bc6169c8c8892707da039c4904227889a0272095c0230255084e29b8004842307fc4978e451259002672287470d5a0022105c5a7088e3d8c2c78688840f0b342c441ff925a169c49285b303fe003c30e8927001a170c2e48749180e2484257820711ae36046be88fd1362247a103c92d002e24942d9800d0b921d1c38390eb124507fe496810b124a16cc00b89230906452446b81ff040e008c47e854d063628aa103c92100de080e10d881083ff35b48a488d71afa23344904095812a064a004c01721f600220facdc30e920ba42c98fd483e7087451241f18b56094c51285ed057e086c360927f0515009e0138123024a259a0eec4b11b01001600288f7013a23bc00288f70b6617343a386ad11ce086c6ff8016800b00140eac621104500160ea853f03aa3844002850109fe086c1c581dd0b2e23420eec8eb0a9623cc73e88ed0b523dc2002c8f31cfa07740ea88ef000a23e465f849b11ea154427f83af21f9001647688ef08be23cc73e800509c21c9c3838f2308d500160ea861b11e6077447685a9096e12e429688f1065e20cc3ba88e70bce00120eec1d511de07c40fa911511ea07cc0ee88f311da16a452441f583e2077447988ed11de16a40ea8e7d03ea14e482d8b1b11f107c60ea81f103ea16f429c85d90c4607da0fac8f31cfa23bc0ea88f5197e07ce8ed88f883e338440ea41dd8a961534475802311c5075647788f70b6623cc476848303aa445447a800d0b921d1c3838deb218223e45f88d7d00460c6c16c81311a35075647b806f043616cc0068e4a837712bc20a41b383663ec20dbc1c91e8506d62d4836a83631e145fc41ad8a9a3d1a0d5c54504b2358a0d4c54b0343169c745419f8a9a351a0cdc54d1449059e2d586330e86370c1c5903705dd058e29f831882b7056c0b0cae702aa059c0b18ae5215605820b1c00d02aa059c28385b102c505d618a837282ab066c55f854b021605d457385a71f721d1c0aa4175833e05d470d8ae4833f2fa408585e703362afc2a58ab1003616a46ef89f2833705d488a8ae4831b0b842d2417582b62b9c55892bb13e5056e29f801b15aa117c0ad84ff07160e4c91b4167831a3b1c52a854d02ea2b940b38ae713e60b64299853f09fe2f2400d8ad507163aca0c6c16720922b9a0bac17502ce386c573417582ea2ac457485e314aa006c2d48be91efd05d60b38ae7062a059c33a8ae682cf29542a6816682e717243a3874d0d4618f40b8cd6301ae23720b3c16715ca14c42d8815b0b95059e0b881671fd505c68ba825914aa15342d390ab1d8e05c410d815b1aed05c60068a550a9a140c1c583a50035059e1c58ae900361fe456a4155801a05542e44165871e3faa0b0c10b02c200345748e450e8a35bc3a38717103e152c55f802321ca04ac4c88add02de059484985511aae37e20b2c80d08ba355c2454161801a2ba472281610e8d058e08583270b921d146b787470e0e2b940b18ae90ba634942a58abf0b2a1e0c6ab4163903e187c0b188af0a96005c55f8d7d026e006c4c892cf15b9058e08585e70b623f5c4f941619a4a042a0adc5e7021505562d98ad482a70fa476441518bca17b43608c0f24f63d7c262820b0a3d05262d5813f8a9a1d72098ce07053d047e4a5916912b5042e550811f1602152c0858b23003633ac49481131629047e0858e111645044e8aa859722ad042e0988af7023e00340858113027e050610d806e827f2a84006810b0226204458041138226008c3bf906b14c5042e0858aa082632a8400d811f024a049c49481e11345047e006801b08362c52089c54b0a9a2c040118a628223117c867410d87161412085c9a301ab049c00d40c98aa614c48c740138af6295a007c00f09961874064400f89a23f642e1810d0026197c685800f0f821f1c1d5810b01aa044c78688bb005e0442089c61d09a2197c68585c301aa32dc23380290636) (ReplayFast.packedGroup 6 0x21c62980a918ce496c34e40a98112027c04180a5015231e401080bb017a31d2054c0a50106022404f8a451852319c0598021031230bc05d8c75015211d46368c73075e44040418089010e152462940b38042029404f80bb0c6e020c04480dd148a06246178c75225a319c059843f02fa31b2059c089010631d405e8c78813f008404f80dd01b6469c21d834901663d0c84a9170813f02ec01080a5013e071c05f812d0b7633d489981b71c0504b619581c7025a020c0438c29189e1d840438083038e06246158c551b0e31440bec475015104b6158828e817f02940e380bb0656454405f8e5f051d02fe04180a5010e315c05d915118aa008405e8c4e813f16fc05d80210a82454404f877301663d0c84a85a4816702ec8a88021014a02140418c45188e02f461e409f817615048a880a506560214041809f09664a440df8c45188e06bc61e85f9023a02ca04fc0bb22a2008405280831b0e40741f98e03006202fc0c48f19025a02a40be8bc1186231bc63584730396027c43341cb81120a8439284e104fe221445c83ff00d505f60548083017a31c423a8c32825b020c6348c65185a11d444f88a90976226a05fc0bb22a2008405280850106311462380bd187a0bc461d40bd8bf202a446284b9117102ee01080a5010a020c04380bb039607445228c370a82373c26940bb804202948f48da1148a3d0c24c85a48167214414c882e8043008c19580210c363242010c0a5010a020c04382a70166008461b9291187a0ab452280850106111c1f78dbd188502ce042808710fa2314085801b0a96178c7af85a91da9027e4628333021500860108d0d019e03340be80b324360fc40408e53013d02ce19580a502f60e2425680810112020c043849d18a6319c63a85430ab6098c06880a901662fcc09684708167141c05980bf017602f40448083185e11d46368c73077214841dd8c7718964bb45ee40a990be22a4199884080430cac052817b0712020414080210152168c24e85430abe07ec64583c68153020405284ad050205ec19580a9025a0a7c2a2854304c20fbc238429f8abe3ae41f785411b120a3a140c17d02f60cac140803504d6098c6fd92790abe076a140c17d02f600cc7548ca0815305ec0fd40a58656029430d8c91014a02a4140828505190a066f381e78a7e13fa0a8d0b5105d02e641a90b5101102960548267016602e405d80bd010a022404380a503ce09fc433887d1156042c2a58f5f02a21afc2c58f3a84ff02140448083010e0a843798f21054621520f3c8c5053e2212052c1e7015212b405282a90152021404382a705560b046638cd1050a0a0415a929504fd0b060428087088e221441b8f5f0d821db42148876855702a41558447055b2214199883685570cac0428089010e334c66382810a8232446648cd70aea332c2ea8cd485531d8c1ad8f00854f02140438855106a152c7998808814b079c05280a910fa152c25688c5054e178c4338081010a021c0858f5f0d821db46e486f707e204d4042808704c62f142f642a790ce02140448bc7094612dc607810a854720dc43c8cc11ebd0a8604280871c6e0a8443188b91ebe210a150ce371b96021404480871ea2123c79c8850853f02140448083117222a4790871b1cc1079e0f3861b051a0a14690428d8a7e14020f3c1a51b0106567188109240611ec0ca8451010212c491d8621010a020c04384ed114e06740eb84c9188a30dc52282b50556150461e8c39188e17e43ff82cb10e5065691d86f7096218840428083010e13ec70481e7114e067461b8a45003235e46238c350a1e348c61f410982120a346f4847f032a204c3c68e7b0f66048414c883c832b37a423f8195053e091c3d3429f9bd211fc0ca829f1cf61de214fcde908fe065409282991cf61eaa0cac1950d02370c384829f024e431a14fc0171fda205a0cac08501063d040ca8123002d0a36414829f051a1f0a14fc247021341244258089010a042482488b111263c7c38f86c1216a20a214ec1251e9d0a667ab90b4827f02140448f1f1ace2222084c13f052e188c08488510bc60a6441e8803010a020c7b287750f550a662a6854b0fe234ec41b41098c4604243ba8299053a056a14cc0850106021c85a86bd0d7e1be43428f410f7a3ca4799854d0531042600d829f216a1af437c8f290c46042443a429f8c460a7641788170eea02543d3429790520a5c3e18085010e0a7401188832492212a14ec8290ffa1fa40428087043a43bc425429790520a36449808501063d0433e8e37216a212a09fc085010604fc414884b216a1afc342828d0f863d04449413f81020a5c09f81750fdd04fe30f87750f4e02140418087032619f43428e3710060c942c6813e852f0a5c146829d010a020c14a90b505c61aec35f8dc30d0a3d048c987d6852b0214041883d024e3d046e88294853b1eac85a82e30d76370c8c9879e85331ebc69d87a2852f187c0408775052e05d43d14297810a020c14c8195052e1a0214ccde90242049c240878c852f1c246e1808105d6166c23681750fed0a5641e8deb10810a3630f8774851716048fb84e0850f0cf419f4271895636ba116c22d02b509b65ea8aa484d739c414942658a8a31fc2a3425d8bda374c35a82e305de281410e8a668077086c17486b50ea2015410d82e90d6a00ec53e890705da)) (q (ReplayFast.packedGroup 6 0x2f645c38bab024a04fc33886cb0e4e053c1aa834f015a139c27181b90536108433080c50d8a1c8419d9035098d0546571800d02a22a3c2a68b87074a44243aa415182a214dc51d4151970e0544037821b16e2352c590415180463bf44e640b5816a140a09fc1251ccd04b62418c96823f352c5b741098436027206dc1d520922c2406d8b7881bb14fc5ec40db966a2b2400d85bf05c61f8c5c3861b0f6a1ab4174821b051902fe1c59296817b289471e8fc30e72092c2c240a9802e039c05e821b0152304428c86b30e1a252c6f58954817b140c1c580a911be005c07382e30eee252a054c0bd1282439c00b80e7017a250401189070a9a02a449c8d7d0b5625943048dc31ae902f60548939048e257c00b80e701770b8c2f385ab0a9618cc6e191410173111c2a585030a020e2c29788c310a63f0a059cdff01cd02a600480a9016625044ad894b0172086c281838b0c9102e605989411a96005a059c0b311be039c054895b002e308c4a540b38046241c2a680e70152005c512821b0a060e2c08f40a9815225940ff8017129602cc3e28954816702a44b28c110166008c48385e7002e16ac1f690531c2e15447e98e2c816725040548965001e005c05989070a9e289471e821b0e72140429792991ad102ce4a080a912ca003c2f3895f002e16ac94c80b30a963edc1978a251c7a1cac2e1821b0e721404297828a8153002405488f68167005c05984cf04de2502059c94b002e0b8c46f8c1125a209042a58259005a2502054c333002e0b8c4c089070152250426788df1c821b2c35692ab129502a62a580170b56041a04bc5a90bd902261648ce4810f14bc71640859586265404b8a5681030d740fb405f80c6017c12a402180420204041c74700a9020604086b9004217342d98817216a2102040c6b901b61d146b7808501061ae40108081010e008c8728089017a054c095882e810f203c85a883681071ae405d8083015202e2042c02107ea021403786b90d46086c05f80ba810b0fd4043821b0109021e0378020810b037438b86b90172020404280870166088c11080d110063d7c41783250b86063206ec021001a1ab417485970351036e40990b5107902fe041808704f502e601080b900a902f635c867f010a020c85a80bc81131c5c35c8085011202cc06d90b5017d036e38b86b9107a42d405940bf9e3e210a059c085011202ca05ecf410f5502ee3f790b50fe102e605c87470d46020c04380bd0f9202fc05d87ee817f00840068081017e20bc7e28c83096e1a4c0ad40bf8e8e1d146b787170dea008404080850112020c05f815b1e423d44407812b103102fe1938021001a18946b9825b101d02f63a386b9216a1a8c3e780bf0fe2153410e80bc817f1ae485a86f50cfe021404180bf0f563d0441e40bf8046091c41b8f29021502f6041808704ed02e605e87470d7202e205ec021001a17242d9885e8177153416482788167206478f8812814b379472b4021814a00840428089010602cc40c87a71026118445e40b3817602cc05280bd024e44ec14c8842817b222c00d813f0e2a3c9a05dc0a50042021404487b90f663c7c38f86c1216a1eaa059c085011202ec33e8dcb1c6e02cc0528819216a210a05dc0a50042021404180bb0f7220647a0888a8177008404280830176064c3d387b3053a1de205dd0f7052d02ce78f848f08c62222052c0a5017620bc05d82970042042400787a71012056c79386850da23d1405940bb817a02ec14a40bd817600843d540bb804202ec3d387b3216a1aec3848021010a021c87783310f6d02ee05e8085010602fc007815b0176006a05fc0a5010a020c44b80bf0d7e1a147a0882e817f02940a840bd814a0a5c04280871e4e19f471b90b506460cbc41780b39e4e1a1c3979133096e138a052c021021202cc05287ad106a025442f40bb9d5e42d2052c085010e02cc0528f270cfa38dc7af86830df217dc010808901063c8441b91150f05029601080b30f5602943db86c112dd02ce0108109010a020c05987ad106a202485a86bf0d0a3d0442c40b3852e0084042808301661eac085880321ee084c090818f0d0a1b4481487ce816702140438f5f0d821db46e486f70d721b2c1998297240639043ef40a58042042404280870f563d7c3d640218042212c084802110de20a42d580a50ffa021404385e7216a43bc35c8e3704361b2c42e8d35110502960108085010e20a442590ef043a1fa2010c109032a008204fc12500350086059809f0042021404380bb014a3d7c35c86cb24d102960428087014a1ffa05dc0210fe2020c04388030f9e0b1c10e82731cb102ce01087f5106a021404380b28153021c35181ac814b20bc81687ec813f027c8d380a5015244cc8a890cb0a820d1c3e081c68153029404f8021010a021c05481c7198a0c5c07890f102b902ce404854d1e6502a68d385bb0a82373c0e884971ea5029604f85bb004202942a091511b9e12647a940a5813e029412285bb0106021c89981c9212a313417885a4813f008404f861b114d029630d81a3034a17d204fc5bb148a027c89984991c39027e30d85bb010602240438c53148a36fc7a98217093231d46738c5d070a0bdc63682d9185e11d462c8c410fb5008605280210176027c52280a92266454478c81b702321832054c0b3014a027c52280830112) (ReplayFast.packedGroup 6 0x86c15f878f165107265558e910e721ab49318af0838f0034026865900aa1d1c3568aab141608f46ff8af0837f006c599861b15562f8c0d88af1036e29a467a8833165233b459a41b78a9a07ca0d8c4df23b6006c5558481081606c47da8af083632ccc4d4885b1556152c2a68b2914d243945788153166a0b7c25c8c1a835b16ac43641559ba6166c27440c38036055408581250185051e1a38147039d068e2c982e90a39029e0d18a6114be0e2c3484057949a007c70c80a721ba12cc6be800d00ae110c44385f10a9a27545258055059a1d343a8863d0da6390419788710b0d06ae70c806e8347284452e419b95f63bf44cd4189895e401203ac0550e8e169c356809d043601d417485970e5a14ec0c484ff071608840ca82e11bfe44542e28fbb07821b3c2a58afb15fa1fe4582418980aa1d1c356809d043601d417485970b4e1cb403a80550e8e1ab404e821b1bfe4454739413584c600b203ad11500ea066c0ad806f00aa1d3431e87470e2e1d2400685a71f7645d4855855d0ace068c10783dd1ace06ac2f386330312293455e819524ce04d20d5ca9913ce081c54b40758336056c02a87470e0e00340d5807503472aec32587328337066c02a87470e0e06ac88a81a3149a430a0d1c1a3033644540d2c0550e8e1c5c3a28d6f034a06a20d5cadb02022b420d4c0550e8e00342d3872d21ae4a020d2c54b15762af40458ac4834744540cd80550ea21b4c25490050346202c4028831197a1f2a0d1c06f044206542e283c102ca1f820d0ce6d082d066e203800f0b8a08d488a855d0a8606c417f8e02832b088c872806e82e7003410c81f50aa21a940b9417d8a9a0c2404e40158a9a169c00a80550e8e1a8c39681778a9a05dc12c809d043609d20bbc00d0b1e01ec32c40c58342163c2cb8e3280430084062416b804219820a6c02105a101f629d84ff00fa3eec29d85c5071e0e543f0816b17fe4a4c6bd82390ac205347f78789243d05362e2807d001a32541df8fbb0a7605ac84b929304720e3c1ca87e1115a2ffc6bd8561222a0f046b2814d072a14ec45f855d0a8e39ac0bb848320da487a0bbc7d503d6487a0b5c5c5192a0efc1c7807d1f760e543f088ad08ba0e2c10d800d0a7644541d78d95029a394c0608bf91c7638147d6819a80fb05dc29d807d0a01053608a9235254205ac054407d8a764a4c03e8c0517fe44542e28fbb09fe22fc0748165057620343ec83c1022a046491a83f304ca32e46678c9b24b239b40a682671122318a0bbc53b1a8a0ebc27f417382e6151205ec54b0b56111c05e414f9c6e372c0b78e5b1e59047e542854d023e14bc280821b144a2c6208fc2cb003a28c2082c4470a9a1d4c3a080b90aa21a9c10d81aa80ff18f42c4403b862a0d040a74025815a00ec08f802500fe008c082407f804a05f403f806f043605dc00685cd0e8e1d34356863d1bfe042c57a8a03040e2bfa0bbc177043d04160828159043e44540bbc53b0d9d041629b810482b3027410d818c80ff009430e81dd013a056410d8177031a14bc29b853100fe28da0c6c5c90e8e1ab46ff818c8327033406781d6831f152c8be41898a9642f20bec17d004a063c0858189140614dc4d0802315fe23342e7418f804a027410d8dff144a1ad42a58751031e286c6be8104831f14dc2e7417d804a05dc19382471b52027410d817d031b26840c4d149161105f65128dff0a961ad47ed8a1a823f00ec056817d008f011c01288b30dca337c08f90e716de02e46418ba8823f2c7c10d8dff0d661c345c2811f0046272c0938e20823f2c7c10d811e82fb02b4023803b004a2d2c51c817d04360b345c2818916de152c5128b1e8313008c58f8e5d139505f60be8b85024e272c6c58c0916de1b949668cdf01722ea20bec17d0a96439c5b7417d9f6a2c7a055c0ab1ac505ce12c8ee0807702b401d817282f318748524173808e00940b9809d151a2c7c2a691b9144905ce10d8173151a2c7c5a58dff0d621a9c31e8d6304b228e42a291750aa2064429988dc82e7086c0b9854b0a9a29d453091151bfe27846f68a8a82e7086c0b98a2514c105ce10d887b15ea280c29b81730b662c4a01dc0ad004a011c01d80ac820b25c48a48a208077429c2a88105001a00ec501821914c100ee171817916d6076401d809c82f305dc2e681618e8e1ab40a8c1091bfd04165468a39214e154458f92630d6218f403c81910a663a42012c04715c21b944f88025020a2af42a5815104023f543a38fb9153d05462a58aaf059a14dc1054105804a2b844f88aaf20521b343a48535222a2b7a012cae113e20094082801710361364570853714a6153488a8adf0b62336c2e5410593e22b2429b85cf0e8e1c1c6be898f1fda2b4a012cabd13e22b8429b85cf0e9e1cac3a6863d1036170c0128c8302c1011e0a88105008e2aba082c61b10c214fc1d4834b10c205544f88adf0a6604147088abc82a305e406d817d0c3616ec741886102a2042a0bed1db0c3616ec23d8481000a25144ac82cd1b3a089c708893e82f305e4023cde90902011a0bcc17923ba24d20bcc14b02f2011c59f417981b6052c023903515e9054630d85bb1d0640d45ca414f8c3616ec30a82e51ab205e2056cae302a22ebc0568b4d1bd212045908b87173640d44ae40ad80422b8c0a88baf0b7e22d4675853f12ba)))) (q (q (q (ReplayFast.packedGroup 6 0x35e07d81f881a7098493c828e803b0b2400e40cd8ee23722062ce9101ae183a057c21d02e500e62d5854b10f602e200ac0550ea21b4c3a386ad013a086c00a8dff015e00e481489fe8073027410d801500aa1d1c356803905d2164c2cd82ef019a1d546ff874f0e561c5c383800d1f7604a409380ef02fa152c4be846b033606540a9818d133e12e406540af802a027410d8123007201cc02a87470d5a37fc0918948802b01d402a87510da61d1c38b8fbb00720334091815b002a02bc0ca80c5152e2acc4c485e70b62063c5548153155e342455640c580aa1d4436980cd02b61d3c39587470b4e03144f384e721da3ee2062d2b700a902be4ea90291495029e2f38a9880af056c76e810a807301543a387070b8600e40118fbb055e034c02b81ab0a061f841c590850b49015e01c8023055e3eec02a87470d5a003410d8e1707da031405382e10fc20ba402b40a78072048c02a8747001a033410d80231c2e0fb4062854d01a61ab4077874f0e561d3431e87170e0e1a8c0c585c30b4a1174236846b023a0e2c0538dff14a61a4405740a78a9a008c05340d3824601cc02a874d0c7a1d1c35686a30b4e034c2f3872d0a9a054452740d38396297201cc0cd0b86034c03780f1043601543a386ad0b4e00e40418177056500e67dd812300aa1d1c356821b01de1d3c395874d0d321c5c383800d0446088407e89eb15520b3412b803910660f0416b860505ce36ea01ccabd1f9e420c01c91a1019503f602a874f0e561d1c38b87070d5a44446ff82e90252166c170846b07822bfc6cf80ca81e301543a386ad019a01bc10d80ef119a0152065c4e1019638a2069c0550e8e1ab406985e70b2e2a6c0a082e881a701543a386ad0b4e1cb40699239028237fa069c54b1571033606680d306564b32070c1930f15034e02a8747019a003c2d380d319b61cb40678a4c81a7033404180cf9f761e2c22b80a11e49033609180cd0c3a033c1968d72819f033c03780cd00aa1d1c006821b001e293406240cf819a020e041806f0436169c35682e902ee165c39640cd8c3a003c2e1800d00aa1d1c06680d30c2a12dc067806f04361c5c062854b13162a6455d92af1579034e091800f001a01543a380cd00de086c3a886d3065e033c062834f0a962aa2067c06f04361ab46ff819b0a960312066c4d10c3a003c09185c70b863eec3c580cd019e115c05181fd0fce0dfc03a8d7321ce32b410a82831ca616943ac8545022a0c6c63d8310818b169c39680c519b5032e2229066815f2634556876b02e22942031c12723f900a6855802880b304cc0028027126500a6853805901fa03c407d81e503d603dc07080cb030a3eec0578267064e09ac14782931ad61504111834102ea048c1a580a90b863f840148c11090632946448c9f18fa2f946538c8f083a018c15281b901a60532057c341015e14fc89985bb1aa2349c92c40af80b203c40f281eb030a048c71d80af1822120c0998dc5010a2f0c0aa40599f76429c2b280591f89048e0c283410b86187c0918880826f18542208612824704dc091831303c2068c7dd8372834701543a386ad00ea0034037821b0b4e45340d1817722fa03147dc85ad177d05de5268dff1ce5048e30f8775001e048c00680551f8a1d1c25b86ad0d2608b2091c09d043604dc0bb81d109260e7c2d885310d1e048c6d9819a824701dc4c58123157107462f485e70eaa08c20bbc8d3043601e41cf823b0b6214c42e58755073e401c3a386a300ee009c1648176826f027430f8e43026d072e87387fb043614bc0b841c9a06a042a0a2c14517f9071e383872709c6434465741bfa21638fa0b1ca2515e503be077815a82c337fc60c412b8106058441289f508b2173c3a287511ade1b4c0b1827102562bb20b1d029156505862d38ac10a963ee45514139a06a01ca038c463029d00ee01d8071032201bc10d8ad700aa1d1c35681be80e300ec5b3828d04362b5c2a58a25162d00ee56b803b0046270c5be8127162e304c07a8ea5172d00ee5418071150600ec5a08a2f058e04e42a681d5173a0d54368872b16fa16a48ad84e723b2178c2218b67174a07dc91490f1075a1f047924139950633ac038c161032100ee51781c700762e940e48ad70b56178c09c8a8300e2464a09ccb7d038e00ec5d281c915ae178c31183271b5a04e45b38163095a30744e1416396fa071c0e48ad7172e058c7e8895282732b5c0e38623026e04e45cb89c318462c5a0e4cad705c62c5a0b0c16115ad071e56b819116fa0584541805522921d1c4e186ad004601bc10d81bf9bfe2c5a01dcde9090200ea0b0c54d0eaa0874517407382c22cec0398075167105860398b39222a2ca40398b392406006c223854b14162f8c59981bf16362cf2039caab00e629a450581b715e101ce5558af100e62cec05ec16100a901ce0398553167a2aac57882e30bce15442a2825917c6373c0e3832f19ea0c7c1eb8b2880e7282c57881c9167601cc59e85e303aa2aac00d80bd1c222ca20e4c07315e22cf40068aab0213042487d407390b62aac039854b0a9a2ca4534802321ca26a40a98af1166a071c59d80550e8a0b7c0a741c78362218400d407380e62cec2d880731676071c2cc80550e8e1ab45559141013901ce5558be3141614cc0e48a6915e2179c430801b144a01cc7e184470362) (ReplayFast.packedGroup 6 0x2b3a07bc5ab0ead0296052928481eb16ac7e04027804e2fc206ec0dd1c2203d410d8aad1656152c0b140f5851a037655680dd13562d0c8a4807281bb2d0c2d380dd0e9203d407b8b450bc6008c3178a6a81ef00545a140f596562d0c00a8b45228a178c0c740dd968600543d2400f801e009206dcea50049034e17e899d024a261a02cc15b132a2a946848ad8809f15fc68e403d85e64b02016c125194644e2005c4ab0049000e012807d005a000c1f78dc0800700f401680150322170c30f85011f76013c41d820d05b203b48ef80031a3e478c005404f805a170c0748fbb005e0aec1e0402d89fe00f42f885ef01d214047dd804f0a8a150c10783ef0fb200b431380cd01b615142808f871f763e1406f81ed00b10336266817f028901662808545041e35ac7dd84f303ae3aac02c402d809e00b42a183ef0bde189475a854307de1514280820f01d236f40a282d7019a034c06dcffd0449034e2a285011f0e20fc0f580f700b1013e02785ef1d9a4a8c07a80dd1d71013e27f838f17da17bc02780d30c4a036c07ac3ef0882128a06dc501041a15ac06c903f18c1034e0278501041a00f481f86270bde4882027c50119e613fc016803d0be217bc06e8eb907de3dec2b58e4701b2034c06d86271a5a060427c81e309ee013a06dc0dd005a17c42f780da81bb14047dd859f0b4612741db925881b714041068cf309fe3ae41f78f7b0ad6391c06c80d31a5a06040f091a8819b083428040af87de3b4a016c0e90a023eec1f69053005a083c0688f35088218142ad405997ce016201ec07d0f1217bc07485011f7600f42a38bdf1d7100f6280820d007a167c2ef848116b100f627f803d078a08ca01ec3ef1c221e242f882dd01d213fc280803d222e368c0ed85d106ad00f665987ea804b02bc8248025007a2cfc0668b470f7e02bc01e80250aa2154c5a4911506be43f201ec03d015e38440128ac9157a178c2d4854b01f22a7a056c47b0bb900f605785bf01ba00f2023c33303e100f607a803d008e02b42f181090046036c5b6854b015e33ac4ac801b22ae2e5206dc0ad007a008c0578ceb01b6251449f854b01f9036e057803d0046178c2d580db24661e845b14109815a02bc5448ceb120a29e49198a8081eb011c066854d015a03d40578ceb0bc6036c0b3812512b203f6063894e81eb14fc05740cd83aa02ba022c333008a371a057c03d015e033402a87470d5a008c037821b01ea03f45578dff15e903d606680550e8e1ab401e802300de086c07a89f11bfe280a07ac0cd007a008c07a80cd00de086c02a87470d5a0ba46ff85970b26485c57f40af815e278406680550ea21b4c07e902914d902be06680550e9a18f43a386a3001a02bc084806f043605c2084c0cd021202be07e80cd155e02bc506410980aa1d3431e87470d460034020817081fb042454f80fd02fa033207ec0fd14c204260668123015a03f4084800d1c8a1d3431e87470d46027410d89f1018a294a084c0cd001a03340918109015903f6066803d004601bc10d8123015a091c07e8e450e9a18f408a90fb15fe042c12f87330aa60e2c7f58b1c822b1d3431e803d004602b40ad8abd088e1ccc2a5918d07163fac56f40fd807a0334011806f043614dc50d89f11a96280a07dc52f1f8103360668b6f0a9628e45708b1f19be1b9408a803d065603345b78039175212c49088ec11696041c05640cd807a008c546854d004a439c88a87fb1472086c0c8852f0592154c2c187390d5a2c7c6ff8ae0816b17144069235023206ba01ec0fb007a2c7c07d8ae1139603f471f86b317321c346f58b84807b00f487b80b4807b033401e80b501f6084405440fb81f6048402a8015015a047419989a081f7048402a8015015a209c584914901f5048602a87470e0e03ec01e89ad00e643ac59f411d8bc6169c3a387450ea21cb46b786d30c6218b207dc03d155e03d600a80ad035200fc1998a9e819b033408e80fa819b048405a84df01ea08040664121807a26b4557812101f703d405a84df0402027410d913881eb02d407a814b007a084207acae1004a00f45a589cb024247ac58f40cda57227c205ac0b5007a033455789ad15ea03d40568015169606c409387c5167d03d605a80cd007a2bd44d68095167d033605a80cd131e2a7c56980950049033605a80cd134200944e080fb0cd5033601280cd01ea056458f40f585c60ccc8f586af04363f4c61280fc819b03d42a5814d05c60ccc06691eb0d5e049c10d8d5d170505367088afe81eb16ac2f180f90e5a1b2c8148a02816b056c08589c905c62e5400d80f5071602d207dc2cd12e1011e2fb8024807b053401e9049008e015409180ad0bc61d24372862f14a500f601e9049008e048c05685e300aa1d24372818901f63d6c55e40fba092011c01e818900de086c09180ad0b5e00340c6403d81f6412402380550e8e1ab40ad89c902164aac01e40fb829a03ea0acc209162505368248047024602b42d7800d02b103ee8248047024603ec0564141a2ba4aaa08ec121024a26e2023c04715c22c7c1718cdf022a272c5c292d10a9606245b7404797522c7c08a89cb008e02b404a8b98822b009451c8a8d0a9a1b943048dc315c2498c58f40fd824e2e1207dc20915a503c62f19216808b16bc39a911d21f618ec2ac804504d21902000c2430001)) (q (ReplayFast.packedGroup 6 0x68e003917e833f001c415419b800e23020cac00716fd064e0038b18831f001c5cf418d800e2b620c2c00715f106060038b4e82fb001c5af4177800e29da0bac007158505ce0038b6882e3001c5974167800e2dca0b1c00712ed058600389b682b3001c4e74151800e260a0a6c007156905160038aa48287001c567412b800e28fa08ec007148d03f60038a7c81e3001c54840db800e29ba06cc007152903560038b5481a3001c5bb40c9800e2c9a062c007174d02f60038bb2815f001c5c940a1800e2c0a04ec00714cd026e0038b0e8123001c426408f800e2bba045c007135d020e00389a480ef001c5024075800e274a037c007143901960038a8480ab001c5184053800e295a026c00713c501160038994807f001c4fb402d800e284a010c007138900560038a268023001c4df400d824a3ed2004d22d0049001e0088021002a002456880550e8a35bc3a6863d00ea2b340068a9b000e008c55c85531b92097c03981e902b500860108009000e0044011806f043601d401f800d21f62c34016810b048e48e40228072805b008400a8075001a45dc3a6863d0012001c008802300de086c87d8afb18162c32010c0090022001c011806f0436005403a803f0a6e45dc3a386ad249900260038011004601bc10d801500aa1d1c356800901de00846ff8065119a2c12010c01100aa1d1c3568007004601bc10d800901de1d3c39587451ade1d3431e800d002a01d401f802100a600b48ec8ac4805b004402a87470d5a001c011806f043600240778221032a024486c809b00490086010820704be2acc2a98ab6801301543a28d6f0e8e003400880070046005403a8247009a01543a386ad000e0044011806f043601dc016800880ef001c0088247002a12c419585c71d39019602a874700221ab4003802300de086c077802d001208840ca8015012200940e982d7015e136a029c011000e091c00a807515da056c048812b0049011616680c88023005400380751f76027474a844d002212cc29283e71a5a01141948d7f03c2393444380a11cda0a1c0ed80d906de46a2022c09d0022001c10d80550e9e1cac3a386ad008a4374221845309ce03ba022c075013a34b400a80110a4a4aa4012844d07ba086c74a80550e8a35bc3a387170d5a003400385c70b4e39ac2a281db0aa20af406c922703c603bc6b3905501ba38b45434011802a01da003c075002a001c037821b00a600fc3918011114a45dc3a386ad1bfe0584078899a8023005403a8723000e014c01f801500de086c2d38fd503ea1d1c3568dff02c20bbc2f181271eb62bea003c05300ea02743fd8393043614bc00a8011004a001c8bb87470d5a37fc0858045012212ec86c8b0c800f02740038015072600443fd852f0436014c03a8143050a45dc2a287470aa21ab46ff816105de37e491f81271925014e00a8075007e14740328053154e3a8c562405380ca014c0038327002a0694746815b00ea147402a874f0e561d146b7803f0bc6020c90b8aba810712fc8e790b1158101960038053002a01543a3871700ea1e0c0c480251aae056c068809121b22b32029c01500aa1d146b787470e2e003403a804d0f0600940328997154e2b440b78f1f07ba014a032c7451ade1d1c38b808b01ba2a74199811c809b00842a580fc80432b045628a991b922aa2003c015000e023c05e803f0a6e01d48bb87451ade1d3431e87470e2e1a8c04e878304360094062808b14a1001e04780bd01060d2c01f853700ea45dc3a6863d0e621a643a386ad0d4602743c1821b004a43ec06282e905de1664469814b14ca14dc88990d90aa614440de84c5098601340328229066e1b0c01082cf04ae001c2c3408f817a16bc2f1803f0a6e01d48bb874d0c7a1d1c351806f0436023c87d80c5242e296a047c03f017a14dc04740bd807e14dc03a91770e9a18f43a386ad0d46027410d80c5130a2964177812714fd020e01f853700ea45dc3a386a30e9a18f404e821b018a1ab40418a4b14d2440c4bf40838ea21b4c814803e80ef01543a386ad00de086c0bb800d010603f2004c5c7001237fc03b4045934e4524588403f807e011405e803f12d245244ff4045808a008c00a8c81001a173c72487470d5a00fc2a6809d1aea275a022c06f0436003400a803f0b9e1d1c3568dff13fa281c2a5914e807f005464089f90b5e00fc0c789ea807f00fc4b380151902008c0cf89d4807f279c4f7803f002a02544fc403f80aa1d1c3a287070e2e35bc01f8075002a320402289ed13de27d44fc868f1b6a022c06d89ea808b01543a386ad007e01144b480430289011602280550e8e1ab438382ef1c7e086c4ff91072189011600a8c8100aa1d1c356803f01aa169c3a4862f001a049c7ad89ff1452277450b8045031201ca06ac15b12e603541164145807e259c037820312d500fe0a28247007e008c195814509623b0402a8749001a169c0a68025180e27ac50f8a09008a27f20a6c03f065605142588ec1004601bc11182211aaa053472987d90705053641984ef245900fe00a8c810b4e01543a486330a9a27644f28e9f007d05160ad80550e8e1ab40a8810a8247056c2148aba81a3265c5538d0915b5033600f83ed01a203343f380a307c904863ba8024822b127c01241098c3a406202ec2c500b903f62d3872d21ae4a0a07ccb0f1f6a) (ReplayFast.packedGroup 6 0x54c0ec82e30a9605f47e8817983c202a209bc7c502e5042617185e725a2049c3e2854b02e504162a5816682033c0c09b8ebe818b02bc06282311bd503be0be812702c1035e1fa85510a86151430e85c3021218441c38f5281130224029403f83fe054c87086330e1200fc08090d50a66064205cc209017e035c0b8814d030216ac07780b910f60612077c5e7030902de3a080b90df2086c2028e69016d035e05f804701de05d40ad823b0162014c04280d705962eec5de810481df02fc104804702f2179c17180ef25a2068a0bcc047017e020c050809b0216111c8748192817f092c0bc81db0412011c05f82558106049c04d40bfa1c2179431987090bda1ad4177821b0a0602fc04d424ba1c2011c1254179a1c2011c0bc824b831205320bcc1db0bca438410480470be6092c0458a2504361404297825502a23dfc0bc8e2c84ab289410d85010a5e07c419781090aa203d40b1424b83b6179487082090eae06940a74209808e07cc0a981d90412076c2a581610457308c0be420982a617a407781a325561ab4365854b00df40a403740bd8b8602f2077c1590072058205ec7e10b4901ae714848d02de0042023c18b03d612cc077804700d608240ec81f3017a15142a3856307ba232c281821b1bfe069474041f38a9605c205ec06b008e12cc2f785c30962062c10481d704b2076405e832f026e09847dd854b02fa059c74187f3015107662a580a0817b07ac2f284b109663b7435d8dc30e1237fc10d80bd0347006c01c817c817b470c281406b808e152c259804701de062c050820905c603440b8833303ae348412c8edd1caa1ae40f94047808e12c40f585e521c203bc0d181d900d60e6c0c0406b83d612c42f290e101de011c0d181d900d602f41cd810a817b179419980bd0072023a035c5e50bda1b4c2f9806b069a0324047811d058e07c406c41d9a1c203bc0f5809b00e602bc199806a834712c40f585e521c217b436985ef0b86068c0ec8073003600541158e4083b312c40f585e5008e068c87087571b9603bc71483dd0ace092c0c0812b03b24352125c5e50735068e25881eb0bca43843ab8dcb01de011c0d1824a83ff07fc0ad424b888e006a0d1ce2907ee45a2023c1eb0bca43842f686d30eae38dc25985f30bde05d40508171144a086c02380d10b86068c0f8832f0c26154403780f50a6632540c841a3896605d405081e51449011e51282e30be6491c72b804704d205da035c5e50eae35bc3b3859100d503be0d184b103d612cc0778167097205ca077c54b0bde12dc2e18615065e438425881eb0bca17cc077824b0972060408581f102b5092e0f585e50be606340c981f101b903be2f285ed0d6a1d5c71b824b0972060402b80ef01e209a46c2424b831a037403282cb04a5068e25881a303d501ae03588530c010916047815b17ee063208fc11f01b9090e0fe82010419047e08f818c8483372c6b38064847f05c4166806e847b394c666423ba1c2016211cc151013a307c03242358a9a0272119c54d01b108c6047812700e9089e123823f03de06e210fc62503b636b2069c0d301cd08660a180fd043a00520d1c1a3017a12e4062402f8416002c15b820d022a00bc76741898312051210bc00b041600920c4c04500b2014c0a985e71f7217b436586870bce054c044817506a20b2c69b831d22e501660a981450312084c0a2815300b23ee43938175019a3f140078e1302b508562b182030a850166066819f190605142f381530eae372c02c4213828a179c066804502a61d5c6e582131b5e002c0a1816f25963e02109c14502a606267dc86cb03120532108c4850969083e2428468804b128c012420d894a0092105c3ed0049080e1f7802482f705ec012420187e200920bfc17f004907f6232802483f7119c01241eb895a00920edc4a90049057e2d4815e831340a401f4101831a04040a140cd83120514047815321c20334254900503b503360668175011e43840a9815b088e2c6c0c64189a1c2009404785e302a61d7438e81890aa2150c1ee91370319076e0a68107007d0626012815321c2057c0c640cd804601140478145019a07ec0ad40cd8046067c0a290e5008a023c0c480cd029a08040124153833e08240c581db0a9605d48728153011e07f410180cd02b5054e0cf82090316152c0ba81db21ca054c012814308c207ac105848f00b20f7434a420b831a08240c581430a9605d40ed819f21ca054c01287190e2e1c243938fed0152082c0ad84af0929082e8f2818c841301140ed854b004605d2101c025028a152c0ed817503fa008c0ad804503120534100c3331a2a0632066c4af07da1e0c1f48c21019907f60ed8145004607f2044d0e1011214bc3fd408984ce076c0a285e721ce086c044803e83ff111c0ba41fd808a07ee04a818c81af383c06b4135843a04aa066c135019a00d20fcc047010507d635c86ad1bfe232476e41f38d9615c472b4007800e46da07cc00701f101660038058810b001c042411f800e047a054c007015107b6003825c83d7001c1364013800e004a079c00701e5039600380e483d3001c6464191800e06420f2c00710d1076e00384d483b3001c73b41d7800e38ea0e8c0071c0903b600380ec8397001c61341bd800e30320dcc007182106c60038d8a8357001c48141a9800e49820d2c00722d9))) (q (q (ReplayFast.packedGroup 6 0x1ab436586ab1c6e372c22484450a9a0b8c03584bd097608140b5835506720c7a021c02300ee058c01f8014805f37fc12a82ee80533eec0098153001e17c42f980290726439c1448ed707ba082c20c8443233100a60d88195007e064a00fc22121cd004e2a681d70052439c10d8191003e003c0178d7d002500be0eb8233089a16d42a982fb041500a688a81d6803f054c11a802903ae003c2a6801f0436385c6ff83dd04160904355401fa1ce075a007c54d001e007c078824702a600a40f1801c8053153406d809d046600a435c86cb01da395a014c54d01ca027476e823304b201ec2a680e501b603b41f59194803f152c0118109020a03440ec921102e234841998259003e3b740a9401f82e21ae402c400f9f76003c00f832702a600a40a9801f001e152c0be810502c2087c61180a0805336a4017401f801e153407882270a9a02740a980fd02a20504032400f801e075c88a854d001e03c40c8854d03ae06ec0a985e9023e007c06c83d30039007e2dc85f70aa6156c1ee820b226e130c890400f82a63eec007806f003e010c014403f807e308c005406f8a9603440be81d902c205c495586ad00b31b2c11f8e5680873eec021801f095e0164041808b00ea439c10d81cb111d01667dd803f019201bc2a3807b07ba049c03c910900b101be7dd803f024e118403783dd00f2086c281838b08de01c4382407985de1aac038cdcb226e064a037cfbb007e150c2a88059071632a42814059824e118423787050e1e35bc35a82eb0326164c8c54057872232a48d84043895e439410583810a86151c13180330086061c0fe8034808712bc0fd817f022a1f9c0518018807f43949558c230d56082c71b854704b2098c796816d0067090c10681fb0069007e05780730022026c0d482e3002a0b3472080a50d9605bc35c820b10ae491a007c0010066003c2578ec1034a06c400f809b029e1aac021401f801e00040938fcf0e1e1ad400f403380023eec017c01b0053063c00381590052042c22f86b318461c34105846f0a8e0e2c131802f03f607f411e4029800e08b200ec01d015200a401980010046013401f85e9023d01366be8000807f00340c94033803a064c0548029024a00041718c131c7e3f2c359838b0e1a45ac22e802f8016082c281802f027a105a014c195003b16ac0008029003a008c6be809b01fa01cc2f3854d23dd007600e80010b8606e4099812d03ee02041b3861f1f8a17d40e28101001500a6054862b0e1e1ad40928001003f0104177401d815200740dc801f206a18ac3878687010600040cb809308a6040a00fc00f002237c404d401d819e0006014801d0bce000408490e1003e00cc0ba814300b2011422f84e9016e07a2014c01f0002042400e85e7006600a487087a0805305f40778f60803f007c0f0810921c200742f3872d0e4e00fc0148174807f02a400e803f0212003410c8a24807f000401990e1003e187c00e8109007e02a4026817519da0482026c00d02fa33b40f58d80807f078400f4033803a179c000818d007205ca014c001003e4b2c858401f803e042400e85e721c217b4369806f02e1007e00e801f0176000200fc01d0bce000426f803f0299000600f815b02120074014819b00020854019811b0152003400d4033803e00740ad8109000e3ed2014c01d003e056c2d5802902ce00042f38d350066063c23180b9029e06c42fa4033800200a400f801d0bce06040ad85ab02ce34d471b8109144a086c01981910be207c419785c3025600742f381090a6603d42a885030a863dac30c4033803a056c084855d0a8a096413080571abe0cbc0d888a1038a33843e08568803f187400081dd04760004014801f0362007400785e7021206940a780f6800300cc000804d003a042400782271c7e1ac435586b30d4e18f46e586852156064412390a71f8a154425b807104721a5c0b180210592087429991e123020fe413e407182c201c40b9400182b6089c1238085000100ce019819f02b6007c070832c806700cc026c0f1026a00740848a2480670074019804d005b06dc016404d821200cc2d5801d0bce289410d81e50a02035c0434033803a179c08480db02ee035c512821b0a0214bc07a804c803f187405f85f48003170c0588000803b007c08480a1028a027403b82c9043a00cc0c8853300f214cc00e40798bca165c00782e9021601fc3584033828a027403b821d059216ac2ae854500f209640c280ab0b2e35da018c1fb1075007e04880311906042400f8031013636bc10881450b56428438491bb02f100c60a285ab0212007c2f285ed0da606148148076803f003c0848fbb014205140858077088e16ac00f8033006208042b38543032233342a885330436097c39c86ad23663f0a00fcfbb026e151c131801f047904de007810b1f7604dc00fc01f03f602f209bc3dd0142111c03b8fbb0212394c2818501071614bc20186fb0e7e081c12f907b030904260ec854b0211046e0ef81d30fe639fc7fe41098236075c0a98fbb02fa04240f9823f02ba02a409b80ef03be074c73f85431ffa080c3f9413782fa04dc0a9415d824a0b52084c17d0236075c0a98daf021207ac0b0411b82a6152c08d81610456076208dc54b02fa076c0f981d702a607641718fd10b8602a40ef81d31cfe150c2a28ffd04b2057408d861883b7) (ReplayFast.packedGroup 6 0x1be00f893680db007c49d406b803e2aca034c01f156d019629c800080c7175c00040618bbe000202fc01f11fd017600f89fa80b30c5c0004057803e04e44f4405583ce0002028c53f0001013671880008023007c06e400b80020144000800b0a7e3502005c001002202342978d910b7e0934026800b00620aec2d240378b7e0002008c0010022120469e40118022000400f8d8f0f120f3c600853d10c200dc00290f10a3634648bd82491f4633a2008cccb003e014c93e8d33006e039c18e8d0f003e00dc073800500d23464008833301ba007c01b805300e624dc06385710935013601b804c801700dc007800a806f000401b81c10b7e0ec201bc0010a7e000400f803700ae300409d814b1a7a11ec0fb851b1a3248a43c48d4107aa3ad412792411a7e011400484bb002900de000801f00ae300409d814b196a34f423d81f7034e317c01b851b18b606646658d1903160ee43c48d410fca093c69f804500aa15d406e849b141d015e000814b015a007c000804b009207dc8788d2902ae37f40e185db0a7a305a02ac061058a0b2c04c864f0ce6377426281b280a702b4000404d803e04c46d5404788f60002022ca29146627e40228127008229048748111088e086c8738a1e808b28cc00f8979142a27e42d58045143e008c4f2854d190247ba022c00113f2152c0898ceb0009010e019801f03ee01060ea8000806b476400d403399d60002017ce11000100b600f897b00e500a62da85b70075008625c84471b2d007e8248000803b027c0ad401980b6462200ac00103ce0e2c061400f801e490c4b0400f8986003a008c2cd1275003e25d8950801b12e425d8ada80173afc69f4007842e082c0bd845500da037a000c0070002023c2f181430016003c0c68011008a00340c181ef015100460058247001b43840038001001e0912000c00d000e0224000400d800e0334003800b000236bc87084b30425001e0058011000e02741938091001a095400a88af00390046003809b000e064c1338007001a095400f40078b56003c2f382e3002217b435a82eb001a002c1138006802300642d5800f001a179c3ae870d05c600a400880c725a20082014c00d018900460088095032900662f385ab001e006425b8fe680333f14005400d801601340058015001a48440e88029004600640d14029802a002c04d8019824a05e200ac00f01f207440aa400d801a005406c811d036e032200ac00b044e16ac00a801901360274092822f01520644189807c8033005400781b701fa03c40638064802b003c00a812b018e0152006c1d121c2003c0f6400b801a002c00c81ab001e3ed40c24019801600342d5800f006600640e885ed0d6a00ba00cc00f0016003400c821b005a140c1c580eb005203ca016c033001a002c00781d1005a01d40d881f88067002c01680330bce020a019c00b000200342d5800f0bda1ad402f402d801a0064007812702aa049c1484019801a026c00c82cd002900662d5800f258500360a1814d0b520624005c00b0002003400780af037a03540e88e97012d003600c85e3001e4384006809d01fa014c17180971ba6289436986c1025200ca006d0e1001a002c000800f1f7600b404d80350322064c2f1872d0ed2174c25b855302be002441d80fb00ed00d619580471a4214ec0b28c95107603a414280b4805b002c00080cd005a0034199826e805b003400c800b0002011c0be8175014205dc6c0862723d604940f180a8801b00640058001001e01cc06d8185029a003405480471d32360200cc019029a00b40c24019806a16ac00785e30596094c19981a900320e2c03b822f1fd6064200cc00f0bc60b2c12983330032178c0a4870d0b56003c2f686b501fd00d60a2814312ea1b4c2f1800f012d00ce06d805d248e041c320400b8066061401190e1001e02748f785e5001500ce0198023011100ce020800f144900ae10585430a8e154412c863e805308740b1400b8416151c00583930342439a00fc1110f8a027400cc21d00ed004e872800b041600cc2a1854700ae00d40fd811702fe04542d280190b863432007c00f0a96007c084817d01a2004c25d80290716365c2b78a7302e500a62a5810901a212ec281821b02a602842a58c131bfe04a435586b31b961c3439580cb2105004e2a5801f02e600a42a5801f021203440be800f08be12fc009838b08d629cc383856f1ea9004e00780130a9605f401582011f76140c10d8e5302a6002407781108057152c08480d11f76150c0ec8551012a29cc0b0838b03d60024281811503fa394a014c54b003e0424068817d001e05cc015854313661544014402b8212137c1018eb48053192c539401f8026003c26f8fbb21ca007c01480430016082c2fa85430a8e015c01a81fb022a1104302802a8087004c0a98023001e010c031908100b1018e007804300d646640ca8013001e010c035919902a6008c2308021029e018a035c0430026054c011800f07ba151c12c806b0d7e1acc796816f090e00446cb838b0a06086c017406b87ba151c12c804302a6003c39584e1090e3cb435d8dc30026054c011805f808200ba021c01302a6008c221839321ce086c01786b30e1a016402183dd1a26151a02cc09b04aa3f3a021cfbb0026054c007802321ce086c0219115032200bc35886990afa15e4128822900be)) (q (ReplayFast.packedGroup 6 0x9c0118a16801b00240038003024a01cc0a585010436388c069802315f5002e0018007024a00242f185ab001600bc53840098032001e02180010062056c003801f00e5001e00080070062056c0048037001a01a425f87bf0b6e15442a9806b0a460e647918710801b16a400080070062056c0048015008a003c166800d1ed10056018815b08be001c01b84bf0f7e16dc19984e30aa2154c3948aa30e2647cc23b400f80022a9c2f387a1158a008c00a400995b600441998a9c800f010c0008031000e00240ad800f108e0042007c5e3108e29447bf85a9158d002652c8ad100d201142a691ab0d9606d41c58054800f0004018815b000e01a402282cd001e111c0118ac4800f00c40ad80090046001a004c3590022003c16689ee800f111c00385ff1575000e00d814b0002000c04b815b0012007c2d4802d00522a7456d86cb0d92179c1998d310e0e35bc3d0846d024616442cd802a805b378c6f58045256a1c3a00fcad115361f8c56340098036052c001809702b6000403480110f7e154c004806a8037006c03984ff0a020e2c10d90d0803700bc018801b003e00642f1802d0392152c5b2402d89ba1d0c10d810c8037007c018801a803f0064000802d0032178c09f86cb003d00b68f58b07097e211c7b482cd0059007e26b813f009500660008019003e28a4166802f16c200c48958034806300dc04b401f803200040514019800201cc03f8010802b082c92c400f86a6139a001c0b1000500260328008801701cc00a91828013000c00581690062025400c8081000200bc75a8055075e00f45ff85230a02154410d8fbb071600042d2845d1042002400f800f004a1acc386872b08d6038a00fc5e5018a007c2f5803b0f422d845ab85b705f500ee0e39082803f179401d8fad008e007c4f640478b561e8201dcfad00e62d8457d8ab91c46285a018c081012d00a6008902913dd009605980168033000c00581690102025c03b400b8006002c04080870106016403b802300060204043808300b201dc00580af00060204043808300b201241ec83a707b617c404f85ef251e325411187d9101a03240fd9235035e1a2c7b34015a39a01ca005c0030102021c041805900ee17c42f78feb00161bbc76f8067013a08dc0e1808a80170e541128c94800300040494007888e01e2000c00300c6140401780030032002c02c803b1f76086c1c5800100c600c400a8007002e039c6ff86b10d6618f4386872b210600a403980b71279005600180c300b202b2003c0030016030c02c803b00320e2c0318fbb0062031401280150656179408783c50002021401b80a5114e001c19782f517c2049403981ad0f6a07d491c40158006030c00a403b80b60e3c7dd80bc804b000c00c806300164a3c2d1845d075e0e2c0008037003e11ac38787070da61c9c85b8fbb014200c405d8007065e0d3c8f28010803f01cc55c902920e6476200cc00304360164005838b0002030c0428037003234b46fb8fc708ba168c087820f018202d400f81eb065e0ebc1c985f5018e00ec15c80248077000c02c801701ce417448080a90bce37fc359870d08d636140394025800602442a8806300160f145f7800117c2030c00f81eb0716021401b801d033a00941ee803b024a01cc53881ad0b2e1aba01dca4d0076013c7d68047014d013e0398a4f0a6604ba023c1b50e4e476201dcacd15822edc01d401f8006005602c80768017000c03184fe800f030c04280148003000c02c80050186007c021804f000215342a5800b000e056c0e4801a800f152c2a68007008d002e042800a808f000c02c80051ed2138c3938047015627ac09f8a16808f000c02c800513aa04fc8e540079f76021425b84b9013202e400381eb1b0238d2000cbdb01860004023404f80060164002805d00ae0042023c00300b200140ad8a2d0226006a014c047003500860db80e68007000c028808c802b0404047400380a6000a005ca191b06277a001c07d00c202240058051017e0054014802120ba00bc0018ced1285008600a8029009e2b4402880bf005e01540018ac507160082027c5ab009e014405f802f000633b45b0404f809e01fe089854b005e01fa027c62b0e0e1c9c38786d309ce43b40894015801600544b0400b80a202fc014803700c23eec02a850100060aec1de8ebf098607340058d491f52013a014c0291742178c4a8815b003600740aa854b005e2d92014c0110052255c56d8b81014704fc3659029008900a602880bf005200ec2a982fb0005012e3938d4306a90126024804b0145018603080511a89018629780608193046408b85a4818f0204032852880c300dc03040c5803a042c0ad88c70035007e2f38597140227fc8aa89e6802b007c00a400197720002061c861000102fe2ed80008177051c00040b98c6e000205bc7a9000102d60e780008163007c72740af803e4752056c01f0a3502ae67a80008153007c70340a5875a0002051c01f1bf902866ac8000813f007c6aa409d803e212204dc01f081502668658000812f2f640004095803e48a2049d1db000102468a88000811f44cc000408d8f120002045c01f0c0d02262408000810f176400040858c360002041c621000102062de800080ff007c598407b803e1e1a039c01f00e501e600f8aa880ef007c0fb4075803e24c2038c01f11b1) (ReplayFast.packedGroup 3 0x288033008200040018017001225343cd800b251e00142a589430046004c4708c2301cd0016001800720ba001416691830006179c073400b802e242401080048013000c0028007002e140410d8e2301cd001e0038001000601b4039801701ce0024008845f009a026c0df400980f601cc0048075004600fc038400980de178c01c40078006017c2a6800100da178c82e80170bda1ad4002821d0049000e01b80970016000c003812500e6007400485e30b56052c00682cd004e008c3d08a16801b002c0018007024a01cc00485e30b56052c8c1854b001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29349 : (runProg 6 (evenMask 217) (s29349,get4 s29349 0) p29349).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h56 h64 h80 h84 h90 h91 h93 h100 h106 h107 h114 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s29349 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4258 u90 90) u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),(R (R (R Z5106 u84 84) u93 93) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1937,(R Z6843 u28 28),Z1937,Z1937⟩,(R Z3235 u64 64)⟩,⟨⟨Z194,Z4546,Z194,Z194⟩,⟨Z1105,(R Z5277 u107 107),Z1105,Z1105⟩,⟨(R u100 Z2288 100),Z7082,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3454⟩,⟨⟨Z387,Z4773,Z387,Z387⟩,⟨(R u91 Z1379 91),(R Z5535 u93 93),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R Z7593 u28 28) u44 44),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩,Z3691⟩,⟨⟨(R Z646 u93 93),(R Z4927 u106 106),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1694 65),(R (R Z5760 u106 106) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R u56 Z2899 56) u64 64),(R Z3987 u90 90)⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4294 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u114 Z897 114),(R (R Z5149 u84 84) u106 106),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u7 Z1986 7),Z6896,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3302 126)⟩,⟨⟨Z288,(R Z4602 u107 107),Z288,Z288⟩,⟨(R u7 Z1143 7),(R (R Z5333 u90 90) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2344 u125 125),Z7156,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3524⟩,⟨⟨Z452,(R Z4815 u93 93),Z452,Z452⟩,⟨(R Z1470 u30 30),(R Z5565 u93 93),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2658,Z7700,Z2658,Z2658⟩,Z3754⟩,⟨⟨Z683,(R Z4971 u93 93),Z683,Z683⟩,⟨(R Z1790 u36 36),(R Z5801 u107 107),(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u121 Z2957 121),Z4054⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4387 u93 93) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z974,(R Z5177 u84 84),Z974,Z974⟩,⟨(R u71 Z2023 71),Z6926,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3341⟩,⟨⟨(R u7 Z315 7),Z4668,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1183,(R Z5368 u90 90),Z1183,Z1183⟩,⟨Z2408,Z7292,Z2408,Z2408⟩,Z3596⟩,⟨⟨(R Z517 u27 27),Z4857,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1586 91),(R Z5620 u107 107),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u117 Z2761 117),(R Z7761 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3833⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5021 u107 107),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u100 Z1857 100),Z6089,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u121 Z3055 121),Z4114⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4438,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1053 117),(R Z5227 u93 93),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u57 Z2089 57),(R (R Z6997 u28 28) u44 44),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3388⟩,⟨⟨Z334,Z4750,Z334,Z334⟩,⟨Z1235,(R Z5395 u90 90),Z1235,Z1235⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7499,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3645⟩,⟨⟨(R u80 Z584 80),Z4888,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R u80 Z1640 80),(R Z5716 u106 106),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u117 Z2864 117),(R Z7851 u44 44),(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z3878⟩,⟨⟨(R u80 Z796 80),(R Z5065 u84 84),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R Z1894 u53 53),Z6735,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R Z3123 u122 122),(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4263 u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z827 1),(R Z5116 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1954,(R Z6878 u44 44),Z1954,Z1954⟩,Z3247⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4555 u106 106) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1119,Z5285,Z1119,Z1119⟩,⟨(R Z2316 u46 46),(R Z7103 u44 44),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3491⟩,⟨⟨(R u65 Z415 65),Z4783,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1389 91),(R (R Z5543 u93 93) u106 106),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2619,Z7615,Z2619,Z2619⟩,Z3710⟩,⟨⟨(R Z651 u93 93),(R Z4939 u90 90),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1706 u113 113),(R Z5769 u106 106),(R Z1706 u113 113),(R Z1706 u113 113)⟩,(R (R u56 Z2904 56) u64 64),Z4006⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4307 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z924,(R (R Z5156 u84 84) u106 106),Z924,Z924⟩,⟨(R u7 Z1993 7),Z6900,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3317⟩,⟨⟨Z293,(R Z4619 u107 107),Z293,Z293⟩,⟨(R u7 Z1149 7),(R Z5341 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u126 Z2377 126),(R Z7167 u44 44),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3545⟩,⟨⟨Z460,(R Z4819 u93 93),Z460,Z460⟩,⟨(R u126 Z1542 126),(R Z5598 u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2663 u113 113),Z7717,(R Z2663 u113 113),(R Z2663 u113 113)⟩,Z3760⟩,⟨⟨(R u80 Z691 80),(R Z4981 u106 106),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u100 Z1797 100),Z5821,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4066 u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4414 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z982,(R (R Z5194 u90 90) u93 93),Z982,Z982⟩,⟨(R u56 Z2050 56),(R Z6961 u28 28),(R u56 Z2050 56),(R u56 Z2050 56)⟩,Z3355⟩,⟨⟨(R u71 Z319 71),Z4703,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u56 Z1195 56),(R (R Z5374 u90 90) u106 106),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2429,Z7348,Z2429,Z2429⟩,Z3614⟩,⟨⟨(R Z541 u107 107),(R Z4863 u106 106),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R Z1603 u93 93),Z5627,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R (R u117 (R Z2771 u113 113) 117) u125 125),(R Z7766 u28 28),(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩,Z3860⟩,⟨⟨(R u71 Z745 71),Z5029,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1861 100),Z6527,(R u100 Z1861 100),(R u100 Z1861 100)⟩,(R (R Z3092 u44 44) u64 64),(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4450,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,(R Z5237 u106 106),Z1077,Z1077⟩,⟨(R (R Z2131 u106 106) u107 107),Z7006,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3425⟩,⟨⟨(R u7 Z340 7),(R Z4755 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5402 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2485,(R Z7526 u28 28),Z2485,Z2485⟩,Z3661⟩,⟨⟨(R u80 Z591 80),(R (R Z4907 u84 84) u93 93),(R u80 Z591 80),(R u80 Z591 80)⟩,⟨(R u80 Z1646 80),(R Z5723 u107 107),(R u80 Z1646 80),(R u80 Z1646 80)⟩,Z2869,Z3882⟩,⟨⟨(R u80 Z800 80),(R (R Z5075 u84 84) u90 90),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1902,Z6793,Z1902,Z1902⟩,(R u62 Z3181 62),(R Z4183 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4274 u90 90) u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z845 65),(R Z5122 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1971 u118 118),Z6888,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R Z3258 u125 125)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4582 u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1127 u118 118),Z5296,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2322,Z7126,Z2322,Z2322⟩,Z3501⟩,⟨⟨(R u65 Z424 65),(R (R Z4789 u90 90) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1393 91),(R (R Z5550 u93 93) u106 106),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2634,(R (R Z7648 u28 28) u44 44),Z2634,Z2634⟩,Z3716⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4945 u90 90),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u114 Z1744 114),(R Z5782 u106 106),(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R u57 Z2940 57),Z4022⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4312 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z942 u27 27),(R (R Z5163 u84 84) u107 107),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u71 Z2010 71),Z6914,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3322⟩,⟨⟨Z298,Z4643,Z298,Z298⟩,⟨(R u71 Z1165 71),(R Z5345 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u126 Z2390 126),(R Z7244 u44 44),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3568⟩,⟨⟨(R Z488 u106 106),Z4827,(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1555,Z5607,Z1555,Z1555⟩,⟨(R u56 Z2671 56),(R Z7729 u44 44),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3784⟩,⟨⟨Z705,Z4990,Z705,Z705⟩,⟨(R u100 Z1847 100),Z5845,(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u57 Z3020 57),(R Z4082 u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4419 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z992 u28 28),(R (R Z5199 u90 90) u107 107),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u100 Z2061 100),Z6975,(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z3373⟩,⟨⟨(R u71 Z325 71),(R Z4733 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1203,(R (R Z5381 u90 90) u106 106),Z1203,Z1203⟩,⟨Z2437,Z7365,Z2437,Z2437⟩,Z3618⟩,⟨⟨(R u80 Z573 80),(R Z4869 u107 107),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z5637,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2825,(R Z7828 u44 44),Z2825,Z2825⟩,Z3864⟩,⟨⟨(R u71 Z751 71),Z5049,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1865 100),Z6653,(R u100 Z1865 100),(R u100 Z1865 100)⟩,Z3103,(R Z4138 u84 84)⟩⟩,⟨⟨⟨Z155,Z4466,Z155,Z155⟩,⟨Z1088,(R Z5258 u106 106),Z1088,Z1088⟩,⟨(R (R Z2162 u44 44) u46 46),Z7021,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3433⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4760 u84 84),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u91 Z1368 91),(R (R Z5511 u93 93) u106 106),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u80 Z2493 80),(R Z7578 u28 28),(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3670⟩,⟨⟨Z615,(R Z4913 u84 84),Z615,Z615⟩,⟨(R u80 Z1652 80),Z5731,(R u80 Z1652 80),(R u80 Z1652 80)⟩,(R u56 Z2882 56),(R Z3919 u93 93)⟩,⟨⟨(R u80 Z804 80),(R (R Z5080 u84 84) u90 90),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u117 Z1914 117),Z6804,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u126 Z3203 126),(R Z4199 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4283 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z859 u113 113),(R (R Z5139 u84 84) u107 107),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R Z1976 u118 118),Z6892,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R Z3263 u125 125)⟩,⟨⟨Z268,(R Z4590 u107 107),Z268,Z268⟩,⟨(R u7 Z1135 7),(R (R Z5329 u90 90) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2334,(R Z7134 u28 28),Z2334,Z2334⟩,Z3512⟩,⟨⟨(R u65 Z431 65),(R Z4794 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1439,(R (R Z5557 u93 93) u107 107),Z1439,Z1439⟩,⟨Z2646,(R Z7692 u28 28),Z2646,Z2646⟩,Z3737⟩,⟨⟨(R u80 Z679 80),(R Z4966 u93 93),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1765,(R Z5794 u107 107),Z1765,Z1765⟩,(R u57 Z2946 57),Z4046⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4380 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z961 91),(R Z5170 u84 84),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u71 Z2018 71),Z6921,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3328⟩,⟨⟨(R u7 Z307 7),Z4647,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u71 Z1172 71),(R (R Z5363 u90 90) u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2402,(R Z7255 u28 28),Z2402,Z2402⟩,Z3591⟩,⟨⟨(R (R Z492 u90 90) u106 106),Z4836,(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨(R Z1578 u27 27),(R Z5612 u106 106),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u114 Z2694 114),(R Z7751 u28 28),(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3827⟩,⟨⟨(R u7 Z722 7),(R Z5013 u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1852 100),(R Z6015 u44 44),(R u100 Z1852 100),(R u100 Z1852 100)⟩,(R u57 Z3032 57),Z4091⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4431 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,(R Z5207 u90 90),Z1023,Z1023⟩,⟨(R u100 Z2074 100),Z6986,(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3382⟩,⟨⟨(R u71 Z330 71),Z4738,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5388 u90 90) u107 107),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2451,(R Z7393 u44 44),Z2451,Z2451⟩,Z3633⟩,⟨⟨(R u80 Z578 80),Z4876,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R u80 Z1635 80),(R Z5709 u106 106),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u56 Z2834 56),(R Z7844 u44 44),(R u56 Z2834 56),(R u56 Z2834 56)⟩,Z3874⟩,⟨⟨(R u80 Z790 80),(R Z5060 u84 84),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R u100 Z1869 100),(R Z6689 u44 44),(R u100 Z1869 100),(R u100 Z1869 100)⟩,(R Z3118 u122 122),(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4523,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1100 u30 30),(R Z5269 u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2212 u44 44),Z7026,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3446⟩,⟨⟨(R u71 Z366 71),(R Z4767 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u91 Z1375 91),(R Z5519 u93 93),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u80 Z2500 80),(R Z7589 u28 28),(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3675⟩,⟨⟨Z626,(R Z4920 u84 84),Z626,Z626⟩,⟨(R u1 Z1666 1),(R (R Z5753 u106 106) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u56 Z2890 56),Z3975⟩,⟨⟨(R u80 Z808 80),(R (R Z5087 u84 84) u90 90),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1928,Z6816,Z1928,Z1928⟩,Z3231,Z4226⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4259 u90 90) u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),(R (R Z5107 u84 84) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1945 u46 46),(R (R Z6844 u28 28) u44 44),(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z3242⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4547,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1107,(R Z5280 u107 107),Z1107,Z1107⟩,⟨(R (R Z2291 u106 106) u107 107),Z7084,(R (R Z2291 u106 106) u107 107),(R (R Z2291 u106 106) u107 107)⟩,Z3455⟩,⟨⟨(R u1 Z389 1),(R Z4774 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1384 91),(R Z5540 u93 93),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R Z7594 u28 28),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩,Z3696⟩,⟨⟨Z647,Z4935,Z647,Z647⟩,⟨(R u65 Z1698 65),(R Z5763 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R u56 Z2900 56) u64 64),(R Z3994 u93 93)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4295 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u114 Z909 114),(R (R Z5150 u84 84) u106 106),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u7 Z1987 7),(R Z6897 u44 44),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3303 126)⟩,⟨⟨Z289,(R Z4603 u107 107),Z289,Z289⟩,⟨(R u7 Z1145 7),(R (R Z5335 u90 90) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2345 u125 125),Z7158,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3528⟩,⟨⟨Z453,(R (R Z4816 u93 93) u106 106),Z453,Z453⟩,⟨(R Z1471 u30 30),(R Z5570 u93 93),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2660 u113 113),(R Z7714 u44 44),(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z3756⟩,⟨⟨Z686,(R Z4972 u93 93),Z686,Z686⟩,⟨Z1791,(R Z5809 u107 107),Z1791,Z1791⟩,(R u121 Z2963 121),Z4055⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4391 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z976,(R Z5185 u84 84),Z976,Z976⟩,⟨Z2030,Z6927,Z2030,Z2030⟩,Z3351⟩,⟨⟨(R u7 Z316 7),Z4670,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u56 Z1189 56),(R Z5371 u90 90),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2413,(R Z7322 u28 28),Z2413,Z2413⟩,Z3610⟩,⟨⟨(R Z519 u27 27),Z4858,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1588,(R Z5623 u107 107),Z1588,Z1588⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R Z7763 u28 28) u44 44),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩,Z3854⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5024 u107 107),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u100 Z1858 100),(R Z6155 u44 44),(R u100 Z1858 100),(R u100 Z1858 100)⟩,(R u121 (R u91 Z3057 91) 121),Z4115⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4439,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1056 117),(R Z5228 u93 93),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u57 Z2095 57),(R Z6999 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3390⟩,⟨⟨(R u7 Z335 7),(R Z4751 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1242 57),(R Z5396 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R Z7512 u28 28),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,Z3647⟩,⟨⟨(R u80 Z585 80),Z4896,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R u80 Z1642 80),(R Z5717 u107 107),(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R u117 Z2865 117),Z3879⟩,⟨⟨(R u80 Z797 80),(R Z5071 u84 84),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R Z1897 u53 53),Z6737,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u62 (R u57 Z3125 57) 62),(R Z4171 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4264 u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z828 1),(R (R Z5117 u84 84) u106 106),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1955,Z6884,Z1955,Z1955⟩,Z3254⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4559 u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1124 u118 118),Z5287,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2318 u46 46),Z7105,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3495⟩,⟨⟨(R u65 Z418 65),(R (R Z4785 u90 90) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1390 91),(R (R Z5544 u93 93) u106 106),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2620,(R Z7627 u44 44),Z2620,Z2620⟩,Z3712⟩,⟨⟨Z652,(R Z4941 u90 90),Z652,Z652⟩,⟨Z1712,(R Z5772 u106 106),Z1712,Z1712⟩,(R u57 Z2936 57),(R Z4010 u106 106)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4308 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z938 u27 27),(R (R Z5157 u84 84) u107 107),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u7 Z1995 7),Z6905,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3318⟩,⟨⟨Z294,Z4623,Z294,Z294⟩,⟨(R u71 Z1158 71),(R (R Z5342 u90 90) u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u126 Z2382 126),(R Z7217 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3563⟩,⟨⟨Z467,(R Z4821 u93 93),Z467,Z467⟩,⟨(R u126 Z1546 126),(R Z5599 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2664,(R Z7723 u44 44),Z2664,Z2664⟩,Z3762⟩,⟨⟨(R u80 Z692 80),(R Z4982 u107 107),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R Z1817 u107 107),Z5822,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u62 (R u57 Z2972 57) 62),(R Z4067 u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4415 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z983,(R Z5195 u90 90),Z983,Z983⟩,⟨(R Z2052 u36 36),Z6965,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3357⟩,⟨⟨(R u71 Z320 71),Z4704,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u56 Z1197 56),(R (R Z5375 u90 90) u106 106),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2430,(R Z7357 u28 28),Z2430,Z2430⟩,Z3615⟩,⟨⟨Z546,(R Z4866 u106 106),Z546,Z546⟩,⟨Z1606,Z5630,Z1606,Z1606⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7780,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3861⟩,⟨⟨(R u71 Z746 71),Z5034,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1862 100),(R (R Z6555 u28 28) u44 44),(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R (R Z3093 u28 28) u64 64),(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4451,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,(R Z5238 u107 107),Z1079,Z1079⟩,⟨(R (R Z2157 u44 44) u46 46),Z7013,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3427⟩,⟨⟨(R u7 Z341 7),(R Z4757 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5410 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u80 Z2487 80),(R (R Z7527 u28 28) u44 44),(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3663⟩,⟨⟨Z596,(R Z4910 u84 84),Z596,Z596⟩,⟨(R u80 Z1649 80),(R Z5724 u107 107),(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R Z2876 u120 120),Z3885⟩,⟨⟨(R u80 Z801 80),(R (R Z5077 u84 84) u90 90),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R u117 Z1903 117),Z6795,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u62 Z3188 62),(R Z4186 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4275 u90 90) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R Z5125 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1973 u118 118),Z6889,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R Z3259 u125 125)⟩,⟨⟨Z247,(R Z4583 u106 106),Z247,Z247⟩,⟨(R Z1128 u118 118),Z5305,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2323,(R Z7130 u28 28),Z2323,Z2323⟩,Z3503⟩,⟨⟨(R u65 Z427 65),(R (R Z4790 u90 90) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1426 91),(R (R Z5551 u93 93) u107 107),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2635,Z7671,Z2635,Z2635⟩,Z3719⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4947 u90 90),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u114 (R u100 Z1750 100) 114),(R Z5788 u106 106),(R u114 (R u100 Z1750 100) 114),(R u114 (R u100 Z1750 100) 114)⟩,(R u57 Z2941 57),Z4030⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4370 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z943 u27 27),(R (R Z5164 u84 84) u107 107),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u71 Z2012 71),Z6916,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3323⟩,⟨⟨(R u7 Z302 7),Z4644,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1167 71),(R Z5347 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u126 Z2394 126),Z7247,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3569⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R Z4828 u106 106),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨Z1557,(R (R Z5608 u106 106) u107 107),Z1557,Z1557⟩,⟨(R u56 Z2673 56),(R Z7736 u28 28),(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3789⟩,⟨⟨(R u7 Z716 7),(R Z5002 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1848 100),Z5852,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u57 Z3021 57),(R Z4083 u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4426,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z994 u28 28),(R Z5200 u90 90),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u100 Z2067 100),Z6976,(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z3375⟩,⟨⟨(R u71 Z327 71),Z4734,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1210,(R (R Z5382 u90 90) u107 107),Z1210,Z1210⟩,⟨(R Z2448 u107 107),Z7383,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3619⟩,⟨⟨Z574,(R Z4871 u107 107),Z574,Z574⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5645,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u56 Z2830 56),(R Z7829 u44 44),(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z3866⟩,⟨⟨(R u80 Z785 80),Z5056,(R u80 Z785 80),(R u80 Z785 80)⟩,⟨(R u100 Z1866 100),Z6661,(R u100 Z1866 100),(R u100 Z1866 100)⟩,Z3107,(R Z4146 u84 84)⟩⟩,⟨⟨⟨Z162,Z4467,Z162,Z162⟩,⟨(R Z1097 u30 30),(R Z5259 u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2204,(R Z7023 u44 44),Z2204,Z2204⟩,Z3441⟩,⟨⟨(R u71 Z363 71),(R Z4761 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1369 91),(R (R Z5512 u93 93) u107 107),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u80 Z2495 80),(R Z7584 u44 44),(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3671⟩,⟨⟨Z620,(R Z4914 u84 84),Z620,Z620⟩,⟨Z1654,Z5736,Z1654,Z1654⟩,(R u56 Z2884 56),Z3955⟩,⟨⟨(R u80 Z805 80),(R (R Z5081 u84 84) u90 90),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1919,Z6807,Z1919,Z1919⟩,(R u126 Z3209 126),Z4202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4284 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z864,(R Z5140 u84 84),Z864,Z864⟩,⟨Z1977,Z6893,Z1977,Z1977⟩,(R u126 Z3291 126)⟩,⟨⟨Z269,(R Z4591 u107 107),Z269,Z269⟩,⟨(R u7 Z1137 7),(R (R (R Z5330 u90 90) u93 93) u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2336,(R Z7135 u28 28),Z2336,Z2336⟩,Z3517⟩,⟨⟨Z436,(R Z4797 u90 90),Z436,Z436⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5559 u93 93),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2649,(R (R Z7693 u28 28) u44 44),Z2649,Z2649⟩,Z3738⟩,⟨⟨(R u80 Z680 80),(R Z4968 u93 93),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1779,(R Z5795 u107 107),Z1779,Z1779⟩,(R u57 Z2947 57),Z4048⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4382 u93 93) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z966 u84 84),(R Z5171 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2019 71),(R Z6922 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3333⟩,⟨⟨(R u7 Z308 7),Z4654,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1174 71),(R (R Z5364 u90 90) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2404,(R Z7287 u44 44),Z2404,Z2404⟩,Z3593⟩,⟨⟨Z500,Z4837,Z500,Z500⟩,⟨(R Z1579 u27 27),(R Z5615 u106 106),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u114 (R u100 Z2695 100) 114),(R Z7753 u28 28),(R u114 (R u100 Z2695 100) 114),(R u114 (R u100 Z2695 100) 114)⟩,Z3829⟩,⟨⟨(R u7 Z723 7),(R Z5014 u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1853 100),Z6057,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u121 Z3045 121),Z4094⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4432 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1044,(R Z5224 u93 93),Z1044,Z1044⟩,⟨(R Z2080 u120 120),Z6987,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3384⟩,⟨⟨(R u71 Z331 71),Z4743,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5389 u90 90) u107 107),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2452 u107 107),Z7490,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3635⟩,⟨⟨(R u80 Z579 80),Z4881,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨Z1637,(R Z5710 u106 106),Z1637,Z1637⟩,⟨(R Z2851 u53 53),(R Z7845 u44 44),(R Z2851 u53 53),(R Z2851 u53 53)⟩,Z3875⟩,⟨⟨(R u80 Z791 80),(R Z5062 u84 84),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R u100 Z1870 100),Z6713,(R u100 Z1870 100),(R u100 Z1870 100)⟩,(R Z3119 u122 122),(R (R Z4155 u84 84) u107 107)⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4526,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R Z1101 u30 30),(R Z5270 u106 106),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u100 Z2285 100),(R Z7043 u28 28),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3447⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4768 u90 90),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u91 Z1376 91),(R (R Z5532 u93 93) u106 106),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2501,(R Z7590 u28 28),Z2501,Z2501⟩,Z3677⟩,⟨⟨Z629,(R Z4921 u90 90),Z629,Z629⟩,⟨(R u1 Z1672 1),(R (R Z5754 u106 106) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u56 Z2891 56),(R Z3978 u84 84)⟩,⟨⟨(R u80 Z809 80),(R (R Z5102 u84 84) u93 93),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1930,(R Z6829 u28 28),Z1930,Z1930⟩,(R Z3232 u64 64),Z4235⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4260 u90 90) u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),(R (R Z5113 u84 84) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1948 u46 46),(R Z6846 u28 28),(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z3245⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4551,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1108,(R Z5283 u107 107),Z1108,Z1108⟩,⟨Z2295,Z7096,Z2295,Z2295⟩,Z3456⟩,⟨⟨(R u1 Z392 1),Z4776,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1385 91),(R Z5541 u93 93),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),(R Z7595 u28 28),(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,Z3707⟩,⟨⟨(R Z649 u93 93),Z4936,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u65 Z1700 65),(R Z5766 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R u56 Z2902 56) u64 64),Z3998⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4296 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5152 u84 84) u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),Z6898,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3306 126)⟩,⟨⟨Z290,(R Z4614 u107 107),Z290,Z290⟩,⟨(R u7 Z1146 7),(R (R Z5338 u90 90) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2346 u125 125),(R Z7159 u44 44),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3530⟩,⟨⟨Z456,(R (R Z4817 u93 93) u107 107),Z456,Z456⟩,⟨(R Z1472 u30 30),(R Z5579 u93 93),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2661 u113 113),Z7715,(R Z2661 u113 113),(R Z2661 u113 113)⟩,Z3758⟩,⟨⟨Z687,(R Z4977 u93 93),Z687,Z687⟩,⟨(R u100 Z1792 100),(R Z5810 u107 107),(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R Z4058 u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4394 u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z977,(R Z5186 u84 84),Z977,Z977⟩,⟨(R u56 Z2038 56),Z6929,(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z3352⟩,⟨⟨(R u7 Z317 7),Z4671,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u56 Z1191 56),(R Z5372 u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2415,(R Z7333 u28 28),Z2415,Z2415⟩,Z3611⟩,⟨⟨(R u91 Z522 91),(R Z4860 u106 106),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u91 Z1597 91),(R Z5624 u107 107),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R Z7764 u28 28) u44 44),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩,Z3858⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5027 u107 107),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u100 Z1859 100),Z6245,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u121 (R u91 Z3059 91) 121),Z4118⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4442,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1070 u93 93),(R Z5230 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u121 Z2126 121),Z7002,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3422⟩,⟨⟨(R u7 Z337 7),(R (R Z4752 u84 84) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5398 u90 90),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z7518 u44 44),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3649⟩,⟨⟨(R u80 Z589 80),Z4903,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1643,(R Z5718 u107 107),Z1643,Z1643⟩,(R u117 Z2866 117),Z3880⟩,⟨⟨(R u80 Z798 80),(R Z5072 u84 84),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1899,(R Z6744 u44 44),Z1899,Z1899⟩,(R u62 (R u57 Z3130 57) 62),(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4270 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z840 65),(R Z5119 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1957,Z6885,Z1957,Z1957⟩,Z3255⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4562 u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1125 u118 118),Z5290,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2319 u46 46),(R Z7118 u28 28),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3498⟩,⟨⟨(R u65 Z421 65),(R Z4786 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1391 91),(R (R Z5546 u93 93) u106 106),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2623,(R Z7629 u44 44),Z2623,Z2623⟩,Z3713⟩,⟨⟨Z657,(R (R Z4943 u90 90) u107 107),Z657,Z657⟩,⟨(R (R Z1735 u36 36) u50 50),(R Z5773 u106 106),(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,(R u57 Z2937 57),(R Z4011 u106 106)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4310 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z940,(R (R Z5158 u84 84) u107 107),Z940,Z940⟩,⟨(R u7 Z1996 7),Z6908,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3319⟩,⟨⟨Z295,Z4631,Z295,Z295⟩,⟨(R u71 Z1161 71),(R (R Z5343 u90 90) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u126 Z2384 126),(R Z7223 u44 44),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3564⟩,⟨⟨Z477,(R Z4824 u93 93),Z477,Z477⟩,⟨(R (R Z1547 u90 90) u93 93),Z5603,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R Z2665 u113 113),(R Z7727 u44 44),(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3763⟩,⟨⟨(R u80 Z693 80),Z4983,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u100 Z1845 100),Z5830,(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z3018,Z4071⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4416 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z986,(R Z5197 u90 90),Z986,Z986⟩,⟨(R u100 Z2057 100),(R Z6972 u28 28),(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z3359⟩,⟨⟨(R u71 Z321 71),Z4707,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u56 Z1200 56),(R (R Z5377 u90 90) u106 106),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2431,(R (R Z7358 u28 28) u44 44),Z2431,Z2431⟩,Z3616⟩,⟨⟨Z548,(R Z4867 u106 106),Z548,Z548⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5631,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7792 u44 44),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3862⟩,⟨⟨(R u71 Z748 71),Z5035,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1863 100),Z6633,(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z4134 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4462,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1082,Z5239,Z1082,Z1082⟩,⟨(R (R Z2159 u44 44) u46 46),Z7016,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3428⟩,⟨⟨(R u7 Z344 7),(R (R Z4758 u84 84) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1312 u28 28),(R Z5411 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u80 Z2489 80),(R Z7529 u28 28),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3665⟩,⟨⟨Z599,(R (R Z4911 u84 84) u106 106),Z599,Z599⟩,⟨Z1650,Z5725,Z1650,Z1650⟩,(R u56 Z2879 56),Z3886⟩,⟨⟨(R u80 Z802 80),(R (R (R Z5078 u84 84) u90 90) u106 106),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R u117 Z1905 117),(R Z6796 u28 28),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z4187 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4278 u90 90) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z851 65),(R Z5126 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1974 u118 118),Z6890,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R Z3260 u125 125)⟩,⟨⟨Z262,(R Z4586 u106 106),Z262,Z262⟩,⟨Z1129,Z5312,Z1129,Z1129⟩,⟨Z2326,(R Z7132 u28 28),Z2326,Z2326⟩,Z3505⟩,⟨⟨(R u65 Z428 65),(R Z4791 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1427 91),(R (R Z5552 u93 93) u107 107),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2644,(R Z7683 u44 44),Z2644,Z2644⟩,Z3733⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4950 u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u114 (R u100 Z1754 100) 114),(R Z5789 u107 107),(R u114 (R u100 Z1754 100) 114),(R u114 (R u100 Z1754 100) 114)⟩,(R u57 Z2943 57),Z4031⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4371 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z954 91),(R Z5165 u84 84),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u71 Z2013 71),Z6919,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3324⟩,⟨⟨(R u7 Z304 7),Z4645,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),(R Z5350 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2396 u106 106),(R Z7252 u28 28),(R Z2396 u106 106),(R Z2396 u106 106)⟩,Z3570⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4830,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1569,(R Z5609 u106 106),Z1569,Z1569⟩,⟨Z2675,(R (R Z7737 u28 28) u44 44),Z2675,Z2675⟩,Z3823⟩,⟨⟨(R u7 Z719 7),(R Z5003 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1849 100),Z5868,(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R u57 Z3029 57),(R Z4086 u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4427,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z995 u28 28),(R Z5201 u90 90),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u100 Z2069 100),Z6979,(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z3376⟩,⟨⟨(R u71 Z328 71),(R Z4735 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1222,(R (R Z5383 u90 90) u107 107),Z1222,Z1222⟩,⟨(R Z2449 u107 107),Z7390,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3620⟩,⟨⟨Z576,(R Z4874 u107 107),Z576,Z576⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5652,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2832 56),Z7832,(R u56 Z2832 56),(R u56 Z2832 56)⟩,Z3868⟩,⟨⟨(R u80 Z787 80),(R (R Z5057 u84 84) u90 90),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u100 Z1867 100),(R Z6675 u44 44),(R u100 Z1867 100),(R u100 Z1867 100)⟩,Z3115,(R (R Z4150 u84 84) u106 106)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4515 u106 106),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1098 u30 30),Z5260,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2207,Z7024,Z2207,Z2207⟩,Z3443⟩,⟨⟨(R u71 Z364 71),(R Z4763 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1372 91),(R Z5513 u93 93),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u80 Z2498 80),Z7586,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3672⟩,⟨⟨Z621,(R Z4916 u84 84),Z621,Z621⟩,⟨Z1659,Z5745,Z1659,Z1659⟩,(R u56 Z2885 56),Z3967⟩,⟨⟨(R u80 Z806 80),(R (R Z5083 u84 84) u90 90),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1924,(R Z6808 u28 28),Z1924,Z1924⟩,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),Z4203⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4286 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z875,(R Z5146 u84 84),Z875,Z875⟩,⟨(R u7 Z1981 7),Z6894,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3293 126)⟩,⟨⟨Z270,(R Z4594 u107 107),Z270,Z270⟩,⟨(R u7 Z1139 7),(R (R (R Z5331 u90 90) u93 93) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2339,(R Z7136 u28 28),Z2339,Z2339⟩,Z3519⟩,⟨⟨Z440,(R Z4798 u90 90),Z440,Z440⟩,⟨Z1461,(R Z5561 u93 93),Z1461,Z1461⟩,⟨Z2656,(R Z7694 u28 28),Z2656,Z2656⟩,Z3739⟩,⟨⟨(R u80 Z681 80),(R (R Z4969 u93 93) u106 106),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R Z1787 u36 36),(R Z5797 u107 107),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u57 Z2948 57),(R Z4050 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4383 u93 93) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z971,(R Z5173 u84 84),Z971,Z971⟩,⟨(R u71 Z2021 71),Z6923,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3335⟩,⟨⟨(R u7 Z309 7),Z4655,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1175 71),(R Z5365 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2405,(R Z7288 u44 44),Z2405,Z2405⟩,Z3594⟩,⟨⟨(R Z514 u27 27),(R Z4849 u106 106),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1584 91),(R Z5616 u106 106),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u100 Z2700 100),(R (R Z7759 u28 28) u44 44),(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3830⟩,⟨⟨(R u7 Z725 7),(R Z5016 u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1855 100),Z6059,(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R u121 Z3046 121),Z4095⟩⟩,⟨⟨⟨Z88,(R Z4434 u107 107),Z88,Z88⟩,⟨(R Z1046 u53 53),(R (R Z5225 u93 93) u106 106),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2083,(R Z6995 u28 28),Z2083,Z2083⟩,Z3385⟩,⟨⟨(R u71 Z332 71),Z4746,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5390 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2453 u107 107),(R Z7491 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3642⟩,⟨⟨Z582,Z4882,Z582,Z582⟩,⟨(R u80 Z1638 80),(R Z5712 u106 106),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u117 Z2862 117),Z7847,(R u117 Z2862 117),(R u117 Z2862 117)⟩,Z3876⟩,⟨⟨(R u80 Z794 80),(R (R Z5063 u84 84) u106 106),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1871,Z6725,Z1871,Z1871⟩,(R Z3120 u122 122),(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4527,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z1102 u30 30),(R Z5275 u106 106),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u100 Z2286 100),(R Z7049 u44 44),(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3451⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4770 u93 93),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u91 Z1377 91),(R (R Z5533 u93 93) u107 107),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u114 Z2602 114),(R Z7591 u28 28),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3689⟩,⟨⟨Z632,(R Z4923 u93 93),Z632,Z632⟩,⟨(R u65 Z1689 65),(R (R Z5756 u106 106) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u56 Z2894 56),(R Z3985 u90 90)⟩,⟨⟨(R u80 Z810 80),(R (R Z5104 u84 84) u93 93),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1931,(R Z6835 u44 44),Z1931,Z1931⟩,(R Z3233 u64 64),Z4247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4262 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z825 1),(R (R Z5114 u84 84) u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1951,Z6866,Z1951,Z1951⟩,Z3246⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4554 u106 106) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,(R Z5284 u107 107),Z1114,Z1114⟩,⟨Z2310,(R Z7097 u28 28),Z2310,Z2310⟩,Z3458⟩,⟨⟨(R u1 Z398 1),Z4782,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1388 91),(R (R (R Z5542 u93 93) u106 106) u107 107),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2613,(R Z7596 u28 28),Z2613,Z2613⟩,Z3708⟩,⟨⟨(R Z650 u93 93),(R (R Z4938 u90 90) u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u65 Z1703 65),(R Z5767 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R u56 Z2903 56) u64 64),Z4000⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4306 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z921,(R (R Z5155 u84 84) u106 106),Z921,Z921⟩,⟨(R u7 Z1992 7),Z6899,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z3315 u120 120)⟩,⟨⟨Z291,(R Z4618 u107 107),Z291,Z291⟩,⟨(R u7 Z1148 7),(R (R Z5339 u90 90) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2347 u125 125),(R Z7163 u44 44),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3531⟩,⟨⟨Z459,(R Z4818 u93 93),Z459,Z459⟩,⟨(R u126 Z1541 126),(R Z5586 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2662 u113 113),Z7716,(R Z2662 u113 113),(R Z2662 u113 113)⟩,Z3759⟩,⟨⟨(R u80 Z689 80),(R Z4978 u93 93),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u100 Z1794 100),(R Z5816 u107 107),(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4403 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z980,(R Z5192 u84 84),Z980,Z980⟩,⟨(R u56 Z2044 56),Z6931,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3353⟩,⟨⟨(R u71 Z318 71),Z4702,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1193,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1193,Z1193⟩,⟨Z2427,Z7338,Z2427,Z2427⟩,Z3613⟩,⟨⟨(R u91 Z531 91),(R Z4861 u106 106),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1598 91),Z5625,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R Z7765 u28 28) u44 44),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩,Z3859⟩,⟨⟨(R u71 Z742 71),(R Z5028 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1860 100),Z6269,(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z3071,(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4443,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1076,(R Z5233 u93 93),Z1076,Z1076⟩,⟨(R u121 Z2128 121),Z7003,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3424⟩,⟨⟨(R u7 Z338 7),(R (R Z4754 u84 84) u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5401 u90 90),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),Z7520,(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,Z3651⟩,⟨⟨(R u80 Z590 80),(R (R Z4905 u84 84) u90 90),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R u80 Z1644 80),(R Z5720 u107 107),(R u80 Z1644 80),(R u80 Z1644 80)⟩,Z2868,Z3881⟩,⟨⟨(R u80 Z799 80),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u117 Z1900 117),Z6746,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u62 (R u57 Z3131 57) 62),(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4271 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),(R Z5120 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1963,Z6887,Z1963,Z1963⟩,Z3257⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4571 u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1126 u118 118),Z5291,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2320 u46 46),(R Z7124 u44 44),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3500⟩,⟨⟨(R u65 Z422 65),(R Z4788 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1392 91),(R (R Z5549 u93 93) u106 106),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2632,(R Z7647 u28 28),Z2632,Z2632⟩,Z3715⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R Z4944 u90 90),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R u114 (R u100 Z1741 100) 114),(R Z5781 u106 106),(R u114 (R u100 Z1741 100) 114),(R u114 (R u100 Z1741 100) 114)⟩,(R u57 Z2938 57),(R Z4014 u107 107)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4311 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z941 u27 27),(R (R Z5160 u84 84) u107 107),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u71 Z2007 71),Z6911,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3320⟩,⟨⟨Z296,Z4642,Z296,Z296⟩,⟨(R u71 Z1163 71),(R Z5344 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u126 Z2388 126),Z7224,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3566⟩,⟨⟨(R Z487 u90 90),(R Z4825 u93 93),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1553,Z5606,Z1553,Z1553⟩,⟨Z2666,(R Z7728 u44 44),Z2666,Z2666⟩,Z3764⟩,⟨⟨Z703,Z4989,Z703,Z703⟩,⟨(R u100 Z1846 100),Z5837,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u57 Z3019 57),Z4079⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4418 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z989,(R (R Z5198 u90 90) u106 106),Z989,Z989⟩,⟨Z2058,Z6973,Z2058,Z2058⟩,Z3372⟩,⟨⟨(R u71 Z322 71),Z4730,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u56 Z1201 56),(R (R Z5380 u90 90) u106 106),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2435,(R Z7360 u28 28),Z2435,Z2435⟩,Z3617⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R Z4868 u107 107),(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5636,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2792 62),(R Z7827 u44 44),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3863⟩,⟨⟨(R u71 Z749 71),Z5040,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1864 100),Z6641,(R u100 Z1864 100),(R u100 Z1864 100)⟩,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R Z4135 u84 84) u93 93)⟩⟩,⟨⟨⟨Z141,Z4463,Z141,Z141⟩,⟨Z1083,Z5245,Z1083,Z1083⟩,⟨(R Z2161 u46 46),Z7019,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3430⟩,⟨⟨(R u71 Z361 71),(R (R Z4759 u84 84) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5417 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u80 Z2490 80),(R Z7568 u28 28),(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3666⟩,⟨⟨Z609,(R (R Z4912 u84 84) u107 107),Z609,Z609⟩,⟨(R u80 Z1651 80),Z5730,(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R u56 Z2881 56),(R Z3903 u84 84)⟩,⟨⟨(R u80 Z803 80),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u117 Z1911 117),(R Z6802 u44 44),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u126 Z3202 126),(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4279 u90 90) u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z854 65),(R (R Z5138 u84 84) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1975 u118 118),(R Z6891 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R Z3261 u125 125)⟩,⟨⟨Z267,(R Z4587 u106 106),Z267,Z267⟩,⟨(R u7 Z1132 7),(R (R Z5327 u90 90) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2332,(R (R Z7133 u28 28) u44 44),Z2332,Z2332⟩,Z3506⟩,⟨⟨(R u65 Z430 65),(R Z4792 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1430 91),(R (R Z5554 u93 93) u107 107),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2645,(R Z7690 u28 28),Z2645,Z2645⟩,Z3735⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4951 u90 90),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u114 Z1757 114),(R Z5791 u107 107),(R u114 Z1757 114),(R u114 Z1757 114)⟩,(R u57 Z2944 57),Z4042⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4379 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z958 91),(R Z5167 u84 84),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u71 Z2016 71),Z6920,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3326⟩,⟨⟨(R u7 Z306 7),Z4646,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1171 71),(R Z5351 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2401,(R (R Z7253 u28 28) u44 44),Z2401,Z2401⟩,Z3589⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4831,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1574 u27 27),(R Z5610 u106 106),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u56 Z2684 56),(R (R Z7750 u28 28) u44 44),(R u56 Z2684 56),(R u56 Z2684 56)⟩,Z3824⟩,⟨⟨(R u7 Z720 7),Z5010,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1850 100),(R Z5991 u28 28),(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R u57 Z3030 57),(R Z4087 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4430 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z996 u28 28),(R Z5206 u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2071,Z6981,Z2071,Z2071⟩,Z3380⟩,⟨⟨(R u71 Z329 71),(R Z4737 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1229 u84 84),(R (R Z5385 u90 90) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2450 u107 107),Z7391,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3632⟩,⟨⟨(R u80 Z577 80),(R Z4875 u107 107),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1633,(R (R Z5708 u106 106) u107 107),Z1633,Z1633⟩,⟨(R u56 Z2833 56),(R Z7838 u44 44),(R u56 Z2833 56),(R u56 Z2833 56)⟩,Z3873⟩,⟨⟨(R u80 Z788 80),(R (R Z5059 u84 84) u93 93),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u100 Z1868 100),Z6677,(R u100 Z1868 100),(R u100 Z1868 100)⟩,Z3117,(R (R Z4151 u84 84) u106 106)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4519 u107 107),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1099,Z5266,Z1099,Z1099⟩,⟨(R Z2210 u44 44),Z7025,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3445⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4766 u84 84),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u91 Z1373 91),(R Z5514 u93 93),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u80 Z2499 80),(R Z7588 u28 28),(R u80 Z2499 80),(R u80 Z2499 80)⟩,Z3674⟩,⟨⟨Z625,(R Z4919 u84 84),Z625,Z625⟩,⟨(R u1 Z1663 1),Z5752,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u56 Z2888 56),Z3974⟩,⟨⟨(R u80 Z807 80),(R (R Z5086 u84 84) u90 90),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1925,(R Z6814 u44 44),Z1925,Z1925⟩,Z3211,(R Z4215 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4288 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z887 u50 50),(R Z5147 u84 84),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u7 Z1984 7),Z6895,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3294 126)⟩,⟨⟨Z287,(R Z4595 u107 107),Z287,Z287⟩,⟨(R u7 Z1141 7),(R (R Z5332 u90 90) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2342 u125 125),(R Z7141 u44 44),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3521⟩,⟨⟨Z447,(R Z4813 u93 93),Z447,Z447⟩,⟨(R Z1469 u30 30),(R Z5564 u93 93),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2657,(R Z7695 u28 28),Z2657,Z2657⟩,Z3741⟩,⟨⟨(R u80 Z682 80),(R (R Z4970 u93 93) u107 107),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R Z1788 u36 36),(R Z5800 u107 107),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u121 Z2956 121),(R Z4051 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4386 u93 93) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z973,(R Z5176 u84 84),Z973,Z973⟩,⟨(R u71 Z2022 71),Z6925,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3337⟩,⟨⟨(R u7 Z310 7),Z4666,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1182,(R Z5366 u90 90),Z1182,Z1182⟩,⟨Z2407,(R Z7289 u44 44),Z2407,Z2407⟩,Z3595⟩,⟨⟨Z515,Z4851,Z515,Z515⟩,⟨(R u91 Z1585 91),(R Z5617 u107 107),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u114 (R u100 Z2706 100) 114),(R Z7760 u28 28),(R u114 (R u100 Z2706 100) 114),(R u114 (R u100 Z2706 100) 114)⟩,Z3831⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5019 u106 106),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u100 Z1856 100),(R Z6063 u28 28),(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R u121 (R u91 Z3048 91) 121),Z4103⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4435 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1049 u53 53),(R (R Z5226 u93 93) u107 107),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u57 Z2086 57),(R Z6996 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3386⟩,⟨⟨(R u71 Z333 71),Z4749,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5392 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2454,(R Z7497 u44 44),Z2454,Z2454⟩,Z3644⟩,⟨⟨(R u80 Z583 80),Z4887,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1639,(R Z5715 u106 106),Z1639,Z1639⟩,⟨(R u117 Z2863 117),(R Z7849 u44 44),(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z3877⟩,⟨⟨(R u80 Z795 80),(R (R Z5064 u84 84) u107 107),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨Z1893,Z6734,Z1893,Z1893⟩,(R Z3121 u122 122),(R Z4163 u84 84)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4535,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1103,(R Z5276 u106 106),Z1103,Z1103⟩,⟨Z2287,Z7051,Z2287,Z2287⟩,Z3452⟩,⟨⟨(R u71 Z370 71),Z4771,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1378 91),(R Z5534 u93 93),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R Z7592 u28 28),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩,Z3690⟩,⟨⟨Z638,Z4924,Z638,Z638⟩,⟨(R u65 Z1692 65),(R (R Z5759 u106 106) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u56 Z2897 56),(R Z3986 u90 90)⟩,⟨⟨Z811,(R (R (R Z5105 u84 84) u93 93) u106 106),Z811,Z811⟩,⟨Z1936,Z6837,Z1936,Z1936⟩,(R Z3234 u64 64),Z4251⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29349 ok29349)
