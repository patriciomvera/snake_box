import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s18055 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 112156629106740) (lf 155653) (lf 155653)) (node (lf 4228259887) (lf 999881586957287446) (lf 4228259887) (lf 4228259887)) (lf 128108474179749) (lf 9060401192)) (node (node (lf 9887580933094851559428) (lf 8412634134196832010298) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12819325111) (lf 108863999901766) (lf 12819325111) (lf 12819325111)) (lf 958517) (lf 119855827861590)) (node (node (lf 47832447000599) (lf 8456503382) (lf 47832447000599) (lf 47832447000599)) (lf 42336231399437) (lf 3162407) (lf 8053653528)) (node (node (lf 14966579351) (lf 7674728314962298044424) (lf 14966579351) (lf 14966579351)) (lf 48934106505241) (lf 3408241) (lf 8412697168098940895260))) (node (node (node (lf 1597587) (lf 126450683084852) (lf 1597587) (lf 1597587)) (node (lf 1450159) (lf 891813892027105312) (lf 1450159) (lf 1450159)) (lf 15638249700) (lf 6442876939)) (node (node (lf 1695889) (lf 8486529196882861523002) (lf 1695889) (lf 1695889)) (node (lf 14161584323) (lf 999906875724726340) (lf 14161584323) (lf 14161584323)) (lf 1693419988264583256) (lf 126450683084811)) (node (node (lf 50031738724379) (lf 125352379449440) (lf 50031738724379) (lf 50031738724379)) (lf 6375989319) (lf 3473717) (lf 126451891093528)) (node (node (lf 6644097059) (lf 7674593209172499939340) (lf 6644097059) (lf 6644097059)) (lf 122060489244826) (lf 3375485) (lf 8456142888))) (node (node (node (lf 13221601413) (lf 1026920777310076982) (lf 13221601413) (lf 13221601413)) (node (lf 1499191) (lf 127555698196516) (lf 1499191) (lf 1499191)) (lf 1957999) (lf 100064886849590)) (node (node (lf 3288604689) (lf 8456421448) (lf 3288604689) (lf 3288604689)) (lf 1026932878448541828) (lf 3547567) (lf 102258474024984)) (node (node (lf 1286173) (lf 936857582399258694) (lf 1286173) (lf 1286173)) (lf 5436448841) (lf 3260743) (lf 1035913683047710748)) (node (node (lf 88858040197222780681601030) (lf 8191029990041315360788) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 14967062734) (lf 9060024344) (lf 112158239719464))) (node (node (node (lf 79791760605864921497911300) (lf 1026920777310273590) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11585104751532957909018) (lf 936839987864404006) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 974899) (lf 1035930175722176523)) (node (node (lf 10403094675) (lf 8412697194487219961932) (lf 10403094675) (lf 10403094675)) (lf 44535120437257) (lf 3195157) (lf 8456142872)) (node (node (lf 87971467526284) (lf 1044923083607244808) (lf 87971467526284) (lf 87971467526284)) (lf 14698569875) (lf 3408225) (lf 918820090991411228)) (node (node (lf 12550791339) (lf 7305631311597431685142) (lf 12550791339) (lf 12550791339)) (lf 6778806339) (lf 8455913483) (lf 100064014286900)))) (node (node (node (node (lf 548883) (lf 112158642372660) (lf 548883) (lf 548883)) (node (lf 7449600047) (lf 7305703371390492999706) (lf 7449600047) (lf 7449600047)) (lf 127558718357668) (lf 100064618266676)) (node (node (lf 112710479126669) (lf 981886979388653626) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819308721) (lf 127557308973136) (lf 12819308721) (lf 12819308721)) (lf 8121147479) (lf 9060679766)) (node (node (lf 100065692762246) (lf 126451891093590) (lf 100065692762246) (lf 100065692762246)) (lf 114912724082885) (lf 3457321) (lf 119852807929880)) (node (node (lf 53328528793625) (lf 8191246156226359771144) (lf 53328528793625) (lf 53328528793625)) (lf 66526963769369) (lf 3359091) (lf 1035913683048071196))) (node (node (node (lf 872488965) (lf 125352379449396) (lf 872488965) (lf 872488965)) (node (lf 3959857203) (lf 8191246169420499304480) (lf 3959857203) (lf 3959857203)) (lf 1908966) (lf 126450682724363)) (node (node (lf 1302663) (lf 102263038083130) (lf 1302663) (lf 1302663)) (node (lf 15235342531) (lf 1044949476047454278) (lf 15235342531) (lf 15235342531)) (lf 1007675) (lf 9329164384)) (node (node (lf 102815008792731) (lf 1035953266674679908) (lf 102815008792731) (lf 102815008792731)) (lf 14027448519) (lf 3424567) (lf 837755296490520604)) (node (node (lf 15235063971) (lf 936849886958714892) (lf 15235063971) (lf 15235063971)) (lf 6241869901) (lf 3473789) (lf 102259413696552))) (node (node (node (lf 1105927) (lf 918834385313693750) (lf 1105927) (lf 1105927)) (node (lf 101717107957927) (lf 1044949473765752868) (lf 101717107957927) (lf 101717107957927)) (lf 13503584176538181550126) (lf 100062001020939)) (node (node (lf 11879456909) (lf 119855223881800) (lf 11879456909) (lf 11879456909)) (lf 98531217821735768226848774) (lf 3227913) (lf 6442778648)) (node (node (lf 51129237069845) (lf 127557308473424) (lf 51129237069845) (lf 51129237069845)) (lf 14027440332) (lf 3391821) (lf 7527091322972686172188)) (node (node (lf 819750800901554310) (lf 8191102047635353419796) (lf 819750800901554310) (lf 819750800901554310)) (lf 14966964382) (lf 100064618266648) (lf 8456421416))) (node (node (node (lf 9664798854) (lf 1035927977907241014) (lf 9664798854) (lf 9664798854)) (node (lf 102816351084699) (lf 7453376411968333201450) (lf 102816351084699) (lf 102816351084699)) (lf 811059) (lf 5771952135)) (node (node (lf 12013756563) (lf 112158239883340) (lf 12013756563) (lf 12013756563)) (lf 1663051) (lf 3277079) (lf 102259413696536)) (node (node (lf 2080595991) (lf 747672310840082440) (lf 2080595991) (lf 2080595991)) (lf 14094467220) (lf 3391845) (lf 1035913683047874588)) (node (node (lf 1532075) (lf 7305703369191469744150) (lf 1532075) (lf 1532075)) (lf 15369789635) (lf 1035913683047514123) (lf 102262634922036)))) (node (node (node (node (lf 1204357) (lf 126450683002932) (lf 1204357) (lf 1204357)) (node (lf 11745452199) (lf 7674737332057157451802) (lf 11745452199) (lf 11745452199)) (lf 13208400242012121219110) (lf 9328721972)) (node (node (lf 13758472325) (lf 981886979791339578) (lf 13758472325) (lf 13758472325)) (node (lf 1515697) (lf 7453376422963449479230) (lf 1515697) (lf 1515697)) (lf 8523800631) (lf 119853210615815)) (node (node (lf 48929945346069) (lf 1035947767908532314) (lf 48929945346069) (lf 48929945346069)) (lf 114362968260748) (lf 3260715) (lf 119853210615832)) (node (node (lf 87046200935750735069642768) (lf 999873890375893000) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 52232909840411) (lf 3408249) (lf 1026906485001322524))) (node (node (node (lf 1409392645) (lf 8456699956) (lf 1409392645) (lf 1409392645)) (node (lf 12282388643) (lf 7305658340891777351716) (lf 12282388643) (lf 12282388643)) (lf 15973761226) (lf 9329115188)) (node (node (lf 7600842271574581133446) (lf 1035940071326974024) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 42336097181701) (lf 999913472794493008) (lf 42336097181701) (lf 42336097181701)) (lf 69826438225983) (lf 126451891093515)) (node (node (lf 120409073885339) (lf 936823497538797576) (lf 120409073885339) (lf 120409073885339)) (lf 14966972619) (lf 3440955) (lf 85768349745180)) (node (node (lf 55528894308389) (lf 7453376395475658784780) (lf 55528894308389) (lf 55528894308389)) (lf 6241755165) (lf 3383707) (lf 102263037575208))) (node (node (node (lf 581639) (lf 918834387998048310) (lf 581639) (lf 581639)) (node (lf 9076653869361651925158) (lf 1044931881713664038) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7449976913) (lf 918836583665713163)) (node (node (lf 14026940553) (lf 8456503368) (lf 14026940553) (lf 14026940553)) (lf 1035941177349128326) (lf 3195149) (lf 8456044568)) (node (node (lf 10478164980977407000588) (lf 666607517547266056) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 14027440272) (lf 3359063) (lf 819740902544556060)) (node (node (lf 22542605918217) (lf 891794095985967124) (lf 22542605918217) (lf 22542605918217)) (lf 53332689952801) (lf 119855827861528) (lf 8053850152))) (node (node (node (lf 221195) (lf 981886979388538938) (lf 221195) (lf 221195)) (node (lf 102816283967642) (lf 7674737344151785357360) (lf 102816283967642) (lf 102816283967642)) (lf 2023635) (lf 9060483144)) (node (node (lf 29139004497941) (lf 1026932873683042380) (lf 29139004497941) (lf 29139004497941)) (lf 120410282221763) (lf 3391773) (lf 102261024309272)) (node (node (lf 6375596055) (lf 792708307113869320) (lf 6375596055) (lf 6375596055)) (lf 48934106488855) (lf 3539301) (lf 918820092333621276)) (node (node (lf 11476967565) (lf 999900282413105174) (lf 11476967565) (lf 11476967565)) (lf 15504007331) (lf 9060122664) (lf 119852807815220)))) (node (node (node (node (lf 1335431) (lf 1026940568519524404) (lf 1335431) (lf 1335431)) (node (lf 1450033) (lf 127553684307994) (lf 1450033) (lf 1450033)) (lf 131407277777063) (lf 5771788299)) (node (node (lf 1187979) (lf 1026922976333529146) (lf 1187979) (lf 1187979)) (node (lf 4765294659) (lf 891820484265033796) (lf 4765294659) (lf 4765294659)) (lf 16577781943) (lf 119854821228555)) (node (node (lf 18143619751945) (lf 1026940570264436826) (lf 18143619751945) (lf 18143619751945)) (lf 5436465223) (lf 3309873) (lf 125351037239320)) (node (node (lf 2617548835) (lf 6272586616372495335436) (lf 2617548835) (lf 2617548835)) (lf 104576584816600607743361050) (lf 3506553) (lf 4832264232))) (node (node (node (lf 11074084997) (lf 918834384642572342) (lf 11074084997) (lf 11074084997)) (node (lf 1387172460461703204) (lf 792723700276658212) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 130857051963562) (lf 837769595309211702)) (node (node (lf 5435957261) (lf 6443155528) (lf 5435957261) (lf 5435957261)) (lf 15369609413) (lf 3195139) (lf 9329164408)) (node (node (lf 8043492070650799079562) (lf 936836691275677728) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 16040845519) (lf 3350935) (lf 918820090991247388)) (node (node (lf 125355399856260) (lf 936825694213242892) (lf 125355399856260) (lf 125355399856260)) (lf 69825498701911) (lf 3506559) (lf 8053653544))) (node (node (node (lf 1630343) (lf 981884780768084022) (lf 1630343) (lf 1630343)) (node (lf 9076653868811560468630) (lf 7674737338654227218470) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 202317387923504) (lf 981886979388424203)) (node (node (lf 1543675923) (lf 8456699976) (lf 1543675923) (lf 1543675923)) (lf 48933703852103) (lf 3244303) (lf 119852807651352)) (node (node (lf 88521223348365) (lf 675614716802023432) (lf 88521223348365) (lf 88521223348365)) (lf 1794259) (lf 3490139) (lf 837755299040804892)) (node (node (lf 1333091880732508168) (lf 999880487445659668) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 12986944728738332016672) (lf 8053260295) (lf 100060390408244))) (node (node (node (lf 1269899) (lf 102262635036730) (lf 1269899) (lf 1269899)) (node (lf 69823216705567) (lf 936845485422542896) (lf 69823216705567) (lf 69823216705567)) (lf 1728691) (lf 9060728904)) (node (node (lf 10537312403) (lf 119854821228630) (lf 10537312403) (lf 10537312403)) (lf 14698537163) (lf 3178785) (lf 112155286896664)) (node (node (lf 10671579287) (lf 101164197281800) (lf 10671579287) (lf 10671579287)) (lf 53332287348809) (lf 3457383) (lf 918820094346887196)) (node (node (lf 11409850508) (lf 8191246163922941165590) (lf 11409850508) (lf 11409850508)) (lf 13134604257418382426180) (lf 102258474024971) (lf 8053653556))))) (node (node (node (node (node (lf 286725) (lf 1026932871938015284) (lf 286725) (lf 286725)) (node (lf 7449485359) (lf 127553415872534) (lf 7449485359) (lf 7449485359)) (lf 127558718603460) (lf 9060483112)) (node (node (lf 81000833945388945089052676) (lf 8486421110491804434490) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819325103) (lf 999907981276201030) (lf 12819325103) (lf 12819325103)) (lf 2023543) (lf 9060483158)) (node (node (lf 84022336846697872777953286) (lf 1035953265466703958) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 100344827939109294114947140) (lf 3227943) (lf 8456306712)) (node (node (lf 14966841503) (lf 882780299661443080) (lf 14966841503) (lf 14966841503)) (lf 66526426882073) (lf 3441009) (lf 981870488727535644))) (node (node (node (lf 1597603) (lf 8053850164) (lf 1597603) (lf 1597603)) (node (lf 1450129) (lf 999900283084193824) (lf 1450129) (lf 1450129)) (lf 15638249700) (lf 9328918580)) (node (node (lf 1302667) (lf 1026922977675739194) (lf 1302667) (lf 1302667)) (node (lf 15235326147) (lf 7674755370644922777670) (lf 15235326147) (lf 15235326147)) (lf 206716307144792) (lf 9060679776)) (node (node (lf 85231410240267290920763402) (lf 125352782102624) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 7449731143) (lf 3506485) (lf 8456699928)) (node (node (lf 11208532131) (lf 7305676342096147333132) (lf 11208532131) (lf 11208532131)) (lf 122060489179290) (lf 3391869) (lf 100060390408232))) (node (node (node (lf 11074183301) (lf 1035927976699035702) (lf 11074183301) (lf 11074183301)) (node (lf 34638307581975) (lf 7674737337554715590692) (lf 34638307581975) (lf 34638307581975)) (lf 8523735143) (lf 100064618528822)) (node (node (lf 5436219409) (lf 119853210615880) (lf 5436219409) (lf 5436219409)) (lf 56630687899719) (lf 3383707) (lf 112155286634520)) (node (node (lf 18143888236565) (lf 936859781019861066) (lf 18143888236565) (lf 18143888236565)) (lf 6510223437) (lf 3457353) (lf 85769960456220)) (node (node (lf 88859811084653856798556166) (lf 7305631310497920057364) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 122610177917086) (lf 3489857543) (lf 112158642372648))) (node (node (node (lf 79174032212100) (lf 100063611977782) (lf 79174032212100) (lf 79174032212100)) (node (lf 11585104749883086422042) (lf 999890383050309670) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1007715) (lf 102262634921995)) (node (node (lf 14161191059) (lf 981896877006602316) (lf 14161191059) (lf 14161191059)) (lf 48933166948361) (lf 3227925) (lf 100060390408216)) (node (node (lf 1302559) (lf 738665111585325064) (lf 1302559) (lf 1302559)) (lf 14161584277) (lf 3440993) (lf 85767678918684)) (node (node (lf 1433771) (lf 1044923084546768918) (lf 1433771) (lf 1433771)) (lf 6778806307) (lf 85765396856843) (lf 102259413696564)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119852807929908) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879702699) (lf 891813891624452122) (lf 11879702699) (lf 11879702699)) (lf 1892455) (lf 100059182432267)) (node (node (lf 13758505101) (lf 102261024538682) (lf 13758505101) (lf 13758505101)) (node (lf 12819308705) (lf 122058139484248) (lf 12819308705) (lf 12819308705)) (lf 8121147447) (lf 9060728918)) (node (node (lf 819742003734659206) (lf 126452293746774) (lf 819742003734659206) (lf 819742003734659206)) (lf 112713566560397) (lf 3162411) (lf 6443155480)) (node (node (lf 53328528777241) (lf 936823495189987336) (lf 53328528777241) (lf 53328528777241)) (lf 66526426767385) (lf 3424627) (lf 85769960816668))) (node (node (node (lf 1409359877) (lf 125352782102580) (lf 1409359877) (lf 1409359877)) (node (lf 3557187603) (lf 936836689329520672) (lf 3557187603) (lf 3557187603)) (lf 1908964) (lf 8053489671)) (node (node (lf 1695879) (lf 112155958018120) (lf 1695879) (lf 1695879)) (node (lf 1613893) (lf 999907975236354118) (lf 1613893) (lf 1613893)) (lf 1007725) (lf 125352379449355)) (node (node (lf 120407194837147) (lf 1035953267077333092) (lf 120407194837147) (lf 120407194837147)) (lf 14966989007) (lf 3522871) (lf 85766739132444)) (node (node (lf 11476983971) (lf 999900281742016524) (lf 11476983971) (lf 11476983971)) (lf 6241869853) (lf 3506557) (lf 918836583665713192))) (node (node (node (lf 73735) (lf 8043699250522946633782) (lf 73735) (lf 73735)) (node (lf 135802102669463) (lf 7305703377987562766374) (lf 135802102669463) (lf 135802102669463)) (lf 16040911055) (lf 1026920777309929483)) (node (node (lf 14026940557) (lf 125351037239368) (lf 14026940557) (lf 14026940557)) (lf 113263053914246) (lf 3260681) (lf 125351036780568)) (node (node (lf 18143888187405) (lf 828743704423596040) (lf 18143888187405) (lf 18143888187405)) (lf 114912791199888) (lf 3440973) (lf 8043600157037493141532)) (node (node (lf 1035923583015338118) (lf 101165002588180) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 122610177917086) (lf 102263641554968) (lf 119853210615848))) (node (node (node (lf 9664798852) (lf 100064014827574) (lf 9664798852) (lf 9664798852)) (node (lf 104466155454634) (lf 7674737340853250474026) (lf 104466155454634) (lf 104466155454634)) (lf 679987) (lf 9060401224)) (node (node (lf 14161240211) (lf 112158642536524) (lf 14161240211) (lf 14161240211)) (lf 12175256455500754599946) (lf 3293463) (lf 918836583665713176)) (node (node (lf 4228112411) (lf 8191102041038283653128) (lf 4228112411) (lf 4228112411)) (lf 14094467220) (lf 3424613) (lf 85769960620060)) (node (node (lf 12550791339) (lf 792716003695263766) (lf 12550791339) (lf 12550791339)) (lf 15369789603) (lf 85770967646236) (lf 102263037575220)))) (node (node (node (node (lf 1335429) (lf 8053768244) (lf 1335429) (lf 1335429)) (node (lf 16040452267) (lf 7674755346455666966554) (lf 16040452267) (lf 16040452267)) (lf 131407277777123) (lf 112155286732811)) (node (node (lf 13758603405) (lf 8412697184591615311930) (lf 13758603405) (lf 13758603405)) (node (lf 1515681) (lf 7674737351848366751806) (lf 1515681) (lf 1515681)) (lf 7986798679) (lf 1026940568519524363)) (node (node (lf 18143619768329) (lf 119854821277786) (lf 18143619768329) (lf 18143619768329)) (lf 112713499443340) (lf 3309867) (lf 1026940568519524376)) (node (node (lf 10805829789) (lf 127552476348424) (lf 10805829789) (lf 10805829789)) (lf 104576584825608357357961290) (lf 3424633) (lf 1026906485403975708))) (node (node (node (lf 2483134469) (lf 837769591081353270) (lf 2483134469) (lf 2483134469)) (node (lf 12282388627) (lf 747687704002871332) (lf 12282388627) (lf 12282388627)) (lf 15973761194) (lf 8456142855)) (node (node (lf 1140957193) (lf 112158239719496) (lf 1140957193) (lf 1140957193)) (node (lf 13758931139) (lf 127557308186704) (lf 13758931139) (lf 13758931139)) (lf 14093884496544902529118) (lf 126453166309478)) (node (node (lf 120409073901723) (lf 936831193717538838) (lf 120409073901723) (lf 120409073901723)) (lf 16040714443) (lf 3473723) (lf 85769960357916)) (node (node (lf 10773348921001831055364) (lf 7674737324360576057356) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 1826911) (lf 3408255) (lf 112155286896680))) (node (node (node (lf 1122439) (lf 100062001283126) (lf 1122439) (lf 1122439)) (node (lf 9076653869361651925142) (lf 891813892429758502) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7449747505) (lf 102263641784378)) (node (node (lf 14027071633) (lf 1035953265466703944) (lf 14027071633) (lf 14027071633)) (lf 44535120453701) (lf 3244301) (lf 4832264216)) (node (node (lf 88521223397525) (lf 828744803935240200) (lf 88521223397525) (lf 88521223397525)) (lf 14027423888) (lf 3359067) (lf 837755297430192156)) (node (node (lf 26940786663433) (lf 8191246162823429537812) (lf 26940786663433) (lf 26940786663433)) (lf 12986944728738600517712) (lf 9060483096) (lf 8456503336))) (node (node (node (lf 352267) (lf 102261024423994) (lf 352267) (lf 352267)) (node (lf 1564735) (lf 891809489148756016) (lf 1564735) (lf 1564735)) (lf 2023603) (lf 125353654517832)) (node (node (lf 29139004465157) (lf 1035940072535146572) (lf 29139004465157) (lf 29139004465157)) (lf 13758980291) (lf 3440925) (lf 1026922976333217816)) (node (node (lf 6375858207) (lf 1044931879700398088) (lf 6375858207) (lf 6375858207)) (lf 47834326425623) (lf 3359079) (lf 8412634117704157593628)) (node (node (lf 11879620749) (lf 127555698081814) (lf 11879620749) (lf 11879620749)) (lf 1859779) (lf 3489988619) (lf 6443040820)))) (node (node (node (node (lf 1597575) (lf 119854821228596) (lf 1597575) (lf 1597575)) (node (lf 3288719401) (lf 7305658338692754096160) (lf 3288719401) (lf 3288719401)) (lf 9076870068535266394310) (lf 119855827861556)) (node (node (lf 1187975) (lf 1035930175722487866) (lf 1187975) (lf 1187975)) (node (lf 5033746499) (lf 8191246189211708604484) (lf 5033746499) (lf 5033746499)) (lf 16577773750) (lf 119856096542810)) (node (node (lf 48929945329673) (lf 1035947769116541018) (lf 48929945329673) (lf 48929945329673)) (lf 6376005711) (lf 3375413) (lf 8053850136)) (node (node (lf 2885984291) (lf 7305604284502109274124) (lf 2885984291) (lf 2885984291)) (lf 104576584825607806998102042) (lf 3539321) (lf 112155286732840))) (node (node (node (lf 13221568645) (lf 100061330079798) (lf 13221568645) (lf 13221568645)) (node (lf 1387172460461703188) (lf 1044931881579446308) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 893029) (lf 837769590141796363)) (node (node (lf 2214731785) (lf 125351037157448) (lf 2214731785) (lf 2214731785)) (lf 13758931077) (lf 3318163) (lf 85764591550488)) (node (node (lf 8043618172539944263818) (lf 936836691678330912) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 1712209) (lf 3547567) (lf 981870486713958428)) (node (node (lf 1368103) (lf 8191291194421656813580) (lf 1368103) (lf 1368103)) (lf 69825498701903) (lf 9060401163) (lf 8456306728))) (node (node (node (lf 40134926082057) (lf 8412697182392592056374) (lf 40134926082057) (lf 40134926082057)) (node (lf 1515702) (lf 891803991590617126) (lf 1515702) (lf 1515702)) (lf 1007735) (lf 102263910301754)) (node (node (lf 1812127763) (lf 1026932871938097228) (lf 1812127763) (lf 1812127763)) (lf 44535120453641) (lf 3260687) (lf 6442876952)) (node (node (lf 87971467575444) (lf 8191029983444245594120) (lf 87971467575444) (lf 87971467575444)) (lf 1728707) (lf 3539291) (lf 8486340029205837201436)) (node (node (lf 1400875) (lf 127553281654804) (lf 1400875) (lf 1400875)) (lf 12986944727638820388896) (lf 9060679704) (lf 918834384642424884))) (node (node (node (lf 1400971) (lf 102263037689914) (lf 1400971) (lf 1400971)) (node (lf 69823216672815) (lf 999895880608448560) (lf 69823216672815) (lf 69823216672815)) (lf 135255098540210) (lf 9329164360)) (node (node (lf 10537312389) (lf 119855223881814) (lf 10537312389) (lf 10537312389)) (lf 14698504387) (lf 3211553) (lf 5771952152)) (node (node (lf 12819095707) (lf 127555697967112) (lf 12819095707) (lf 12819095707)) (lf 66526963769431) (lf 3285391) (lf 1026906483659030556)) (node (node (lf 11812503692) (lf 7674755344256643710998) (lf 11812503692) (lf 11812503692)) (lf 13134604257418382426148) (lf 9328721960) (lf 8456306740))))) (node (node (node (node (node (lf 548869) (lf 1035940071326974004) (lf 548869) (lf 548869)) (node (lf 3154468903) (lf 7305631313796454940698) (lf 3154468903) (lf 3154468903)) (lf 127558718603428) (lf 8053391367)) (node (node (lf 9887797105876965343236) (lf 918836586618650682) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12819325087) (lf 127556637884486) (lf 12819325087) (lf 12819325087)) (lf 8523817079) (lf 126452897726550)) (node (node (lf 84023517438318590189256710) (lf 125352379449430) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 100344827939109294114947084) (lf 3260711) (lf 1026932871938015256)) (node (node (lf 1318945) (lf 7674737322161552801800) (lf 1318945) (lf 1318945)) (lf 66526963769417) (lf 3457393) (lf 981870489130188828))) (node (node (node (lf 7158066364012550996100) (lf 8456503348) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466419) (lf 127555698163744) (lf 1466419) (lf 1466419)) (lf 15638249700) (lf 125351036878859)) (node (node (lf 1433739) (lf 1026922978078392378) (lf 1433739) (lf 1433739)) (node (lf 13624729795) (lf 936857580050448454) (lf 13624729795) (lf 13624729795)) (lf 1040507) (lf 8053850123)) (node (node (lf 85232590831888008332066826) (lf 126451891093600) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 7449862223) (lf 3522869) (lf 85765396955164)) (node (node (lf 11476967587) (lf 7305703363693911605260) (lf 11476967587) (lf 11476967587)) (lf 120410617757850) (lf 3416479) (lf 918834384642424872))) (node (node (node (lf 13221666949) (lf 100063611781174) (lf 13221666949) (lf 13221666949)) (node (lf 11437512784544503578662) (lf 891802892078989348) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 8523735119) (lf 981884783385329718)) (node (node (lf 9731940489) (lf 1026940568519524424) (lf 9731940489) (lf 9731940489)) (lf 98530627489893313900199942) (lf 3178761) (lf 5771690008)) (node (node (lf 18143888236557) (lf 999913474338046032) (lf 18143888236557) (lf 18143888236557)) (lf 6510223433) (lf 3342667) (lf 85770363109404)) (node (node (lf 88859811120685952352403462) (lf 7674584206371291693076) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 14967062686) (lf 9060122648) (lf 6443155496))) (node (node (node (lf 79174032212100) (lf 100064014630966) (lf 79174032212100) (lf 79174032212100)) (node (lf 94905178124557991190806554) (lf 7305703380186586021930) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1007667) (lf 102263642112058)) (node (node (lf 10403111059) (lf 981896877409255500) (lf 10403111059) (lf 10403111059)) (lf 48933703852041) (lf 3162391) (lf 100062001020952)) (node (node (lf 2214846487) (lf 1044925282630533128) (lf 2214846487) (lf 2214846487)) (lf 1720516) (lf 3490145) (lf 85768350007324)) (node (node (lf 12550758563) (lf 7305658333195195957270) (lf 12550758563) (lf 12550758563)) (lf 15504023779) (lf 837755296490422283) (lf 918836583665713204)))) (node (node (node (node (lf 1106053) (lf 6443155508) (lf 1106053) (lf 1106053)) (node (lf 11879702695) (lf 7305793443383040573466) (lf 11879702695) (lf 11879702695)) (lf 61029808136231) (lf 102258474123275)) (node (node (lf 10537246853) (lf 1026922976333447226) (lf 10537246853) (lf 10537246853)) (node (lf 1564849) (lf 15570763864) (lf 1564849) (lf 1564849)) (lf 8523800679) (lf 8456421387)) (node (node (lf 18143619768341) (lf 8456699990) (lf 18143619768341) (lf 18143619768341)) (lf 114912724033677) (lf 3195179) (lf 8053768216)) (node (node (lf 53328528777233) (lf 8191291192222633558024) (lf 53328528777233) (lf 53328528777233)) (lf 1794139) (lf 3252619) (lf 85770363469852))) (node (node (node (lf 2483101701) (lf 126451891093556) (lf 2483101701) (lf 2483101701)) (node (lf 3959873587) (lf 999887084515426336) (lf 3959873587) (lf 3959873587)) (lf 16040878251) (lf 9060679732)) (node (node (lf 1433759) (lf 112156629106760) (lf 1433759) (lf 1433759)) (node (lf 55530236715075) (lf 127556637098054) (lf 55530236715075) (lf 55530236715075)) (lf 893021) (lf 125353654681700)) (node (node (lf 102814874558611) (lf 125352782266468) (lf 102814874558611) (lf 102814874558611)) (lf 16040730831) (lf 3359035) (lf 918820090991149084)) (node (node (lf 8338730055520019054755) (lf 127555697999884) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 6510321741) (lf 3539325) (lf 981886979388424232))) (node (node (node (lf 188423) (lf 918834385984782390) (lf 188423) (lf 188423)) (node (lf 105015642841255) (lf 7674638259462424887334) (lf 105015642841255) (lf 105015642841255)) (lf 16040911023) (lf 100063611633675)) (node (node (lf 10805715081) (lf 126450683084872) (lf 10805715081) (lf 10805715081)) (lf 126457193447558) (lf 3293449) (lf 126450682626072)) (node (node (lf 85837127537679366701088780) (lf 7305577260705321746440) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 114912791199888) (lf 3457357) (lf 819740900531290140)) (node (node (lf 1035927981531652230) (lf 7674728321559367811092) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 53332690051153) (lf 9060286488) (lf 119854821228584))) (node (node (node (lf 1138699) (lf 918836583665827898) (lf 1138699) (lf 1138699)) (node (lf 104466155454618) (lf 7305766433879904206896) (lf 104466155454618) (lf 104466155454618)) (lf 111830139851395718072385586) (lf 5771952139)) (node (node (lf 1220629) (lf 8486529206778466173004) (lf 1220629) (lf 1220629)) (lf 120410416455883) (lf 3277083) (lf 102260353220632)) (node (node (lf 6375596059) (lf 1044926382142177288) (lf 6375596059) (lf 6375596059)) (lf 1605780) (lf 3457381) (lf 85770363273244)) (node (node (lf 12550758563) (lf 891813891356016662) (lf 12550758563) (lf 12550758563)) (lf 1892579) (lf 85769960259595) (lf 112155286896692)))) (node (node (node (node (lf 1597573) (lf 8456421428) (lf 1597573) (lf 1597573)) (node (lf 16040452263) (lf 8191291202118238208026) (lf 16040452263) (lf 16040452263)) (lf 135805726957799) (lf 112159514787892)) (node (node (lf 7526974222789667537028) (lf 981886981401952314) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1450145) (lf 1044943977952362558) (lf 1450145) (lf 1450145)) (lf 7986798647) (lf 1035947770123173978)) (node (node (lf 48930482233367) (lf 119855223930970) (lf 48930482233367) (lf 48930482233367)) (lf 114362968211596) (lf 3178801) (lf 119854821228568)) (node (node (lf 10805813393) (lf 7305586270103599759372) (lf 10805813393) (lf 10805813393)) (lf 104576584825608357357961242) (lf 3449251) (lf 1035913684256079900))) (node (node (node (lf 4630814725) (lf 7527109351664846848054) (lf 4630814725) (lf 4630814725)) (node (lf 12550824099) (lf 1044926384021225508) (lf 12550824099) (lf 12550824099)) (lf 15973564586) (lf 9060728884)) (node (node (lf 2214731789) (lf 112158642372680) (lf 2214731789) (lf 2214731789)) (node (lf 125907840311491) (lf 127558247759960) (lf 125907840311491) (lf 125907840311491)) (lf 14093884496544902529086) (lf 126452293746699)) (node (node (lf 120409073868947) (lf 936831194120192022) (lf 120409073868947) (lf 120409073868947)) (lf 14966972615) (lf 3522875) (lf 85770363011100)) (node (node (lf 15369281699) (lf 891789697939456012) (lf 15369281699) (lf 15369281699)) (lf 53332690034775) (lf 3441023) (lf 5771952168))) (node (node (node (lf 1237127) (lf 100063611895862) (lf 1237127) (lf 1237127)) (node (lf 9076626847213796245654) (lf 936849888703545382) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 202317522370640) (lf 102260353220619)) (node (node (lf 14027202705) (lf 125352379449416) (lf 14027202705) (lf 14027202705)) (lf 48933166964805) (lf 3162383) (lf 112155286732824)) (node (node (lf 88521223397517) (lf 7305586267904576503816) (lf 88521223397517) (lf 88521223397517)) (lf 1728595) (lf 3391835) (lf 7527109337371195686940)) (node (node (lf 26940786647049) (lf 936830092259754004) (lf 26940786647049) (lf 26940786647049)) (lf 12986944728738600517664) (lf 126452897726488) (lf 126451891093544))) (node (node (node (lf 614411) (lf 1026922976333332538) (lf 614411) (lf 614411)) (node (lf 69823216705591) (lf 8191246178216592326704) (lf 69823216705591) (lf 69823216705591)) (lf 1859795) (lf 9060679752)) (node (node (lf 10182728842672787832836) (lf 112158642733132) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 14698520779) (lf 3490077) (lf 102262634922008)) (node (node (lf 10805829787) (lf 891813890416492552) (lf 10805829787) (lf 10805829787)) (lf 52232641372183) (lf 3408231) (lf 8486421093999130017820)) (node (node (lf 11812552868) (lf 7674737329858134196246) (lf 11812552868) (lf 11812552868)) (lf 1859747) (lf 100059182333959) (lf 125351037042740)))) (node (node (node (node (lf 1335435) (lf 119855223881780) (lf 1335435) (lf 1335435)) (node (lf 3288670225) (lf 8191102054232423186464) (lf 3288670225) (lf 3288670225)) (lf 9076843046387410583718) (lf 119852807651339)) (node (node (lf 1302673) (lf 102262635233338) (lf 1302673) (lf 1302673)) (node (lf 13356277955) (lf 1044943978355015748) (lf 13356277955) (lf 13356277955)) (lf 1693419988264583256) (lf 119855828156506)) (node (node (lf 48930482233353) (lf 119855224127578) (lf 48930482233353) (lf 48930482233353)) (lf 7449747535) (lf 3391797) (lf 8456503320)) (node (node (lf 2886000675) (lf 7305631306099873546252) (lf 2886000675) (lf 2886000675)) (lf 122610245001371) (lf 3187075) (lf 119852807651368))) (node (node (node (lf 10000375941) (lf 981884780365283382) (lf 10000375941) (lf 10000375941)) (node (lf 11363716796102272647188) (lf 891813892295540772) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 893005) (lf 100060390408199)) (node (node (lf 3288473609) (lf 126450683002952) (lf 3288473609) (lf 3288473609)) (lf 125907840311429) (lf 3449251) (lf 85765396856856)) (node (node (lf 8043618171440365453450) (lf 936853183950094398) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 5436465225) (lf 3162439) (lf 85768349843484)) (node (node (lf 30239321546787) (lf 828744804740546580) (lf 30239321546787) (lf 30239321546787)) (lf 69825498701855) (lf 9060483083) (lf 981896874993221672))) (node (node (node (lf 79790579942186610048679940) (lf 981884782378696758) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1531963) (lf 8191246172719034187814) (lf 1531963) (lf 1531963)) (lf 974947) (lf 1026922976333217803)) (node (node (lf 3422740499) (lf 112158239801420) (lf 3422740499) (lf 3422740499)) (lf 48933166964745) (lf 3293455) (lf 125351036878872)) (node (node (lf 87971467575436) (lf 1044917586049024008) (lf 87971467575436) (lf 87971467575436)) (lf 1728659) (lf 3318163) (lf 837755300651417628)) (node (node (lf 10994520702000933650442) (lf 7305604289999667413014) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 1859683) (lf 9329115160) (lf 100062001020980))) (node (node (node (lf 1663115) (lf 8043699252721969889338) (lf 1663115) (lf 1663115)) (node (lf 69823216672799) (lf 104465953390654) (lf 69823216672799) (lf 69823216672799)) (lf 991349) (lf 112158239719435)) (node (node (lf 85771907383428) (lf 125351037239382) (lf 85771907383428) (lf 85771907383428)) (lf 8043708269824413548682) (lf 3244321) (lf 6443040792)) (node (node (lf 14966579355) (lf 855758701897170952) (lf 14966579355) (lf 14966579355)) (lf 53332287348761) (lf 3309935) (lf 85769960734748)) (node (node (lf 3288719403) (lf 936831191771381782) (lf 3288719403) (lf 3288719403)) (lf 13134604253569890156580) (lf 112159246352424) (lf 112155958018100))))) (node (node (node (node (node (lf 286739) (lf 112158239719476) (lf 286739) (lf 286739)) (node (lf 4228243495) (lf 7305658335394219212826) (lf 4228243495) (lf 4228243495)) (lf 125909249589412) (lf 9060679720)) (node (node (lf 10537279629) (lf 918836587021303866) (lf 10537279629) (lf 10537279629)) (node (lf 12819292319) (lf 114361558040656) (lf 12819292319) (lf 12819292319)) (lf 8121147495) (lf 126450683002891)) (node (node (lf 86871553228934) (lf 125352782102614) (lf 86871553228934) (lf 86871553228934)) (lf 100344827939109294114897932) (lf 3309863) (lf 112158239719448)) (node (node (lf 53328528793629) (lf 891787498916200456) (lf 53328528793629) (lf 53328528793629)) (lf 53332287234073) (lf 3482023) (lf 1026906483659112476))) (node (node (node (lf 1089541) (lf 1035953265466703924) (lf 1089541) (lf 1089541)) (node (lf 3691421747) (lf 891800693055733792) (lf 3691421747) (lf 3691421747)) (lf 15638249700) (lf 126452897726516)) (node (node (lf 1695883) (lf 1035930176930496570) (lf 1695883) (lf 1695883)) (node (lf 14161600707) (lf 8191291226307494019142) (lf 14161600707) (lf 14161600707)) (lf 1007707) (lf 9060728928)) (node (node (lf 87421711769747) (lf 8456700000) (lf 87421711769747) (lf 87421711769747)) (lf 14027448523) (lf 3359031) (lf 819740897712603164)) (node (node (lf 12013838499) (lf 891813890684928012) (lf 12013838499) (lf 12013838499)) (lf 6510321755) (lf 3441021) (lf 100062001020968))) (node (node (node (lf 13221798021) (lf 100064014434358) (lf 13221798021) (lf 13221798021)) (node (lf 11437512784544503578646) (lf 936838888352776228) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 8523735087) (lf 100064618610742)) (node (node (lf 10805715085) (lf 119854821228616) (lf 10805715085) (lf 10805715085)) (lf 98531217785703672605851654) (lf 3211529) (lf 119852807553048)) (node (node (lf 15944730714125) (lf 999913474740699216) (lf 15944730714125) (lf 15944730714125)) (lf 5436416017) (lf 3375437) (lf 819740898920677404)) (node (node (lf 127005875298467) (lf 7674593213570546450452) (lf 127005875298467) (lf 127005875298467)) (lf 122610177917086) (lf 9328558104) (lf 8053768232))) (node (node (node (lf 9195012228) (lf 1026920778652483638) (lf 9195012228) (lf 9195012228)) (node (lf 105015911211163) (lf 127555698245674) (lf 105015911211163) (lf 105015911211163)) (lf 811091) (lf 102263037575179)) (node (node (lf 14161207443) (lf 1026932871938179148) (lf 14161207443) (lf 14161207443)) (lf 12101460473106039078920) (lf 3227927) (lf 100063611633688)) (node (node (lf 6375612447) (lf 7305658325498614562824) (lf 6375612447) (lf 6375612447)) (lf 1720468) (lf 3514795) (lf 1026906483658915868)) (node (node (lf 1400995) (lf 8191102048734865047574) (lf 1400995) (lf 1400995)) (lf 1876195) (lf 85770967367708) (lf 102261024309300)))) (node (node (node (node (lf 1138821) (lf 125351037157428) (lf 1138821) (lf 1138821)) (node (lf 16040468655) (lf 7453376403172240179226) (lf 16040468655) (lf 16040468655)) (lf 13208400242012121219142) (lf 4832264203)) (node (node (lf 112710479093893) (lf 102262635151418) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416589985) (lf 127558248497246) (lf 12416589985) (lf 12416589985)) (lf 8523800663) (lf 9329164374)) (node (node (lf 13745439023113) (lf 1026940568519573594) (lf 13745439023113) (lf 13745439023113)) (lf 114362968260804) (lf 3244331) (lf 8456421400)) (node (node (lf 10625473221738958618640) (lf 1044949471886704648) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 52233044189211) (lf 3375481) (lf 8486529180390187106332))) (node (node (node (lf 4630585349) (lf 126452293746740) (lf 4630585349) (lf 4630585349)) (node (lf 12550856883) (lf 127554086961184) (lf 12550856883) (lf 12550856883)) (lf 16040681643) (lf 8053489675)) (node (node (lf 1695903) (lf 1026932871938015304) (lf 1695903) (lf 1695903)) (node (lf 55530505183301) (lf 127556905533514) (lf 55530505183301) (lf 55530505183301)) (lf 1711434936395595868) (lf 125352782102539)) (node (node (lf 120407060603027) (lf 126452293894246) (lf 120407060603027) (lf 120407060603027)) (lf 13893198023) (lf 3391803) (lf 981870486713860124)) (node (node (lf 1351717) (lf 7305766414088694906892) (lf 1351717) (lf 1351717)) (lf 6510321693) (lf 3359103) (lf 102261024309288))) (node (node (node (lf 319495) (lf 918834387595395126) (lf 319495) (lf 319495)) (node (lf 7010591510958326464662) (lf 792724799788285990) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 131407076245678) (lf 100064618856502)) (node (node (lf 11879456905) (lf 8053850184) (lf 11879456905) (lf 11879456905)) (lf 126457663250566) (lf 3178765) (lf 8053391384)) (node (node (lf 10478164982626875818004) (lf 7674512142180183867400) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 114912791199888) (lf 3490125) (lf 8486322014807327686684)) (node (node (lf 26940786663461) (lf 7674737328758622568468) (lf 26940786663461) (lf 26940786663461)) (lf 53332690018385) (lf 9060401176) (lf 119855223881768))) (node (node (node (lf 106507) (lf 102260353335354) (lf 106507) (lf 106507)) (node (lf 104466155389082) (lf 7453376415266868084784) (lf 104466155389082) (lf 104466155389082)) (lf 2023651) (lf 9328836680)) (node (node (lf 29139004465171) (lf 1026932873280389196) (lf 29139004465171) (lf 29139004465171)) (lf 13893214411) (lf 3293467) (lf 981886979388424216)) (node (node (lf 4228112407) (lf 7305703361494888349704) (lf 4228112407) (lf 4228112407)) (lf 52232775720983) (lf 3506533) (lf 8043699236229295472668)) (node (node (lf 11879669901) (lf 101165136805910) (lf 11879669901) (lf 11879669901)) (lf 15504007363) (lf 3489988615) (lf 5771952180)))) (node (node (node (node (lf 1204359) (lf 119853210615860) (lf 1204359) (lf 1204359)) (node (lf 16040583343) (lf 999883785980543002) (lf 16040583343) (lf 16040583343)) (lf 131407277777095) (lf 9060401204)) (node (node (lf 81605370723245044590002182) (lf 981886981804605498) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 104465954111648) (lf 7674737355146901635140) (lf 104465954111648) (lf 104465954111648)) (lf 7986667575) (lf 1035947767908483083)) (node (node (lf 48929945346057) (lf 1026940569861783642) (lf 48929945346057) (lf 48929945346057)) (lf 5436465227) (lf 3211569) (lf 119855223881752)) (node (node (lf 88521290514576) (lf 7674521151578461880332) (lf 88521290514576) (lf 88521290514576)) (lf 104576584825608357357895706) (lf 3473785) (lf 100059182432296))) (node (node (node (lf 9463472261) (lf 837769592691966006) (lf 9463472261) (lf 9463472261)) (node (lf 12550824083) (lf 7305703376888051138596) (lf 12550824083) (lf 12550824083)) (lf 15168258218) (lf 8456142859)) (node (node (lf 3288473613) (lf 119852807929928) (lf 3288473613) (lf 3288473613)) (lf 15369543875) (lf 14093884496544902398014) (lf 8456699915)) (node (node (lf 6862900449933387776138) (lf 936833392740794394) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 16040714439) (lf 3309887) (lf 85766739230748)) (node (node (lf 15369281669) (lf 8191246158425383026700) (lf 15369281669) (lf 15369281669)) (lf 69825498701915) (lf 3473791) (lf 6443040808))) (node (node (node (lf 1368199) (lf 100064014549046) (lf 1368199) (lf 1368199)) (node (lf 9076653869361651826838) (lf 101166210547750) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 202317522370608) (lf 981886979388424199)) (node (node (lf 1204243) (lf 125352782102600) (lf 1204243) (lf 1204243)) (lf 40136939708425) (lf 3211535) (lf 5771788312)) (node (node (lf 86322065875085) (lf 7674521149379438624776) (lf 86322065875085) (lf 86322065875085)) (lf 6107619411) (lf 3440987) (lf 8043618171436002656284)) (node (node (lf 1333088032240467976) (lf 1044949472692011028) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 12986944728738600452128) (lf 126450682494987) (lf 8456699944))) (node (node (node (lf 1155211) (lf 1035930175722291258) (lf 1155211) (lf 1155211)) (node (lf 69823216705583) (lf 1044943977012838448) (lf 69823216705583) (lf 69823216705583)) (lf 1859763) (lf 9329115208)) (node (node (lf 10182836929063844724740) (lf 1026940568519524438) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 13893198019) (lf 3522845) (lf 102263037575192)) (node (node (lf 14966595743) (lf 936849886690279432) (lf 14966595743) (lf 14966595743)) (lf 103367511432038939215151126) (lf 3424615) (lf 918820093944234012)) (node (node (lf 11812552844) (lf 891795195497594902) (lf 11812552844) (lf 11812552844)) (lf 1876069) (lf 100059182333963) (lf 126450682888244)))) (node (node (node (node (lf 1335443) (lf 125351037239348) (lf 1335443) (lf 1335443)) (node (lf 1369121227842846736) (lf 7305703374689027883040) (lf 1369121227842846736) (lf 1369121227842846736)) (lf 9076870067985174806694) (lf 6442876935)) (node (node (lf 1433745) (lf 102263037886522) (lf 1433745) (lf 1433745)) (node (lf 13624713411) (lf 936856480538820676) (lf 13624713411) (lf 13624713411)) (lf 206716307161204) (lf 125351037239307)) (node (node (lf 1269787) (lf 1035953265466703968) (lf 1269787) (lf 1269787)) (lf 6375989323) (lf 3424565) (lf 125352379449368)) (node (node (lf 3422871587) (lf 7305658327697637818380) (lf 3422871587) (lf 3422871587)) (lf 122060489244874) (lf 3219847) (lf 6442876968))) (node (node (node (lf 11074117765) (lf 100062001168438) (lf 11074117765) (lf 11074117765)) (node (lf 1387172460461588500) (lf 936849888569327652) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 7315693645) (lf 100060390408203)) (node (node (lf 5435957257) (lf 8053768264) (lf 5435957257) (lf 5435957257)) (lf 15369543813) (lf 3482023) (lf 85769960259608)) (node (node (lf 8043618172539877081226) (lf 936857581996605510) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 53331750395977) (lf 3227975) (lf 1026906483658752028)) (node (node (lf 56628540153895) (lf 7674521155976508391444) (lf 56628540153895) (lf 56628540153895)) (lf 69825364451415) (lf 85770966892568) (lf 112156629106728))) (node (node (node (lf 79791760533807327459983364) (lf 981884782781349942) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11585104751532957909034) (lf 1044943976341749798) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 974931) (lf 1035930177937129530)) (node (node (lf 10134659219) (lf 981896875395989580) (lf 10134659219) (lf 10134659219)) (lf 48933703852101) (lf 3326223) (lf 8053489688)) (node (node (lf 86321998758028) (lf 720650713075810312) (lf 86321998758028) (lf 86321998758028)) (lf 14698569923) (lf 3375457) (lf 837755301054070812)) (node (node (lf 1342097980609806346) (lf 7674539171474529533974) (lf 1342097980609806346) (lf 1342097980609806346)) (lf 6913040483) (lf 9060728856) (lf 100063611633716))) (node (node (node (lf 1155085) (lf 918836585008037946) (lf 1155085) (lf 1155085)) (node (lf 11732412989545260630046) (lf 936857586492899398) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 958565) (lf 112159515148364)) (node (node (lf 47830433718291) (lf 8053850198) (lf 47830433718291) (lf 47830433718291)) (lf 1679437) (lf 3195173) (lf 125351037042712)) (node (node (lf 12819095703) (lf 7305793433487435923464) (lf 12819095703) (lf 12819095703)) (lf 66526426882121) (lf 3375473) (lf 981870487116922908)) (node (node (lf 3288719399) (lf 8191291199919214952470) (lf 3288719399) (lf 3288719399)) (lf 13134604257418382180388) (lf 112155286634507) (lf 981896874993221684))))))
set_option maxRecDepth 524288 in
private def p18055 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1382269c43b0a91066e0cd802d03be136402e42a389a6138c07a42a185460a8423d45ab8a4e146a2d2c5a90aca0f4a28bc1ff039e02de05b80330a2d095e2a785a8849f093c23982568a2f01bc28b44cf80de133a261c4a5098514b6245852c8b47059458d459f894a2b22275c16509d500a603780288b3b12a4598459589522cd22c6c4a5161d161e2528afc80bb012c02e405f8096017a1cdc4a707350e5e25383968727129c1c943fd88fe0ff20e0c04f03810216037808483bf01cc0ef412580e20492040c06f01010b1602882c48593014416441c5809e07120e1c04f03850416026810482070134081408380de020a2bec343157508f6240823c8477120411d423f890208fa11cc48104710bae03a82ea893f11f424f44b3894a12ca12fc4a904bd0e662538398872b129c1ca4577894e2b32132c4a904c9098e254826284c312a413044a388fa128a25ac4a509690ffe23f83fe87f311fc1fc43fb88fe0fea2a9c5950aa515ae2ca85768acf16542b545498b4a168a29dc5a50a9113c62d284f089c7163427144d58b3a135229ac53b0a69149629d852489ef14ec27b45658ace15922acc5670ab1153e2b3854e89eb159c27a45798b0e15e22a6c5870a99150e2c385428adb161c2b6446d8b6211b22b9c5b10ae515762ae857c89ff167c27f44af8b5a12ba2d4c5ab095d168e2d184ae8b4f16a425745898b4e12ba236c58908d9151605d804b0a89141602785049623120459b4ae5894e2cf225bc4a5096d2b5e0698ad685fb01f417e41c980ae07220e5c0570395073602b81cc82170154085406980a601a204ac0770129041e02a8106827301e409c413780f204da09ec07902790b3602c82cc859f01641674ad9854a2b62270c4c70b3e138407a45459692017229ec3f3004914e605e8b2a85a3016416844ed95ca0f22165c2cb09d914de2ae85368a3314e42a2451380f205f42874063806e014c031450f81aa0cac05844cf899e0212035c03b00d5141e29e84c48a0b08145884097812e146408240038486000a014c02901091366264850e80c3025c26c84c900c1137e26f809689d7012c089810489cf044c27344d589aa025a0d2c1a503f512e602581d1005a0172001c04b0972157428381c1000e000c58b44b9809613342758b228017002c04b8505097105ae2ae851281bf037c02a8181020d048e0b5807102452d2e0d281f6824709fc09185370aba13ba267c4cf012d135e26b809696932ccc0c74b478992134a59ec3a706ae0ed41ca457b876a248a0eec07303b914be23e8b3c8a23169429744e7809602ec0b2818f0206139c27e42cb8af6144214ec05906520a741654b45808e0daa5a1c49f168312bc2c885a50b452cfe15c84068a13161c284410980aa037c084435386a60f5259ec485093d2cee2d985558b4a15522c9c5950b25137626e809696731204114823a896f123c1dc84b6966f08a411c4b35845a09d413045af8b6216bc580452d88fa08a4130852d0b62163c24f4b31890208a4598450d83be025c282850c8a17167428540398072019a281c58d0a052cce27e84c98b1a1322595c04f03a62caa598c23915ea0982597c5b10a592cb6240823915fe127a595c02b00b913462cf84d08987130c25b4b298b3e1432267c4d50b3a133a593c4d9012d0b1e04b82c709b214fe2c6853e964b036c26d4b2380ba00040814b218072019228bc081043e13442cf8516963f01f458ec3270161136e26d809689cf1634273451989ce163426c44db89b62b8408144bb89761462272c59d09c92c6e026802d0176044c58cc05d0b0b025c2c284c48a031674280453d8b3a14f2282c59f09ad13e6060818f012e161427c413b80f204ea031c0c500c513a6274857b0a092c5e081805d09ca16742624b158b3e1382589c4bb0a0d04fe03c813e962306740e0413f81ca04fa28ac21f012e14542c2c59d09a912fe25f8584961f121425a8ac7958e1272586c059053a0b32585c4b5098716bc26185a18b4212ba584c079027d2b262428ac88a570e141a28ae6898313042954af595ea14b2583c3af03160f52582c08906292c0e090814e9603121457c4aff8b2214762d2851c95f70d641b343d7895e0f5c57d85a2835306a40124afd892212da293c5b10a4d2bee2d2856095f3129425b4af78b5e2bd62d8851a95b708ec28fc4af15b6147a2c5c101048d154e2c5846c8a5316c42a944bd897a14a412345518b621542579c4f315e3165428f4aef832a02240ae4aed892e0df4575c10106ed2ba617a830e8aff129425984550b5e16c42bf4ae7893a158e1e983538b2616542b14349869202841a9406780a6019a1e2c2a507892b9605080af032d2b8e02c82ca95c315ec2744adf814e02ac0124add895e15ac56dc5950b4d06a60d381a908f52b6602c832f0595274e19c80b0938327644e0837113a52b5e195835080cb014c0324ad5841e113a1e2c07d065e0bf21e0c3c5015e0f02569c393095e154c2d885a095a311f424f83fb159f16442b4c5a50ad12b361d38394959711f424284a5083e1104564c49f096a2b1e2c78ac58b6216ba250c47d09120e0c2504ac388fa0e142514ac188fa122c2504abf86b60d740124abd874e129c1da835707252aee21e83ad06052ae655c883b070a214a55cc37b06fe20fa24ec47d09392ade1a0834511d1) (ReplayFast.packedGroup 6 0xb5c4eb85fd068a02ac04d805700320d445308a9f140a291c0e88606816f015c53081ff03a201544fe80a90136044c51581970282056405b89b8940b100459849e198020d14055809b00b228124ebc9d713c128161a88aa493c3300402c8aac93af0b741a280ab01360d4455945fd868a02ac04d85fd06a2275a4cec51d047d17f61a280ab013601642fe8351139d17f61a282d705ba0b144e6842b00ae271c15c8401138a074430385fd09460eb42b1499b88022f8a041c14b0105051e4cd8a05028e26724cdc14b0286266a4e1c05900aa278408789c2980b12142594c0385ea10c2600c38506f21a225ffc09306292ff62c88bfb8a3a08e2151c1b11621020e15180828c8f0d143234bf9874e130a5fbc05900ae014c4b38bf5946207545254bf380b2015c02982d905ca259a1e1c35907852fc60e781d112e12fbe5b48bed976208e22e6c5cd17da1a0c1c3866a97db0df41c086708b9b174c2e683790b9d256e02c805500a626444ad837113112a9e02a80590156026c1a88ab113fe2a9c16e83710cd52fae05580a907912fa602c8a8297cf110c2594973839e25ca265c4cb15d92f9602c805707ca107251ec05900a625d40e88a3c97c7003400c81b8899715442af42c58156026c1a840058996150416d82c5000a017a5f0c179020d00ee01d806686d32afc1b44bdf86160a7c17e4bdd809a05c426e4bdb857e010c2034bd982ba05840708b0897af16442b483f897a710fc5e94bd588d208f25e9c2af07f11486290856d07f61174234849f15fe08f2290c5210b2e08f4230849e97a30bd4189456f8a9e15ba5e7c2ef06212f3607c816097970e9c1db839284af0eb412b857c9793024c0fb49d380fa01ec4e94bc78432115a5d4c48117512f165788238978715441bb4bc1868211525dfc07d00f20e8a5dec10113e12e0e5c183d49777110425a4bb98b22147459c4bb784762ed6292859b09392ece1fd8bb18ada14825d7c22701e208ea5d6c22704752eae23e82750b3d2ea628f8b10974f2bf421a4ba58b2214745884b4388fa2d0a2c5c4970b152e8e03e80790551104e209847a9743169c25f8454973f169c2b683f8801f003c00e81b8973b12a42a444bd897a16d25cdc43d0b512e662608246972314945c844c18982166a5cbc35106212e561148ada8b57122c116823b0b56091a5c9c4a70a912e462cd849e971f08440d581ca834708340d181ca869f0f2404e834e863f01d418f84d4971b081c0b98b26971705ec13381369713123425a4337866e0b3a5b4c43b16d116be2d7858e959f0ffc567849e970f115c5c2c4bf0b2d141e28382c496772cec1ca49eb821e046c4f54b838aca16a204bc04d012d136626c81dc970306740ee4b7f808e00925bec3ef065f126423d408b8446022c0fb410b82f2039408542d1865e0b425bdc281045e09aa5bcc09302c12da61ef83fa96bf15a41fd4b3d8aca16e235ac0e1026d1ac621d85a08d4311d4201469786b20d92168c2a505a105360a686b08d0f024c0fd45d7876e0e9c1ea414d829a16442eb414d8aaa05341b386b500e201d41aa835916f21a5a1cdc3bf073519861ac836a8c5310f42c445e98262057a298c48507ce0bd41cf85310861175e29786b48a6311041d984b2829b14c42f4814d075e1a82298cb3d0d2e0d6407686b5090a175c31485310cc204c41d083b30d0e12842c8858f0a3a2b145af8b6915f12cf607686b500e201d42eb8629167a164428e8555047611ac5bcc39b077e1a1a59ec4a10d0d14c659e853115e22ce25bbc1e904e12dd61d983a096e7121423e84a5168505360a686a096e30f9c2184b3d80e201cc59e4b6f810e05725afc22516bd2da6139826c96b30bd41cf414d829a1ad45ac835916d21a5c3438555076e0dec5b3c56107a52d66076807100de2dbc2f4815109e6164c5ac8b6696df053407686b5090a18a42eb8389093a16442cc851d0aca2ce41e9866107660edc34b8b6d82620e820a6cb5901da1ad4242807100ea12742c8858f09e214742aa8ac5029a0e5c57c8b6d0d2e09cc2f4862916721984098826d044a08ea0a6c55516d2147427880ed0d6a01c403783b3076e0f4434b814d074217a40988629167219825b6c0ed00e201bc0a84b6b876e0e5a5b4c07100ea0d541ac83990d2d2d9e35a8b65890a12725b1c34316c310f41824b5f847618a25aec0fb06d52d6e1f583e900492d661bd868696af0bd45aac359073d2d4e1ac83a096a307a42194b4f895e116c24e4b4d8b4208a45978262969307a41354b3d8c522cde11482628aaf01d40378556966b2d0424e455786860c1227dcae50aae164c24e4265845a09d4132418f831e13ec0404b3380820252598c04303712cae1f684308b3b137429b827e8a0f141c02f4037806e0252282c17901ca04da035c0cf00d5066e0b78243020503de0e9819b040a0674015853901b2131426385010a162c5428281dd0486167407b40eb826e04ec075839e8a7b0fd429e4b2386560f22154c35907490a9e15482a708f5154e2a9855707252c6e1f38402962f0e9c2c44b0f850a02c210bc183042d2bf622789d387da10da27dc4d109f516b619c85ac842f085c4e94acd87ce10da564cb33032113a6114825e838b13a40e24abb818e0d422d8c14101f916b610b844e83fb050407a419b817a07f40cd44e18056)) (q (ReplayFast.packedGroup 6 0x2ac054802b06ea0f2c558402b812e00a408785ce8053025c0148003022225b2014c029058a014c4c583450ba500a60298097021a257c02b896914b603b4162898b051625f4121805700aa0d9c323847108f20962001c08300b2000c16289c68007000c04180970156026c02c8055051e03dc01489eb14e60b945388a77069601640a389a50166015c52582ff0056131c25c899b146d00ae059802b09a20212014c0f70006025c041802b00b2064408780d9005201240a389c503a607fc29c84c5098e140458a899b137206640e1840b00ba0ae4212405d813600340fe809480930164055809b01ea0d2c301402983220364087805900ae00a452f8539098a13940cd828b152900a60c8810f017a0a3c0158059005227140e98539098e134427f899b137201244d982e5136901260cc801b001a021417f81b307ee0b02014c0ab01360d34014899b0b7500a618482ff021e02f4015805d098a131c268899b005207fc0428ad700b201244db89b102e20c7a0c8c0bd0056016402b805513ca27dc0e982e5023627d402e84c709a2051c4ca895105fe02120a3c0ab157503de04b80ed06d903d6301830d1489000e02c8003144203d41488a1e81eb025c041800300b203b402b8a1b03a6270c2e040038106016402a82c50006051c07a816513ea0b944fb40f58106025c08c805900ae015407a8a5913ea29c407b853881eb020c04b8119017600ac02c805700aa0d140c884fd0992138c0de853901ea27920dec05900aa27a407ac0d901e9051e00180830176025c015805901da015c02a8147037a0d141488a5313da0594207816103e628f20dec003058a020c04b805900ae015453f8a5913ea036414489d709cd051e0018083012e04642df40f781b204642704003858a020c04b8119017602a402c805700aa005c0a0814b028603dc52c89f5136628440b2813704ba000c0f981ef148629ac25c8199040a1362001c017015204dc12e805500b227d402b8a5914e2077429c81d300061314549850b17162e0453540f7812e050404181190176016402b805505c2051c07b89ed13ca0a444f481dd0a72074c26684bb043d03de16289c502ca025c0a0801701060b840a381430296046405d8059037a269c14889a503ba074c00189af171603dc4d141bd858a020c04b81bd05221a8a0dec4d503ba026c00680950152005c09c813704ba0b8402c830b073a2a6c1e8831b0b7a06f226ac1dd0152005c0b2813704ba046405d805909aa0cf40de44d580e601d45348a6f04ce074c0018a9083bb016400b81ff040e08145368b8b14c906f60b280d9023202ec01580590092135426b84db098a2ca402e85390b7606f40f881dd14c9051e0a18141023202ec02c809b00ae0154024800d028e281c50589dd141a02540b2830b141e0a4403a8317141214e40ff85848b7725d402c8bf70b47074451b408380b2014c04b8083130e014c02c805512aa04442e74083812e014c02c805512aa261c1b7898901da02ac05483ca806300c405a80828a2f11d41b5440f82262b2402e43cf8b2e128a0e0c19903810686221840e816f122424e40978342015c02a805300322a0416286a3129a025c05b8321131e17344b8898b12b225a406181ff05a60dd44c185bb140a2f744b18b130332073c0e0824312fa0a2c51840b780b2014c02a8985130e25541e7836f0d05025e02c8055012e271405b82e513ea29c41b78600816f016430189c500aa00645528a7313ee0b8418d81d303fe2a6450289b90a2e289c1e885bd0b45025e02b80550032267c16b82dd05b62a7c53089fd14f2281404b80b7148d253e24f8aff0475025e190804902e20dd42dd80bd03a607fc26a8097098a000402e460183a618024a6c059129a253c4e882e5139d253e16e82db13a9253602c8053129e2532540c0ab01360a441a886a294b70b14351c0590d46271e4e382dd05b62a1a4e3ca8105ca29fa4c7c053133e271c16c898e948b2a741718aac933f0b744cf4a3180aa014c4af898b12b20f441ba8682938f014c4c9499f85b62aca016cbb107fd00a64ba80bd00b2015c518899f005a00a45a3805c92eb08640e98bf692e716bc29746a380b2014c4ba897905b225da1ecc5cb07872ed459c41a1834202ac05483c305b60f2455343c3815602a402986a3079226420d0c1a1015602a402c86a315560f0c1b241a187b2068402c8053003225cc19d89c50d46271a28bc0a9013601640cb814102b2145c4da497387b20684055809b06a225ca4e6c46104751a8e1ec89cd0d45278628e8bac92e7016402b8053003229644b9898493af090c54949cd86fe1a0a4e3c98712e7180c50289731371271602c805714b62fcc52c49b9948a0b94521460395520b9455641a183420164029894d07b2180a0d0c1a105ba276c0d083d9058a0b5c16d89b91399180e2e9805b0c0526e64dc899b138926e602b89c712e7074430143cb95f60f2a4a8c0ab01360d320d0c0530b9a25420cfc1a1033e11b24b6c3710b9d253e4a882d9129d0f66600834507b202ac04d805306a2262a2fec97312d91516215842907ca101a1ecc9d70bfa0d1400c89e105ba26e425185910b3214742b283d907a60e9c1d78545035e281411f86970c3528ae1ef83f88a8b02ac04d805700aa0d444fe8a61148e044c0b2802d03a215124dcc9e105ba) (ReplayFast.packedGroup 6 0xcfc1ed46a78d4e1a741da868a96bb2afc01280f906cd2d3e1d981fc8e23024c18843c789020f1a385c6d9077e1b5a384c7090e220efc385470f8e2e0ed43874b4d82560e9258ac48516292d1e5d2852e8b5f0edc2d74b4186822d8259ac3610741273e24f852f139d29fe24f852f14fd275e13a8aca898b10f45a141fd898a301200dc3e703d210cc21b807d03fa006c0f483e7086e10cc1998b31166a11cc03e809309922f2417981f914ca2b545f2840106a20c5200dc1e907ce10dc219833316622cd423c807d05fa006c14f8b0f04de04a4058822113ae07da587c283161d07f6598813103fa09bc5f58216967704a41374b3580fa09c4135812902620a0c058801b05fa0a345e44b31810e088c0fb402d805a08e2594c35b05660d92575c3bf06ae2baa592c33b08b12a7654e85a0962b123c24888549627123c1df8357167612ca1a6c47d069913de27b83fa960b0e0c38e4b0385660daa57bc0ed15ed2b1e5638ae4899f121426743cf879e0fea57fcbc30b1d2bde155836c89f70dec27d439385d20e4a57ac3b70e290f3e2b683ce95bb123c1ab83bf16762be256dc7bf07521f2a56bc08f02c12b262b38b68958f047c0ad4ac188be15da384c3b707721c2255dc1bf08210aa609882a8954f0d0418144fb891213ea265c4cb07a50e7623e839c8b5f0e9c2d783928a8b0aac2a24a9d8a520e5254dc3b909f92a56020815e9527123445e4a918a9216cc2594a5f844e2982197c3e5065d118652f8525047211942308b348973023c25c4a81892212d253fc487105d026603b807d0132029c5cb4a7994ca09aa53bc0d3160929ce1a183450fd929c6538881d076a2052538c3b9076e202a537ca6f0db60e0c4064a6f87120dec36b439b88fa0e6a536c3ad074e1ffa535c26d04de01ec5324a6980f201ec13746fb87120dec1c286fa8dfb1bf41c1838b11711bf637e837f0e15299611a82370049070e1d681c294c3120456d4a5f8b362d3a52dc3ad074e212a065c0cb06a129661a183ad0b49294e2428bb694970ed42d78abc948f01345924a45888615fa2abc35508d6155a521c225047128f61df8c04946f2e1c2974a3188861152513c3b906f6020a2abc55706d5288642c83a9109925562458954943f03c411f4a1b87722c1a507c11f12e12836101851494172b442c8846917f513de2308bec829f062c0a744f3890213cc27b8af1095e119411d4a0986ae0e4a300c3b70c01281e1d683a711c1281650283a9074e23a2502c913075a238a4fbc49907e211ea4f6c917074e24824f5c3bf076e23fa4f4c9e912260eac3c549e9874e0ebc3c149e590020ea440b49dd85760c524ebc15706d5245648a873d0756205a48ac3a7075e1cea472c915074e0eb4472491591d60ea448a49d5867e0f4a4e8c8e70752243a397c3a70e5d273e24384891215273623b826a86a70d4c24e49c786b20d9457d829f138b011416049c390460ebc3a149b993721ddc1d6878a93730ec41d788e8936f26d45d6478d8f1a0eb41d78772936b03b457d49b187621cc23c6c8e707621e1a3bcc77911d60ec43c64779875a0ebc3bc49af92460eb447847398e7220041d8873c8e730eb41d78738934f0d644d2c04700860daa2b1c56316c9268e292899a933f0efc47e499b88c208e24cac3b9096515ce2b9858e931f0f7c2438ad08fc31f84560497d890e127a4bac227047125c6117828104d925b601f809492bf089c4acc1af0471255e1b08135074125562408b3492a309c409cc26b02f604e24a6cadd07f51f861138bfc8e3302440fb46b5864e0d42351c1210ecd1a0e03e8abf06ca0d9c14f80f9004919d622883d28c8f2cf41e946078c06232c1c587188c070e141c486fe8c030ee447b45d385762d722e0c0e101f916fe23e847f105116f600186788b77000c33a44098a8a10221a6c489069916be2aa8b668b4703b459c459f823e2cda2abc0ed047514e657a84e88a5b12a42408b948a432ce457f852e8a1713f4262c4c50b69140657b84b4884b129421244ff8a9216242c88af1139a127a27ec48d17cd139e5b4845709cb073c20844e3802a06e2270cb691135136611181fa89ab2cdc57a8b10899f16bc24e44cd808e0c52264c2bd098f06dc20344c58b2614ba25dc443171112e615e8314884b15242c8852e881f110c04143d1887612ba1e5c34508b10f1e2548b4c873b12942428b3487372d04251434f890a122c3f0434d86f62cd21a5c4a90a59068624681a0800b02fc002432b8876148218fc04f17190c36195834e833310ec0cc430986ae0e6a162c3a716d50a2e21e8556851311f42cf40bd82fa02f202ec17d00b903960728be0843f04c41d14205826207f61d0847904e107ce0388073166d077619c82130161070e1a183d2837b12942d341b3890212a42d3419b81da08fa0ccc1b107f5064600f80110371063e21d83f882e30f9c20240c588b22e142514037818a00da0a3c17d0d6902e605c831d099d03de1d58b028107121404140f597ea074c2d140bd86620e741e340b587e60bcc21840b383d207d204bc48707be2f5c24f40298152026c0a98196800701540018029012e0b7416d82c513f9025e02a805312b20b641628956810b10ec22a4083958e12ca02ec39d0271012605a818e8057074c30340298156026c1a8800300520b6c16e809701da))) (q (q (ReplayFast.packedGroup 6 0x1c3c38e44ef8922129413a8b0a89830fb4219449583622d1a12ac495157505fe128825502fe2e040834147874a051c1cf44bd8882115224dc1b1038911261f281978572100a066c0cd032d109615c8364843f0bd410f440d84ea122c20684c10a5d103e19c8331165510360df85f0803b00742fe8964803b00740e981d11475007651a81d514a10066011801d0032004c53c43d9876e30121eac489076a2b9a1ddc04506c9097e13a822d04bd03a6245849e80bb07a4137826b08ee03a402e8436859f0ca41674377876e2b142948ac109650dce2ab845882f705ec13380ea86a708b4130431d82fa04da18bc07300e22662147c0d100d107260d5821103910a1e192831d07a5095e192844884870bd41d24215888a0eec25941cd842a0732104c21908b107160e2845d09ed0716505849e833f166c05b416582e60c6c2ce4123850e0a5a087c5790b6d041617d839e8207149458840ff8756152206cc47d07621092055c0c306361452054c0471669018624884bd0b0d01660ba807901a62c7202ac04b00c1014e1f384328057295c1218a7c80530fb45a8400d891e12f425b4003801a02ac05483c909d6016402b80550b7a12942dd847d090a17345b2858f158a000c1dc84b712b62aac5318a011382197c1038373081a03640b7810f0206067c0e240038b7616f42e6800d015602a41e480290006016402b805500a62aac5318a011322276404184cf081a0c8c16480d902de043c2a08ae1020900a657d85be801b00342de4017887a095a006c0ab01520f2401484eb024616fc00686170d12005c321802b01da2c044f085b28057005c32185cf0cbd005e24280ed00ae015400b827304b208bc32985cf0785005e2e784ce801b048c2df80ab01520f2400680ab01520f244ad84eb00ae015400b85db06fa298c5008113145a0a3c0158a7a802f016402a89f115160dc4541400d802e00342d88209002e003407e848f09d60dec02b8a6300aa280402c8aab06e619c44ad8317022602ec0b285d106f6123c267820701fd0c5e24784eb06f6015c53180551402016455583730ce203b45168153142e05a406d8317024a13bc26785370786081c13f431786f6123c1d383528413256c24784eb00aa18b430d837b074e28042e2811306a5048e27580ab01520f2400b800d06b20e842da812312b60824316837b01fa0154500815307aa1712104c95b06b20e84275805506ee0c5c2f5820902a628042ed83d5822628b21bbc95b091e0dec1ac83a100aa28040768017001a03f45b68153145a044c1ec412386b203b430b8689062e048c335822914a50c5e00b800d0b610826275837d0bb5048e2f38b6d0ca504361d6854881ff12742cc85650b1e15442c88555074e0d5c27d8abd07a60ddc0388317148d00a624184eb0b7600a42da86350b9a03fc345869d0bbe0e9c1ab84a109f616442c78599023e14742a8856515da0ddc1ea864f021a25c459c866481ff173431a80ab01520f242da802909d616ec33c8483081e128426780830b1e08242a881230932126c57580fe8937015431c86448247133c04182090906126c12080ff08861a5207fc4a10b321594583858f0aa2164428e83a706ae13ec1ea837701fe043459c8122881f11cc2e885c90932103c2ea45cb85d210c22e4c5c9099e13ec1398275023e09b42e5467980b2015c5318aab081a1a1424c86430cbe133a335c66b09d518d627585bb0c6a19ae1bd85cf8712173a31ac6350b79197e02b805514c6090c50046358b76197c2da8483093a133c2c8851d0cd602ac05483c90b6a015431a82750ca6172c31cc25b177918d631a86388cd702ac05483c908e2005c006866a8cbf02ac05483c908e216ec2418017001a126424e85910b1e1474562865f0cd72db407e83668cbf16d431a84fd0cbd18d60148471167203b41b3462782422b92304c389139516d62da84ea8be308b4122402989d6185c05580a900b2015c02a8053079218d41dc802913f2262452e85c517d2044c51485f1051e074c53a402989d6185c31a83b9015602a41e485bb06f611c43048b650b32159427586170c6a0ee402b8055015602a41e489e700a625ac2e2810f0226272450e83d500520e9c1d0861a8c13103431384990c12133c12d866a881b10340414671899e090c57f80b68cd7015412189f08b7f13ac35383b9076e1a022dac0030cd60ee433c4557970a127a236c51d095208a42ab846c80030dd400044e787be10ec2d985b50b6e15a42b584bf09cd141e5a881e9139913ae001867089b7024c189428b875a0a2a004c4810b7d001602684da8003044c00282db15c213ac00480010a0d2f961e98b3d15f12f8e111822101612f361d4858895e72c240448bcc81ef03dc5798b3897c308a44e5c0f1176d25e64e58979021e27ba5eec3b70b0d136604384d894db01dc03e831293cb29b44f24bd788ee11bc129441d89321072202c3eb036a10125e1c17516112ed61198b0897630ee42d2424b849611ea5d2c799070a1e7a5ccc2c31219292e1d38a4a972f2e5c44883a910fd2e5e1d383ad10f92e5603c807b04e12cd603e8b94841f04bc59a420b8416083c2194b95853e00925c6c2fb16e12e2e2428b9916c92e2624c8b6b08f51bf644e83b9111d1bee37d86fc97030954073847a96d708c4119802496cf08540e54b61875a) (ReplayFast.packedGroup 6 0x163644e83af0eb9143624d87b0851f110c08d403b80c600ec147831489ef10ec38244eb8916214225bc275096d125e13a858688c3122c2428856862f2c5424b886a85e3123c4ca42eb85e217320acc0d505d5031e0ac80c682f301bc18b413f82f204fa172c48108c10b7e2478aea85bb0eb45b142d9846227da16ac8b711920ee4461429d95b20a7418842d388fa120440d41a9808606a20b7c04d02de1372165c2cb05a60b7416c82d513010b2e16582e505c60b7c4c242e5952e0b944bf42cb85962a620bac46f08ee05d21b7c36f04c5139e1d685de899f086459244b987722f92250c353023e2d4a241c443174109a6134871914c911ce1dc85ce813b02741e4417782ee13b208dc43d023511c622184e709f9118e1d5812115390fee5c3849e87870f9459f42cb85962a92087c3df09fa043c0d04213886e10c4109844e86df01cc286430387722bb2170c3b316a50b362458b42854f06c424085a7095e15b4292855707f50a961ee845d177610ca14fc49b0f51094e1d689d4805b08a4016424f86b20bd40a3836a84230f9c069840903e22f420e6c419039908361538ae28357010c01f815e8347162423183f8833f07a42e4801b12a1031e0638095807a02520bac2a70599054e21b81f906662f7a09dc3f501a5049e0f481f882370d0c22a41118ad214745ea83fa819f0aec1b540cd88c62b42056c3b10c510126010801501f9009e12780270092044405680cd041a033c032801303961264129822f023604f40ba8210819b02b4127829702ea046c0d58b08815b08cc12984990092009c088824f17ae0334093813a80af10f421d88e0809301240a9829702ae03840cf80fb00ad01260708049049d009e14f80e1049e009c024c13d045e094c24c80ac804f0a7c127814102a6055c14b820d017a068c009802703961264129811b02c613dc02441a3853e054c14b815701c2067c02bc24f05c22f5c03e8057034612640e38b89166a0a94201841b037210bc0fc40cd849e033414b80cf015a019424c8011027a08bc12940cd82ea0332108c06302c106ae5bd8253042206ac24c81ca853f0b841b3411b845e2ed2088c979022226f408d89528223045c088894a82772e3c5bd8b09003e04ea024ca23009226aa0cfc24f00ae0b840cf822f04662c2409e809d015e0d442158303053e0d92181c07d16d612e417e42e188e211e4129413b96ce10ca056cb8f16f604f409d801f015a072a0cfc4290932067a165c2d305c2261a0cfc0e504a504ae2208052816f02dc239812b0df60c0a095c48308e204ac445880d06ce1bec07683c28257067c05b8499090611c416586f102020e0c25085910b1e15a42a88aeb11220d94155836f113204ac43f843f07fe0b2c2388499033e1bc4080838306ca0dbc44c87af03621f9a1b7c2b910fe21cc1b3834902120d044fe42cb833e02dc238854b059609d427b85870b6614741b380ed16721b6a165c19f016e09d423882cb0b0e133c2d9851d06ce168c53742cb833e02dc13a847105960dbc1b38a6f01da16aa165c471016e067c5b285910a2213aa092c25f0b2a077c16581248a9709d4116810107062e2a275c59504ea047c5ba84ce860700a40f4844104d609cc2c641a5898207d42208bc6833f11c40cf80fb06cd067e24c81a510c210ec41f8ab9016e14bc2cb84bf10a6067c220808308aa0efc1a08859025621320d2c0b70a5e165c25f849908de11c441f84c7084a213421e834108aa11040cfc4eb09822cac0f38682825711c41218b590256067a05bc82508e20c0c24c8865044e120c4808b05016e12742c8851d047206bc2cb85430d5213ac23784070fa60aac4688bb701da152c47582b5012613240d2815e8a9710f41a080c5081f075417340b7816e248a0cfc40f079102de24c886508e220944808b05033e0dac15580b70b2215a4327419f844e240458280ed047614940cf4303860611c41b243038c8620942c885690c8a160c2a582ab0606248c327c43b0c9e0ffa181c2ab0572234447288eb068210f422a83030ca711041748b708c9f06c43e946458b26190e48084a10e3918e60c183c88c6b07a421b462d804a0fd40f680d385ea10da04dc09b14ee034c05483108c37023c15d83128c2f11dc23782508a33113c1998436800302ec00044df85de2caa175c32d06a1092e14d84df0a320baa073c23301ce092a02fc0bb023a017a209c0af013a0d42150c2a116fd027e04f80a1089d0b6e20a841285a70b4c4c182db153d0b4e16982d71315068e5c781a303f117f60d780b28be309d45f245eb894a12a443d45e7891e2a4a2efc34307b5176e03b807902b9175615c8a6c8b4b0ed42d245d180ee01ec0fc45cf84ea130a051c0a701460f2228bc2b90a2e2cfa2e6c02106be0c761d2831d073d143e256849a85db0bb444883af0ead0bb61d583a70eb10696049812f0256009417681a51791079628781e514f1143e012813514d50bb61108be305da0e7c28783108b930f9c01081e9046e2d445668271066604d417e45c580f601f456644c7857e131a2dfc1e9016616f60fc80c9819202521f5c3eb036a2cfa115c22b01de08ea2ddc43b08ad16de2b48bfb08d20ff22dac79303621cd22d8c48b172225d22cec43b159d15be21f83070ade0ffa2abc4690471150621d81c489f707a45bd44f78e12)) (q (ReplayFast.packedGroup 6 0xebc1d8884c8b0f1a2c3df83af0e5912863a483ad0e990da61b481f4858f0b1c57d4461890a12d2226c2b70c59108624484871021107615a8402877700fc0218160871f0adc1f282bf0535072e0e5861686d325b40fb435385721a84212410d887e04321a5c679121d0b1e1ac8146853f0d6423d427b84f6009214dc4ed127509f61e4817d074909ee1dd8366827b038409e426b87561182123c43d10a5081614d82c681cb039412c4165838e107205fc3ed127501a62528b0a80c30ebc3f9405584320dca01ac035053e25942c8820500c211f402e843b0a92165c25f80550eca01a43b483af119901a60f4808b0052274c220844b089a2bf42dd867b05e60864135826904dd01562cb84bf0b2215a42218b690bfa16ea01ac061053e08144b2843b0b2e12fc0b28247084201541a4803480ab07a40c181af038a0da201ac96503d22cc4034825b12f6299c5448073006a23341a188b0806b02fc2c78ac50b2e15e42c8856909fa110c1ef8b69145612ec18d8255006a09f413d80548547096c546424793a60a8a0b2c25d0c7a18fc12385bb051207f422a820101860592151c1e900522cc41514205853e01843fa89650b22147442082050ece2ebc37f42058ce607a4598820511a60b8601482a38896113433d8b3b016108162c78ac509fa0ecc102897111890a7e2eb88d684c307a413742478882110c0148842833b09d45ee83b7024209842d9416d892a1fba0adc2fb0861040616a83b7077e22e206dc09302b9018606d88d5108a23643fc887900c2231c080851b0545040613a8ac5165e056c2c3400d820200320adc3b30941018643c822d04ea1c0403088be824b0edc5fc406182020efc03040db824a056c0b6819d045a091c13a8973076625942c8851106a6047c5a9851d045a11f402e843b01b62dcc07f814904761fc2123c48b0eda1fec4a780f10e0506760ad88470fb21d1c29080f10dc505b646b88410fea09d41a58973023e0b84351415b90661f8c24582270bbe253a092c141053e056c1c785d701b709d4116848b12ca2eac4b985910b1e111c288852704be1654123824502da036c0ce81248baf1fec21d849b0f750e3e4b4884682b7235c42087f504ea14bc1a5852112e6166408f80ed076615940ad8b53030a231430185d711950a7e43a87e308760a7a092c97306a610ec5b9838f024925c61db88ca92d710ec5b949698fb212543d148af87da300c45746a38d4623124b2c49f0a5e122c423495b88961134058421f843e2caa151c2a30f7122b61d78b4283f311040fc460391aa180c46544bd867612f23b2c76507620ebc45647658eca0eb43b04957825224024a9cafb06ce0d74472c8e502bd0aa617a82a8899f133c5ff43d5874e0f524a5c7f3075a1fb21b4c7f9131e1fda001c00306d1077600181dc8d3b000c34e41a9800606a24a3c00314d5085e001821684d3000c134494180062c7a150c003054102a600180a883cb000c0f2493b80062e2249ac00316b524060018be291e3000c59a467b80062c3a316c00316b917ae0018b6a8b5b000c53245138006144a058c00301610096001802489db000c55f43a38a7a2d4210fcad9083d03ae07583a280b3000c0498b7917fe136c02c815e83f308642dd4183812607e2083c1e9139a18d202ec4a50bd6129c464818306b2041c1f382c106ea017410f4375800604c415482fb14d5087e25284a711920d6408383e7030619ec2f5839f05f6087a160c2bf17b60daa10fc003098e0792083c4a5094e23241ac81830bd6041c17a8b5905520172083c4a5094e23242f58107043e271c154421f830601742f541078692129445a88d10686129c46483590bd6255c1cf8b53020e251a0c1c4a5094e23242f5821f06b2060c133c2c104ce090a0c1c4a5043e060c46888b506920d0c25288d1094e23242f583c90e060be4154876d09da062c49d42c185ea034c21a83ed0b59087e25288d1094e23242f5817b116a0d241a1894716a62d544ab8107826612944608ad9020e25041ba893482f72d6410f847505ea034c0bd83a2820b000c34e8105004904d600182c1048604d4316467188f614f6001853c8ccb19c4332412b83b604aa472cbc302c123862538ad2918712745c28320916f03b44a7486187662c1a42bc38d05f9063e155818e8847108c00e45578ad214742ab819890a7129c5e64643844e190a015c02b13dd1d761d58b9c8e6b07544b4471d832a2dba38cc1ed04e11c3e0228a94864310f45e04001951e2a141908a85144a2a244f9800112f51c2609083c68d5329c43408816860326cc5518301152d1a9e0388a4688c3048456e43238912118214cc299058f014419182c68d3b0d841af80248d2b18d41998b508bfb08642fe468b875a26c2344c4a5095222a204ec0a101391a161fa81e708651a0e0f481f683bb01ec0ee4681904a0efc4064679933e248a21cc3b7076a230210bc0a705f20e8c1d2821708ea10e206ac0d506a119c637d88cf06fa1c02335c1e900a5199637d870d117e0e1c47f465f85ea2caa327c42508ea2cfa0d6c1e707ea06b2235c47f08762e72130c5110aaa098423585768a2b080c14385148c8b2ee456146438916253a314c34308b113fe23e84fe8bbf1d4c07886e88b9f0ccc17e45cd887a10ec47845ab887610f444042a788760a9a2d1c1b10059) (ReplayFast.packedGroup 6 0x6c155847d02120744095859103a612a429080ed03aa2bec27c854883ab1214256843d109a20e429583b9109104ae41b883302562b0a0e9c86500aa21420e8c52f0946052e4328385108d04261a78109093d04ae41a8055106d04263ed80550fb903261d68b728057122c00e849f08120aac00d802b0b22144406480c10fa601543e140c98f5e01543d540c5898e1132060cbab013704ac12f402b803a00ac0b8840908520afc15b85c5135618b2015c6fb02e210240e6806b15f6074c12d8109051a00aa02ac597097e164429d857c806310f4314401d803a2ae400e848b093e1644288803108120afc2de81db03d203041c281d08063122c24f85910a3a026c018843d018a122c24f85910a7601541a0805d168503164db87f4803b102415f85bd03920aac1a4809b0062128c2c885970b3214742a18565003a0314250884d10721d241a281e9106a19140648b10818b007420482bf0b7a072404d8031018a128c2c8851108120afc2de81db029607a40e8c86d04be22d20a5c4a30b2214744ba85970a8610241558349068a0b9c0ea81d114aa0a4452640c987b60b9c0a581d503a226840648a4c818b007425185910a22102415f85bd0183076c0f4887f04be23aa00ec4a30b2214ec01880c50942030421e89990946165c25f85910a760cfc104801c818320fc1a080c0818b10f404d80c500ba1d944aa40c5813610242518591087a165c2a1851d055600c424589750682103c1b9409b80621ce404d87db0fba1f645618385067e164429d80c1887a0304062409b94de026a060c2190039026e20482bf0b7a122c24f85910a22026c0ed81e90fca097c404409b8136122c39c8031087a266424f85910a760cfc02ac055003b07ec0fa807f00c6072418385450039026e245849f0e7220043f98597097e164423e82cd173a0c843f384410cd500c628a809b070a210c25180310b2e16643d285f70e4e17d425f8565087a2d84129811b08b2061c0c683251419026e2c3805d0f6610f410940318916127c2cb84bf0736145404d8219044600c406083cb0f650306245849f0b2e12fc31440318916127c2cc85650b22147411383490b0e2eb421e87b30e5a0d14304822b08120f6c0188b33052226a204dc48b093e16642b28597097e164428e839b044e0d2428a858703f607d403f806303b617bc2f987b30e5a17fc1a2845908aa18245d680f312aa0f6c0608287040624c40c3809a8be7122c24f85910a76161c4cc884308120aac18345ef8b3215942c885110a3a089c5d6843d0f661cb41a280b307b61eac0a182628a2b161c23e87a70f7e122c24f85910812267c3d7843d17390e6e2c38ba50f3e17bc2f987990e4a1e5c3cd84a3091616642b28b61030e063425185990aca0cfc21e80c50a2a230a19cc34114e61fca166c43d1001084e1cd82cd0f4e0e143d140eb887a20d2057c2f5180618d41098339015e03aa0a9c1e902a526ae0f38685159a112c17e499f8b7e0104093499980ba1d941cd496f885205c22bec57d0ca6046a4b3c4a909891df61be8a1a833b24343be888f033a21523e2c09909d90e0e1c186cf0f8e0df43e840f581ea259c0e7896e843f0fb410f47bd887a239a37fc6ff15b51dde1748acc8d8b1b143c183a90eed1b161d883ab11c50e0e1c1838906f61b121c1c7c507061b2237fc3a7075a1ef231ec63d0dfd26565cc88d893171e441d7892093132b242c449878f2a0ec4479498396ee055c09349818b7e00f4093415b85aa01ec29e815b0049240e2448487120525fe22e893492f70f7c20849798d7e0ebc38d4971856a0092255c2ab095525b604688e4889f0fd422746b58d6a0c4a227c53d089e01ec16a43a58e42110c391435f82620d7c17d83a4889f14f421680a5089d25a62528a908b7b16f40fa4735956e1cd24b2c43d087623ba4b1c92f124a0ee448444f7887a13da4a6c3af11bd24d623f894c863b008418e48d1894e12a444a457b8af6246218ec2fb0639113e1f982d515be113a466c2f3086d221e25488a490eb0bcc5664859813214f2421c34506821efa420c0350f711cd64598343119d07360e481cd00a5199633286fb1081146628c843288732b6420b8b7085ab10cc21a807d0a79044e51789930226280a0e9c2d517e2258c0e98a3885ab293c39a8a328203040416a843911a12106420838706f21c32420c71b070223fa408c2bf01f619822b9c573093d1fd61d683a907621dfa3b8c3ab07521dc23c4c789075624423b7c73107561f2a3b6c43f16e51d363a683ab10b113e652d8a208347127c2c885930ad2068a0b3c343087a046c27381c308b20a1c101816709f11da628b82b907d606dc0014767835e16c237fc90f07561e1a035c06300d607ea030c0610e6d1a8e369837f0dad1a860d889748d1706bc07685168cf303ec07c8934899f133c3434673840202aa08cc9db1326046451745fd8bfa1dba18bc489062d11c62468470819b116c06643d586f60f52255c43b145510761f4841c88db0d6c58143f9890211b20a9c1530865068e23f81a28137012c58c40898112026a066c4ab01990f862548ba883cb29a40f242ad855a0f841fc463f940e274231ec3a7075e1e0230bc3ad05c9180e47e83af0ef5118e1ab83bf08c517f61d38770869718041a545df89421f8439c45d7913e0eb444344a18942)))) (q (q (q (ReplayFast.packedGroup 6 0x29bc01381af0a82068a136c02309c5084e598867a8347009c0d784a308760f3c23484670b1e15441fb81910346084c40441a380fe128c2cc85650b1e15442938597097e068c0e1826d0d51068e41287dd0db620342a582df0b161f9c40b8273034509b6273811b030a11041dd868502b5059e2cc85650b2e12fc2c8853b0516059a0d1c13106ea03ec3878660819f0bd416340cd88da0d6433080cf026901fe066807f04da10ec24d81a3075e1f4a136c3f70ea216d42d8407f80fe11fc3a2834f104a0ebc24f843b0b222e743f5816917262072134c1db04c5099e2208b2a84af1104014412b87b204ac5e5416985ea18d4083847502d109260f48b490d2a022c33d418f8e9a0ebc12b40cd8a5e164428e80cd031e25ac48a86a1034b1dbc1d7872e831f03342978597097e1644288851d094a11fc21d8549122a143c0e281af0492063c0d281db03d20bb459c8b3702921cc412bc3a70e95092621d852f0b1e2b142cb84bf0af20f7c51884bb088613f40d083cd146e05cc02886490ce5063e3c483af0e9d033603f852f0b1e2b142c88569090a0bd41ac8b55019a0ecc1ee8af903fa09cc2208507031e093a0f2c359019b300c5ac8441169d01fe03f8027035e150203fc0cd10021ce43ed848b004e06bc23e849f0b22163c2aa8ac504920fb421d8ad100fe119c0f4863500520ba4404844117960a9451b87ff04e6086417d8683007e0792124c0cd004e06bc3ed848b093e16442b48b691009033601381af087e071421f8027035e03341d882490e8909361748bca8493009c0d7843f0a5e16442b483ff055e071439b421f894a221a0d1c1a315ee087a0d1c47d0346117422d8b9e845712942c441d187ba074210bc43b042d087e27f845b08ca253a10bc43d100508261ac831c83df1fd42fe41cb874e1dc20e4c3f3119906ce21e8a588313129c2a9417b891e11ca082cbbf020905a6133817a82c305a435341118876168a063c48f097102860508216816f01e4134407f973a1f92013c0b7004e031c21d8111016e031c0138161087611f403f84a909361f4c1d68b9b0366153c25f81ca80ff02dc063802702c201dc44f87b10bae0d0c0d8832b01da01fc1488349147d01fe2e881f503f6079c03f808d0ade0aac0014161818e02dc0138779087604fc286849b09521f4c1a687c88223126c3e140c7816e007449189af0b9a031c45284a9069a241a063c077027d02de0b080b70a5e165c25f85910a76147424284a5004e062421d80c70396044424a8b39168603b457d86fe822317442b487ab0362263c1ff81110392220a0e5c5d10c520eb408d8343043211040fd868500fe023416e830709da0ba4155843106d603e429e40c7804e05840c4843b016e14bc2cb84bf0b2214742c9847d018e072c24a8b39048e03b457d87ca839717442b487af03620ffc08884e103930aac07681a50cc20dac0f3835d12da13b20c4c52f0b1e2b1424284a5003a062447381c91686281c46d8a271536110447689c71655072600e84ad0e0a0e240e44189890a12940c483ad098906260b0852f0b22147424284a5004e007444c818916720ea40768afb121d072646d84850772289c2288ae683131ef45a14161816e01de059812709b201dc04680c90cf61a5423b853d025a2dda063c87f092a1efa05bc027003a02dc06384850f1a2dcc3de84f7071210f42d58be10ee504fe0f485bf133e260400880150cc2048c23b8950816f02dc063c43b018d048e31a869505f9031e5b982090b0d02de24284a5003a1e345a1801d0f7a267c4c086610c0225cc16681fc804f009c00e882b0f4218dc4048633087e20941d686e10712128c2cb8599097e159431484e70386046c10c821b043a062414384dd0aba095c0fa81fb0816087a013c22b04da121405b8615100210ec0638219051a0fec06484410fca009c09f40c7845609b405b88010c2a1e6c26c852f0b1e2b1400e80b303ea07ec3f281e303ce0234276813f043e031c220842f12b60f645a687fe818f13b41f6829b16fa008424c8b2b02b623c41e282f70006107c05880c70492048a09fc52f0b1e2b143ed84b70ff902de115826d003a02dc10c81c8804f0a34064829505220884342802703de10cc26081ca804f05740b080e101f614f40ad8431027e009a0e4c43f090a0ce41b940c983d2041c13785070666255a05bc5d1087e136405981f503f6078c0f3808d09da072405b8441085e07f41d9839f0d5102de06484ed0f3e087c20583ed0536126459580b708f60bdc124824d0162064c14b421f80c62e3c21141c9887e072417384410886032405bc821016e087a181cad916550b9e2978597097e046c14487e704ea1f72136c73905ce14bc2cb84bf0b221214235843b0fca02cc0f4821904d90b9e39c876c859b09cc220850684db06941fd8443100908ae00e852f0b22165c29d84bf1006207c21e86290686046c10c8a31088207ec4138b2b00fe0ba416e40cd819a25fc5a1422388860c82109c8010fb61ff418186d484132dcc24d873884070e1412941d587ca131c15b81d313560e3a0e9cba306b224ea072c22f01ca09b20e8c321154e04ae22085ca821311d433c836a8057004407d88e4803b102415b85c5003a0afc1f3802b12de26ac14d402b88120adc2e2801d057e17ac1ac832f12dd007600e802b0812) (ReplayFast.packedGroup 6 0x3f20c1c51102bf024c0af818283ef121c2b98410811b02340fb40bb894a0a9a017c04b05c602ec2c2802e835309f41e0405f846e2dda017c02f00bd038e07e80e306c9003e00781a8844311fc358420b88ee11bc1fa842d0542060a0c9c09317a204bc17a8c030d0a10d423a847708de078c1218193054207ea0afc15f03b6167a097c12f06c2090a0f0c21107ce034c0f38531057a1a720c9c7110a260e7a0aac5c50ed1041e1f3819707ce13242e2810716f2036c0708155030610240f3897082ab1714200829d0695041e14a819503261a1c5e4840103c6136c4a08bfe8153082c1b4401996721a2c588400d815200344538019016f2d240f48507020e0724137833315aa02da00cc2b3105a006424088f3130e10f428f80190f2a20b415282c910d104b60f48507020e0ccc04f8ad506d10066054800d114e04b40f0822104de00640aa81f6803302a40968221001a229c0f0801903ea0eec00d81b8825b02a400688a7169207a423b8518815300344538283015224a40f4832281530034453892f05061acc1fb81e90a3211d423b846f07ea09c41168441086a0ad403b812d015206a41b542b5887612941528869105a12043ca82b505ed08b61ee892f054a21a42488273105a12d42d9856903321f52006c92f124a0a944348275045a1c8400689088607124413a812485ef162457882c9975e1c82163c4810b110ace252892e854b249417b82c909f6229c163882d045212a453083a70566246c1ac85d305490bde492872105ee0df448442f7925e12b416484fb114e20b459c851b0a462b142b2890912c619d417842c98e420b1c27d88a7095203b44168481124a26d448d890906fa0ed40c282c906d906161da83a70b522e0c2ac8185158d0b2616488f3057210ec49442c989f6229c25481b2858f0b24479843d09f6229c4168229130e1e5425482c6859320b416489290f2a13ec453843b056a0bdc1f042c98f2a13ec453882d056a242415c8795081208440d7891b162204841ab851b09aa14a40ed877707310b1e53080f10e410ad61d7892484ff12045ce42598772191c178425183160ebc1ed421b915a1d020fcc38d078106b657a8722831311f425789a3168505c629c8b3882db0f9c26481e910ea16b4124415386ae0efc0c4410187ce006c0f4840902a6034c4cf40f7835e009a073c0f1031603da035c16d1182039c45d806b117a22fc28583b30852101458d8171008e0194080416d80d622f43b188c10bce039c45d866f00ba22fc21483251172142c456840509da0ecc080843d16b222aa07ac43b0a16110c22a8289058e28da073c3f702d901ae0b6832f09320f94181866f0fde0e2420c8337117e01ac21e88ab099223042978acb0b2209cc28e81f910de2c440d78407062a0ad412c8251035a039c012406b917e01ac2c18593071d01ae1818441065e0e243da88bf0fde0e6c19b8419093209041f2840b0cda19a422b84550432086c10e88c1159607f40b9831b09ba2c9c29b853f04fe0b2458881af01ea01ac203439b8a4a166c1c7c52f11810e261f2840508060cbc337838e865f20ec45f80e90b22147419781af12ea1fba197c32f117d0c0e45f84c10052076c4378303107603a42c888c10a22097a181c8bf02da00a443786850fde0c0c0d78b4711810c0e337838f081105b646088bf0f6a22ec01a842b048214bc2cb84bf02da110422188bd07da1264181841a82db10ec3368669051207f422a845702e60c6c061820109ba14dc0b6827e86eb1fec588887a869706dc0da802483ff09d406341c183fe073c0e0432b8ba602fa08bc32b0696241a08ac115022e25821b1c43b13110d3e5bb84770c690d360d783e0866f105c19b433f835e0ce659f801c865f0f0c00e432b869615ea193c1b7057a1022192c1b7057e1022168c4a5069a289c1bd84510ac50b3e16882cf161a0c3a191c3e70a310c761f38c0285830ee4160417582ea2c3420142c187a62cf427e420986b20f9c14f8209058217aa18ac2b5057a17aa17bc1b10fa90bbe1ab88e0821b11fc08642ed8fa20ebc39942e78d6a0d22024c04908d90b7e3328ab485ab199455842c784ee09e405542a5854a069a159c925075a23ca152c243025e113a14ec2f309b50a5e23f843b039503ee594862d057603ec1b6420f894a2ec20fcc22f169107be2528482821f0ee408741cb8926110c0e541dd95b20a7418941cb877225a20d3cb591806034c121809d02fa07720d1c995125d052e3fa814a82bb1aec1d586c682b30e74370414b83de072c4a640d188ba2d7a031c0631642034418a402b811a00aa085c08f099904160968270817b0bcc01240b1825a0b52032c20f0209000603f81a30126052c2c885690002064c0ca80650556026414a8bc90d0e078c0d780b107fa2f3c17783dd065a10c2032c07f000206540c981a309b62ffc5368327128224040f18bc88003068c03f80930bb62de414b815d01f2042c0fc82b306c6009429e81e70d0a2f240458183086e0ccc0ac8ad5052201940d380bd05b62b8c00041f980fe068c5bc80f9052e176c0a58597097e136c179802503ce1a140fc8bc8852f03ec56b428789da19c20a5c52f0946127c245814a835309b40d440c981921a0a0d1c027035e068c143829708762b4424284ea852f10fc1918ad0850f11742348b2c8347)) (q (ReplayFast.packedGroup 6 0x25e37a81d50de610ec04b41d583060b8c37a86ed06fe07542cc85650dee0ee45138253068a110437583d5063a1bba0eac6f70a5e1bd204bc09701050746578895e839b0f7c35081b117650716071836c8307020c0c1843b087a019437c81bf87ce132408381550572038a0c1c7010306019404bc49b012d060e1f38701067e1c042d886e30e062d1c27d86e882cb09d4540415d86b2069a04bc6cf037e12b40b286cb03061b341ef8487131e25f404b81af0b22163c15581bf01060fe434b836506da1b040ae84791305060e36886cf037e12b404181650d9607140d78027037e1b3c1f681e5030605720dfc6cf02ca1b2c4b586d08307059436586cf02ce1b0404186d10a5e2d1c2908591035e03b40c1419b868a123c1dc82b282cb0e0c36780830d920bdc0d78165054a1b0a0b2c6cf0106128c2c8851d033605520adc5c5063504b61f881648257112c26f410d8f8a0d9a084c2b903a903d6253846281b303c41d7814e818308bc13e819e817f02fc3dc8027035e03043d48799168e1eea060c7b9017e1e6401381af09f616c43d140bf817e1ee43cc85fb0ed203b43dd816d0a421ea205fc06507ee21043cc87b70f761ee4297859100ba02fc08687b2817f1eec3dc87b70a5e1644288851d090a10ec02e84fb0f522d1c59c81af115a03b40af872a816f10f408388b2815f211c03280af017e20e40608747108a007429785910b26147405b40c1887a0ec45b98844817f019442284290a5e0f942c8851d067e190411f80ed0ed102be42386e3108a121424f85910b261474057801d107206bc05b8a1f0e8d02de0d78b1110661204123823f047220f40768225026217a40f88270815f0424371874701e208fc0d7844912dd019603288d700d6123c46a849f0b1e166456285651196235c1dc837b144e2a6c0e18441115e234a032c8c511aa235c242849f0b1e2b142c8855500d628f41ab844311a60fb409588ca802b019400a882080cb01944114067898e019a032c0650b2e25f2032c82300ca1f7400a8821015e0b8c3cf840d104902be411801510420194000881f0fba122c2bc866b003611043cf81bf12fa09542c784690a4e091413980b70259005641180650002207c1f387dd0c4603a42c88511015e040431a869502da09f400a82fc815f20941718001103e03043ee4065904613ec17180af10420fb441280650a5e207c2c8843b01ea0ccc121873c815f102c243824f015e207a010c43d097e15342b68bd3055e074200ac825090a1fcc24f858f158a165c25f87dd002a008401180bf10020c84220866b02b60b8c40b8681092d02fe41287dd0c4610741f7816d016a07341718417082a275a032c2e300ca2094297858f158a16442aa83e50c4612b421e8801020e13240f0873d102e048405f80b508821aa40fe40bf87ca24ec1aa86a907290196412852f0b220f94171847d0c46019439e80d90eba200440b832705d60fac14d4065820e00740db81b5104a14bc2c78ac50c460cdc032869d076602fc602844117190cde40088250a5e164c23e8336815f0b8c24f858f158a16442c9847d1042209427e83b3015e0f9c4b781b5036e0ccc39e810700ca0cdc400433388fa03643ae880103ca205a057c43d10020f9c08380af0d51093e4108a7f0b22165c25f843b06660aac07a82e308fa0d8439e875d049e205a1b0c98f035e0ccc15584cf01e9090e21d852f0b1e2b14311816707da090c40b802b101a28f422080b50d0a0a6a07ac823101a122424f8593100210fc23e80f5066f214c40b424381ea208a0e7c2f50cbe12f438840f582ce0b8c30f8621104a03d441083ed03ca090a07ac52f0b2e12fc1ef898f01ea0b2422181cf03ed090e1ac83f705b2009c4d381b882af0d643308bd1049e055c12143338876025c411432f835e040218dc27d02010b8e197889d05c606bc17bc64f00390b8e44e831b05c6226c243849d0b22147419982f70de10cce197810710fe2274439831b05c6226c243849d0b2e12fc111889e85ef1f9c50f875885c7227418d84a30b2214743f3889d0636128c44e832f07ca0ce40d782e3093211f432d8593047208fc11280ed053e2244123876910fd0b8e44e831b065e20dc245849d0b22147417b82e311350c6e439831b0de10bde17b87e6865f227444c87e7113e129424287af0876143c5a1431b8702222a171c3e505c60ce218ac76706710bde44e80011132227441b840b0ece25ba171c1af12ea1f9a164c443146d0af615387cc856b06c436742a5887a185a0accb1101071b7c0ac86e10dbe121424f858f158a0a9436e82b90812041c35e8083057a1b6436b82b50ca628f215ec359074219844d385c0856b1b5c37086df090a127c2c885550db21c2c1d58a0881071b7c15286dd0d46041c35e82b90dc2121424f85910aaa0ecc041844116e200f417486d90756282436b42b3858212b452242a58dc21b6c21d852f0b221214252847f0b8e04342a488ad0daa0e9c35e80fd0db100f65e883590cc200f4121416789f600020acc1670da61b5421e86d70d7a0ec41bf815882cf1b540a085c314de1b6c25183ad02cd0a861f48406853b00343e382c30f7109ee594827a8507256c0144109832e0ae42ea810884fb0f9c31a81b5036e172417d8024845b0ecc03240fd86b204bc0f285d30a7900f601e80e102ae) (ReplayFast.packedGroup 6 0x14a45978b3703b62b34174871b058a1c8a039c0b5035e020c0388072816b1c6c005871f00ea1afc0418071012e12a41f38481075e005c59f870680eb002c38f8075020e1c1a03ac00b0e3e1c6c0418071012e08a42548481087a044c2c48af112b2005e1a1843d08120aac00b8653174101c6391800b0e3e01c43838113087a020c27d86e7044e12041158af1065e08e2038c00b0e3e17740b6400b8e4600fc252843b010612042ec80b50d7e01c403a8135023a075411585250b0216cc2b3823f026e03cc0778969096a05cc0c182ad174224d422b8347067a0f8c100800a826b02d44bc4071816a1afc03887070876020c22083a50cbe0fb438a84330756076c0f48709012d02d60388707094a10ec09a81d5044216cc29480b4826f266c04140b5826a020c240871b025e1c540d684fd001a02d41aa88e10e1a0ba413382f0816b1c6c2ee812f035a13f400683ed0e2a04d42e98137088202d4218832b05d21b9c1cb849717ba047c04b8273128d04de178870c826b1c6c1d38715025f0bd409783590c3621640d3411583d20b82038c113094a01c2089c3ad0e3501d615a808280e72c4404b407181060a9c367404f81da057a025c04f00960762037c101035e08fc11c80ed044a0554036c15b033d00fe01f806d093e00fc24284890d1901b60898591007e0004288806d0c961abc038806f0cb901c6038807304c901be2c885550a3a00fc03880750c4a25d40d780270d3e05a4162869280db16442c78ac50a7601b40378441026a182c31b81650c1a006c0b685e30c260454307413587ce164409a851d00da05b4080827d035e290c0cf41358a2207cc28e803f0c760cfc4ba409f83d205b404f406f87ce164428881450b2204d428881f30a7613c4038806f095a10f40a1813702a203b45a881550ca1051603880730c1618dc33582650c1904d62c8853b0a2213c42c9803f08fa01c40f98135028604dc1d780d9045617820a1cb51028504de33585e4826b19ac1714113826a13ec2c8803f0aaa14ec288806d00e201d4037811303e6199c32a82e306120b7432c80fd0ca1044e2c881130876163c5628597097e155429d807100ea01bc31b8619002a0c2416e8a9b0c3a184c0e7814c826b1644089843b0a2213ec09a85e30c1a11ac1d78014826b00fc0f9849b0bf1044e2c88135022618dc2c8858f158a155429d803f00da01c403a806f002a0b74162861303c21872089c591026a14440f9813709f6044c221814d093214440f985550a7601b403880750286082417182c50cb1044e28881f3007e044c0fe4143820e194414582e2826f13ec33341358a2218940f984fb0cb9047623f83d0822b01d403783b11681044e17183b90ca903d634a80dd83d2084a01fc6b7007e1a94317869900e201d416283b70ab6156429a85b903e6198c27d864d09222f7416684b2807f03742f6806d01ea0d7c09881e900ee2ddc0bc803f0b5903d631780dd0bda198c0f985330a9a1a94036828b0cfa0d640ab812f0326082c0d340dd8c5e120435283af0d6e03742a3854d165e06f40f9866302d219f421f815b0d550376352807500de0b7433e807100e605a40ab866305720f1c21d86aa805711d41ae835906b6008c091802b0049029e1558156800f001c00a4045808a271409a82f5028d029603d807d014a029c5d340d781260b9c5ff40a9969607ea011c02307ea079c05440c7934a06e205ec07d017902a621985cf086d0146089811500a1027658a8317121902561bc837d030501464ae811d13c501361c3834504a100de1ab81e4805f0df4063401986ba0d6c1a582f6800f2ce41714005875e0ee424784a500320bfc21e83430152110c222844700a206cc26185a10b5205ec1eb837d06f209e4597854f031a0a2c0268349028209740178145142a14144ff816f000a05ac00380dd03be098a017c2ff060e26ec01780371319013617f814104ba0c3404e804d07920cc419a8095028a0c1c155802f05320c0401b8984812b025406b85051426081450840d793f608144fa409586e2001450880d7026d013617f817d030202544ef804d000a001c06e836e812b05040a1814502c226fc04a899680a3006417f843d068602a4223844501ea0f04186838d02ba062c0c6818700a218e41e4893d02fa060413a893702c224ca028c331066a250c49f807500a2092a0aec0f500320bfc1868343028205dc49c40f580320bfc1a183b906922512054c3b9091e15fa00cc1f101520064117800d07da057411783af077209142b0877d0e3e11fc21d80f50336231a122c22f075e12942aa81d50c4e245a054c019075e0a5c0548064803307c411783af077209141a2837904b20f4c22085610aaa189c28e831d0032206a127c0ed02a909160f8822f0772123c12285b3096611041f3831d0866076c46381210c4e156c29a8b370ff109160f8851d0032155431381f10772123c0c1877d0abe2b142598441063a1fc2121c379041d07c6121822f0cfe0ebc0a0825d077207c4459873506f2031c1e982750ac2213c2aa84990c4e08244714243845e0ebc25288ef03aa15843be8706845f0ebc1dc82d083e30ee40f888b10a1622ca0f8c1f1075e0ee4247852b015200320f8c77501521d820cdc34506f20f4a054c3790335027e1f384330646027c05441e586fa132a0eac47f09a5))) (q (q (ReplayFast.packedGroup 6 0x1e74021852104fe06bc076815f0dfd00ce008801707ee10ac01a8071090a001c0b38033035e167415582af008e1ffc24a887c808f2ffc06b841302a100ce0b3843b000204242cb84bf0a121214013868705fe024c10c8291052a26b45ec85bb06e6012c520803302c6111c05c4017802e00440038107003a06bc03884850282006c29785910b2e163c2cc853b097e2b142b28043008e2d1c32b887d05c62e5c21e811b068600c402a82150882111c10e8b7105d200d41828203056202041de84d10225011e2cc8565000e041c53786a9026d010e00880710f3a2d1c3d64017802e224c27d885b103200440388485093e164428e800712be01da00bc81900e20044003852f0a422d1c2c880ed035e14440af863f00ae09fa008c0711036005c48b806b0022281200bc00700360044502881b112a234400888e3002e244a008c011122e041c003401180da160421d8071000e004426d84cf17fe0cec22a844100261a140f18059008603e405e40118556004444a80751035004600380110126049a009c44108860392008c0070b0210ec03880730026004408583bb011e06ac023833b011204a418984551282110422181eb01c901ce2c0843b0d36001c04981e90d06072410c85ad08ae2ddc22080b080db206c03f87cc80a70ec40554007813e01b4029809b0212165c25f85910a3a01c4252859305a600543bf8691015a237c0578173096201cc171800704ee03b40aa890f00fe021401f85ba815f04242c78ac50b22144403884610976110448884c109f6076c0b5409f80a6026c03881fd088201b40848591094a142c04f81d512220064487409f80a613ec036809b02121644288851d002a1dfc1718007122208a40a48269098101fe0d8855680db014c27d807f013601c404f8521168e03b40d7802700da12b41d785170f02126c0d2406d813601fc0298071013e2d1c0d780270a4203b425281090b22075428b806d0f01027e04d80710eae08bc444407f813601c403f873a8137244c03988950f0601c400288f880e713ec029406b894a0af2029c03500e201ac029891708760b4c48989e9068a090c47c405380e201ac02988e3087a1b1440d885d044e0b4c252822b15e208e40d7807280a701ac42e824f00e21244035881b10ba089c34d816d112a09d404d81db00a61104280823a813709d40b8881a80d7026c0358071090a12940df809e809b013401a409f804e06bc5a1843d0ffe16c4425409b80d6052c0aa80ed122a190c0c7407f845e202a035c07f00d6216a036c22f11ed01ae40c87810c8603c4389401f87ea007c0f6823502de034c09c4065814a027a030c443091a08ac03481d5174225a42b5858102e625ec22b8207007d01765398014806b02d402e806b00ca00d4084859103aa01b430887fb002a01844a583a701fa1fc2036c50f017d01ae03580b5013604242c8851d07ce02bc19f85c5047201b41ba40af813601ac05a83e7026a04242c78ac50b2214742c9847d003225bc21481af1622065c0da85c500ba03044368877048e02b427e8871045a1d4a035c0b501361fec00c809b016a04242c78ac50fee01ac54d8014813702d41fb80af01d2163c56285910a22164c05a83e708fa0c543fd80b70fc6026c0b240b78b8a017400d816d0e6e02b43f640178902005a05ac8cf016a236200bc43d069a005a05ac0b70ed60ebc3fc848100d6051c247800510f205dc0e580b512d102de05b806502f621e43fc867709f6211411381e900ee2cc40d7811517de003205bc17b10f2233c05b87f90902017427d8845044e03bc45982a9118e0e9c08e8a6115e205e20bdc0bf0ff2233c0be817b162105f6240805d035e06c4032810711660eb400b417b919e02dc3fc848100ba149457884af023a0eb4463812f116505e63458974816f10ec05b806482ef19dc21d843d00ca05b4459407b80f601f421b416f846a1c620b5c4e905c5058604988e480db08940b6806c81df10f4077415d86921cd43328a8682af2abc55a8391143103fe25380fe82a306545798aee829b009c0d7851d08fa152410b8b110b5502ae21e80aa828f01ac1dc88d8815f02bc3ec4145844e122c2d881af003a22dc28b411d894e2c5a061c44307be10ec120810903ee142c164898f0512165c0e08579097e140c0d08a310632030c08e4143856e0a8200cc5c5003104de00a8a7313ca0f4a084c52f093e122440a8109120e10ec24d87c88213127c243852f0912242c3478019821200641b24135836e132400e412187ce10a40cb40ab8312116c2328b2c807f00fc055411d807e0c7a089c03f09ad044615d84ec81e710f424083ad06862e82077c3ad0b12074400b40e58982003205ac257001901d608887cc80e7005c4894071919201c43e7891d0946164428e8073123220740d88b1102ce225a039c91d00e2128c2c8851d00e601d40d78975103901d6039891d00e2128c2c8851d003a20740838785175e1c5a039c07312de207442f891d00e2128c2c8851d035e2c4427d889680e7217c40e87cf0e2e016c24c891d00e2128c2cb85090b22147403981af1622075c44b81bb05020392039c3e506722472038c717070223ea005c0b5035e020c038809704522f140058707022610f40418071012e12a4163400b80ea1afc038809700161c7c04182b904221c5409080730a36) (ReplayFast.packedGroup 6 0x1ec002c005011d008e1f3838d0156041c011804a807b005c0f4801300ba023a016c2f1011d00961a480b91291007e595800c802f007c05780170159007e05680af003e2e8c01e401f800202b405784ad017a030c05f81b1014e00b2001c01f00fa024418580250006038402f404d846e0412000c0010099004e000801281a700040ce40cf80020572066c0010df9002e000800a813b000404e40cb80020a72006c0010019031600081a28187000417640bf8002270a05ec0010b1902e60008734816f00044b240b580021a22058c00113d502be00089e8815b00044dc40ab800218c2054c0010c55028600086b8813f000442a409b8002223a04bc00111fd023e00088128113000442740858002201a041c00111b9020600088e880ff00043c5407b80021fa203ac0010fbd01ce00087d080e300043eb406b80021812032c00110c5016600088f480af0004454405380022432023c001124d00e6000886a80670004442402b800220c2013c0010f81007600087c6803300043a1401786b21092007c359000d000600080190b8a041c01583e7003a06d40234001801e273c2c78ac50b2e12fc2c8851d00ae00640008017004e00cc02c88a105c62a6c4464033801e000400a88271536203a013c5110a3a015c00c8001114a00e4415401780ae000401381af002e2294588882a802f006402b800f000200cc0298059002d014e00a828f104d00ce02b80190002220402c88028033003c039806500a6006403a8027035e00cc08485910a3a2c442cb84bf006a01ac3af82230ea901ae00c8075004e06bc01981090b22147411f80f100e1014e00c8075004e06bc01981090b221474588800f00d6014c3ad4075801e10a41a980738066000408484fb0b22087c039878d029901ce084858f158a01cc000800f120600d42138607059e2ab403a860311fa14ac1d98b57022d01d600082c3125608bc48f4073801e00043c9878f0ef62a6c3c3401980020064415873f002a08bc4074019806613ec007842100321ce403987eb12ce2022039c01900661ce400a800f084204242cc85650b1e2b142528073098a1ff2039c3b915360dec0e188048033003c090401785c622841478880801f003c00c8016801f003c1f6807b00e608cc118847904f5003e0398233046211e424c8019004e003c5a281b880e7006403983ed093211ec084859100020a7c1ad8007024618fc253814c80e7274c1f6849908f60d5408485910aaa0064000812b06ba0a7c106800700e618f403a8287022201fc0488393062501fe00c8001022d01d6215812c80e7126404980fb038e02a4148817e80330064019407182b2025a02cc52f0b22144428e8b47007203da02bc4fb006500061fb801700b2009c000843f021216442b481af00ae0ffa000c071000204242c8851d087601640b380a5005601cc16c8027035e263c035407380e20164052802b07ee031c013407180b2009c0d7854100b20004084859102ce1f9439c846a80d7220c588880480b3059c1fb805900e200040848591035e16dc155806b03222674076816100e501ae0358bd1012206e2039c007000204242c8805900e206bc28e8b1100e5000e536800280e7016400081090b2211f421d807f01fe1ca2038c167006a016400081090b22144428e83f7085601c401c868705220b8c1c28a8c80e30fdc21580710cca0a44546407187ee10ac0fd81f503ce02440b380cf021a0714003813d07821994185815680d7079c09d4059800204242cb84bf0b2215a402c8093087601ac03881cf17a212ac417407187ee29bc1e086a908562ad2035c43b00020054084859308fa01ac02c80a501f90166000801502ce04242cb84bf0b2210ec02c84a5090a030c10d80710cbe00d42208345010901c62c9847d00d7047400340598fd61d141d7846a80930e7c003404596a6001a01ec04906b200f402280cc80af0abc01a404d80d6228c414800b00e220a4035804d00d6228c414800b12420164003890513da120449684a500ad01c6038879080d720a4004890509f6219c113806b000e07a4496848f124227b402e8441086a0ba45a883dd02a501761ab82f1162616cc08f8555049a0d3a02bc05d00ad01ae02c898b124224b425287911052002c03980f114be13cc4338a0f029d0166097892111de25940358059114501ce0b4896480e308a4078823b0a46159427a892101ce0364003811f124224141be886116a5013645182290e3e2484038879101e208ec2918565009901c64b288a300e22ce4291856512ca12b438f89210d5a24141be8035068a03ec1e983f503ce0ed4069800680e3024c076895280df12941d383b7024a168422f85290aed01b624085a080d70eb41ac836700bb03b4296882880b31ab409881e904de1c74050867a80af0df40c2404f859600d2021c45309c900e65888b39035e013a019c0330072005c01a8059002e00cc02b8043035e177c25185910b3214742b2805d0fc20b94588806f01d5017612d8349006a020c02e801512ee094402d872480b30e2c1c28083028a1b9202bc043002e0ae419280e302a901560ee83290195010e00b83e70b8a010c01981b5009700ac023c0c506c9010e083801680670bdc00bc0010c0e10ac151401182d2056a003c0330022005c21d81670f5a004400b8001021216442888071000e)) (q (ReplayFast.packedGroup 5 0x4c006800107be01dc0cc807b08e215c408180cc80ef003400e80730196043a016c23d035e00b2037c04b03f22aaa036c43b0002041c030406b8092169202dc0ed00b5018621e808080ab2b641878055069100b60308285005a0982030c06108ee02cc34a890080c307a45a4828d03e90136035806080070bcc0014033807e0052018c349017210ac524402f86aa003c1da83a711c1008e21e80328043009c042803300f60f8200fc039039a01c200dc44108860ba400f40138026008c0f4834f04de01f401780dc8027004c0f48b77014a09bc23b80f4802700c403980130036008408f803100020124025809708e22c4c12b800c806300141d38021023e129400d8013016e013428384410061013600d8013016e008408f800108fe09cc037403186ee01b2010c0210062028438e81148043004c018801b0252008c0f483ed00421a5421b808710ae09b40934031803600040098059087e003402380a1012200c42c0856916d206bc03b403183d2013422a80310882086404683a2802707a40498bc9051a004a048c343008d01ee00081b10009017e04a825880b7003c1b3404b8162011c1da805280930e9c1d480808087003c024403585ae00d2020c05b006900fe1a28034807b0b0c01a400785ea001a017c2f9000d00b6099800680570bec00340238262001a010c9d30505004e53480c880232e541244005809600ac2528005001200b42d38023000200bc00883ed006a0084042801302d20bd41758ba100f60cec2778ae9062201d402081d28023012c01584a5000a002401685490b6616042ba8011000100be025802b094a0014004802d004600bc00982f50e220cec5d0402f809600ac2528005001200b42d38001010a008401a402d805a005c011802f08820014000804b01260bd45e8871105560cec19684550b0215a41ff81af01aa1a1a017c017004602ac0c9802d810a0eb400a4023802a001c01580050012129402583a7076e15242d085b30a5213f4006802d16560ba455e808e80330d0c08d857f01a21602009c02b0882110c32f800c802302a4006848d07be110c0f78363082212ec27e84570086081c0b9803e800b00ac0028019010a012c05581e90202004400980c1000e01d401a8491068215fc1df808e8033006403d8005010a00ac00a83ad0686008c408808f005e09d403a800b06fa0b0412c800d08820f945c681d2805f00bc0054023802a01ec01e802a803300ac0038023002900160838019005602ac0b6807b000a0052025c04b005501760838000809710f40428015015610ec000816d00f6041c01e402d888200b201ec0050031008e0118019007a) (q (ReplayFast.packedGroup 4 0xa422080a5002604fc0028481002e000404e8019001e014c00f8005000202742408013027e029400683ed0c6a00a422080170032003c01c8227008e0ba4029802f005600244d285ad05b60092007c013002e25a4034804b04e6003c0158b49134a16b200cc061087a020c02c80b900bd00260098017090212bc292805b0059000627d8001006a02e2000c035007600043328035007602dc004801900f60074013807100e60eb41074019807600d4007800d05b2031c0184001801602dc0048001016a012c0248021007a01ec00283e105c6026c02b835706fa006400d85ae807b0074039838300d500ee01a800d07ca0d2405c803b0812050c15f803d009607e416a403d801e24ec03c80a3008900ee00683e500ce00d405c8349007610043328ab2807700d4006834907ca100c21c804e806b003401d83c30572015403182b90cca1094027800f08262c8c025806f154200d44c8403b8856002c01d866513262a340208293003a01c4039811900a20ee406f82de803f012c1774007801e001c0d480070085003600f8005001a10a40ba8353069202e44a48aa9018a00f40418097088603ca00fc00d00020f7c002804d00e2066403d843b0ae21494588805709f6007a026c00d000a002400084a500ee005c21d804d002e02ec0004077800a) (ReplayFast.packedGroup 3 0x2000c002800f0012023c04b8053013e034c24083a70606001c21d805c8013001402580010012011c01c83a7007e00dc0054009801e00140258003016a000404e800d00221204004806504ea125c13585b300fe1444036859504be152408f81db0092036c14a8bc88023005403a8033012a0e9c2f8400f800a000c00682e30136015c004c03f012a0e9c02f8a4b08820ba4595400580020024002800c8013096c067400781720184011843d01060164044809503fd0016095800680070034009800501320fb40f486950c6a00440e4808b0b5a000c1a889dc800b00341f6863505d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18055 : (runProg 6 (evenMask 217) (s18055,get4 s18055 0) p18055).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h52 h56 h64 h76 h84 h86 h90 h96 h100 h106 h107 h110 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u94 := (R u126 (R u96 (R u86 Z1541 86) 96) 126)
  have u118 := (R u126 (R u117 (R u86 Z2807 86) 117) 126)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u128 := (R u126 (R (R (R (R (R Z3210 u94 94) u110 110) u118 118) u122 122) u125 125) 126)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have u108 := (R (R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112) u124 124)
  have good : Claims4 f s18055 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5366 u90 90) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1137 7),(R Z7287 u108 108),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2602,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R Z268 u22 22),Z5536,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u96 Z1580 96),(R (R Z7750 u28 28) u108 108),(R u96 Z1580 96),(R u96 Z1580 96)⟩,(R u62 (R u57 Z2972 57) 62),(R Z4590 u107 107)⟩,⟨⟨Z503,(R (R (R Z5801 u107 107) u112 112) u127 127),Z503,Z503⟩,Z1931,Z3498,(R (R (R Z4847 u76 76) u100 100) u124 124)⟩,⟨⟨(R u71 Z749 71),Z6858,(R u71 Z749 71),(R u71 Z749 71)⟩,Z2251,Z3827,Z5030⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5398 u90 90) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 (R u86 Z1210 86) 96),(R Z7446 u28 28),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R Z4287 u90 90) u112 112)⟩,⟨⟨(R u71 Z322 71),Z5572,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u65 Z1694 65),(R Z7812 u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z3094 u28 28) u64 64),(R Z4655 u112 112)⟩,⟨⟨Z609,(R (R Z5841 u112 112) u124 124),Z609,Z609⟩,(R u7 Z1995 7),Z3568,(R (R Z4896 u76 76) u124 124)⟩,⟨⟨(R u1 Z827 1),Z6966,(R u1 Z827 1),(R u1 Z827 1)⟩,(R (R Z2344 u110 110) u125 125),Z3873,(R (R (R Z5087 u84 84) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5448 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1341,(R (R Z7529 u28 28) u52 52),Z1341,Z1341⟩,Z2825,(R Z4324 u100 100)⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5679 u100 100) u107 107) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1761 u100 100),Z3339,(R (R Z4754 u76 76) u84 84)⟩,⟨⟨Z652,Z6635,Z652,Z652⟩,(R u56 Z2042 56),Z3647,(R Z4947 u90 90)⟩,⟨⟨Z938,Z7050,Z938,Z938⟩,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R Z3978 u76 76) u84 84),(R (R Z5146 u84 84) u124 124)⟩⟩,⟨⟨⟨Z164,(R Z5488 u112 112),Z164,Z164⟩,⟨(R Z1470 u30 30),(R Z7623 u108 108),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u57 Z2941 57),Z4403⟩,⟨⟨(R u65 Z418 65),Z5726,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1831,Z3413,(R (R (R Z4798 u76 76) u90 90) u127 127)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z6791 u52 52),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,(R u121 Z2128 121),Z3759,(R Z4991 u100 100)⟩,⟨⟨(R u86 Z1051 86),Z7195,(R u86 Z1051 86),(R u86 Z1051 86)⟩,(R u57 Z2515 57),(R (R Z4047 u76 76) u127 127),(R (R Z5326 u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5372 u90 90) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1149 7),Z7346,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2612 u118 118) u122 122),(R Z4254 u90 90)⟩,⟨⟨Z288,(R Z5551 u107 107),Z288,Z288⟩,⟨(R u96 Z1637 96),(R (R Z7761 u28 28) u52 52),(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R u57 Z3021 57),(R (R Z4614 u107 107) u124 124)⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z5809 u107 107) u124 124),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,Z1951,Z3512,(R (R Z4868 u76 76) u107 107)⟩,⟨⟨Z765,Z6866,Z765,Z765⟩,Z2261,Z3833,(R Z5037 u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5406 u90 90) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u57 Z1242 57),Z7471,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),(R Z4295 u90 90)⟩,⟨⟨(R u71 Z327 71),(R (R Z5586 u124 124) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u65 Z1701 65),(R Z7825 u52 52),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4672 u112 112) u127 127)⟩,⟨⟨Z628,(R Z5855 u124 124),Z628,Z628⟩,(R u71 Z2010 71),Z3575,(R Z4907 u84 84)⟩,⟨⟨(R u65 Z847 65),(R Z6996 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u62 Z2356 62),Z3877,(R (R Z5103 u84 84) u100 100)⟩⟩,⟨⟨⟨Z88,(R Z5455 u107 107),Z88,Z88⟩,⟨Z1369,(R Z7559 u52 52),Z1369,Z1369⟩,(R Z2851 u53 53),(R Z4343 u112 112)⟩,⟨⟨(R u71 Z363 71),(R (R Z5686 u100 100) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1790,Z3353,(R (R (R Z4761 u76 76) u84 84) u112 112)⟩,⟨⟨Z659,(R Z6683 u52 52),Z659,Z659⟩,(R (R (R Z2077 u100 100) u112 112) u120 120),Z3672,Z4955⟩,⟨⟨(R Z964 u84 84),Z7104,(R Z964 u84 84),(R Z964 u84 84)⟩,(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z3990 u76 76),(R (R (R Z5164 u84 84) u107 107) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z5501 u124 124),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1490,Z7667,Z1490,Z1490⟩,(R u57 Z2946 57),(R (R Z4477 u100 100) u107 107)⟩,⟨⟨(R u65 Z430 65),(R (R Z5736 u112 112) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1871,Z3427,(R (R Z4814 u76 76) u100 100)⟩,⟨⟨(R u7 Z716 7),(R Z6814 u108 108),(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R (R u106 Z2186 106) u108 108) u122 122),Z3776,(R Z4997 u100 100)⟩,⟨⟨(R u117 (R u86 Z1058 86) 117),Z7241,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,(R u121 Z2541 121),Z4103,(R (R Z5338 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5385 u90 90) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1167 71),Z7378,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2635 u52 52),(R (R Z4268 u90 90) u100 100)⟩,⟨⟨(R u86 Z292 86),(R Z5559 u112 112),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z7776,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,(R u57 Z3031 57),(R Z4621 u112 112)⟩,⟨⟨Z550,(R Z5818 u112 112),Z550,Z550⟩,(R (R Z1974 u110 110) u118 118),Z3522,(R (R Z4876 u76 76) u112 112)⟩,⟨⟨Z780,(R Z6878 u108 108),Z780,Z780⟩,Z2310,Z3859,(R Z5045 u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5417 u90 90) u124 124) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u121 Z1276 121),Z7494,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z4308 u90 90) u124 124)⟩,⟨⟨(R u71 Z333 71),(R Z5658 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1725,(R Z7843 u108 108),Z1725,Z1725⟩,Z3231,(R Z4703 u124 124)⟩,⟨⟨Z635,Z6011,Z635,Z635⟩,(R u71 Z2018 71),Z3593,(R (R Z4914 u84 84) u112 112)⟩,⟨⟨Z879,Z7016,Z879,Z879⟩,(R u62 Z2368 62),Z3881,(R (R Z5114 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5463 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1389,(R Z7586 u52 52),Z1389,Z1389⟩,(R u56 Z2881 56),Z4379⟩,⟨⟨(R u71 Z367 71),(R (R (R Z5692 u100 100) u112 112) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1817 u107 107),Z3373,(R (R (R Z4767 u76 76) u84 84) u127 127)⟩,⟨⟨(R Z677 u30 30),(R Z6744 u108 108),(R Z677 u30 30),(R Z677 u30 30)⟩,(R (R (R Z2081 u100 100) u112 112) u120 120),Z3716,(R Z4965 u127 127)⟩,⟨⟨Z973,(R Z7154 u108 108),Z973,Z973⟩,Z2463,(R Z4018 u76 76),(R (R (R Z5176 u84 84) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5524 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z7713,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u121 Z2956 121),(R (R Z4486 u100 100) u112 112)⟩,⟨⟨Z452,(R Z5742 u127 127),Z452,Z452⟩,Z1902,Z3452,(R (R Z4819 u76 76) u112 112)⟩,⟨⟨(R u7 Z723 7),(R Z6835 u108 108),(R u7 Z723 7),(R u7 Z723 7)⟩,Z2198,Z3783,(R Z5005 u112 112)⟩,⟨⟨(R u86 Z1108 86),(R Z7254 u28 28),(R u86 Z1108 86),(R u86 Z1108 86)⟩,(R u121 Z2548 121),(R (R Z4126 u84 84) u90 90),(R (R Z5355 u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5391 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1182,(R (R Z7393 u52 52) u108 108),Z1182,Z1182⟩,Z2646,(R (R Z4279 u90 90) u107 107)⟩,⟨⟨(R u71 Z318 71),(R Z5566 u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u1 Z1663 1),(R Z7799 u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z3059 121),(R Z4643 u124 124)⟩,⟨⟨Z557,(R Z5827 u127 127),Z557,Z557⟩,(R u7 Z1984 7),Z3550,(R (R Z4883 u76 76) u112 112)⟩,⟨⟨(R u1 Z814 1),Z6920,(R u1 Z814 1),(R u1 Z814 1)⟩,Z2320,Z3863,(R (R (R Z5076 u84 84) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5443 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z7518 u108 108),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R (R u117 Z2771 117) u125 125),Z4314⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5673 u100 100) u107 107) u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u106 Z1755 106),Z3319,(R (R Z4732 u124 124) u127 127)⟩,⟨⟨Z647,Z6329,Z647,Z647⟩,(R u71 Z2023 71),Z3613,(R Z4941 u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z7027 u108 108),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z2407,Z3885,(R (R (R Z5136 u84 84) u100 100) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5481 u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1393,Z7613,Z1393,Z1393⟩,(R (R u56 (R Z2904 u52 52) 56) u64 64),Z4391⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5707 u100 100) u124 124) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1823,Z3385,(R (R Z4791 u76 76) u90 90)⟩,⟨⟨Z689,(R Z6760 u108 108),Z689,Z689⟩,(R u121 (R u106 Z2115 106) 121),Z3739,(R Z4972 u112 112)⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R Z7167 u108 108),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,(R Z2479 u64 64),(R (R Z4041 u76 76) u124 124),(R (R Z5315 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5530 u100 100) u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1569,(R Z7723 u108 108),Z1569,Z1569⟩,(R u121 Z2963 121),(R (R Z4510 u100 100) u127 127)⟩,⟨⟨(R u106 Z473 106),(R (R Z5794 u107 107) u124 124),(R u106 Z473 106),(R u106 Z473 106)⟩,(R u117 Z1911 117),Z3469,(R (R Z4838 u76 76) u100 100)⟩,⟨⟨(R u71 Z742 71),(R (R Z6844 u28 28) u108 108),(R u71 Z742 71),(R u71 Z742 71)⟩,Z2247,Z3789,(R Z5011 u127 127)⟩,⟨⟨(R (R (R u86 Z1127 86) u94 94) u118 118),Z7275,(R (R (R u86 Z1127 86) u94 94) u118 118),(R (R (R u86 Z1127 86) u94 94) u118 118)⟩,(R Z2581 u52 52),(R Z4135 u84 84),(R (R (R Z5361 u90 90) u100 100) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5367 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1139 7),(R (R Z7288 u52 52) u108 108),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2607 u118 118) u122 122),(R (R Z4162 u84 84) u112 112)⟩,⟨⟨Z269,Z5537,Z269,Z269⟩,⟨(R u96 Z1581 96),(R Z7751 u28 28),(R u96 Z1581 96),(R u96 Z1581 96)⟩,Z3018,(R (R Z4594 u107 107) u112 112)⟩,⟨⟨Z514,(R Z5802 u107 107),Z514,Z514⟩,Z1945,Z3501,(R (R (R Z4848 u76 76) u100 100) u127 127)⟩,⟨⟨(R u71 Z751 71),(R Z6859 u108 108),(R u71 Z751 71),(R u71 Z751 71)⟩,Z2252,Z3828,(R Z5034 u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5401 u90 90) u112 112) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R Z7450 u28 28),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R Z4288 u90 90) u112 112)⟩,⟨⟨(R u71 Z324 71),(R Z5575 u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u65 Z1695 65),Z7818,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z4666 u112 112) u124 124)⟩,⟨⟨Z620,(R (R Z5842 u112 112) u127 127),Z620,Z620⟩,(R u7 Z1996 7),Z3569,(R (R (R Z4903 u76 76) u124 124) u127 127)⟩,⟨⟨(R u65 Z840 65),Z6975,(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z2345 u110 110) u125 125),Z3874,(R (R Z5090 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5449 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1358,Z7547,Z1358,Z1358⟩,(R u56 Z2830 56),(R Z4334 u107 107)⟩,⟨⟨(R u7 Z344 7),(R (R Z5680 u100 100) u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1773,Z3341,(R (R Z4757 u76 76) u84 84)⟩,⟨⟨Z653,Z6653,Z653,Z653⟩,(R u56 Z2044 56),Z3656,(R (R Z4950 u90 90) u124 124)⟩,⟨⟨Z940,Z7075,Z940,Z940⟩,(R (R Z2449 u107 107) u112 112),(R (R Z3985 u76 76) u90 90),(R (R Z5147 u84 84) u127 127)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5492 u112 112) u124 124),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1472 u30 30),(R Z7627 u108 108),(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u57 Z2942 57),(R Z4415 u124 124)⟩,⟨⟨(R u65 Z422 65),(R Z5730 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1833,Z3415,(R (R Z4801 u76 76) u100 100)⟩,⟨⟨Z705,(R Z6802 u108 108),Z705,Z705⟩,(R u106 Z2171 106),Z3760,(R (R Z4993 u100 100) u107 107)⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),(R Z7200 u52 52),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,(R u57 Z2516 57),(R Z4059 u90 90),(R (R Z5328 u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5382 u90 90) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z1158 71),(R Z7355 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2613,(R Z4255 u90 90)⟩,⟨⟨(R u86 Z289 86),(R (R Z5552 u107 107) u112 112),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u96 Z1638 96),(R (R Z7763 u28 28) u108 108),(R u96 Z1638 96),(R u96 Z1638 96)⟩,(R u57 Z3022 57),(R (R Z4618 u107 107) u127 127)⟩,⟨⟨(R Z545 u107 107),(R (R Z5810 u107 107) u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,Z1957,Z3517,(R (R (R Z4869 u76 76) u107 107) u112 112)⟩,⟨⟨Z771,(R Z6874 u108 108),Z771,Z771⟩,Z2262,Z3837,(R (R Z5040 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5407 u90 90) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u57 Z1245 57),(R Z7479 u108 108),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),(R (R Z4305 u90 90) u124 124)⟩,⟨⟨(R u71 Z329 71),(R (R Z5654 u100 100) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1712,(R Z7827 u108 108),Z1712,Z1712⟩,(R u62 Z3181 62),(R Z4687 u124 124)⟩,⟨⟨Z629,(R Z5856 u127 127),Z629,Z629⟩,(R u71 Z2012 71),Z3579,(R (R Z4909 u84 84) u100 100)⟩,⟨⟨(R u65 Z849 65),(R Z6998 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u62 Z2358 62),Z3878,(R Z5104 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5456,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1377,Z7581,Z1377,Z1377⟩,(R u117 Z2863 117),Z4347⟩,⟨⟨(R u71 Z364 71),(R (R Z5687 u100 100) u112 112),(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1813 u100 100) u107 107),Z3355,(R (R Z4762 u76 76) u84 84)⟩,⟨⟨Z663,(R Z6738 u28 28),Z663,Z663⟩,(R (R Z2078 u100 100) u112 112),Z3674,Z4958⟩,⟨⟨(R Z966 u84 84),(R (R Z7133 u28 28) u108 108),(R Z966 u84 84),(R Z966 u84 84)⟩,(R (R Z2453 u107 107) u127 127),(R Z3994 u76 76),(R (R Z5165 u84 84) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R (R Z5508 u124 124) u127 127),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R (R Z1495 u94 94) u125 125),Z7668,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u57 Z2947 57),(R (R Z4478 u100 100) u107 107)⟩,⟨⟨(R u65 Z431 65),(R (R Z5737 u112 112) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1897 u53 53),Z3428,(R Z4815 u76 76)⟩,⟨⟨(R u7 Z719 7),Z6815,(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R (R u106 Z2187 106) u110 110) u122 122),Z3778,(R (R Z5000 u100 100) u124 124)⟩,⟨⟨(R u117 Z1064 117),(R Z7244 u108 108),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u121 Z2542 121),(R Z4114 u124 124),(R (R Z5339 u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5388 u90 90) u107 107) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1171 71),Z7383,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2640,(R Z4271 u90 90)⟩,⟨⟨(R u86 Z293 86),Z5560,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z7777,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,(R u57 Z3032 57),Z4627⟩,⟨⟨Z551,(R (R Z5821 u112 112) u124 124),Z551,Z551⟩,(R (R Z1975 u110 110) u118 118),Z3524,(R Z4877 u76 76)⟩,⟨⟨(R u96 Z787 96),(R (R Z6879 u52 52) u108 108),(R u96 Z787 96),(R u96 Z787 96)⟩,Z2316,Z3860,(R Z5046 u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5419 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 Z1277 121),(R Z7497 u108 108),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z4309 u90 90) u127 127)⟩,⟨⟨(R u7 Z335 7),(R (R Z5661 u100 100) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u106 Z1743 106),(R (R Z7844 u52 52) u108 108),(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R Z3232 u64 64),(R Z4704 u124 124)⟩,⟨⟨Z641,Z6213,Z641,Z641⟩,(R u71 Z2019 71),Z3594,(R (R Z4919 u84 84) u124 124)⟩,⟨⟨(R Z887 u22 22),Z7017,(R Z887 u22 22),(R Z887 u22 22)⟩,Z2401,Z3882,(R (R Z5127 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5474 u107 107) u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1390,(R Z7590 u28 28),Z1390,Z1390⟩,(R u56 Z2888 56),(R Z4386 u107 107)⟩,⟨⟨(R u71 Z369 71),(R Z5693 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1819,Z3375,(R (R (R Z4787 u76 76) u90 90) u100 100)⟩,⟨⟨Z679,(R Z6754 u28 28),Z679,Z679⟩,(R (R (R Z2082 u100 100) u112 112) u120 120),Z3733,(R Z4967 u100 100)⟩,⟨⟨Z976,Z7155,Z976,Z976⟩,(R Z2475 u64 64),(R (R Z4022 u76 76) u112 112),(R (R (R Z5177 u84 84) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5525 u100 100) u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1553,(R Z7714 u108 108),Z1553,Z1553⟩,(R u121 Z2957 121),(R Z4492 u100 100)⟩,⟨⟨Z457,(R Z5745 u124 124),Z457,Z457⟩,(R u117 Z1903 117),Z3454,(R Z4820 u76 76)⟩,⟨⟨(R u7 Z725 7),(R Z6837 u52 52),(R u7 Z725 7),(R u7 Z725 7)⟩,Z2204,Z3784,Z5006⟩,⟨⟨(R u86 Z1114 86),(R (R Z7255 u28 28) u52 52),(R u86 Z1114 86),(R u86 Z1114 86)⟩,(R u121 (R u117 Z2550 117) 121),(R (R Z4127 u84 84) u90 90),(R (R (R Z5356 u90 90) u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5395 u90 90) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u56 Z1189 56),Z7416,(R u56 Z1189 56),(R u56 Z1189 56)⟩,Z2660,(R Z4282 u90 90)⟩,⟨⟨(R u71 Z319 71),(R Z5567 u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u1 Z1672 1),Z7800,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z3069 u107 107) u124 124) u127 127),(R Z4644 u124 124)⟩,⟨⟨Z561,(R Z5830 u124 124),Z561,Z561⟩,(R u7 Z1986 7),Z3563,(R (R (R Z4887 u76 76) u112 112) u124 124)⟩,⟨⟨(R u1 Z817 1),Z6925,(R u1 Z817 1),(R u1 Z817 1)⟩,Z2321,Z3864,(R (R Z5077 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5445 u100 100) u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z7520 u52 52),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R u62 (R u56 Z2783 56) 62),Z4315⟩,⟨⟨(R u7 Z339 7),(R (R Z5674 u100 100) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u106 Z1756 106),Z3326,(R (R Z4733 u76 76) u84 84)⟩,⟨⟨Z649,Z6331,Z649,Z649⟩,Z2030,Z3620,(R Z4944 u90 90)⟩,⟨⟨Z917,Z7028,Z917,Z917⟩,Z2409,(R Z3939 u107 107),(R (R (R Z5137 u84 84) u100 100) u127 127)⟩⟩,⟨⟨⟨Z161,Z5482,Z161,Z161⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R Z7614 u108 108),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,(R u57 Z2938 57),(R Z4396 u112 112)⟩,⟨⟨(R u1 Z398 1),(R Z5719 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1825,Z3386,(R (R (R Z4792 u76 76) u90 90) u112 112)⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z6761,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,(R u121 (R u106 Z2117 106) 121),Z3741,Z4974⟩,⟨⟨Z1023,(R (R Z7168 u52 52) u108 108),Z1023,Z1023⟩,(R Z2480 u64 64),(R (R Z4042 u76 76) u124 124),(R Z5316 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5531 u100 100) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1571,(R Z7727 u108 108),Z1571,Z1571⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4512 u100 100) u127 127)⟩,⟨⟨(R u106 Z484 106),(R (R Z5795 u107 107) u127 127),(R u106 Z484 106),(R u106 Z484 106)⟩,(R u117 Z1914 117),Z3470,(R (R (R Z4840 u76 76) u100 100) u107 107)⟩,⟨⟨(R u71 Z745 71),(R (R Z6846 u28 28) u52 52),(R u71 Z745 71),(R u71 Z745 71)⟩,Z2248,Z3823,(R Z5023 u107 107)⟩,⟨⟨(R (R (R u86 Z1128 86) u94 94) u118 118),Z7278,(R (R (R u86 Z1128 86) u94 94) u118 118),(R (R (R u86 Z1128 86) u94 94) u118 118)⟩,(R Z2582 u52 52),(R (R Z4144 u84 84) u100 100),(R (R (R Z5362 u90 90) u100 100) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5368 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1141 7),Z7300,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2608 u118 118) u122 122),(R (R Z4181 u84 84) u124 124)⟩,⟨⟨(R Z270 u22 22),(R Z5540 u124 124),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u96 Z1582 96),(R (R Z7752 u28 28) u52 52),(R u96 Z1582 96),(R u96 Z1582 96)⟩,(R u57 Z3019 57),(R Z4602 u107 107)⟩,⟨⟨Z515,(R (R Z5805 u107 107) u124 124),Z515,Z515⟩,Z1948,Z3503,(R Z4853 u76 76)⟩,⟨⟨Z758,Z6864,Z758,Z758⟩,Z2259,Z3829,(R Z5035 u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5402 u90 90) u112 112) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1235,(R (R Z7451 u28 28) u52 52),Z1235,Z1235⟩,(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z4291 u90 90)⟩,⟨⟨(R u71 Z325 71),(R Z5576 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u65 Z1698 65),(R Z7823 u108 108),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u62 (R u57 Z3125 57) 62),(R (R Z4667 u112 112) u124 124)⟩,⟨⟨Z621,(R (R Z5845 u112 112) u124 124),Z621,Z621⟩,(R u7 Z1997 7),Z3570,(R (R Z4905 u84 84) u90 90)⟩,⟨⟨(R u65 Z843 65),Z6985,(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R Z2346 u110 110) u125 125),Z3875,(R Z5091 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5452 u100 100) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1363 u28 28),(R Z7548 u108 108),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u56 Z2833 56),Z4338⟩,⟨⟨(R u71 Z361 71),(R Z5681 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1787,Z3351,(R (R (R Z4759 u76 76) u84 84) u107 107)⟩,⟨⟨Z654,Z6677,Z654,Z654⟩,(R u56 Z2047 56),Z3670,(R (R Z4951 u90 90) u127 127)⟩,⟨⟨Z943,Z7090,Z943,Z943⟩,(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R Z3986 u76 76) u90 90),(R (R (R Z5158 u84 84) u107 107) u112 112)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z5493 u112 112) u127 127),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1473,Z7636,Z1473,Z1473⟩,(R u57 Z2944 57),(R Z4418 u127 127)⟩,⟨⟨(R u65 Z424 65),(R Z5731 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1836,Z3422,(R (R Z4806 u76 76) u112 112)⟩,⟨⟨(R u7 Z710 7),(R Z6804 u52 52),(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z3762,(R (R Z4995 u100 100) u112 112)⟩,⟨⟨(R u86 Z1054 86),Z7220,(R u86 Z1054 86),(R u86 Z1054 86)⟩,(R u121 Z2535 121),Z4067,(R Z5329 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5383 u90 90) u107 107) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1161 71),Z7370,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2632,(R Z4259 u90 90)⟩,⟨⟨(R u86 Z290 86),(R Z5553 u107 107),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R (R Z7764 u28 28) u52 52) u108 108),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,(R u57 Z3029 57),(R (R Z4619 u107 107) u127 127)⟩,⟨⟨Z547,(R (R (R Z5816 u107 107) u124 124) u127 127),Z547,Z547⟩,Z1963,Z3519,(R (R (R Z4874 u76 76) u107 107) u124 124)⟩,⟨⟨Z773,Z6875,Z773,Z773⟩,Z2295,Z3854,(R (R Z5041 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5410 u90 90) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u57 Z1248 57),(R Z7483 u108 108),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u117 Z2758 117),(R (R Z4306 u90 90) u124 124)⟩,⟨⟨(R u71 Z330 71),(R (R Z5656 u100 100) u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1715,(R (R Z7828 u52 52) u108 108),Z1715,Z1715⟩,(R u62 Z3191 62),(R Z4688 u124 124)⟩,⟨⟨Z631,(R (R Z5862 u124 124) u127 127),Z631,Z631⟩,(R u71 Z2013 71),Z3589,(R Z4910 u84 84)⟩,⟨⟨Z859,(R (R Z6999 u28 28) u52 52),Z859,Z859⟩,(R u62 Z2362 62),Z3879,(R Z5107 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5457 u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1378,Z7583,Z1378,Z1378⟩,(R u117 Z2864 117),(R Z4363 u124 124)⟩,⟨⟨(R u71 Z365 71),(R (R Z5688 u100 100) u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1815 u100 100) u107 107),Z3357,(R (R Z4763 u76 76) u84 84)⟩,⟨⟨Z674,Z6741,Z674,Z674⟩,(R (R Z2079 u100 100) u120 120),Z3675,(R Z4959 u112 112)⟩,⟨⟨(R Z968 u84 84),Z7147,(R Z968 u84 84),(R Z968 u84 84)⟩,Z2456,(R (R Z4002 u76 76) u100 100),(R (R Z5170 u84 84) u124 124)⟩⟩,⟨⟨⟨Z194,(R Z5521 u100 100),Z194,Z194⟩,⟨(R (R Z1496 u94 94) u125 125),Z7698,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u57 Z2948 57),(R (R Z4479 u100 100) u107 107)⟩,⟨⟨Z440,Z5738,Z440,Z440⟩,Z1899,Z3446,(R (R Z4817 u76 76) u107 107)⟩,⟨⟨(R u7 Z720 7),(R Z6816 u52 52),(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z3780,(R (R Z5001 u100 100) u127 127)⟩,⟨⟨(R u117 Z1067 117),(R Z7250 u28 28),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u121 (R u117 Z2544 117) 121),(R Z4115 u124 124),(R (R Z5352 u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5389 u90 90) u107 107) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1174 71),Z7389,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2644,(R Z4272 u90 90)⟩,⟨⟨Z295,(R Z5564 u124 124),Z295,Z295⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z7780 u52 52),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,(R u57 Z3033 57),Z4630⟩,⟨⟨Z553,(R (R Z5822 u112 112) u127 127),Z553,Z553⟩,(R (R Z1976 u110 110) u118 118),Z3545,(R (R Z4881 u76 76) u124 124)⟩,⟨⟨(R u96 Z798 96),Z6910,(R u96 Z798 96),(R u96 Z798 96)⟩,Z2318,Z3861,(R Z5049 u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5420,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u121 Z1279 121),(R Z7499 u52 52),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z4310 u90 90) u127 127)⟩,⟨⟨(R u7 Z336 7),(R (R Z5662 u100 100) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1744,(R (R Z7849 u52 52) u108 108),Z1744,Z1744⟩,(R Z3233 u64 64),(R Z4707 u127 127)⟩,⟨⟨Z644,Z6215,Z644,Z644⟩,(R u71 Z2021 71),Z3596,(R (R Z4920 u84 84) u127 127)⟩,⟨⟨(R u86 Z897 86),(R Z7018 u108 108),(R u86 Z897 86),(R u86 Z897 86)⟩,Z2402,Z3883,(R (R (R Z5129 u84 84) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5479 u107 107) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1391,(R Z7592 u28 28),Z1391,Z1391⟩,(R (R u56 (R Z2899 u52 52) 56) u64 64),(R Z4387 u107 107)⟩,⟨⟨(R u71 Z370 71),(R (R Z5696 u100 100) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1820,Z3382,(R (R Z4788 u76 76) u90 90)⟩,⟨⟨Z680,Z6757,Z680,Z680⟩,Z2083,Z3735,Z4968⟩,⟨⟨Z982,(R Z7163 u108 108),Z982,Z982⟩,(R Z2477 u64 64),(R Z4030 u76 76),(R (R Z5185 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5526 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1566,Z7715,Z1566,Z1566⟩,(R u121 Z2961 121),(R (R Z4506 u100 100) u124 124)⟩,⟨⟨(R Z462 u42 42),(R (R Z5752 u124 124) u127 127),(R Z462 u42 42),(R Z462 u42 42)⟩,(R u117 Z1905 117),Z3456,(R (R Z4824 u76 76) u124 124)⟩,⟨⟨(R u71 Z733 71),(R Z6841 u28 28),(R u71 Z733 71),(R u71 Z733 71)⟩,Z2207,Z3786,Z5007⟩,⟨⟨(R (R (R u86 Z1124 86) u94 94) u118 118),Z7273,(R (R (R u86 Z1124 86) u94 94) u118 118),(R (R (R u86 Z1124 86) u94 94) u118 118)⟩,(R u121 (R u117 Z2551 117) 121),(R Z4129 u84 84),(R (R Z5357 u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5396 u90 90) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u56 Z1201 56),Z7420,(R u56 Z1201 56),(R u56 Z1201 56)⟩,Z2663,(R Z4283 u90 90)⟩,⟨⟨(R u71 Z320 71),(R (R Z5570 u112 112) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u65 Z1689 65),(R Z7801 u52 52),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z3092 u52 52) u64 64),(R Z4646 u127 127)⟩,⟨⟨Z564,(R (R Z5837 u124 124) u127 127),Z564,Z564⟩,(R u7 Z1987 7),Z3564,(R (R (R Z4888 u76 76) u112 112) u127 127)⟩,⟨⟨(R u1 Z823 1),Z6939,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2336,Z3866,(R (R Z5080 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5446 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1312 u28 28),(R Z7524 u28 28),(R Z1312 u28 28),(R Z1312 u28 28)⟩,(R u62 (R u56 Z2786 56) 62),(R Z4321 u100 100)⟩,⟨⟨(R u7 Z340 7),(R (R Z5675 u100 100) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1757,Z3333,(R (R Z4735 u76 76) u90 90)⟩,⟨⟨Z650,Z6581,Z650,Z650⟩,(R u56 Z2036 56),Z3642,(R (R Z4945 u90 90) u112 112)⟩,⟨⟨Z919,(R Z7043 u28 28),Z919,Z919⟩,Z2411,(R Z3947 u112 112),(R Z5140 u84 84)⟩⟩,⟨⟨⟨Z162,(R Z5486 u124 124),Z162,Z162⟩,⟨Z1447,Z7615,Z1447,Z1447⟩,(R u57 Z2939 57),Z4399⟩,⟨⟨(R u1 Z401 1),(R (R Z5723 u107 107) u124 124),(R u1 Z401 1),(R u1 Z401 1)⟩,Z1827,Z3388,(R (R Z4793 u76 76) u90 90)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z6762 u52 52),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,(R u121 (R u106 Z2119 106) 121),Z3756,(R Z4977 u124 124)⟩,⟨⟨(R Z1044 u22 22),Z7181,(R Z1044 u22 22),(R Z1044 u22 22)⟩,Z2507,(R (R Z4044 u76 76) u124 124),(R (R Z5320 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5534,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1572,(R (R Z7737 u28 28) u108 108),Z1572,Z1572⟩,(R u62 (R u57 Z2966 57) 62),(R Z4547 u124 124)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5796 u107 107) u112 112),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,Z1919,Z3471,(R (R (R Z4842 u76 76) u100 100) u112 112)⟩,⟨⟨(R u71 Z746 71),(R Z6852 u108 108),(R u71 Z746 71),(R u71 Z746 71)⟩,Z2249,Z3824,(R (R Z5027 u107 107) u124 124)⟩,⟨⟨(R u7 Z1132 7),(R Z7283 u108 108),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2584 u52 52),(R Z4146 u84 84),(R (R Z5364 u90 90) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5371 u90 90) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1146 7),Z7325,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R Z2611 u118 118) u122 122),(R (R Z4182 u84 84) u124 124)⟩,⟨⟨(R u86 Z287 86),(R Z5541 u127 127),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u96 Z1585 96),(R (R Z7759 u28 28) u108 108),(R u96 Z1585 96),(R u96 Z1585 96)⟩,(R u57 Z3020 57),(R Z4603 u107 107)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5806 u107 107) u127 127),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,Z1950,Z3505,(R (R Z4857 u76 76) u124 124)⟩,⟨⟨Z762,(R Z6865 u108 108),Z762,Z762⟩,Z2260,Z3830,(R Z5036 u112 112)⟩⟩,⟨⟨⟨Z35,(R Z5403 u90 90),Z35,Z35⟩,⟨(R u57 Z1239 57),(R Z7470 u108 108),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R (R Z2716 u84 84) u100 100) u124 124),(R Z4294 u90 90)⟩,⟨⟨(R u71 Z326 71),(R Z5579 u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u65 Z1700 65),Z7824,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z4670 u112 112) u127 127)⟩,⟨⟨Z626,(R (R (R Z5852 u112 112) u124 124) u127 127),Z626,Z626⟩,(R u71 Z2007 71),Z3572,(R Z4906 u84 84)⟩,⟨⟨(R u65 Z845 65),(R Z6994 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u62 Z2351 62),Z3876,(R (R Z5095 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5453 u100 100) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1364 u28 28),(R Z7557 u108 108),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u56 Z2834 56),(R Z4342 u112 112)⟩,⟨⟨(R u71 Z362 71),(R (R Z5685 u100 100) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1788,Z3352,(R (R Z4760 u76 76) u84 84)⟩,⟨⟨Z657,Z6679,Z657,Z657⟩,(R u56 Z2049 56),Z3671,(R Z4954 u100 100)⟩,⟨⟨Z958,Z7102,Z958,Z958⟩,(R (R Z2451 u112 112) u127 127),(R (R Z3988 u76 76) u90 90),(R (R (R Z5163 u84 84) u107 107) u124 124)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z5497 u124 124),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1487,(R (R Z7650 u28 28) u52 52),Z1487,Z1487⟩,(R u57 Z2945 57),(R Z4419 u127 127)⟩,⟨⟨(R u65 Z428 65),(R Z5732 u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1844 u52 52),Z3425,(R (R Z4811 u76 76) u124 124)⟩,⟨⟨(R u7 Z714 7),Z6811,(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z3763,(R Z4996 u100 100)⟩,⟨⟨(R u117 (R u86 Z1056 86) 117),Z7224,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,(R u121 (R u117 Z2538 117) 121),(R Z4086 u107 107),(R (R Z5333 u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5384 u90 90) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z1165 71),Z7377,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R Z2634 u52 52),(R (R Z4267 u90 90) u100 100)⟩,⟨⟨Z291,(R (R Z5557 u107 107) u124 124),Z291,Z291⟩,⟨(R u96 Z1649 96),(R (R Z7766 u28 28) u52 52),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u57 Z3030 57),(R (R Z4620 u107 107) u127 127)⟩,⟨⟨Z548,(R Z5817 u112 112),Z548,Z548⟩,(R (R Z1971 u110 110) u118 118),Z3521,(R (R (R Z4875 u76 76) u107 107) u127 127)⟩,⟨⟨(R Z779 u32 32),(R Z6876 u52 52),(R Z779 u32 32),(R Z779 u32 32)⟩,Z2299,Z3858,Z5042⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5411 u90 90) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 Z1274 121),(R (R Z7484 u52 52) u108 108),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u117 Z2761 117),(R (R Z4307 u90 90) u124 124)⟩,⟨⟨(R u71 Z331 71),(R Z5657 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1724,(R (R Z7838 u52 52) u108 108),Z1724,Z1724⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z4691 u127 127)⟩,⟨⟨Z632,(R (R Z5868 u124 124) u127 127),Z632,Z632⟩,(R u71 Z2016 71),Z3591,(R Z4913 u84 84)⟩,⟨⟨Z864,Z7002,Z864,Z864⟩,(R u62 Z2364 62),Z3880,(R (R Z5108 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5462 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1388,(R Z7584 u108 108),Z1388,Z1388⟩,(R (R Z2876 u120 120) u127 127),(R Z4366 u127 127)⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5691 u100 100) u112 112) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1816 u100 100) u107 107),Z3372,(R (R (R Z4766 u76 76) u84 84) u124 124)⟩,⟨⟨(R Z675 u30 30),Z6743,(R Z675 u30 30),(R Z675 u30 30)⟩,(R (R Z2080 u112 112) u120 120),Z3677,Z4961⟩,⟨⟨Z971,Z7153,Z971,Z971⟩,Z2459,(R (R Z4014 u76 76) u107 107),(R (R Z5171 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5523 u100 100) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z7712,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u121 Z2955 121),(R (R Z4480 u100 100) u107 107)⟩,⟨⟨Z446,(R Z5741 u124 124),Z446,Z446⟩,(R u117 Z1900 117),Z3447,(R Z4818 u76 76)⟩,⟨⟨(R u7 Z722 7),Z6832,(R u7 Z722 7),(R u7 Z722 7)⟩,Z2196,Z3782,Z5004⟩,⟨⟨(R u86 Z1105 86),(R (R Z7253 u28 28) u108 108),(R u86 Z1105 86),(R u86 Z1105 86)⟩,(R u121 Z2547 121),(R (R Z4125 u84 84) u90 90),(R (R (R Z5354 u90 90) u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5390 u90 90) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1175 71),(R Z7392 u108 108),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2645,(R (R Z4278 u90 90) u107 107)⟩,⟨⟨(R u7 Z317 7),(R Z5565 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z7798,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,(R u57 Z3034 57),Z4631⟩,⟨⟨Z555,(R Z5826 u124 124),Z555,Z555⟩,(R u7 Z1981 7),Z3546,(R (R Z4882 u76 76) u127 127)⟩,⟨⟨(R (R Z806 u76 76) u112 112),Z6912,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,Z2319,Z3862,(R (R Z5073 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5424 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1280 121),Z7515,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z4311 u90 90) u127 127)⟩,⟨⟨(R u7 Z337 7),(R (R Z5672 u100 100) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u106 Z1746 106),(R Z3234 u64 64),(R (R Z4731 u124 124) u127 127)⟩,⟨⟨Z646,Z6273,Z646,Z646⟩,(R u71 Z2022 71),Z3611,(R (R Z4940 u90 90) u100 100)⟩,⟨⟨(R u86 Z909 86),Z7019,(R u86 Z909 86),(R u86 Z909 86)⟩,Z2404,Z3884,(R (R (R Z5131 u84 84) u100 100) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5480 u107 107) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1392,(R (R Z7593 u28 28) u108 108),Z1392,Z1392⟩,(R (R u56 (R Z2900 u52 52) 56) u64 64),Z4389⟩,⟨⟨Z387,(R (R Z5697 u100 100) u127 127),Z387,Z387⟩,Z1822,Z3384,(R (R (R Z4790 u76 76) u90 90) u107 107)⟩,⟨⟨Z683,Z6759,Z683,Z683⟩,(R u57 Z2095 57),Z3737,Z4971⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z7165 u52 52),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,(R Z2478 u64 64),(R Z4031 u76 76),(R (R (R Z5192 u84 84) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5527 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1568,(R Z7716 u52 52),Z1568,Z1568⟩,(R u121 Z2962 121),(R (R Z4508 u100 100) u124 124)⟩,⟨⟨(R Z464 u42 42),(R Z5790 u107 107),(R Z464 u42 42),(R Z464 u42 42)⟩,(R u117 Z1909 117),Z3458,(R (R Z4825 u76 76) u127 127)⟩,⟨⟨(R u71 Z740 71),(R Z6843 u28 28),(R u71 Z740 71),(R u71 Z740 71)⟩,Z2212,Z3787,(R Z5010 u124 124)⟩,⟨⟨(R (R (R u86 Z1126 86) u94 94) u118 118),(R Z7274 u108 108),(R (R (R u86 Z1126 86) u94 94) u118 118),(R (R (R u86 Z1126 86) u94 94) u118 118)⟩,Z2560,(R Z4131 u84 84),(R (R Z5358 u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5397 u90 90) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1203 u22 22) u32 32),Z7437,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,Z2665,(R (R Z4285 u90 90) u112 112)⟩,⟨⟨(R u71 Z321 71),(R (R Z5571 u112 112) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u65 Z1692 65),(R Z7808 u108 108),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z4651 u112 112)⟩,⟨⟨Z599,(R Z5838 u112 112),Z599,Z599⟩,(R u7 Z1992 7),Z3566,(R (R Z4892 u76 76) u124 124)⟩,⟨⟨(R u1 Z825 1),Z6964,(R u1 Z825 1),(R u1 Z825 1)⟩,(R (R Z2342 u110 110) u125 125),Z3868,(R (R (R Z5081 u84 84) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5447 u100 100) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z7526 u28 28),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R u62 Z2789 62),(R Z4323 u100 100)⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5678 u100 100) u107 107) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u106 Z1758 106),Z3335,(R (R Z4749 u76 76) u124 124)⟩,⟨⟨Z651,Z6633,Z651,Z651⟩,Z2041,Z3645,(R Z4946 u90 90)⟩,⟨⟨Z926,Z7048,Z926,Z926⟩,Z2413,(R Z3974 u76 76),(R (R Z5141 u84 84) u112 112)⟩⟩,⟨⟨⟨Z163,(R Z5487 u127 127),Z163,Z163⟩,⟨(R Z1469 u30 30),(R Z7616 u52 52),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u57 Z2940 57),Z4402⟩,⟨⟨(R u65 Z415 65),(R Z5725 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1829,Z3390,(R (R (R Z4797 u76 76) u90 90) u124 124)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z6789 u108 108),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,(R u121 Z2126 121),Z3758,(R Z4978 u127 127)⟩,⟨⟨(R (R Z1046 u22 22) u53 53),Z7183,(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,(R u57 Z2509 57),(R (R Z4046 u76 76) u127 127),(R (R Z5325 u90 90) u124 124)⟩⟩,⟨⟨⟨Z247,(R Z5535 u112 112),Z247,Z247⟩,⟨(R Z1574 u32 32),(R Z7749 u28 28),(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4548 u124 124)⟩,⟨⟨Z497,(R (R (R Z5800 u107 107) u112 112) u124 124),Z497,Z497⟩,Z1924,Z3489,(R (R Z4843 u76 76) u100 100)⟩,⟨⟨(R u71 Z748 71),Z6856,(R u71 Z748 71),(R u71 Z748 71)⟩,Z2250,Z3826,(R Z5029 u112 112)⟩,⟨⟨(R u7 Z1135 7),Z7284,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2586 u52 52),(R Z4147 u84 84),(R Z5365 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18055 ok18055)
