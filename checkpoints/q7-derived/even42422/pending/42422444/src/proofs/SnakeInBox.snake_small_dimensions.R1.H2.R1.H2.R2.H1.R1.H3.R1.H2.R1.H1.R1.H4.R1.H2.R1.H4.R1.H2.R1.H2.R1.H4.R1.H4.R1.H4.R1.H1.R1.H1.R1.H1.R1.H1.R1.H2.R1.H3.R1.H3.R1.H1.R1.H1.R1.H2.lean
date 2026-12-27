import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s38956 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260753) (lf 127553415708694) (lf 57349)) (node (lf 1008911880453062800) (lf 16643981364) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12101460469257547055112) (lf 126450683002924) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 9076870068535266394310) (lf 127556637384774) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 900799099506311300) (lf 3219847) (lf 7453232293481722200100) (lf 900799099506311300)) (node (lf 1053937981793255562) (lf 128658296356966) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5302214727) (lf 1117015860944044084) (lf 5302214727) (lf 5302214727)) (node (lf 811091) (lf 7453223270889304653832) (lf 811091) (lf 811091))) (node (node (lf 10805715085) (lf 109960223064108) (lf 909828291207708714) (lf 10805715085)) (node (lf 65424633159703) (lf 1008892084881113116) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151174) (lf 8634085135074296856634) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17248821441) (lf 666609715228344332) (lf 17248821441) (lf 17248821441))) (node (node (lf 8043618171440365453450) (lf 1035951066443415563) (lf 7969903275824812474438) (lf 8043618171440365453450)) (node (lf 12953526433) (lf 1117002666804314152) (lf 12953526433) (lf 12953526433)) (node (lf 12986944728738332016672) (lf 1117015860944044118) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3522857) (lf 7305631310497920057364) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1335429) (lf 3211615) (lf 1044925283838492698) (lf 1335429)) (node (lf 12013887651) (lf 119859250413626) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 864791188308672564) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 1044912088490803208) (lf 1925227) (lf 1925227))) (node (node (lf 42334217805837) (lf 327687) (lf 972878685588357156) (lf 42334217805837)) (node (lf 3154468903) (lf 819740897712635932) (lf 3154468903) (lf 3154468903)) (node (lf 1712209) (lf 8265006136212335362102) (lf 1712209) (lf 1712209)) (node (lf 8121147479) (lf 7305676339897124077576) (lf 8121147479) (lf 8121147479))) (node (node (lf 3422773267) (lf 837769595577647158) (lf 891809487940780080) (lf 3422773267)) (node (lf 136352328261814) (lf 102258474057768) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232909840411) (lf 9150566950839874437184) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260681) (lf 1044919785340747788) (lf 3260681) (lf 3260681))) (node (node (lf 88521223397517) (lf 105563585773596) (lf 88521223397517) (lf 88521223397517)) (node (lf 5570601027) (lf 1026943867054456872) (lf 5570601027) (lf 5570601027)) (node (lf 6913040483) (lf 8634103170363527299168) (lf 6913040483) (lf 6913040483)) (node (lf 3473717) (lf 1071957876316946452) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630585349) (lf 3408231) (lf 6125057710773940551712) (lf 4630585349)) (node (lf 125355399856260) (lf 13422477384) (lf 125355399856260) (lf 125355399856260)) (node (lf 129207314768067) (lf 105558888153140) (lf 129207314768067) (lf 129207314768067)) (node (lf 1062978719843958954) (lf 6493929528659879837704) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 385031) (lf 1106006) (lf 828755801064947750) (lf 385031)) (node (lf 35737416622121) (lf 1008892084880834588) (lf 35737416622121) (lf 35737416622121)) (node (lf 123709085524113) (lf 1035927976699150390) (lf 123709085524113) (lf 123709085524113)) (node (lf 136905775456473) (lf 127555697967112) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10537312403) (lf 1035930175722176523) (lf 909835988728627270) (lf 10537312403)) (node (lf 102816351084699) (lf 123151745187880) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241869901) (lf 1117002666804428872) (lf 6241869901) (lf 6241869901)) (node (lf 3195157) (lf 7969759128750899150860) (lf 3195157) (lf 3195157))) (node (node (lf 2080595991) (lf 13690830888) (lf 2080595991) (lf 2080595991)) (node (lf 55530505150469) (lf 918834384642424876) (lf 55530505150469) (lf 55530505150469)) (node (lf 1603345245797105732) (lf 891789699885613068) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3473729) (lf 7305604289999667413014) (lf 3473729) (lf 3473729)))) (node (node (node (lf 188423) (lf 3539313) (lf 101165807730720) (lf 188423)) (node (lf 22542605918217) (lf 15301640278) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249052438445024641036) (lf 1026932871938015284) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16040911055) (lf 1044919785072312328) (lf 16040911055) (lf 16040911055))) (node (node (lf 1433759) (lf 1035913683047514123) (lf 936839987327434790) (lf 1433759)) (node (lf 3959857203) (lf 8265006121918684200988) (lf 3959857203) (lf 3959857203)) (node (lf 14698569875) (lf 900822185827434554) (lf 14698569875) (lf 14698569875)) (node (lf 17181802684) (lf 8191264170624869285896) (lf 17181802684) (lf 17181802684))) (node (node (lf 50031738724379) (lf 112159514869836) (lf 909835981346619460) (lf 50031738724379)) (node (lf 12550856863) (lf 981886979388424232) (lf 12550856863) (lf 12550856863)) (node (lf 15101321423) (lf 8634058123372137234508) (lf 15101321423) (lf 15101321423)) (node (lf 3473693) (lf 7969885229540465754124) (lf 3473693) (lf 3473693))) (node (node (lf 53330676293649) (lf 15033172012) (lf 53330676293649) (lf 53330676293649)) (node (lf 8486430125394151096454) (lf 918839882200645676) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61029808136231) (lf 101166210834470) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424585) (lf 828759098526138390) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 548869) (lf 3490135) (lf 1044943975268007958) (lf 548869)) (node (lf 3422855203) (lf 112162400469046) (lf 3422855203) (lf 3422855203)) (node (lf 128107132035271) (lf 1035947767908483116) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076870068535266164902) (lf 5460866824533992112136) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1138699) (lf 3441021) (lf 7305676355290286866468) (lf 1138699)) (node (lf 26941055131685) (lf 85765396955164) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 1117021358502264884) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 6272640657369000624136) (lf 2023651) (lf 2023651))) (node (node (lf 11879456905) (lf 123154362794028) (lf 936842186350690346) (lf 11879456905)) (node (lf 12416639155) (lf 8412697168098940895260) (lf 12416639155) (lf 12416639155)) (node (lf 66526963769431) (lf 8265060184905422045248) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227907) (lf 7969660049559096819724) (lf 3227907) (lf 3227907))) (node (node (lf 18143888236557) (lf 1035953265466703883) (lf 1044949476047454278) (lf 18143888236557)) (node (lf 17248559265) (lf 1035940071326973992) (lf 17248559265) (lf 17248559265)) (node (lf 123710025179297) (lf 1117019159478976598) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260715) (lf 828753600833699860) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597575) (lf 3408225) (lf 828755800259641370) (lf 1597575)) (node (lf 55528357404707) (lf 128655343566906) (lf 55528357404707) (lf 55528357404707)) (node (lf 58829174300739) (lf 1008906378532012084) (lf 58829174300739) (lf 58829174300739)) (node (lf 13355992209000575352874) (lf 6051198663690790535176) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 81000834017453136398098442) (lf 1138732) (lf 936838887815807012) (lf 81000834017453136398098442)) (node (lf 11879702695) (lf 981870486713892892) (lf 11879702695) (lf 11879702695)) (node (lf 5436448841) (lf 900819986804178998) (lf 5436448841) (lf 5436448841)) (node (lf 7986667575) (lf 7305703361494888349704) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161191059) (lf 100064886964278) (lf 7674737344151785357360) (lf 14161191059)) (node (lf 16644571321) (lf 119852807585832) (lf 16644571321) (lf 16644571321)) (node (lf 104576584825608357357895706) (lf 9150593972437638709312) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195149) (lf 7969714092754625363980) (lf 3195149) (lf 3195149))) (node (node (lf 88521223348365) (lf 119857237147676) (lf 88521223348365) (lf 88521223348365)) (node (lf 6644359235) (lf 100059182432300) (lf 6644359235) (lf 6644359235)) (node (lf 6913024035) (lf 9150639028225121796196) (lf 6913024035) (lf 6913024035)) (node (lf 3408183) (lf 7674737328758622568468) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483200005) (lf 3391851) (lf 1044925284241145888) (lf 2483200005)) (node (lf 56628540153895) (lf 126457259802696) (lf 56628540153895) (lf 56628540153895)) (node (lf 8634058123378647646346) (lf 1035933474257109044) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15906676941) (lf 7453160220494521352200) (lf 15906676941) (lf 15906676941))) (node (node (lf 81605370723245044590002182) (lf 14630871130) (lf 7969786164642314584102) (lf 81605370723245044590002182)) (node (lf 3288703017) (lf 7527091322972686172188) (lf 3288703017) (lf 3288703017)) (node (lf 1008921229322190992) (lf 8412697182392592056374) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1153058410315186392) (lf 936823494653018120) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 47832446984211) (lf 918839886160166976) (lf 127556637884486) (lf 47832446984211)) (node (lf 12953559197) (lf 900819985864507432) (lf 12953559197) (lf 12953559197)) (node (lf 6241755165) (lf 8412724213885960978504) (lf 6241755165) (lf 6241755165)) (node (lf 3162391) (lf 7305703363693911605260) (lf 3162391) (lf 3162391))) (node (node (lf 10805829783) (lf 15301640232) (lf 10805829783) (lf 10805829783)) (node (lf 47833655337027) (lf 1026920777309929516) (lf 47833655337027) (lf 47833655337027)) (node (lf 130307766132963) (lf 936830094205911060) (lf 130307766132963) (lf 130307766132963)) (node (lf 3457347) (lf 6125057705276382412822) (lf 3457347) (lf 3457347)))) (node (node (node (lf 1237127) (lf 3473779) (lf 891800691847757856) (lf 1237127)) (node (lf 1333091880732491784) (lf 123159932829786) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 130305886871693) (lf 123151745466420) (lf 130305886871693) (lf 130305886871693)) (node (lf 24696963152) (lf 828750301493461000) (lf 24696963152) (lf 24696963152))) (node (node (lf 1187857) (lf 9060057128) (lf 7969885243834116915238) (lf 1187857)) (node (lf 12282388643) (lf 8043681221830785957916) (lf 12282388643) (lf 12282388643)) (node (lf 14497235092) (lf 8043699252721969889338) (lf 14497235092) (lf 14497235092)) (node (lf 2105583) (lf 1044949471886704648) (lf 2105583) (lf 2105583))) (node (node (lf 85232590831888008332066826) (lf 1117004867103031372) (lf 127556636950596) (lf 85232590831888008332066826)) (node (lf 1499311) (lf 105558888153128) (lf 1499311) (lf 1499311)) (node (lf 1008928926708908190) (lf 8634085144969901506636) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211553) (lf 1044953870201716748) (lf 3211553) (lf 3211553))) (node (node (lf 10625756967207516225552) (lf 16643981356) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1646665) (lf 1053947873035026476) (lf 1646665) (lf 1646665)) (node (lf 131407277777123) (lf 127555160940592) (lf 131407277777123) (lf 131407277777123)) (node (lf 3195211) (lf 8191147084731138834454) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548875) (lf 3359067) (lf 1044953870872805398) (lf 548875)) (node (lf 6644097059) (lf 125356540198966) (lf 6644097059) (lf 6644097059)) (node (lf 128106595147913) (lf 1035951066443415596) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835915977) (lf 6051162634893771505672) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 614411) (lf 3383707) (lf 7305703376888051138596) (lf 614411)) (node (lf 1351106279510458404) (lf 918820090991149084) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14966989007) (lf 8043618185729653817398) (lf 14966989007) (lf 14966989007)) (node (lf 1859763) (lf 7305658325498614562824) (lf 1859763) (lf 1859763))) (node (node (lf 14027202705) (lf 109960223064116) (lf 101166881472560) (lf 14027202705)) (node (lf 12282388647) (lf 8412724189696705167388) (lf 12282388647) (lf 12282388647)) (node (lf 1549291054346977352) (lf 1008911876090413120) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3350935) (lf 675616914483101708) (lf 3350935) (lf 3350935))) (node (node (lf 51129505521685) (lf 1117019159478976523) (lf 8781623065464292442182) (lf 51129505521685)) (node (lf 106115288670369) (lf 125351037157416) (lf 106115288670369) (lf 106115288670369)) (node (lf 123709622460577) (lf 8634085152666482901082) (lf 123709622460577) (lf 123709622460577)) (node (lf 3457325) (lf 7969741118750436147220) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335443) (lf 3514795) (lf 999900282681540634) (lf 1335443)) (node (lf 55528894308389) (lf 12885606464) (lf 55528894308389) (lf 55528894308389)) (node (lf 113813212455107) (lf 918836583665713204) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407546245291) (lf 7305577260705321746440) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 702640716170477700) (lf 12214919222) (lf 7969885242734605287460) (lf 702640716170477700)) (node (lf 1433771) (lf 1053928081825562652) (lf 1433771) (lf 1433771)) (node (lf 6510223377) (lf 8043699250522946633782) (lf 6510223377) (lf 6510223377)) (node (lf 2023655) (lf 8191147077034557440008) (lf 2023655) (lf 2023655))) (node (node (lf 12013756563) (lf 1035927976698888203) (lf 7969930285327948841008) (lf 12013756563)) (node (lf 1414197357163397146) (lf 136347495268392) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 122610245066907) (lf 8043699260418551283784) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326221) (lf 7453223273088327909388) (lf 3326221) (lf 3326221))) (node (node (lf 846764701413228692) (lf 128653330300956) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 14161600707) (lf 112155286732844) (lf 14161600707) (lf 14161600707)) (node (lf 15369789635) (lf 909801899371872264) (lf 15369789635) (lf 15369789635)) (node (lf 3440955) (lf 7674755343157132083220) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000343173) (lf 3539307) (lf 7305658338692754096160) (lf 10000343173)) (node (lf 100617059360931) (lf 119860458373196) (lf 100617059360931) (lf 100617059360931)) (node (lf 51132727140427) (lf 109956934729780) (lf 51132727140427) (lf 51132727140427)) (node (lf 7449960527) (lf 1044917586049024008) (lf 7449960527) (lf 7449960527))) (node (node (lf 1433745) (lf 15435874311) (lf 891813892429758502) (lf 1433745)) (node (lf 105564995960976) (lf 8412535038512355262492) (lf 105564995960976) (lf 105564995960976)) (node (lf 6107619411) (lf 8486511180285328752694) (lf 6107619411) (lf 6107619411)) (node (lf 1007723) (lf 7453376393276635529224) (lf 1007723) (lf 1007723))) (node (node (lf 10256777044239291965446) (lf 918844284475113544) (lf 972891881070067792) (lf 10256777044239291965446)) (node (lf 12953542815) (lf 1008906378532012072) (lf 12953542815) (lf 12953542815)) (node (lf 53332690001999) (lf 9150611991234194735176) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293463) (lf 891813890684928012) (lf 3293463) (lf 3293463))) (node (node (lf 1302683) (lf 426028) (lf 1302683) (lf 1302683)) (node (lf 98530627489893313900199942) (lf 900822184887795756) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 129757943210210) (lf 765696606900404250) (lf 129757943210210) (lf 129757943210210)) (node (lf 3293509) (lf 1044925283570057238) (lf 3293509) (lf 3293509)))) (node (node (node (lf 40134925950981) (lf 3375481) (lf 127554086797344) (lf 40134925950981)) (node (lf 58826892337187) (lf 136354072559706) (lf 58826892337187) (lf 58826892337187)) (node (lf 1062963875027697804) (lf 1008926169741606964) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 24696717360) (lf 7969714090555602108424) (lf 24696717360) (lf 24696717360))) (node (node (lf 5435957261) (lf 109960491499560) (lf 1044949473899970598) (lf 5435957261)) (node (lf 837769598262853778) (lf 9150485866255372320796) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 52232775720983) (lf 8633995063081749282874) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023647) (lf 5534689831825006821388) (lf 2023647) (lf 2023647))) (node (node (lf 120407194837147) (lf 125353654517846) (lf 972891874627551300) (lf 120407194837147)) (node (lf 21475369008) (lf 1035933474257109032) (lf 21475369008) (lf 21475369008)) (node (lf 53332689952801) (lf 1008926169741606998) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309861) (lf 6125012668180596998164) (lf 3309861) (lf 3309861))) (node (node (lf 106113677893777) (lf 13422362676) (lf 106113677893777) (lf 106113677893777)) (node (lf 48933703852103) (lf 1117002666804314156) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407277777095) (lf 122058139721822) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391821) (lf 972878684648833046) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 7305631313796454940698) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 105565599039546) (lf 15235063971) (lf 15235063971)) (node (lf 128107668906121) (lf 1053967664244621356) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108541542600) (lf 7305541231908302716936) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1663115) (lf 126452897726475) (lf 1044931881579446308) (lf 1663115)) (node (lf 1433647) (lf 1035913683047612444) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 8633913996089433210934) (lf 16040714443) (lf 16040714443)) (node (lf 958565) (lf 8191102041038283653128) (lf 958565) (lf 958565))) (node (node (lf 1812111379) (lf 123154631229492) (lf 972878686393663536) (lf 1812111379)) (node (lf 135801968320663) (lf 8634103132980131954716) (lf 135801968320663) (lf 135801968320663)) (node (lf 136904298930377) (lf 8265123235300205346880) (lf 136904298930377) (lf 136904298930377)) (node (lf 3383707) (lf 828747003226963980) (lf 3383707) (lf 3383707))) (node (node (lf 10478164982626875817996) (lf 10469343260) (lf 8191327260602071187536) (lf 10478164982626875817996)) (node (lf 9445602263833815416992) (lf 1026940568519524392) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1153045214564909216) (lf 9150612001129799385178) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3309873) (lf 891813891221798932) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1089541) (lf 3457381) (lf 7969885237237047148570) (lf 1089541)) (node (lf 11074289796) (lf 126456722931776) (lf 11074289796) (lf 11074289796)) (node (lf 129206375243971) (lf 1026922976333217844) (lf 129206375243971) (lf 129206375243971)) (node (lf 129207851638955) (lf 5682272789415183171592) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 918820095354028164) (lf 12886007872) (lf 1044949473765752868) (lf 918820095354028164)) (node (lf 1958063) (lf 900805692213329948) (lf 1958063) (lf 1958063)) (node (lf 123709085573321) (lf 9150503894947532996662) (lf 123709085573321) (lf 123709085573321)) (node (lf 1693419988264583256) (lf 909828288926007304) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 29139004465171) (lf 981886982677020730) (lf 114361557975108) (lf 29139004465171)) (node (lf 103916399583387) (lf 109955995041832) (lf 103916399583387) (lf 103916399583387)) (node (lf 122060489179290) (lf 1008916274136924232) (lf 122060489179290) (lf 122060489179290)) (node (lf 3260687) (lf 828753600296828940) (lf 3260687) (lf 3260687))) (node (node (lf 1302559) (lf 12214255656) (lf 1302559) (lf 1302559)) (node (lf 1017928978064261315) (lf 125351036878892) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 15504007331) (lf 666609718516678668) (lf 15504007331) (lf 15504007331)) (node (lf 3350935) (lf 1044953870738587668) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 3441009) (lf 828759099197227040) (lf 11074183301)) (node (lf 1035927981061849222) (lf 128656551526476) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 51132458688525) (lf 1117002666804314164) (lf 51132458688525) (lf 51132458688525)) (node (lf 131407411994831) (lf 693629113969360904) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1695883) (lf 819740903416971292) (lf 999900283486847014) (lf 1695883)) (node (lf 105564995960976) (lf 8264979100320919928860) (lf 105564995960976) (lf 105564995960976)) (node (lf 1794259) (lf 9150620988537844842550) (lf 1794259) (lf 1794259)) (node (lf 208915397509212) (lf 1044943974328483848) (lf 208915397509212) (lf 208915397509212))) (node (node (lf 100065692762246) (lf 1035937874518523976) (lf 127557845844056) (lf 100065692762246)) (node (lf 1581239) (lf 1116992771199516712) (lf 1581239) (lf 1581239)) (node (lf 12913153249393488019486) (lf 1117004865827684428) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3244315) (lf 891789696731480076) (lf 3244315) (lf 3244315))) (node (node (lf 1826975) (lf 13422362668) (lf 1826975) (lf 1826975)) (node (lf 98531217821735768159698950) (lf 1008908577555300396) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 129757943210148) (lf 891800695404544032) (lf 129757943210148) (lf 129757943210148)) (node (lf 3227975) (lf 7305658333195195957270) (lf 3227975) (lf 3227975)))) (node (node (node (lf 79791760605864921497911300) (lf 3473785) (lf 1044953871543894048) (lf 79791760605864921497911300)) (node (lf 90068884532267569981440010) (lf 136354475212896) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465227) (lf 1117012562409111604) (lf 5436465227) (lf 5436465227)) (node (lf 974931) (lf 6493992579054663139336) (lf 974931) (lf 974931))) (node (node (lf 3288604689) (lf 126450682626059) (lf 7305703380186586021930) (lf 3288604689)) (node (lf 11363716796102272647188) (lf 8412634117704157593628) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 47834326425623) (lf 8486484160886587736122) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105569) (lf 6124985642184786214924) (lf 2105569) (lf 2105569))) (node (node (lf 120409073868947) (lf 1035947767908483083) (lf 127557845057604) (lf 120409073868947)) (node (lf 12953559225) (lf 109956934729768) (lf 12953559225) (lf 12953559225)) (node (lf 53332287299617) (lf 1117012562409111638) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309863) (lf 7969687075554907602964) (lf 3309863) (lf 3309863))) (node (node (lf 864779649745649808) (lf 15033172020) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 44535120437257) (lf 1117004865827602476) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108608413863) (lf 122054045843524) (lf 128108608413863) (lf 128108608413863)) (node (lf 3539277) (lf 891795194289618966) (lf 3539277) (lf 3539277)))))) (node (node (node (node (node (lf 90117) (lf 3342673) (lf 7674737329858134196246) (lf 90117)) (node (lf 1335331) (lf 102266795671606) (lf 1335331) (lf 1335331)) (node (lf 12101460473106039095304) (lf 136347495612460) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 9076870068535266394278) (lf 972891876976427088) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 900799099506311300) (lf 3375485) (lf 7969741127546529169444) (lf 900799099506311300)) (node (lf 1053944579064422538) (lf 136354877866086) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 6375989323) (lf 1053967664244621364) (lf 6375989323) (lf 6375989323)) (node (lf 811059) (lf 7674584199774221926408) (lf 811059) (lf 811059))) (node (node (lf 11879456909) (lf 112159246352428) (lf 972878685991010346) (lf 11879456909)) (node (lf 1396180759362289702) (lf 1026906483659030556) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 103367511432038939215151126) (lf 8634103149472806371386) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162371) (lf 7305577262904345001996) (lf 3162371) (lf 3162371))) (node (node (lf 8043618172539877081226) (lf 1053965467167572064) (lf 8191264204709729747014) (lf 8043618172539877081226)) (node (lf 17248559289) (lf 981896874993221672) (lf 17248559289) (lf 17248559289)) (node (lf 12986944727638820388896) (lf 1035953265466703958) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3162411) (lf 7674566191972782178324) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597573) (lf 3277151) (lf 828753601236353050) (lf 1597573)) (node (lf 15235113123) (lf 123157785346106) (lf 15235113123) (lf 15235113123)) (node (lf 50033081294923) (lf 918834384642424884) (lf 50033081294923) (lf 50033081294923)) (node (lf 61030076604459) (lf 5534689829625983565832) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 80999653353768227677749252) (lf 1105960) (lf 999900283352629284) (lf 80999653353768227677749252)) (node (lf 7449468971) (lf 837755296490553372) (lf 7449468971) (lf 7449468971)) (node (lf 5436465225) (lf 8633941017687197483062) (lf 5436465225) (lf 5436465225)) (node (lf 8121147447) (lf 8191120055436793167880) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 900819990092513334) (lf 936845484885573680) (lf 10134659219)) (node (lf 136352328261814) (lf 105557411594280) (lf 136352328261814) (lf 136352328261814)) (node (lf 50033349713947) (lf 8412724209487914467392) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293449) (lf 828750301761896460) (lf 3293449) (lf 3293449))) (node (node (lf 86322065875085) (lf 109961632350236) (lf 86322065875085) (lf 86322065875085)) (node (lf 6644342851) (lf 1035951066443415592) (lf 6644342851) (lf 6644342851)) (node (lf 7181475939) (lf 9150612004428334268512) (lf 7181475939) (lf 7181475939)) (node (lf 3506485) (lf 891794094777991188) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1409392645) (lf 3424615) (lf 6493992592248802672672) (lf 1409392645)) (node (lf 15302172804) (lf 119860189937736) (lf 15302172804) (lf 15302172804)) (node (lf 8043708269824413548682) (lf 981890277923356724) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1071985919098699946) (lf 828744803935240200) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 385055) (lf 1138774) (lf 828759099599880230) (lf 385055)) (node (lf 3288719401) (lf 1026906483658752028) (lf 3288719401) (lf 3288719401)) (node (lf 1008921229322191048) (lf 1053942375477067830) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 136905775325369) (lf 1071957875511640072) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10537312389) (lf 1035930178205564986) (lf 936857586492899398) (lf 10537312389)) (node (lf 846779546229620890) (lf 125351036878888) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6241869853) (lf 8412697192288196706376) (lf 6241869853) (lf 6241869853)) (node (lf 3227925) (lf 1044928581433901068) (lf 3227925) (lf 3227925))) (node (node (lf 6375596059) (lf 704552) (lf 6375596059) (lf 6375596059)) (node (lf 11953832472922519257092) (lf 100061329932332) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1603345245797105700) (lf 891789700288266252) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3506497) (lf 720658408315027478) (lf 3506497) (lf 3506497)))) (node (node (node (lf 319495) (lf 3359091) (lf 891813892027105312) (lf 319495)) (node (lf 26940786663433) (lf 15435874390) (lf 26940786663433) (lf 26940786663433)) (node (lf 12249052440094493409292) (lf 1035940071326974004) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16040911023) (lf 6051252706886319079432) (lf 16040911023) (lf 16040911023))) (node (node (lf 1695903) (lf 1053928083772227612) (lf 972868784883269670) (lf 1695903)) (node (lf 3557187603) (lf 8412580074508629049372) (lf 3557187603) (lf 3557187603)) (node (lf 14564352149) (lf 8043681238323460374586) (lf 14564352149) (lf 14564352149)) (node (lf 17249001695) (lf 1044946173351772168) (lf 17249001695) (lf 17249001695))) (node (node (lf 50031738740763) (lf 981896878281670732) (lf 936857579513495620) (lf 50031738740763)) (node (lf 1532087) (lf 1026922976333217832) (lf 1532087) (lf 1532087)) (node (lf 15101321375) (lf 9150566957436944203852) (lf 15101321375) (lf 15101321375)) (node (lf 3490077) (lf 8191246158425383026700) (lf 3490077) (lf 3490077))) (node (node (lf 10625612834976808796176) (lf 15301640236) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1035937878814244998) (lf 105558888153132) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13208400242012121219142) (lf 101166479269930) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3457353) (lf 792716002353086486) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 548871) (lf 3178841) (lf 7969930271034297679894) (lf 548871)) (node (lf 6644080675) (lf 12214517814) (lf 6644080675) (lf 6644080675)) (node (lf 114912455614601) (lf 1053962166686400556) (lf 114912455614601) (lf 114912455614601)) (node (lf 9076870067985174806694) (lf 5534653800828964536328) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 106507) (lf 3473789) (lf 7969759141945038684196) (lf 106507)) (node (lf 26941055131661) (lf 819740897712603164) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 7379535399074901999670) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 6494001586253917896712) (lf 2023635) (lf 2023635))) (node (node (lf 14026940553) (lf 126450682658827) (lf 972870983906525226) (lf 14026940553)) (node (lf 101717107957927) (lf 8486484144393913319452) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426882121) (lf 8486421113790339317824) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260675) (lf 8191020978444014092300) (lf 3260675) (lf 3260675))) (node (node (lf 51129505521691) (lf 1117018060974129252) (lf 8781587036667273412678) (lf 51129505521691)) (node (lf 106115557171377) (lf 1053954470104891432) (lf 106115557171377) (lf 106115557171377)) (node (lf 141302345490641) (lf 1117021358502264918) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309867) (lf 747678906567671828) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204363) (lf 3440993) (lf 7453250302382673575962) (lf 1204363)) (node (lf 55528894275619) (lf 136351925076026) (lf 55528894275619) (lf 55528894275619)) (node (lf 99739700883462732043010058) (lf 1026920777309929524) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13355992207350703931434) (lf 6124985639985762959368) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 81000834017453136196747268) (lf 425991) (lf 127554355232804) (lf 81000834017453136196747268)) (node (lf 1450159) (lf 1008892084880769052) (lf 1450159) (lf 1450159)) (node (lf 6510223437) (lf 8043681236124437119030) (lf 6510223437) (lf 6510223437)) (node (lf 2040055) (lf 7453277314084833198088) (lf 2040055) (lf 2040055))) (node (node (lf 10403111059) (lf 981884783653765174) (lf 7969885249331675054128) (lf 10403111059)) (node (lf 1531963) (lf 123151745122344) (lf 1531963) (lf 1531963)) (node (lf 104576584816600607743361050) (lf 9150611986836148224064) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244301) (lf 1044923083875680268) (lf 3244301) (lf 3244301))) (node (node (lf 103914654638229) (lf 123155772080156) (lf 103914654638229) (lf 103914654638229)) (node (lf 6644392003) (lf 102258474123308) (lf 6644392003) (lf 6644392003)) (node (lf 7181459523) (lf 9150639029324633423974) (lf 7181459523) (lf 7181459523)) (node (lf 3522871) (lf 7969885233938512265236) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630683653) (lf 3441003) (lf 6494001599448057430048) (lf 4630683653)) (node (lf 88858040197222780681601030) (lf 128656283091016) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8634058124478159274122) (lf 1053947873035026484) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 130307833233612) (lf 7674521149379438624776) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 1187979) (lf 15033491552) (lf 1044931881713664038) (lf 1187979)) (node (lf 4362477613) (lf 819740899860201500) (lf 4362477613) (lf 4362477613)) (node (lf 1008921229322158224) (lf 8634058111277509328950) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1153058410315186360) (lf 972852292208853000) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 47832447049751) (lf 105562176667712) (lf 936859785516154954) (lf 47832447049751)) (node (lf 105565801365660) (lf 918834384642424872) (lf 105565801365660) (lf 105565801365660)) (node (lf 12839366271999406604316) (lf 9150593976835685220424) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3211543) (lf 7969786150348663422988) (lf 3211543) (lf 3211543))) (node (node (lf 1319071) (lf 15435874344) (lf 1319071) (lf 1319071)) (node (lf 47834058006599) (lf 1035927976698888236) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108474425509) (lf 936830094608564244) (lf 128108474425509) (lf 128108474425509)) (node (lf 3178821) (lf 6493992586751244533782) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1368199) (lf 3506547) (lf 936836688792551456) (lf 1368199)) (node (lf 1400875) (lf 125358956118106) (lf 1400875) (lf 1400875)) (node (lf 130306155323533) (lf 125351037157428) (lf 130306155323533) (lf 130306155323533)) (node (lf 24696963120) (lf 720650711733633032) (lf 24696963120) (lf 24696963120))) (node (node (lf 1140957193) (lf 102263909990440) (lf 8191246172719034187814) (lf 1140957193)) (node (lf 12282388627) (lf 8265042150715703230492) (lf 12282388627) (lf 12282388627)) (node (lf 1720468) (lf 8265060181606887161914) (lf 1720468) (lf 1720468)) (node (lf 2105567) (lf 8191327221019652587528) (lf 2105567) (lf 2105567))) (node (node (lf 85232590957989897410068490) (lf 119856096297046) (lf 1071965570347876420) (lf 85232590957989897410068490)) (node (lf 1499295) (lf 981890277923356712) (lf 1499295) (lf 1499295)) (node (lf 1843297) (lf 9150593979034708475980) (lf 1843297) (lf 1843297)) (node (lf 3244321) (lf 828744804740546580) (lf 3244321) (lf 3244321))) (node (node (lf 106113677910173) (lf 12214255668) (lf 106113677910173) (lf 106113677910173)) (node (lf 44535120453701) (lf 1116998268757737516) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108608643271) (lf 108864000188486) (lf 128108608643271) (lf 128108608643271)) (node (lf 3244363) (lf 101165136642070) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 286739) (lf 3391835) (lf 6125039693076896153626) (lf 286739)) (node (lf 11208532131) (lf 126456051843126) (lf 11208532131) (lf 11208532131)) (node (lf 128107668971721) (lf 1053965465221333036) (lf 128107668971721) (lf 128107668971721)) (node (lf 136904835899593) (lf 6272523563778688778248) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1155211) (lf 1105931) (lf 7453277329477995986980) (lf 1155211)) (node (lf 1351106279510458380) (lf 981870486713860124) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16040730831) (lf 8264979114614571089974) (lf 16040730831) (lf 16040730831)) (node (lf 1728691) (lf 7453232278088559411208) (lf 1728691) (lf 1728691))) (node (node (lf 7674638256168252833928) (lf 9060401204) (lf 891813893100847152) (lf 7674638256168252833928)) (node (lf 12282388631) (lf 8486511165991677591580) (lf 12282388631) (lf 12282388631)) (node (lf 15101272265) (lf 1026926274868330560) (lf 15101272265) (lf 15101272265)) (node (lf 3449251) (lf 7305586270103599759372) (lf 3449251) (lf 3449251))) (node (node (lf 51129505521677) (lf 1117021359509012586) (lf 8191291228506517274698) (lf 51129505521677)) (node (lf 141300197695665) (lf 126450683002920) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345441441) (lf 9150593986731289870426) (lf 141302345441441) (lf 141302345441441)) (node (lf 3522861) (lf 828759098391920660) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597587) (lf 3375461) (lf 891797393312874522) (lf 1597587)) (node (lf 55528894341157) (lf 119859653066816) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410416455883) (lf 102260353220660) (lf 120410416455883) (lf 120410416455883)) (node (lf 130307900137643) (lf 7674512142180183867400) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 7526974222789667537028) (lf 12214951990) (lf 1044943976207532068) (lf 7526974222789667537028)) (node (lf 16040452267) (lf 819740897712701468) (lf 16040452267) (lf 16040452267)) (node (lf 101553310987325458780586000) (lf 8265060179407863906358) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023607) (lf 1044931879700398088) (lf 2023607) (lf 2023607))) (node (node (lf 14161240211) (lf 1053942377691824182) (lf 1044949474571059248) (lf 14161240211)) (node (lf 11585104749883086422042) (lf 100059182432296) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610245001371) (lf 8265060189303468556360) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162383) (lf 7674584201973245181964) (lf 3162383) (lf 3162383))) (node (node (lf 846764701413228684) (lf 136349911810076) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 15235342531) (lf 5771788332) (lf 15235342531) (lf 15235342531)) (node (lf 15369789603) (lf 909801899774525448) (lf 15369789603) (lf 15369789603)) (node (lf 3473723) (lf 7969930269934786052116) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074084997) (lf 3285391) (lf 7674593220167616217120) (lf 11074084997)) (node (lf 127005875298467) (lf 123158993305676) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921869) (lf 1008916274136809524) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449960495) (lf 5903651732698609958920) (lf 7449960495) (lf 7449960495))) (node (node (lf 1695889) (lf 15436144742) (lf 909828290939273254) (lf 1695889)) (node (lf 12886352046) (lf 8633895967397272535068) (lf 12886352046) (lf 12886352046)) (node (lf 5839151171) (lf 8634085132875273601078) (lf 5839151171) (lf 5839151171)) (node (lf 1007707) (lf 7674737322161552801800) (lf 1007707) (lf 1007707))) (node (node (lf 84023517546408279781031942) (lf 109960223178824) (lf 999913478834339920) (lf 84023517546408279781031942)) (node (lf 1581243) (lf 1026920777309929512) (lf 1581243) (lf 1581243)) (node (lf 53332690001951) (lf 9150620998433449492552) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326231) (lf 909828289194442764) (lf 3326231) (lf 3326231))) (node (node (lf 14966579355) (lf 12214255660) (lf 14966579355) (lf 14966579355)) (node (lf 98531217785703672605851654) (lf 918836583665713196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1062977070778040484) (lf 101165405528090) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3342661) (lf 6494001593950499291158) (lf 3342661) (lf 3342661)))) (node (node (node (lf 40134926016521) (lf 3408249) (lf 7969885240535582031904) (lf 40134926016521)) (node (lf 58827831877675) (lf 125359358771296) (lf 58827831877675) (lf 58827831877675)) (node (lf 129756131049612) (lf 1026940568519524404) (lf 129756131049612) (lf 129756131049612)) (node (lf 958563) (lf 8191075019440519381000) (lf 958563) (lf 958563))) (node (node (lf 2214731785) (lf 9060401192) (lf 8191327237512327004198) (lf 2214731785)) (node (lf 29140480991253) (lf 918820091662532636) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106488855) (lf 1035930175722405946) (lf 48934106488855) (lf 48934106488855)) (node (lf 1958111) (lf 5682263784414951669772) (lf 1958111) (lf 1958111))) (node (node (lf 102814874558611) (lf 126450683002891) (lf 999913472794427460) (lf 102814874558611)) (node (lf 21475368992) (lf 1053947873035026472) (lf 21475368992) (lf 21475368992)) (node (lf 53332555800657) (lf 1026940568519524438) (lf 53332555800657) (lf 53332555800657)) (node (lf 3162407) (lf 828747003763834900) (lf 3162407) (lf 3162407))) (node (node (lf 123705863938193) (lf 13690830900) (lf 123705863938193) (lf 123705863938193)) (node (lf 44535120453641) (lf 112155958018092) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407277777063) (lf 15570763899) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440973) (lf 999900282413105174) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1106053) (lf 3178845) (lf 7969714100451206758426) (lf 1106053)) (node (lf 11476983971) (lf 109963645616186) (lf 11476983971) (lf 11476983971)) (node (lf 972891882211819656) (lf 1117018059967332396) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1117020816129425608) (lf 7674476113383164837896) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1155085) (lf 136348770959367) (lf 891813892295540772) (lf 1155085)) (node (lf 3288719403) (lf 1053928081825529884) (lf 3288719403) (lf 3288719403)) (node (lf 14966972615) (lf 7527136373262611120182) (lf 14966972615) (lf 14966972615)) (node (lf 958517) (lf 1044926382142177288) (lf 958517) (lf 958517))) (node (node (lf 3422724115) (lf 126450682724363) (lf 999900284157935664) (lf 3422724115)) (node (lf 9076626847213796245654) (lf 9150638988642703196188) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136354476007624) (lf 8412697187890150195264) (lf 136354476007624) (lf 136354476007624)) (node (lf 3178761) (lf 693631312992616460) (lf 3178761) (lf 3178761))) (node (node (lf 10478164980977407000588) (lf 10469408796) (lf 1044953874765119568) (lf 10478164980977407000588)) (node (lf 1597507) (lf 1035947767908483112) (lf 1597507) (lf 1597507)) (node (lf 1153045214564843680) (lf 8634112174264247173210) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3375413) (lf 909828289731313684) (lf 3375413) (lf 3375413)))) (node (node (node (lf 872488965) (lf 3506533) (lf 1044943975536443418) (lf 872488965)) (node (lf 15302172834) (lf 128655746220096) (lf 15302172834) (lf 15302172834)) (node (lf 129207314784459) (lf 1035930175722176564) (lf 129207314784459) (lf 129207314784459)) (node (lf 1071986469458690250) (lf 5903633718300100444168) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 253969) (lf 13422878792) (lf 8191327236412815376420) (lf 253969)) (node (lf 1450033) (lf 918820090991247388) (lf 1450033) (lf 1450033)) (node (lf 123709085556937) (lf 981884780365398070) (lf 123709085556937) (lf 123709085556937)) (node (lf 206716307161204) (lf 936849886690279432) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10182836931262867980292) (lf 1008908580172857402) (lf 118759604551748) (lf 10182836931262867980292)) (node (lf 12550824107) (lf 112155286732840) (lf 12550824107) (lf 12550824107)) (node (lf 120410617757850) (lf 1026930672914841672) (lf 120410617757850) (lf 120410617757850)) (node (lf 3293455) (lf 7305658327697637818380) (lf 3293455) (lf 3293455))) (node (node (lf 2214846491) (lf 12482723880) (lf 2214846491) (lf 2214846491)) (node (lf 55530236715075) (lf 126450682724396) (lf 55530236715075) (lf 55530236715075)) (node (lf 15772442819) (lf 666609718919331852) (lf 15772442819) (lf 15772442819)) (node (lf 3375425) (lf 1044957169273520148) (lf 3375425) (lf 3375425)))) (node (node (node (lf 738671712145571973) (lf 3457393) (lf 792721499911225376) (lf 738671712145571973)) (node (lf 1035927981531652230) (lf 136353133035596) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 51132727140421) (lf 112155958018100) (lf 51132727140421) (lf 51132727140421)) (node (lf 131407411994799) (lf 7305604282303086018568) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1302663) (lf 837755301926486044) (lf 127555698212902) (lf 1302663)) (node (lf 12886352016) (lf 8412553052910864777244) (lf 12886352016) (lf 12886352016)) (node (lf 1728707) (lf 9150639002936354357302) (lf 1728707) (lf 1728707)) (node (lf 2105581) (lf 8781541966586139164680) (lf 2105581) (lf 2105581))) (node (node (lf 100066162565254) (lf 1035937872303685643) (lf 1071975470918910040) (lf 100066162565254)) (node (lf 1581231) (lf 864793387331960872) (lf 1581231) (lf 1581231)) (node (lf 123710025195727) (lf 8265123241897275113548) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277083) (lf 936825693676273676) (lf 3277083) (lf 3277083))) (node (node (lf 1318945) (lf 13690830892) (lf 1318945) (lf 1318945)) (node (lf 127007083520195) (lf 1026922976333217836) (lf 127007083520195) (lf 127007083520195)) (node (lf 1892455) (lf 101166076616740) (lf 1892455) (lf 1892455)) (node (lf 3260743) (lf 7969741119849947774998) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9740205152082650513412) (lf 3506553) (lf 6494001601647080685604) (lf 9740205152082650513412)) (node (lf 129205167055019) (lf 126459138850916) (lf 129205167055019) (lf 129205167055019)) (node (lf 5436465223) (lf 1026943867054456884) (lf 5436465223) (lf 5436465223)) (node (lf 974899) (lf 828752500516749320) (lf 974899) (lf 974899))) (node (node (lf 5436088337) (lf 128652189450280) (lf 7969786166841337839658) (lf 5436088337)) (node (lf 1387172460461588500) (lf 8486421093999130017820) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 52232641372183) (lf 8634058113476532584506) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105537) (lf 6272559594774731063308) (lf 2105537) (lf 2105537))) (node (node (lf 6862900449933387776138) (lf 1117012563684425818) (lf 1071975465952673860) (lf 6862900449933387776138)) (node (lf 12953559217) (lf 1008916274136809512) (lf 12953559217) (lf 12953559217)) (node (lf 12986944728738600517712) (lf 1026943867054456918) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408169) (lf 1044919785877618708) (lf 3408169) (lf 3408169))) (node (node (lf 1008894837821505680) (lf 15301640244) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 48933166948361) (lf 119852807929900) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407143526599) (lf 936857581996605510) (lf 131407143526599) (lf 131407143526599)) (node (lf 3178833) (lf 936831191234412566) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 155653) (lf 3277139) (lf 7969885235038023893014) (lf 155653)) (node (lf 2617548835) (lf 105565330604086) (lf 2617548835) (lf 2617548835)) (node (lf 12101460473106039078920) (lf 1008926169741606956) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 8781695141208057757862) (lf 127557308424272) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 109960357789828) (lf 3391869) (lf 1044926384021225508) (lf 109960357789828)) (node (lf 1053944578863022218) (lf 136355146301546) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7449731147) (lf 1117018059967332404) (lf 7449731147) (lf 7449731147)) (node (lf 679987) (lf 7969732104954111623176) (lf 679987) (lf 679987))) (node (node (lf 14026940557) (lf 112159514787884) (lf 127555698245674) (lf 14026940557)) (node (lf 1396180759362289686) (lf 1035913683047989276) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1777753) (lf 900825484362317888) (lf 1777753) (lf 1777753)) (node (lf 3187075) (lf 7453151215494289850380) (lf 3187075) (lf 3187075))) (node (node (lf 1286173) (lf 1117015861950873696) (lf 7969930297422576746566) (lf 1286173)) (node (lf 12953460897) (lf 1008918473160097832) (lf 12953460897) (lf 12953460897)) (node (lf 123710025179345) (lf 1053967664244621398) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195179) (lf 7969714097152671875092) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1204359) (lf 3318163) (lf 747682205102555162) (lf 1204359)) (node (lf 8338730055520019054755) (lf 125356808634426) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 50032947060803) (lf 100061329932340) (lf 50032947060803) (lf 50032947060803)) (node (lf 13355992209000575549514) (lf 5682263782215928414216) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 81000833945388945089052676) (lf 1138728) (lf 127555698196516) (lf 81000833945388945089052676)) (node (lf 7449468967) (lf 864776894657429532) (lf 7449468967) (lf 7449468967)) (node (lf 6510223439) (lf 9150449851752004452406) (lf 6510223439) (lf 6510223439)) (node (lf 7986798679) (lf 828759097586614280) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403094675) (lf 918834388870463542) (lf 972874282441408560) (lf 10403094675)) (node (lf 16644513974) (lf 112155286667304) (lf 16644513974) (lf 16644513974)) (node (lf 104576584825608357357961290) (lf 8486511185782886891584) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326217) (lf 720652910756888588) (lf 3326217) (lf 3326217))) (node (node (lf 103914386186389) (lf 112160655638556) (lf 103914386186389) (lf 103914386186389)) (node (lf 5033746499) (lf 1053965465221333032) (lf 5033746499) (lf 5033746499)) (node (lf 6778806339) (lf 8634112177562782056544) (lf 6778806339) (lf 6778806339)) (node (lf 3522869) (lf 936830091722784788) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2483134469) (lf 3457383) (lf 828752502127362080) (lf 2483134469)) (node (lf 1368103) (lf 123158724870216) (lf 1368103) (lf 1368103)) (node (lf 8634004080183119200394) (lf 1008911876090232884) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726117) (lf 675614715459846152) (lf 15906726117) (lf 15906726117))) (node (node (lf 647199) (lf 14630469639) (lf 7305703377987562766374) (lf 647199)) (node (lf 4362477615) (lf 1035913683047710748) (lf 4362477615) (lf 4362477615)) (node (lf 8265082710607389065360) (lf 1116992771199778870) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 141303956185273) (lf 891787497708224520) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 85771907383428) (lf 1053944576715079738) (lf 972886383511928902) (lf 85771907383428)) (node (lf 12953559227) (lf 126450682724392) (lf 12953559227) (lf 12953559227)) (node (lf 6510321741) (lf 8634058121173113978952) (lf 6510321741) (lf 6510321741)) (node (lf 3277077) (lf 828759097855049740) (lf 3277077) (lf 3277077))) (node (node (lf 6375596055) (lf 14630469672) (lf 6375596055) (lf 6375596055)) (node (lf 97926681079912863791333380) (lf 981884780365135916) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13134604253569890156580) (lf 936825696562053132) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3522881) (lf 7305631311597431685142) (lf 3522881) (lf 3522881)))) (node (node (node (lf 581639) (lf 3391859) (lf 972878685319921696) (lf 581639)) (node (lf 26940786647049) (lf 15704342614) (lf 26940786647049) (lf 26940786647049)) (node (lf 130306155323595) (lf 1117004865827602484) (lf 130306155323595) (lf 130306155323595)) (node (lf 1076488969238724782) (lf 6125039683181291503624) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1695919) (lf 1053928084040663068) (lf 999890383050145830) (lf 1695919)) (node (lf 3959873587) (lf 8633941003393546321948) (lf 3959873587) (lf 3959873587)) (node (lf 1769682) (lf 8412616119798322495546) (lf 1769682) (lf 1769682)) (node (lf 2105591) (lf 7969930263337716285448) (lf 2105591) (lf 2105591))) (node (node (lf 50031738707987) (lf 1008918476045942860) (lf 972886377069330500) (lf 50031738707987)) (node (lf 1532079) (lf 1053944574500093992) (lf 1532079) (lf 1532079)) (node (lf 14967070927) (lf 8412724216084984234060) (lf 14967070927) (lf 14967070927)) (node (lf 3522845) (lf 1044943974596919308) (lf 3522845) (lf 3522845))) (node (node (lf 10625756950164884652048) (lf 15435874348) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1035941177416278150) (lf 981890277923356716) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 13208400242012121219110) (lf 891809491094913072) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3490121) (lf 7305703369191469744150) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 155659) (lf 3277145) (lf 8191291199919214952470) (lf 155659)) (node (lf 2886000675) (lf 119858981978166) (lf 2886000675) (lf 2886000675)) (node (lf 128107668906183) (lf 1117012562409111596) (lf 128107668906183) (lf 128107668906183)) (node (lf 136904835916005) (lf 5682227753418909384712) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 221195) (lf 3506557) (lf 1044928583044513828) (lf 221195)) (node (lf 24741897609229) (lf 864776894657396764) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448523) (lf 7527109351664846848054) (lf 14027448523) (lf 14027448523)) (node (lf 2023603) (lf 828753600028393480) (lf 2023603) (lf 2023603))) (node (node (lf 11879587985) (lf 136348502523948) (lf 7674737340853250474026) (lf 11879587985)) (node (lf 12416639143) (lf 8634058096983858167836) (lf 12416639143) (lf 12416639143)) (node (lf 66526963769417) (lf 8633995066380284166208) (lf 66526963769417) (lf 66526963769417)) (node (lf 3318163) (lf 1044916486805815308) (lf 3318163) (lf 3318163))) (node (node (lf 15944730714125) (lf 1117018061242564708) (lf 8191327255104513048646) (lf 15944730714125)) (node (lf 106115557171361) (lf 1117004865827602472) (lf 106115557171361) (lf 106115557171361)) (node (lf 123710025113761) (lf 8412724223781565628506) (lf 123710025113761) (lf 123710025113761)) (node (lf 3391789) (lf 7305658332095684329492) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335435) (lf 3473761) (lf 101165405077530) (lf 1335435)) (node (lf 29140078370853) (lf 109964048269376) (lf 29140078370853) (lf 29140078370853)) (node (lf 99740291179273090748661770) (lf 864793387331960884) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407546245347) (lf 828743704423596040) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 112710479126669) (lf 1105972) (lf 7453376408669798318116) (lf 112710479126669)) (node (lf 16040468655) (lf 1026906483658686492) (lf 16040468655) (lf 16040468655)) (node (lf 6510223433) (lf 8265042165009354391606) (lf 6510223433) (lf 6510223433)) (node (lf 16712130791) (lf 7674638242969750470664) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013723795) (lf 1008906381149601846) (lf 8191246178216592326704) (lf 12013723795)) (node (lf 1414197357163462698) (lf 125351036813352) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 104576584825607806998102042) (lf 9150620994035402981440) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3260685) (lf 6493992581253686394892) (lf 3260685) (lf 3260685))) (node (node (lf 103914386137229) (lf 125354795368476) (lf 103914386137229) (lf 103914386137229)) (node (lf 97322144410151951708749891) (lf 105557411659820) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15504023779) (lf 891787500862357512) (lf 15504023779) (lf 15504023779)) (node (lf 3359035) (lf 8191246162823429537812) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630814725) (lf 3457387) (lf 828753601639006240) (lf 4630814725)) (node (lf 88859811084653856798556166) (lf 136352864600136) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1679437) (lf 1116998268757737524) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 7969669054559328321544) (lf 1957999) (lf 1957999))) (node (node (lf 1187975) (lf 15033524320) (lf 8781442903887011250214) (lf 1187975)) (node (lf 4362477609) (lf 8043600157037493141532) (lf 4362477609) (lf 4362477609)) (node (lf 1008921229187940496) (lf 9150566945342316298294) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1153058410315055288) (lf 999873890375729160) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10256632915856606773254) (lf 1008911878707740736) (lf 972888582535184458) (lf 10256632915856606773254)) (node (lf 12953542839) (lf 100061329932328) (lf 12953542839) (lf 12953542839)) (node (lf 1826911) (lf 8486529204579442917448) (lf 1826911) (lf 1826911)) (node (lf 3227927) (lf 1044931879968833548) (lf 3227927) (lf 3227927))) (node (node (lf 14966595743) (lf 15704342568) (lf 14966595743) (lf 14966595743)) (node (lf 56630687899719) (lf 1053942375476805676) (lf 56630687899719) (lf 56630687899719)) (node (lf 130307497681061) (lf 101165137092630) (lf 130307497681061) (lf 130307497681061)) (node (lf 3195205) (lf 738672806824542230) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1630343) (lf 3539315) (lf 972865486348386336) (lf 1630343)) (node (lf 32438747504683) (lf 126458467762266) (lf 32438747504683) (lf 32438747504683)) (node (lf 129756332400842) (lf 126450683002932) (lf 129756332400842) (lf 129756332400842)) (node (lf 202317522141232) (lf 7305631303900850290696) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 2214731789) (lf 105562176487464) (lf 1044943976341749798) (lf 2214731789)) (node (lf 12550824099) (lf 8412616103305648078876) (lf 12550824099) (lf 12550824099)) (node (lf 1769620) (lf 8412634134196832010298) (lf 1769620) (lf 1769620)) (node (lf 16577847519) (lf 1044953869933281288) (lf 16577847519) (lf 16577847519))) (node (node (lf 87421711769747) (lf 123154362794070) (lf 972888576092618820) (lf 87421711769747)) (node (lf 864793395251757214) (lf 1008911876090232872) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 53332690018385) (lf 9150611993433217990732) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277089) (lf 675621312529612820) (lf 3277089) (lf 3277089))) (node (node (lf 123705863954589) (lf 12482723892) (lf 123705863954589) (lf 123705863954589)) (node (lf 48933166964805) (lf 109956934729772) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108608643239) (lf 114361558327376) (lf 128108608643239) (lf 128108608643239)) (node (lf 3260747) (lf 891813891356016662) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 548883) (lf 3440987) (lf 828750302701420570) (lf 548883)) (node (lf 11476967587) (lf 128655075131446) (lf 11476967587) (lf 11476967587)) (node (lf 119311039013001) (lf 1117015860944044076) (lf 119311039013001) (lf 119311039013001)) (node (lf 1117020816129425608) (lf 828739306377019400) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1269899) (lf 9060024331) (lf 7674638258362913259556) (lf 1269899)) (node (lf 1351104630041640972) (lf 1008892084880736284) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 13893198023) (lf 8412553067204515938358) (lf 13893198023) (lf 13893198023)) (node (lf 135255098540210) (lf 7674593206973476683784) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1204243) (lf 119852807651335) (lf 909828291610361904) (lf 1204243)) (node (lf 100617327796375) (lf 8634085118581622439964) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711950553) (lf 1035933474257289280) (lf 16711950553) (lf 16711950553)) (node (lf 3482023) (lf 6125012663782550487052) (lf 3482023) (lf 3482023))) (node (node (lf 51129237020685) (lf 1117021359777448042) (lf 1044949476315889738) (lf 51129237020685)) (node (lf 141300197695649) (lf 136347495612456) (lf 141300197695649) (lf 141300197695649)) (node (lf 1153045214564909264) (lf 8486529214475047567450) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3178801) (lf 7305703368091958116372) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597603) (lf 3391845) (lf 972862187813503002) (lf 1597603)) (node (lf 88253503491431971867082756) (lf 123158187999296) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 129206509478091) (lf 981886979388424244) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411962059) (lf 7969660047360073564168) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 918813498284261508) (lf 12483354682) (lf 7969930278730879074340) (lf 918813498284261508)) (node (lf 1433767) (lf 837755296490618908) (lf 1433767) (lf 1433767)) (node (lf 114912858317001) (lf 8412634131997808754742) (lf 114912858317001) (lf 114912858317001)) (node (lf 16577781943) (lf 101164197117960) (lf 16577781943) (lf 16577781943))) (node (node (lf 7748434236364146507923) (lf 900822189384204346) (lf 108863999754308) (lf 7748434236364146507923)) (node (lf 12685107371) (lf 102258474123304) (lf 12685107371) (lf 12685107371)) (node (lf 122060489244874) (lf 8412634141893413404744) (lf 122060489244874) (lf 122060489244874)) (node (lf 3211535) (lf 7969732107153134878732) (lf 3211535) (lf 3211535))) (node (node (lf 846763051944411276) (lf 360488) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14161633475) (lf 119852807651372) (lf 14161633475) (lf 14161633475)) (node (lf 15772475619) (lf 127552476585992) (lf 15772475619) (lf 15772475619)) (node (lf 3506491) (lf 1044949472692011028) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10000375941) (lf 3375473) (lf 1044926383752790048) (lf 10000375941)) (node (lf 819750800901554310) (lf 125358016593996) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 51132458688581) (lf 1026930672914726964) (lf 51132458688581) (lf 51132458688581)) (node (lf 7449927727) (lf 6125012661583527231496) (lf 7449927727) (lf 7449927727))) (node (node (lf 1302667) (lf 16644104312) (lf 936849888703545382) (lf 1302667)) (node (lf 11879694480) (lf 7527109337371195686940) (lf 11879694480) (lf 11879694480)) (node (lf 5839151123) (lf 9150593966940080570422) (lf 5839151123) (lf 5839151123)) (node (lf 1007675) (lf 7969885227341442498568) (lf 1007675) (lf 1007675))) (node (node (lf 819742003734659206) (lf 1008916276754251848) (lf 127557308973136) (lf 819742003734659206)) (node (lf 12953510063) (lf 1035927976698888232) (lf 12953510063) (lf 12953510063)) (node (lf 105784551419033653416149022) (lf 981896874993303628) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162395) (lf 936849886958714892) (lf 3162395) (lf 3162395))) (node (node (lf 1302679) (lf 12482723884) (lf 1302679) (lf 1302679)) (node (lf 98531217821732469624815622) (lf 102260353220652) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 127558718603428) (lf 909811795379175450) (lf 127558718603428) (lf 127558718603428)) (node (lf 3162439) (lf 828753600967917590) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9740061023700435124228) (lf 3424633) (lf 1044943975939096608) (lf 9740061023700435124228)) (node (lf 90067113590792198824411146) (lf 126458870415456) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129756332400780) (lf 1035947767908483124) (lf 129756332400780) (lf 129756332400780)) (node (lf 1007735) (lf 1044923083607244808) (lf 1007735) (lf 1007735))) (node (node (lf 3288473609) (lf 123154362794024) (lf 1044953871946547238) (lf 3288473609)) (node (lf 1387172460461703204) (lf 8043699236229295472668) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 52232641470535) (lf 8265123232001670463546) (lf 52232641470535) (lf 52232641470535)) (node (lf 140753999085790) (lf 5903624713299868942348) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 120407060603027) (lf 136348502523990) (lf 127557308121156) (lf 120407060603027)) (node (lf 175926222913568) (lf 1116998268757737512) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332555800609) (lf 1035947767908483158) (lf 53332555800609) (lf 53332555800609)) (node (lf 3211559) (lf 693635711039127572) (lf 3211559) (lf 3211559))) (node (node (lf 123708011454621) (lf 704564) (lf 123708011454621) (lf 123708011454621)) (node (lf 48933166964745) (lf 981896874993221676) (lf 48933166964745) (lf 48933166964745)) (node (lf 135805324288199) (lf 114357464334404) (lf 135805324288199) (lf 135805324288199)) (node (lf 3457357) (lf 127555698081814) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1138821) (lf 3342685) (lf 1044923084815204378) (lf 1138821)) (node (lf 12013854883) (lf 112162668904506) (lf 12013854883) (lf 12013854883)) (node (lf 1044949476249747592) (lf 1117021358502264876) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136355080093896) (lf 7969624018563054534664) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 42334217707533) (lf 10470088732) (lf 909828290805055524) (lf 42334217707533)) (node (lf 3288719399) (lf 1116978477548240924) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 864791189785149494) (lf 16040714439) (lf 16040714439)) (node (lf 2023543) (lf 828755799051681800) (lf 2023543) (lf 2023543))) (node (node (lf 5570207763) (lf 136348502523956) (lf 127555698294832) (lf 5570207763)) (node (lf 136902151184567) (lf 3490021416) (lf 136902151184567) (lf 136902151184567)) (node (lf 1794139) (lf 8486484164185122619456) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 7305604284502109274124) (lf 3211529) (lf 3211529))) (node (node (lf 10478164982626875768844) (lf 100066027552796) (lf 1044957173300052048) (lf 10478164982626875768844)) (node (lf 4765294659) (lf 1053962166686400552) (lf 4765294659) (lf 4765294659)) (node (lf 1153045214162190496) (lf 9150621008329054142554) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3391797) (lf 936849887495585812) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409359877) (lf 3539301) (lf 1044949473094664218) (lf 1409359877)) (node (lf 125355399856260) (lf 136352327729216) (lf 125355399856260) (lf 125355399856260)) (node (lf 120410416439491) (lf 1053944574500094004) (lf 120410416439491) (lf 120410416439491)) (node (lf 1071986469458690218) (lf 6051207670890045292552) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 385041) (lf 13422911560) (lf 1044953871812329508) (lf 385041)) (node (lf 26941189365801) (lf 85767678754844) (lf 26941189365801) (lf 26941189365801)) (node (lf 114912724066449) (lf 1008906378532274230) (lf 114912724066449) (lf 114912724066449)) (node (lf 1693419988264583256) (lf 972878683709308936) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1243008891726479364) (lf 1008908580441292858) (lf 122058139484228) (lf 1243008891726479364)) (node (lf 12550824091) (lf 5771788328) (lf 12550824091) (lf 12550824091)) (node (lf 999919527894007962) (lf 1035937872303800392) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326223) (lf 828755799320117260) (lf 3326223) (lf 3326223))) (node (node (lf 2214846487) (lf 12885426216) (lf 2214846487) (lf 2214846487)) (node (lf 55530505150531) (lf 128649974415404) (lf 55530505150531) (lf 55530505150531)) (node (lf 15772442787) (lf 738667312957390860) (lf 15772442787) (lf 15772442787)) (node (lf 3408193) (lf 828747003898052630) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1105927) (lf 3482023) (lf 7305703374689027883040) (lf 1105927)) (node (lf 8486322024707295297670) (lf 14630469718) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388872717) (lf 981896874993221684) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943823) (lf 7453178234893030866952) (lf 16040943823) (lf 16040943823))) (node (node (lf 1433735) (lf 918820095219302428) (lf 1071957877524906022) (lf 1433735)) (node (lf 1466419) (lf 7527136358968959959068) (lf 1466419) (lf 1466419)) (node (lf 1728659) (lf 7527136375461634375738) (lf 1728659) (lf 1728659)) (node (lf 2105533) (lf 7674755336560062316552) (lf 2105533) (lf 2105533))) (node (node (lf 819742003734659206) (lf 1053952273028038728) (lf 127558248497246) (lf 819742003734659206)) (node (lf 1581215) (lf 900822184887795752) (lf 1581215) (lf 1581215)) (node (lf 15101321435) (lf 8412697194487219961932) (lf 15101321435) (lf 15101321435)) (node (lf 3391773) (lf 972854491232108556) (lf 3391773) (lf 3391773))) (node (node (lf 35736342749213) (lf 704556) (lf 35736342749213) (lf 35736342749213)) (node (lf 127007486189767) (lf 1035930175722176556) (lf 127007486189767) (lf 127007486189767)) (node (lf 56631493189671) (lf 127554355683364) (lf 56631493189671) (lf 56631493189671)) (node (lf 3293511) (lf 8191102048734865047574) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9740205152083120300038) (lf 3539321) (lf 828753601907441700) (lf 9740205152083120300038)) (node (lf 129205167022243) (lf 128658162139236) (lf 129205167022243) (lf 129205167022243)) (node (lf 6376005711) (lf 1035951066443415604) (lf 6376005711) (lf 6376005711)) (node (lf 1007715) (lf 738665110243147784) (lf 1007715) (lf 1007715))) (node (node (lf 5436219409) (lf 102263909990444) (lf 1044931881982099498) (lf 5436219409)) (node (lf 1499191) (lf 8633995046589074866204) (lf 1499191) (lf 1499191)) (node (lf 65427317907479) (lf 9150566947541339553850) (lf 65427317907479) (lf 65427317907479)) (node (lf 17249018081) (lf 6493920523659648335884) (lf 17249018081) (lf 17249018081))) (node (node (lf 8043492070650799079562) (lf 1026943869403299936) (lf 127558247759940) (lf 8043492070650799079562)) (node (lf 12953559201) (lf 1026930672914726952) (lf 12953559201) (lf 12953559201)) (node (lf 12986944728738600517664) (lf 1035951066443415638) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3424553) (lf 828750302298767380) (lf 3424553) (lf 3424553))) (node (node (lf 1008911880453079196) (lf 15435874356) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 48933703852041) (lf 123151745466412) (lf 48933703852041) (lf 48933703852041)) (node (lf 135805726941383) (lf 936857582399258694) (lf 135805726941383) (lf 135805726941383)) (node (lf 3211601) (lf 972859988790247446) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 286725) (lf 3359063) (lf 8191246163922941165590) (lf 286725)) (node (lf 2885984291) (lf 109963377180726) (lf 2885984291) (lf 2885984291)) (node (lf 119311039013063) (lf 1026940568519524396) (lf 119311039013063) (lf 119311039013063)) (node (lf 9076843046387410583718) (lf 127557308473424) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 109960827576454) (lf 3416479) (lf 828755800930730020) (lf 109960827576454)) (node (lf 8633913991695749628042) (lf 85764860084252) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6375989319) (lf 1053968763756265524) (lf 6375989319) (lf 6375989319)) (node (lf 111830139851395718072385586) (lf 1044925282630533128) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805715081) (lf 9060401196) (lf 891806189405896746) (lf 10805715081)) (node (lf 11437512780695877238806) (lf 8265123215508996046876) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287348809) (lf 8043699256020504772672) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195139) (lf 7674512144379207122956) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236565) (lf 1117015862219309152) (lf 8191291226307494019142) (lf 18143888236565)) (node (lf 17248559281) (lf 1026932871938015272) (lf 17248559281) (lf 17248559281)) (node (lf 141302345490649) (lf 1053968763756265558) (lf 141302345490649) (lf 141302345490649)) (node (lf 3244331) (lf 1044923084412551188) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335431) (lf 3342687) (lf 7969741122048971030554) (lf 1335431)) (node (lf 1351717) (lf 126456320278586) (lf 1351717) (lf 1351717)) (node (lf 58829979623499) (lf 981884780365135924) (lf 58829979623499) (lf 58829979623499)) (node (lf 13355992209000575549482) (lf 5903624711100845686792) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 81000834017446539126980612) (lf 1105964) (lf 891802890871013412) (lf 81000834017446539126980612)) (node (lf 11879702699) (lf 918820090991181852) (lf 11879702699) (lf 11879702699)) (node (lf 53331750395977) (lf 7527172402059630149686) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986798647) (lf 792708305771692040) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013707411) (lf 100064618528822) (lf 999895880608284720) (lf 12013707411)) (node (lf 136352328261814) (lf 5771722792) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584825608357357961242) (lf 8634085138372831739968) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178765) (lf 7305631306099873546252) (lf 3178765) (lf 3178765))) (node (node (lf 103914386186381) (lf 10469687324) (lf 103914386186381) (lf 103914386186381)) (node (lf 5570617411) (lf 1117018059967332392) (lf 5570617411) (lf 5570617411)) (node (lf 7181492323) (lf 9150639026026098540640) (lf 7181492323) (lf 7181492323)) (node (lf 3359031) (lf 999880487445495828) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630618117) (lf 3359083) (lf 7305649331493499338784) (lf 4630618117)) (node (lf 30239724216359) (lf 125357748158536) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634058124478226456714) (lf 1026926274868150324) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 15906726093) (lf 7305586267904576503816) (lf 15906726093) (lf 15906726093))) (node (node (lf 647215) (lf 14630838362) (lf 7453277330577507614758) (lf 647215)) (node (lf 35737416605737) (lf 6863008536317934354460) (lf 35737416605737) (lf 35737416605737)) (node (lf 941365585509941392) (lf 8265123229802647207990) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 136904835801273) (lf 909801896486141960) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 47830836371475) (lf 1116994971498381370) (lf 999907981276201030) (lf 47830836371475)) (node (lf 12685107357) (lf 837769590141796392) (lf 12685107357) (lf 12685107357)) (node (lf 6510321693) (lf 9150566955237920948296) (lf 6510321693) (lf 6510321693)) (node (lf 3293461) (lf 792710504794947596) (lf 3293461) (lf 3293461))) (node (node (lf 10805829787) (lf 15033172008) (lf 10805829787) (lf 10805829787)) (node (lf 1630279) (lf 1008906378532012076) (lf 1630279) (lf 1630279)) (node (lf 1603345245796859940) (lf 127552745070604) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3547567) (lf 7969714098252183502870) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122439) (lf 3424627) (lf 127555698163744) (lf 1122439)) (node (lf 1333091880732508196) (lf 16643981398) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 114912724082829) (lf 119852807929908) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449747505) (lf 6493974564656153624584) (lf 7449747505) (lf 7449747505))) (node (node (lf 7600842271574581133446) (lf 1116978478823964700) (lf 7674737338654227218470) (lf 7600842271574581133446)) (node (lf 12550856883) (lf 7527172387765978988572) (lf 12550856883) (lf 12550856883)) (node (lf 14497235092) (lf 9150485882748046737466) (lf 14497235092) (lf 14497235092)) (node (lf 17248936159) (lf 8191291192222633558024) (lf 17248936159) (lf 17248936159))) (node (node (lf 85231410240267290920763402) (lf 1035940071326973963) (lf 999907975236206660) (lf 85231410240267290920763402)) (node (lf 1532063) (lf 918839882200645672) (lf 1532063) (lf 1532063)) (node (lf 14967070879) (lf 8486511192379956658252) (lf 14967070879) (lf 14967070879)) (node (lf 3178785) (lf 1044949472155140108) (lf 3178785) (lf 3178785))) (node (node (lf 87046201075363972919820304) (lf 15704342572) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1035941177349128326) (lf 1026926274868150316) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13208400238163494748198) (lf 936845487771353136) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3162443) (lf 7969786155846221561878) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 286731) (lf 3342681) (lf 1044949472826228758) (lf 286731)) (node (lf 3422871587) (lf 123157516910646) (lf 3422871587) (lf 3422871587)) (node (lf 119310502125705) (lf 1026943867054456876) (lf 119310502125705) (lf 119310502125705)) (node (lf 128108608659657) (lf 5903588682303826657288) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 352267) (lf 3539325) (lf 828759099465662500) (lf 352267)) (node (lf 26941055082509) (lf 900805692213231644) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448519) (lf 837769592020877366) (lf 14027448519) (lf 14027448519)) (node (lf 1859795) (lf 747672309497905160) (lf 1859795) (lf 1859795))) (node (node (lf 14027071633) (lf 136348770959404) (lf 1044943976610185258) (lf 14027071633)) (node (lf 101717107859607) (lf 9150566931048665137180) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691900407449987498056) (lf 9150503900445091135552) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3326211) (lf 8781316788803793485836) (lf 3326211) (lf 3326211))) (node (node (lf 18143888187405) (lf 1053968763756265483) (lf 1044953874094030918) (lf 18143888187405)) (node (lf 106115557105825) (lf 119852807929896) (lf 106115557105825) (lf 106115557105825)) (node (lf 141302345441489) (lf 8486511200076538052698) (lf 141302345441489) (lf 141302345441489)) (node (lf 3440941) (lf 7674593213570546450452) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597579) (lf 3490145) (lf 936849887898239002) (lf 1597579)) (node (lf 55528357437477) (lf 112163071557696) (lf 55528357437477) (lf 55528357437477)) (node (lf 99740291233317385855918090) (lf 900822184887795764) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407546245323) (lf 666607516205088776) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 112710479093893) (lf 1138740) (lf 7674737337554715590692) (lf 112710479093893)) (node (lf 11745452199) (lf 1035913683047645212) (lf 11745452199) (lf 11745452199)) (node (lf 5436416017) (lf 918834385313693750) (lf 5436416017) (lf 5436416017)) (node (lf 16712130743) (lf 7969786148149640167432) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161207443) (lf 1008906381418037302) (lf 1044943977012838448) (lf 14161207443)) (node (lf 1414197357163462682) (lf 126450682658856) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 122610245066955) (lf 9150639008433912496192) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293453) (lf 828752500785184780) (lf 3293453) (lf 3293453))) (node (node (lf 720662262378037388) (lf 126454307012636) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13624729795) (lf 109955995041836) (lf 13624729795) (lf 13624729795)) (node (lf 15772459235) (lf 891787501265010696) (lf 15772459235) (lf 15772459235)) (node (lf 3391803) (lf 1044943975133790228) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9463472261) (lf 3506539) (lf 747685503637438496) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 13690912844) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921925) (lf 918844280247222324) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449960551) (lf 8191029983444245594120) (lf 7449960551) (lf 7449960551))) (node (node (lf 1302673) (lf 15301927012) (lf 101166210383910) (lf 1302673)) (node (lf 91880723694654925561987088) (lf 8264961085922410414108) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1728595) (lf 8412724203990356328502) (lf 1728595) (lf 1728595)) (node (lf 1121531562716496056) (lf 127552476184584) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10256777031044682629126) (lf 1035933474257109003) (lf 127556906319946) (lf 10256777031044682629126)) (node (lf 12953542831) (lf 981884780365135912) (lf 12953542831) (lf 12953542831)) (node (lf 53332690034775) (lf 8634103157169387765832) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277079) (lf 101164465553420) (lf 3277079) (lf 3277079))) (node (node (lf 10671579287) (lf 16643981352) (lf 10671579287) (lf 10671579287)) (node (lf 56630687883331) (lf 1116992771199516716) (lf 56630687883331) (lf 56630687883331)) (node (lf 130307766132901) (lf 972859991139221526) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227973) (lf 7969732112650693017622) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1122313) (lf 3252619) (lf 999887084515262496) (lf 1122313)) (node (lf 32438613270563) (lf 128657491050586) (lf 32438613270563) (lf 32438613270563)) (node (lf 114362968260748) (lf 136347495612468) (lf 114362968260748) (lf 114362968260748)) (node (lf 202317522141232) (lf 7674566185375712411656) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 3288473613) (lf 109960223064104) (lf 7969930279830390702118) (lf 3288473613)) (node (lf 12550824083) (lf 8633977032190565351452) (lf 12550824083) (lf 12550824083)) (node (lf 52232775721031) (lf 8486421110491804434490) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023663) (lf 1044957168468213768) (lf 2023663) (lf 2023663))) (node (node (lf 102815008792731) (lf 125353386082390) (lf 127556905418820) (lf 102815008792731)) (node (lf 1581121) (lf 1026926274868150312) (lf 1581121) (lf 1581121)) (node (lf 53332690018337) (lf 9150639015030982262860) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195173) (lf 7674521155976508391444) (lf 3195173) (lf 3195173))) (node (node (lf 123708011454623) (lf 12885426228) (lf 123708011454623) (lf 123708011454623)) (node (lf 40136939708425) (lf 1008916274136809516) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805726957799) (lf 118759604838488) (lf 135805726957799) (lf 135805726957799)) (node (lf 3342667) (lf 936849887629803542) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548899) (lf 3473755) (lf 720660607338283034) (lf 548899)) (node (lf 12013838499) (lf 136351656640566) (lf 12013838499) (lf 12013838499)) (node (lf 128107132035209) (lf 1035953265466703916) (lf 128107132035209) (lf 128107132035209)) (node (lf 136355080093924) (lf 630578719186059272) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1400971) (lf 9060401163) (lf 7969786163542802956324) (lf 1400971)) (node (lf 1351106279510409228) (lf 1026906483658653724) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14966972619) (lf 8486340043499488362550) (lf 14966972619) (lf 14966972619)) (node (lf 991349) (lf 7969741112153366380552) (lf 991349) (lf 991349))) (node (node (lf 1543675923) (lf 123154362794036) (lf 936849889374634032) (lf 1543675923)) (node (lf 12282290327) (lf 8486529180390187106332) (lf 12282290327) (lf 12282290327)) (node (lf 16711885001) (lf 1053947873035206720) (lf 16711885001) (lf 16711885001)) (node (lf 3547567) (lf 6272586616372495335436) (lf 3547567) (lf 3547567))) (node (node (lf 10478164982626875818004) (lf 10469310492) (lf 1044953874362466378) (lf 10478164982626875818004)) (node (lf 141300197630113) (lf 1008926169741606952) (lf 141300197630113) (lf 141300197630113)) (node (lf 1013431976446263456) (lf 8634103167064992415834) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3211569) (lf 101165002424340) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7158066364012550996100) (lf 3424613) (lf 127553684144154) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 125357211287616) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 120410282221763) (lf 1008908577555300404) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411765419) (lf 8191020976244990836744) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 918820095555379338) (lf 12483387450) (lf 8191291207615796346916) (lf 918820095555379338)) (node (lf 16040452263) (lf 864776894657495068) (lf 16040452263) (lf 16040452263)) (node (lf 123709085573325) (lf 8486421108292781178934) (lf 123709085573325) (lf 123709085573325)) (node (lf 2039929) (lf 891813890416492552) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 102263641784378) (lf 111063023042628) (lf 1220629)) (node (lf 12685107355) (lf 105557411659816) (lf 12685107355) (lf 12685107355)) (node (lf 122060489244826) (lf 981894675970048072) (lf 122060489244826) (lf 122060489244826)) (node (lf 3244303) (lf 1044925282898968588) (lf 3244303) (lf 3244303))) (node (node (lf 846764701413179532) (lf 426024) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 15235375299) (lf 123151745187884) (lf 15235375299) (lf 15235375299)) (node (lf 15504007363) (lf 127552476635144) (lf 15504007363) (lf 15504007363)) (node (lf 3522875) (lf 8781587009179482718228) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074117765) (lf 3408241) (lf 7305676353091263610912) (lf 11074117765)) (node (lf 1035923583015338118) (lf 126457528238156) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 42336231399437) (lf 1035937872303685684) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943847) (lf 828747002958528520) (lf 16040943847) (lf 16040943847))) (node (node (lf 1433739) (lf 16644137080) (lf 972878685722574886) (lf 1433739)) (node (lf 105564995960976) (lf 8043618171436002656284) (lf 105564995960976) (lf 105564995960976)) (node (lf 12470404365078690807826) (lf 8486529194683838267446) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1007709) (lf 8191246156226359771144) (lf 1007709) (lf 1007709))) (node (node (lf 86871553228934) (lf 1026930675532202056) (lf 999917876880851032) (lf 86871553228934)) (node (lf 12953510047) (lf 1053942375476805672) (lf 12953510047) (lf 12953510047)) (node (lf 12913153249393756454942) (lf 1035940071327055948) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195163) (lf 127555697999884) (lf 3195163) (lf 3195163))) (node (node (lf 14966579351) (lf 12885426220) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821735768226848774) (lf 981886979388424236) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 129757741858980) (lf 101165808181280) (lf 129757741858980) (lf 129757741858980)) (node (lf 3211591) (lf 747680006079299606) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9740205138888510980100) (lf 3449251) (lf 1044949473497317408) (lf 9740205138888510980100)) (node (lf 90068884478223274941366282) (lf 128657893703776) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 1053962166686400564) (lf 1695823) (lf 1695823)) (node (lf 974947) (lf 6272631650169745866760) (lf 974947) (lf 974947))) (node (node (lf 5435957257) (lf 126452897726504) (lf 828759099868315690) (lf 5435957257)) (node (lf 1387172460461703188) (lf 8265060165114212745244) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 52232641470487) (lf 8412697184591615311930) (lf 52232641470487) (lf 52232641470487)) (node (lf 2105593) (lf 6051198665889813790732) (lf 2105593) (lf 2105593))) (node (node (lf 120409073885339) (lf 1008926172627337306) (lf 999917870841004100) (lf 120409073885339)) (node (lf 175926222913568) (lf 918844280247222312) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332555735073) (lf 1053962166686400598) (lf 53332555735073) (lf 53332555735073)) (node (lf 3227943) (lf 7305604288900155785236) (lf 3227943) (lf 3227943))) (node (node (lf 123708011454609) (lf 14630469684) (lf 123708011454609) (lf 123708011454609)) (node (lf 48933703852101) (lf 1008918473160097836) (lf 48933703852101) (lf 48933703852101)) (node (lf 135805324288167) (lf 122053643190340) (lf 135805324288167) (lf 135805324288167)) (node (lf 3490125) (lf 1071957876451164182) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204357) (lf 3162463) (lf 828752501724708890) (lf 1204357)) (node (lf 15235080355) (lf 12482953274) (lf 15235080355) (lf 15235080355)) (node (lf 1044953874766045320) (lf 837769590141796404) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 136355080077512) (lf 8190984947447971807240) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 42334217674757) (lf 10470121500) (lf 936849888569327652) (lf 42334217674757)) (node (lf 7449485359) (lf 85765396987932) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 8043645207327418089526) (lf 16040845519) (lf 16040845519)) (node (lf 8121147495) (lf 765686708007419912) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812127763) (lf 136348770959412) (lf 1071957878195994672) (lf 1812127763)) (node (lf 12886417590) (lf 100059182366760) (lf 12886417590) (lf 12886417590)) (node (lf 51133398212635) (lf 8634058116775067467840) (lf 51133398212635) (lf 51133398212635)) (node (lf 3227913) (lf 7969687071156861091852) (lf 3227913) (lf 3227913))) (node (node (lf 88521223397525) (lf 102265050841116) (lf 1044957173836922968) (lf 88521223397525)) (node (lf 5033730115) (lf 1117012562409111592) (lf 5033730115) (lf 5033730115)) (node (lf 1859683) (lf 9150639022727563657306) (lf 1859683) (lf 1859683)) (node (lf 3424565) (lf 999900282278887444) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483101701) (lf 3359079) (lf 1044953871141240858) (lf 2483101701)) (node (lf 125355399856260) (lf 112163608428616) (lf 125355399856260) (lf 125355399856260)) (node (lf 129207314800843) (lf 918839882200645684) (lf 129207314800843) (lf 129207314800843)) (node (lf 1071986469458493610) (lf 6124994647185017716744) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 253963) (lf 13691314252) (lf 6494019617145101828134) (lf 253963)) (node (lf 35737416622125) (lf 981870486713958428) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709085556881) (lf 1026920777310191670) (lf 123709085556881) (lf 123709085556881)) (node (lf 206716307144792) (lf 999900281473581064) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1243022085866012676) (lf 1026922978950807610) (lf 15570763844) (lf 1243022085866012676)) (node (lf 12550758555) (lf 119852807651368) (lf 12550758555) (lf 12550758555)) (node (lf 6510321755) (lf 1053952271081717832) (lf 6510321755) (lf 6510321755)) (node (lf 3178773) (lf 7305676342096147333132) (lf 3178773) (lf 3178773))) (node (node (lf 6375612447) (lf 13422362664) (lf 6375612447) (lf 6375612447)) (node (lf 55530505183301) (lf 900819985864507436) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876069) (lf 765688910319009804) (lf 1876069) (lf 1876069)) (node (lf 3440961) (lf 693636810550755350) (lf 3440961) (lf 3440961)))) (node (node (node (lf 73735) (lf 3506545) (lf 1044931881311010848) (lf 73735)) (node (lf 26940786663461) (lf 15033172054) (lf 26940786663461) (lf 26940786663461)) (node (lf 12249052440094493458444) (lf 1008918473160097844) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16040943791) (lf 7969687068957837836296) (lf 16040943791) (lf 16040943791))) (node (node (lf 1695879) (lf 981870490002604060) (lf 891803990382641190) (lf 1695879)) (node (lf 3691421747) (lf 8043645193033766928412) (lf 3691421747) (lf 3691421747)) (node (lf 14698569923) (lf 8043645209526441345082) (lf 14698569923) (lf 14698569923)) (node (lf 1941693) (lf 7969903241739952013320) (lf 1941693) (lf 1941693))) (node (node (lf 1269787) (lf 1117002667811340360) (lf 130857454469230) (lf 1269787)) (node (lf 12550856879) (lf 102260353220648) (lf 12550856879) (lf 12550856879)) (node (lf 123710025195679) (lf 8486484170782192386124) (lf 123710025195679) (lf 123710025195679)) (node (lf 3440925) (lf 7674737324360576057356) (lf 3440925) (lf 3440925))) (node (node (lf 53330676293661) (lf 14630469676) (lf 53330676293661) (lf 53330676293661)) (node (lf 927851487757353094) (lf 1053944574500093996) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 65428391780423) (lf 101166210785318) (lf 65428391780423) (lf 65428391780423)) (node (lf 3342663) (lf 1044926383081701398) (lf 3342663) (lf 3342663)))) (node (node (node (lf 79174032212100) (lf 3187075) (lf 7305658340891777351716) (lf 79174032212100)) (node (lf 837765199679471754) (lf 136354743648356) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7449747535) (lf 1053965465221333044) (lf 7449747535) (lf 7449747535)) (node (lf 1007667) (lf 7305649318299359805448) (lf 1007667) (lf 1007667))) (node (node (lf 9731940489) (lf 105562176487468) (lf 891813892698193962) (lf 9731940489)) (node (lf 30239992635415) (lf 981870486714236956) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426780905495) (lf 8486511182484352008250) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249018049) (lf 828743704692031500) (lf 17249018049) (lf 17249018049))) (node (node (lf 8043618172539944263818) (lf 1035951068658057312) (lf 7674755370644922777670) (lf 8043618172539944263818)) (node (lf 12953526449) (lf 1053952271081603112) (lf 12953526449) (lf 12953526449)) (node (lf 12986944728738600452128) (lf 1053965465221333078) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3457321) (lf 720657308803399700) (lf 3457321) (lf 3457321))) (node (node (lf 1008911880453079184) (lf 15704342580) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12101460473106039095364) (lf 125351037157420) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 131407143297191) (lf 972886379418288198) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244369) (lf 999881586957123606) (lf 3244369) (lf 3244369)))))))
set_option maxRecDepth 524288 in
private def p38956 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c34979530990c21f1c3e28376a60f06140fc5305889a131a981c7d70fd322043f444478132111a980c161113d4a4e0649293029d112e04c844aa5ff01ac15480e6a5fb0fe425952fb81a6039416a52f98d52470a978d2f108954bde01d80a6a5e711e402f83a525e54bd602f92f387e60f4a39bc73701914bc601480e68e6f1cdc38f8078a5df1644265473d8e7a0322976c05f029d4bae06780e105a94ba638f87fe8e671ccc064526ba4d60932965c6c70645219644388650d0d1de605192cb0ef14b9e02c8144a5cb017c130803f00e94a66933807ca4f303cc131829d0ea3017c3a888250ef2092c009800724f11d4602f87230ea24a62971c74d0eb149fe00c80c924fe1c1a970c12325bd05660348158a5bf01a40eb8156a5bb01a409192dc8f9f21bc3e752dd8392055a3efc7b90fbd2abe55780c8a5b7015c96cc21504711cd639a80c8a57700f402f80f3030e01dc95d813aa50f084c94352d780be03ac051807725ab1c7c39552d38a7e13442a78526a4c301ac9304275811e09d2968c2c706ed1ebe44387ae8e931d2443f873f02791e264298788a59f1b1c19452cd90061ee439852cb904a1cba954c09302064aa2964c8750f7d4b1e35d92c58db221cc44388848eff1e8442e877ea58701a40918158a4c30aa49304813910e204a960c409098d4afe166837090eb21dc43a473b8e7603223d6c69b05c20bda38cc3710e321eb295ec2e105e949960809264a5771d04440871ca573124c073477381fe1dca959c69b05c24aca3c1c87f0f054836029920c8eef21bc3bb52b78ed61c7e437871ea557018c13192aaa56b0184064929302a54ace17a9239065d4ac644887aca55f043c2c881fea55b1a6c17a92490d754aae01e80748e53220439451c38d0e1b648e18862a4e31a1c9388832a553015c058529f811e018c106929f04ee4a9e3ba92a591021e12951c1f507314a3e031929e962f06ec0c480c9014a2abe399887f0e4d1dce049804f01611c465578ac504662c5a386c7df01921c4439e47058ee61de4382870d0e361f7494752a18e6e0322947d28f00f11f6643787d8a53f0834126529d874a13ec1ec529b823e4a4294cc075000a05328f2c05323c901fe028807ea52f026494ac48d01cd4a4694880c88e9b21bc3a652938e9a21bc39b52918e721d3c0a647998e1a1e62947c00907a5499604981a924c94a3643f8748a517018401f80f3251301d4933c0c924ce1c6a943c2b500d60c3412a528590a61d6a93ad2750ee54a0e0e0814ca50321fc3b9475791021d5a3eac87f0fa949fe44087348fdb1d6c42987eca4fb1d9c0f2527b81f2078c06492670ecd05fe04a817ea4f3053403a92778e9249d643f871aa4e722043a052719122218a121c097048547ce04c91f2a4df1c343bc4849910e2122936c10305a949ae3bc80c90e1a1cea121c2b1050508ee11d80210485060e04a8182a4d3083412541838256060a3cac2cf01921e54933c87f0e65499602a80b0a4c701ac15a926184260952042c0670109497e03582b50426095a42dc66b0e2b1c5442d525d8046496e01a82389107220c36c525982120b5292bc9dd0a16276292ac10700fd494e250846c8f5702540c147178e2e1eaa91cd2390f59087e10e821f0d2948a61a49228a4a3145c927c6110d9149360568474a4971a7c35c524990e61e76443879ca48f1364272471390ea1c4c922c7bf06e1490e35283cd0a01490626c84e6a47b1b642bf923d110948fe35786ff063a1b323ddd1f7006d1c6638c87ba8f4f22443d3523d910e20a291dc1df06e548e6448879aa3f30bdc3cfc6d923f21e7a433c8670d0d48de0878398a46b016411e5233903220c43da481191222042918c1f50b3948be343881510ee219a403c891100d48b643b879ea45702b40f981b2a45307c405681b2a44f0ac413f5225855e0a02911c64908d9488628a86fd0d91487e1e180190f9621fc381521d8c8e10ec236521b8d7215ec266c87510ee20aa261c4c301a6133290cc6f70d95485e10b8215068548561a18097042a0ac41405213842a09fa908c49b23d1483e033810900fd48360338419010947461d791d0a417026424a83af089548260a28031047d481e06780d30ad1481606980e303f50f7e03683de8103019c0838080a4071f6c3a7c8530e9d48061f085eb8bd617d434a51ff81b2037c01b51fd8d32171c8fdc6d9106e47e643b8888a3ef085c10c8694a3eb01b424a83dea3e7125c22551f180da1b2435683e6a3df019c0878415010147b624f80e6a3d712448f4c1cd0ad1479e083881f80ce01fa100c87f103d07f610080cf03f9479603384170105478e35586cca3c316348efc4910995477603381090105476e08682d6a3b304348ebc39105b1475625987d510fe1fea8e9c6ab0d6218528e8c099092a110a8e7c58b0dc1473636c8371110a221c3de51cb86921b828e4c5410da6109c8e3c525238b1b6440891c39122220a8e0c2b3050546fe10d827ea37b1a5c35d85c3237721cc41ac887106946e614891b78db21e4442e888aa36b1b4c2a084270a5546ce25c84c101cd46c6099817c8d7b1a5c35186bca35f136c26e8036a35b0b2c33851ab8daa0b9419651a984360abc12e51a78a7e1b4c2a784d10a49468628384a7234146961658290a347092413346b98d2e1ae28d0c3cd07fd) (ReplayFast.packedGroup 6 0x191c32053938cba1bd29c8c2ab05a94e3e00f881ea4fb4a3493e538d8b5e17429c5c53f10394c76034931ca713102c0415387870a476e15591daa70b07641b6538385560b629c0c35101cd4dfe15581d9262947b60ec91eca6fb15e4259537b873a0f42997c1d500d24cba9bcc1e5014a4dde3948768900b126c1f343ad875a20128f6c2b923d94dd624d83e4a6e716bc3205371a5d212ca9b7c1d524114db695b81e4a6d7126c1ef53698a8247329b3c03b00e94d96170832ca6c74af491c832ca6c31174052535f891e0f7a9aec2f526b71e743de8370a6b317c41f35357891e13129aad2b111054d4e2ed861c87070e0c37042198c8e08620a9c4fb02a54d46399927ca69f1614265534da42e08e240dc81b03c94b8e0a792e302d14d2e0ec8568a6934ce41b653478e8a1c2a9a2c02704714d0e10692810f06092c13c82fd06560db2397c0f50536023c145803b0e5d4d0602a80b082cf0cac0b3533fa3ee090299ec71f00f11d0601e8740a6771f243cd533985721bd299bc39d07a5086611c82190c814cd63fd84b2a5fb191c37046c587061b1240dd2fd0ed52026404881aa6671d0403b532183aa056a94fc0a3253e1caa98bc72b25fb1d0c09e52f78db24bd63e28372a5db070c39952d780ea49dc94146c58d8a0c8295dc6f723c54ace07a829b007e0a2410382770f0e4a7e38f8074a53b041c945c051103d49e6435882f0af549ae3fb886aa413048c0ab520187d2146a58bc6c70c391de60458778955f022c557489180c649aa447c0ed162d223603692008e1b1204386470580ca1c12445c1bd2515222607b92fc910f120c94e488582324aea440c08b25ad21fe02c920890ef06f4990486f80da4c5a436c1bd25d921a60de927890cf11ec97a485d81164bda429c2a1253d213636a92b2908f016411c407980be01e203ac05f00e901ee02f807a80ef017c03b407d80be01f2314c6d10c5118ae368862a8c4f1b4431346258da21892296c6d30a5914a636985288a4b1b4c29245c58d3217120b3c08d02cd092e031824a814f022c05340ab811602aa13bc08f04ed05a6046816887ab01941ea43d380ca0f4a051c08b014510b6048842c87a301941e843d980ca0f621ebc06507ad093e031824e849b018c126415380c2054a0a7c061029d05460308150829b01840a6442b812210aa217c091085d029604580a48153022c05442f98d360be217bc69b05ed0bee34d82fa85eb1a6c17a4279811e09e235dc6970d750cb636a832c8a571b4c29545278da6149a199c6d506650cc636a8330865f1b5419746bf8d2e1afa2e3c6990b8d170634c85c08b871a642e1407f80d201fa421c87710cd20de43b88428fc321dc3f0477d90ee1df2418c877106d1fc644388688fcf221c3f8478d910e1e323aec8870eb91c2643787088e8721bc3a1473390fe1cca381c87f0e051f1e43f87e68f8b1f1c3e247b78f8e1eda3d2c7c70f491e4e3e387928f031f1c3c047658f8e1d92417c831105d20664188818901320c440447f790621fda3f2c8310fc91d8e4188762875b21741d6484590ba213241fc85d10891fd642e87f48fc721743f1483990ba20e23e4c8910f91209e44888468f73224441f470f8f721c3a412c7b9104d203e3dc880e90071ee440147d38f721f4a3b8c8250ee1135e42984d69047214c411480d90a620323b6c8530ed91c1e44087068f9b22043e6476f91021dba36cc88f0db121ae44686d890d3221436c486391161b6240ec8890db11a1e4368686903721ac343480590d21a1a3e4c8630d0d152e40d854a8e1f20742a544d7900a135a1d6c7c90759006638780188e171c2c00c47098e120062383c70700311c0e3818018a507047c0309282a65706ec99552bd8d364af2969c6d325a549463569250a44b025c9125227812e489a909c0972425478608791e08887026422140b9812602e205ac093016909560358254888b026422244498132112212ec06b04b90966035825884af01ac12b425b80d6096a143c097050d09fe04b827e8503025c1404283812e0a0a8dfc097237d0a1604b828487c301b41f0415d80d20572043c067010d02ce04980b2816f024c05b415780d2055a041c067010546c604a91b082fb02540be417b812a05ea0c0c09503010f8e03683e287cb01b41f251f5875e47d28eec05323b9479608591e4a35301ac8d453318df21b82997c2b925711d0638e88810e8204f2996c6490dc14cae0468119030e059a994c5bb006d4c1e3d0879190ba1e42955c0f525550e561ca86e124ab192411e47978392056e034815a8f170404058c0930161055603481c902a91e1603481c924a91cbe13b87850f16220441287970e5e0b3c051836f260d47ae2c691eaa64f013c07f881e82d702340b5526980aa05123adc1cd0b1207ea1f3c06d07cd05ae0b5875b04f11e26363851a8eb71e243ad47ef8f721fba907c053241d1d5643f87548ef30a74077926905161de2992c49308e14c8e04580ef051e01140515321822e053298fc23123794c760e480e6a383025c8e0531b80ce014c04145238a46147c8e147398936182a064c73901914c6602991e6a62f044424780e6a62b044424880e6a62713ec6aa4aaf955e029a92ac155003e4952988c0e70056055a987c2ad05b11d164298744a61b04140db530b8faa1c6a386c05f0122)) (q (ReplayFast.packedGroup 6 0x264434b8883011a024436986d50da225e44a0898f087605dc6ea462b85261be44c0853f12f2136429687b110ea48b437b899109d6139409b8505123618ac17b452d91f221cc3ce852d13121b8c34982dd09d604dc17b891a8a5b0a4c37d894f0df2260447c88730eba0664470887b105e21243f386f7132214b43fc897912e61424373854d280e263c44c857b2802128490e896691330a4c37c89810db62264044854512ce10ec26c853b0c7605d42dd85bd006e24c60a184ea8dc70a4c37d894f0df2260447c88730eba066447087f912f214b4371889901121364275869502860504485c5b30b6200da0ccc547033123e614986f7132225cc35086f91302142435c452d8a5a25e43fcc2930dee264437c898111f221cc3fc850912e523e614986f91302023440992d312e51fe614986f713221af449887f906c625023fcc08d011e0ccc315c67b0d7114b6315898f09b223e414986f713221a5c37c89810df6253c048808b0a6a14dc21d89670956117c3fc87f50eca218c0cc86d50a5923e614986f9130215144b3843b0ec3136429a462b85261be44c0808d011e18ac2a388e109b214dc0bb94088c570a4c36886f713221a5c37c89810df6253c0468091011e21ac4418763104e066431588e10d060ccc4a0867382ee0cc626c85368527242c19888170f22022c0478293059223e2314d2c906e507b60f981ed01cd14b64a0817711c10cc633989810a5a2264044808d011e1d84314895b12f236fc4b3854911c2136429b817712820cc43b08089113219cc4c0852d0c52256c4bc8dbf12ce136429a854911c21ec43d988750f2240ac9fa86e10c5e1bd29fac69d0d561aec4c8502b8116023c1a4894f12160b2c1494dbf887614e46df853492b70234045808f0a86150447089670c8e5032296c08d012215342ae897912e613442964629931e50544b3808d0122023c4ad86290d121a7435589910d7621cc3d7884927ea501c815898905621924a0185d68c53263c33989810122023c37a864d057218a4332885109261f143db859b2816076c4a783750596242a4adc98f12b61bd424c82b90cc9256e35589910d3a1a2ca0a8967011a0244047895b0d7621cc42493f50c56501c29b8683131225e419986490a862504370834711c150563398981011a023c2a0854912f223842ae84d90a6e05dc4a0833112b7024404787b10f6621d442286290c56193433b86f509ca1aac28286b913211d863b0895b12f136fe34581d10dea0ae4323865d0dc2039c19b84bf278a07cc2cd495b8ce626042ae84d90a6a14dc6df869d0d56264435d88730f5e1f9c4ad89670d2e10ec4c786d127ea50464228862a7eb0244047862b280e1a0c4c486490dc24fd419b894092b70244045845f094212a42ca851312b536fe33989810aba136429b8535011a022c04786f503a20ae424c86650c6a18bc31b86950dc20cf4098894102f61b5419881a70f6e36fc36c4761811a024429584d112e514a63da88190a5119ce339808d0116023c3b0854711c2503637083471236242c4a082e1066650543d947618ce650444a7940d12821d8437053f78db219d435c47618116023c9fb87611216246ca0ac791052a08b447c540da81a1b54046808f28295046046808f2822250436a891b0d36504aa0ac91b2827220c17092b106655046339940f868a1b82a06c69b1235502e046808f06620d4c4a054099282246ca02c2e10665500e10a82808ce7500ca0286732802259c3238649131e501c4c454018122022c9fc46738122023c3fa9401131219144c786d10c5619cc43154018ff21e4c045808f2802242aa03c091011e4fcaa02d4030122022c42788450fee4fec3238649131e2624368869910c5500e048808b011e15144b386470c92242c4c789890b4618ac428879328030a5411788f8a7ff21d442553fda58a1ae29fdc96727f312ac22f4199811a022c0cc53f7868e4fdc2a388e0a7ef0234045834711c206660ef8198a7eb02340478332a7e7168c31553f1893219929f7c0630fba1f6493793eda542003c12653eb8122121439953e98126040407353e785e24f9600f8238a7c71b7c23653e18e521f5a9efc3d3261601e29eec04300c203b49ed8877251a1c9a9edc18f01454f662da863aa7af03bc22b8047014d4f5602083ef07a64f4e9858076a7a3449489583fb224144961f783f522494f3e02780b2a79b124c3324155825605529e5c0950ac21574073802502f94dde29891b0a567028c9bb81e4827f098c95982a1041a00f495581170e361c743c1927304f2213409f53c9824a071c0cf817aa78f03c4023845d014d4dce3229372a78b05ec0bf81330a694f0e029841901054f0616a80e5098d164e2c986e0a77f105404353bd83aa055a58bc413162d4eee08882d4a65316f499451938a3a15a28c1d18308fa121c8bf5183a32611ec8c153b98066049c09483e70bf717ec2fe8694a76f136429d53b58d661bd293ac51906510ece1d983b10d290e5e93a824c871f0aac1bf93aa85b70b6c1cb838f0dc10e1e24783e086f70dec1c386e0a767479c0e4801f02ad4ec60c280b0a75f07240ab53ad881e020a9d5c11105b14ea61bf82d385560b4a9d3c47d0e654e9603481d501cd4e8e02c93a1908e4e7e0188144a73b0e2c370539b80760fe422e939980ee4e5e96a80a4a72b) (q (ReplayFast.packedGroup 6 0x1862238c83d0f02099a1cbd0c121a6188c86e426d9062216210cc6ad02d71bfc365409fa45a0bd2044c089013e251c7b889210d46521c35d82190d461a5c04b809510e621c43d387f10da619fc3688de31b9a374c18182a1041a070408f816a843309b449e949511b6150c10c426f872e01e2136c53f0433522c49c4165a20a3d5c145911c813f02244908f710dfe23640b286ab0d96027c4a188fd01b2035c0658099012e23ac16a8219059209248639373217e251433286232199086649f88fd01ae032c00e802d11d60b5411e82c9045e092483d409f927a23f406c80d70196007401686110c1a23ac49a82d5099624fc11e82c9045e12b484a409d900e140a044cf7101121c0404f809c82cb3dc4380809f8d561454366409d8112525445982191ee2243c473809d291a243ca4a88e705ca05842a1809f1ba2265204fc90f0132024c00e8097005a02549b98647131a11c432084bb0b6a185448f82410466408204ec093012a25a4050948b124a25ea044c8b305ca08647b88099012e1724487948b12f624644b4808912d62652044c2190b923dc445982e5123225a4a45897b121e226c04c80930112007404b802d012a4dcc4c6891f048208cc80f8f2f213a421c0b18165013e0274136826f084524960b08f189233261c04c80931232265432384729233522c4bd853f121e404ca3348e58c1e174246fc6a70b4e470a46ec28f1e7917262e488c2919312a4334462d8b421a648e145c991920d247b886ff01b2035435586cb0d9a522c2b486f50132024c015802d012a145c0da86e111ba138c23782f10d2a18b42e4864a9193036406a948b0ad23dc446f88c90a9e233246fc09520624c0446448dd81b2032c26548d981ae00b412a48a985e21a5244fd42f0af908667b888a9113e246446e88d9291624ac0b080990126007404b809520523c6413980a1051a24cc4928219203d2376454889f12322374a5086970a86058417286d50db21edc19748dda916237ca5b86a30d2e1b547b888e511ba150496348e58d2e1b5404c8097012a191c47282730d7640a488088730a3e1fc2a5bd48b11be026404994b50a8211cc46e54b58d4652ce34b86d5258d24be25d859c9233525448c892e92d709cc213910092331a8ca4a8349012602540da8137123251bc3d649298df64cb244fc929113e522c34b86d5012602541a481b5026e232429f86d90f4a1eb445749298d2e1b542a3896b1106522c408892b02c24b4c494496b8d2e151c36a87f110e61b643db82e529160cbc0b086bd0a1225aa7becf7d1ee6062477f54b185ee52be3d2887d0d7152b628984e4a957170ca54c8390f41529e16f82f6a94b024c04a81b4a92b0d2404980952929528e16f92aca943522c4644425a45a4af2211c423084a49fa4b9c9730db1527e3cf92bca93b21cc3ce92bc9ba309cc6e8549b8d46526634b92c6a92f026404a855d0a7152560fa81b29ee33dc41a483812911524e2d185c2a923109c292548f826e06d27b8c0d7005a0954a47889f291600ac00e8145115e22dc45288c902c2032c00e881f2922524c1c08f70a9270984426549181260254706818f0702394aa47c89f291622cc45b82e5115e232417b81610f364ac4197548d92f6522e04c8095276d522604980950365521e06a802b02b952162f48694a0271a6c48f4f71812602548098f71031e3c529aac8630e2a19a26e8c6d5012e02541998dd126a9216e42d8862a907218c41c85c0a9035044313547f8daa1fc2a33c6d528cd1c5e3518716a8df1e94a374717860a1ae438b887ca8fb132c238547b85c247e2a3cc03b00ee4b5442e547781ae032c16a54758e2a218aa39c6970d7221cca38c8350fe219f42e1546f90fa1aea794c18d1e5151b6157821b04ad51ae154945ea8d319dc3408500a8cf09cc44192b10659519611082230d29518e36e82ed28c31a541118342a8bf084c12b545d82221322a2dc09109061ccaa2cd4590ada15e48375459a2ee15c4836545783a20cfc0bd54558396039aa29c10d28a30734073544f893a0f92a26c48f098d512e0e582ab070a0db21e7c11f0382018439a92a1256a1c1c3bb83cf049d51268dd86baa88f50ac073809506855116229844f1e01510e96286bca8830b2c8e6543fa7fe189aa1ec66b28771c5443c53d3a7a60f42a1cc6430c8e110aa1bc7ef003150d618f86cca867043c0808f06a8631484215542f905e21aaa16c04b027950ae04b82b101cd50a6323863ca84f0ad412a533387f64ccaa12c117023e3bcaa11c46b129d4a4e0309292a8431be437a541f8b6e507635a8694a8370a6c103828904ed506607280d304ae00840415417839e04ac0ae4979892a25e2a0ac1d1067e0ac41b6540d867e489aa05c1030169502691687bea7eb4fd41cc53fb879a46229fad37f0b3940ae2d085c29bab1ee44194dbf906a170a4c8c6ff0dc1263e092817a8ebb1d7441449898d1e17424c0c2b3242525e61d783e092e71d940cd49679062212a4adc8630e2a19c24a7c1050169250616f87a505e9246e26c84ea91f31c042ca48e18f62226691687ac8ff3153429b47b38b5e18ea373c43b0a691b8e414857a8c5705dc29b452d85ba0bda149c7cd0ff9066614986f913020244045852d0f661fd431593fb0c560a4c37d894f0df2260429687b50ec6066447092b10dee) (ReplayFast.packedGroup 6 0x38cea8888ca9b9337240368e3329f23ea2719c06700da37247188fad1b9616147d583fb1f45372e1f494ca9b930fa406f80cd1c660fcc1fa8dc91f723ed49a78fba9b9338cc1f48dc929960fbc1f98fa49b930fa471983ef07ea0fcca888fa721763e747d986c70b123e0c0798dc91b9601ac7c78f9d00d23dbc02e88c1112623541e684f909fe0f2c35c8871041e093c15286f31f6d42ee036806b0b0a536c273868b0d1e1bcc3054e3781be03342634e3380ce38dc1f48e3311de42ec28d8e349c67019c0348e232a5a38d42c283a9a9f238ca127c1bd01921cec3b6926f037a093c17e832706de07a2107c211041e1f221d3c5e1054a4a843ec83d9002a0ea41d392b506020bfca98c6b92a5f1f24438552d89e62302a95c7db0fb21d3c950800d029d54462b59510aa531b84a8dc3490289544647795112a35549ea9086e0aa3723bc256951b07d2037c06680670996146c7724eb39d663a6aa92c7e510f5548e30f861d0b5a175a447c08d111d54860a2951f86920ca2a8dd51b07d223bc28d551d8b421702a8dd51b07ea0fbc25683e901be03342659170aa3723bca8884ad07d2037c066806d09964612304c79d05f5181630486890c0954668a1951787de44e298bc1ad016140660c793169e3b3c7480c818d1e4d3c760c781871e39545646a88c10d421afc43988710f3a201c45682f70d0a1402a89c43b0c755446286850712e9543e035806d00ce3a4415286f31db554361c081feaa170e94215550986920c8a729c8731c4b1e7417a4e0f9c1e389c70481891c49383ea848e0f031a394aa84c18f030e383298bd3170149541e8068eb6a9fb228c46794ed11a54f7e00b800727bd48663559218a9b30d1ca6c4fdd8a2e22ea477c8ef1fba145ca7e5505808201dca81c3c50f9a1c72a80c3f91ff153f6a7d88baa9f301b4a7c83f307f23e8aa7cc06d00ce38c41f58e2ea01b0fcc1fc913482d71abc18e816a91df23bc37f900d21e71aac364500da9fa22ec477923f29f2184c308912d21e123be4778959863e4aea477c95929fa53e47ee86af11de43cc06e80cd0036009c45d88b90c260b6411f90f1059a40324acd4fd29f20374066806b00ce006c0138e9725761aac37b86c912b222ec30982d91d5e08fc74294ff84be228a4acc8a3247e01ac0338e970036009c4ac823f1d0a097c1bf8eaea9fb3f74a7dc4ad119523be250806d00ce106c47754f99fba42ec250806d00ce106a9aec2df26b953de1668376a9eb13cc7e453d5873a4f52a79c06d00d6019c74894f1a0fe099486254ef80da01ac03383f107fa3a42a76c23129d12566306861312b153ae12f82611d5d53a681594e5a9520bd2a71c39d078553861ce8fe8a1e71bdc36450f1915a228c035801b004e08fc4678231210543ae308912ca177232c45d850711813f767ee90f101be036c9238568a01b098484b4fdda1e201ac00d80271182539c7ee90f3114609848cf90bb047e184ca704fdda1e2230403490eb201a538c7ee4fe98e3a1f341e14fdda9ce01a40358fdd01ba228c13193ab1fd1538e035806921d63f7487888c129ce539437f831d225a1ab4364861129c1461e496897f049223d2896c8a329c622c2875c8c129ca01b403584f321d644b437f831d1196228c4588507049222ec92888d2a25b01b446084f3230e43c4a7388a300d601b487580dd04c64eac89654e780da01a40338eeb1c9e13cc76b54e5a1e24aeaa70c06900da037c06684cb233240348c383f509e6254a759c25f1d65495600d802724a953660bb81b0a9af1e7417b50f19146535c363851729c20c74355806b0036009c45894cb29b208fca6890f129c7092446954e181be033445184cb01ba033403594e121e2098c1689132a9c3019c77454df81ba033416c54dd915a4af445a54d980d6019c77490f104c242e2a6bc6ab01ba033403580672432536420994d6a9b7234c45d83cd1181536606f80dd019a01ac03384cb29af435475d88a304c60b5488b54d584c609848474959924609244ac54d384c6228aa68c06d00d616b430354cf80da019c75b82612135533603680671d6e490e131911290131a944049242a997037c06684caa993037406682d4a98f106404354c5903e530e0108254a9831c843ed83f307a2002403b54bf853a2242382c705049952f63478693044952ee0e78156a9730e741f683d0a67b12cc99e87fea96f013c81054a1804600a40178035235e13a2a4fc7cf0fd552368ff83e0a90f12741f053118b6a190a980c5f928bd4b1e14f80ef254114c629887aaa203087c12a50cd816242fe1a386e0a13b0edc34a50958a66474283dc2a1049d40a60d1898ea04303fc041501f80b2175a809c6290d7d3cf60d2898e9bc7260434a4dd383ee12fc2cd4dd1836606dc09287aa9303126431a83b7088925ee0f6859a92d7218c4228624902f211440b496980d24c424a3c06b04ae00b4073494390e620d42e0493f8d621bd249ec051010924e635786190d9124d628b84e492671a0c17c492b8b461702492c3bf0b81248649088390b8619dc34186bb24920be2490c7a110f20be448fc67b0d75246636f81b30362015405a48fd8b5e4dcc475c9810c75239e21d847291cb16b447247f78fee20ea46dc0a110c61fd423148d98c9e169c31248b38d36527a44dce8d219e0fbc86845c98a2e)))) (q (q (ReplayFast.packedGroup 6 0x38ce71983f507e64542719d14507fa450a6e4d16907f6463a4b6c3ef07ea45e247fc37f29bd225e27d896c8717037406691d6849f53246e48e33049e0e2c47f889707ea0fbc37c80dd01b601ac0348e1f0b3241b489d8ffd21c6449407981bd10d2098c14e82fd06f20db43798337066a45ec81a910b091217840468fab841a22427aed4a90b8d38de1f48e36912f1be47d583f507de0fa406f80dd019a01ac034805d004e1b848bb8ffd21c644942c68df501ea0a7483684c722da06f4226864708d612041408f5d112e442a7d5c3f507de3b9e1f9917091ff093c1c5806d11fe3b7c770c3fb07fa458a76fc06d1dbb46141fc91649d330a8494748ff8716093c03688ff1c66372474c858d20e603cc03590e92a22009c76e92e5108e42c276ec06900da40142c69073037a03cc03590e901be037406d80cd00ba00a438d87210eda07940f4818506de4eac895829d0de615749e5919120724fac0c491811ec2119c22148ff9c66093c37c88ff1182142c8f188d491ff0e2c1fd8e331b92093c74c858d0df254441f480dd019a01b483488ff05aa4f4247fc06d00d23fe40de80f300d6437c06680df098e21a413182fd11fe0dbc1bc81e90dc21dac235871f26ce3d6247fc06d00d6437c14e80cd01be131c22680dd01b60174013836d0de645ac47f86e11bea191c235916105023d642429107112f00ec44b48ff80da0cd42c588ff220e0a2c7ac4ec78596229a758c2bb04c653ca74cc06d231a0fec8b3438b849e01b4033838b1d323b547698ea387ee3b1274cc0671d323a7e77283eb1d953a660338e7787e20fb47644e1f804a006c0d581448717093c036806900ce0e2c476ceb71c8654b475e438b87d2037c066838b098d23a676c83ed1d9d0f3e1f68ea8871738cc6e4824f079e54441c5458b819a006c98b438b9cb211342c6858b07d20374066806d00d2019c02e80271cee3b547268e711d0a3b2c0de804d07161b846fa864708d63b7c16a82811c3a12047578e1f01da252c557438b80ce3a140358e9701ba0e2c757825f1d3223b416588e89d33009400d951a9cef39642c6858b01ba01b40338e771cfe3a648e78e9f1d520e2e1c593aa9d3f01ac036806729fe3a4274cc06700da39fc0358e9101ba0334013864708d60b541408e191d52252c12f88e89cef0fa406e80cd00d601a403383ed1d1e39147358e7d1d9e08140de8e770dc237d4324846b1d8e186416a8e17012212042ed8ea701da3a2612f94be9cef019c0348e45037a39f406e80cd004e396c0c281ad06920d1c16b827f1c2e3a9c076894b008a4aca72dc0250036051272cc027108d387e0358067053a0a6c7444e1181ba019c013827f129638441448e1291ff23fc16688e89bef51bca53494b85160a3c73b492792960b2c48343cfa9ce2302127ce331b920fa4033824f079e16142c8858f1d7e39cc7778067124e5324758492780d2019c72781bd01be0334012801b01f24b3c2638ecd2a521134033806b1d320a740368ed701ba01740138df50c8e11ac77082811c3e12047518047112f0a2c55743cf849e019c44b83cf1dce0fac76643cf9b9238cc127889707d216242c3892707d6019c6fb83cf1d6937de03580671d1d0f3e1e78df700ce009400d8ecf0dc21b1ca904df7819a019c00d8ecf0d8e187c32485cf016a39f40228e16879f01a403383cf1d9e391473581bd01f61b1c49bc47b00ce01746fb8e9f011e0a843998727126e187c06f80cd00ce00a400d86490b9e02d42228e7d1c2e3b1c1468453014d37de06e8027050224de322861e879f24dc37086c7079e037403380250036009c0a2834704fe3a7a49bc0671d9d0f3e1e794c9126d0f3e23d80fd041a0a84047806900ce009400d81450dc239140d295091cb20bf41e7493780ce3a9a493ce330b0e37241278067004a006c75d8ee90d8e549c12780671d763ba436383e91f5638cc2ae824f00ce3b2445f806701be00a42218edd019a006c22b80b51c35225e127806d00ce3b4c44b8df7049e019c0368eb71db21b1c28288d50d421ae443888070a0213444634897849e019c0368eb71db21b1c4ba8df7049e019c0368eb71db21b1c7198ed700d63a440348e470a0a225c17e83010d7221cc3ce891306461eb41a98936912f019c03685891cda03ec0348e47037a019c03680691c8e036c012950f0de6225c4938edb06c611fc3d592b5023e396a6fbc24f00ce01b4719855d1dad093e719824f07de145428295149beb037c0668465098d093e71995111bee1614036824f201a44e2127cdc91c6654446fb85850b12161c7dc8505004a006c28a88c111aa1a8412786e1115a05141a388b50cdb52bc3d6424f91aa1a5c350889301e601b4035806900ba3eec8b18ffb21c237d41e683cb09f21ae443c88710e2a083c12782a5053a19b27ddc6a100da0fcc8b486b910e621c441a880728d2170446785cf01ba033400d80270c92191445f80b5114e0a042548f5b22120a348544fb980da37e683483f320d537de6fb8df907e63ede8b9859120dd37e603691669bef01b48b380f30a0a01ac034805d07e645cc28a88c1112623547ff8df71bf244f487283cd07961a8427c86b910e2083c127829d1f670e3c8934fad898e3eae324861e9f4f44e42c2913c9f4b19ec17b4f8390e61e74a534f6f80da01ac87494ef21cd) (q (ReplayFast.packedGroup 6 0xffc1ca806d00ce3adc75a8e6907d6164475d43a78e5e15ac1ff8395049e0fa40368067037e0e9c7168eb71d6a121c1f58ebb0ef2240c70a858b1b6d240e39880df019a019c02e8025011603b4023873d0542131c74e844d014a06140c494571cad1de6033806d1d6e01a472184fb090e20921d3c72f07fe0e5412783e901ba01b4033805d004e0e9c7628e311db21b1c70f8e19008e240c72c8e5b299239fc0c283472a123aa413f82fd04be1de4750490380da019c7628e1f1c32011c07681bf03b61534481858f12261b82481c06700da3864762859b1da61b6c380845d08ea537c4a48ea90596240a70fc6c703b615342c58db70b361b6c72c95229b6f163c70886e09227037c06e80cd00da019c02e8027098e1134323846505023b44750848305422abc14582d51d510e9e1f483ff049e244c2a681db0db6166c70881bf00d2019c6db8e511c4203b41d34e1181be033423584c69b6f0e5428a824f0a9a076c48983e912e936d603480671c8a0fac725491387fe0e54127891326610ea603383a892eb1b6c7d6859a874f022c1ca83ff049e13ec28a84870e5e1414033805d1b6a36dc76783eb12ea0e9c35f943b0cd137d61f4806900ce39141f58e4b1ca2163c3638f26922701a403389131c46394472d86c72a3d244e489896f80364d12489c4fb0dbe0fa46fa86df00ce3a1c2ec8907122608cc4b7478980ce38441a38e5b1c520a3c704472f87fe0e5412783e900da01ac0348067004a006c7488e8d1c7e38ac74784fb07d63a5474d858f0d8e3c9c72c81450b1653241a389071c223a2a1ffc39507d201b40358f6d07fe0fe439790d11f1a439c87686c70f12163c70f8f279f5a1b8270fc06b00da39642c594c9114e41fc79d828f21891cbe1ff80411eda0e54127806d0e5e387c7d4856b0b22163c79381bf1f2a3e6472d80f30036009c0c290690472533a7cac58f00da009400d8f951f5e1b840a285152a3d3e56079858f0ad6037403690470dc20de49d58f9504c641a40c2806d019a006c0588f0301e603749d5834b1f2a098c8348189066e3dda823c6c7004a006ca934f2781ba01b402e80250036009c7c0906320ea1b1c72c86e1208e09840a2858b299206141a395091e4e417413f82fd0ef2415a7d4cdcb1c3f1cbc1ff83f91eda0e541f4806d22863ea48c48e591be9164e70f8592a0d34db403a4df58d8e548a397c3ff07f23db41ca83e900da009c6fa906b0e5e083410290bb20d2211c85750bb81ba01b400d8027221e42cc1408645048141ae0368fa91f5e41a63638fac9beb0ffc02083f91eda0e5412783e901be0374066806d00d2017401395191fda37d47d181c5098e4504831844d0c8e11ac24180f305023d4487f82a1155e0a2c16a91128e5f3db439780dd019a01b4451826305aa44ba397c39507fe0fe47b6824f0a9a0fa406f806d00d200a436394c91f5a400c8949069038a03d4131872f112a187c2ed94bf0c921914241844523053eb606f80cd1f5941a636d854d0b36146a7fcc28f014d3e8e2c894ca8e5f037c06e80db019a01b4014801b004e18543248645098e11143328281016a45fc8c5910d0e5e3d7a1ffcf6d072a093c1f4806d00d244d47d18ff9038a0ffc8b180f708fa45a4363906b217641a4884806d00d6437ca64912104c60a74883935304994426036806b21be009c1028847214d441e036806b21be0a7402e87772542022c9328f588e5f188c39750bb8a9a076c37c859aa0d701b48b490398d8e4802800c5ad0ba10ffe7b6806d072a128489a850522d20ffc36387e38fc623547e6c8790d7d3db612783e9072a0fbc1f990391f72141406f80cd00d601a4012801b1fd63fec7b68fd720021b1c46a84cb0d7e15ac2c8858f10e63f0c3ce80f3037e051445681850f5a079445a876b068e1c7c37092e524aa3f3281cc3f307de093c1f480df019a01a446084fb098e3fea7b7c06900ce06fc0e28e3a9dbf1f141b845598fb6208c2ac439387264e7270ec2732355249e06d80250f560d1c0be4825904a156247fc8ff1d6e0fec89a48ff87ea0fb475a48f38d421ae21cac24f00ce23fc1ca88f3124e3a7c49384ef1181249e036806700d23b5481a8e4691e701b403489271ede3b7c1fe9003225213c4479492780d601a41fa83f321de402c493913091db13ec4799124872b23fc1ca806d27a2093c4768dcb0a9a3872763c6bb1c6b492417b4e1d8df216641c08ec71171252e07a8263053a1ccc949871b000a01d2476c39500da23fc127806b00d223b48a28ff121ae4464493c4fb11e7098c47948ed80da093c035806907ea3fb486894cd09e223ca1cac06d00d2019c4768dcb1c6a23fc127854d07d2037c06e80cd00da01a4033801b004e40e44a58eaf1daa393427d84c726621b6c323846b0b32249c4838281072a38724a5c24f1c6a23fc2a6903907d2037c06e80cd00da01a4033801b004e131c4a58ea91c8e13c483586e10b32191c2358907124e0a041ca8e18929703341f480df098e153481c806709de0fb4753894b20d71c04493494b80ce037400d80270dc21664323846b120e249c1408e17072b0e544a550398dba387c2cc4e3580da019c7188e3507da38ba7ddc7010dc20e342cc48ff849e01b4034806711fe23b403680691f7645147f6903589e223027ddc06907ea3fc47dcc4fb1181) (ReplayFast.packedGroup 6 0x5f2489c3352425241e0de80f92525240e2c786e086730234045808f01ba019c01389031c1a384c19c827e920702340488067003613f44a784671cb90f2e3a583cb0e6923b617e941490d31dac3b3874d0e660f2e1e5814e874f01ac03383a71d1d1d060de81170e821d343b581e503d2063c1b793ab1e8d1f8e2b581bd01e6033400d87410e9a1dac9d881e48e830ffc7d9458b837a03cc08b92ab04c60a7438d871f251a4a0443683cd07964fb21c5c7410026162c1f983f50fc604fc37c859d10d20e2c898486980d6534c87747e39182093c2c5801310d2224c1f783f500d601741e590e3299241b489280f3037a1f8a465c18f030e3c7a434c7410b1a162c00983ef07ea01ac8719177299223b23a0c3e901be033426580130b160fcc1fa824f026e037c06d88c109f6466492085688b17162ca9680128b17004c2c583cb1181162e033824f0b16224c738813f00260fa43a080671dca12b446588258df216723a0c1bd00d6019c74b811701be033402e838f1d5e0a7407c80c925261db427d94e70996037406d80cd00ce15ac0f28185030e4f2c72f458b8026019c74f801307d2037c066858b099516ae1bb8583105e1f0a2c5c0670b1a3ee477544d3826e13b209fc13f00ce004c269858a89ef0fac75a44d387d2037c06684cb00ce01a409f8e43002654b44608ebd09f6161475f413f849e04fc00983ef01ba033403590cf25560b5488843ff838a083e27d814e827f1c6c946801307e60fbc1fa824f00d244ec89c8feb022e04fc2c88fa720c213ec436413f80260fbc1f98dcb2271004e1f480df019a01b41078013027e0ffc80692ef228510a696486be87ff083c034806d027e3fb400983e91c664514a65858d206a451a1d6c28f014504fe009820f00da0fa409f8dc91f460c0209fc013041e093c1f4806d075a04fc363851b041e01b41278013075a04fc36388d50a0a04dc1ff81f5113a1a5c27584d91182231c35086d30a864ff21ffc013041e01b412783ad027e1b1c1ff88d5022e141401e813701b603340fc81850d7e21c4403813d09d61cfc26788c1251a1a8428081c5029a0bf4965440385960dda1ffc06d00d2540480143ad826e0fa47d184ec860345a41fc9188827f3b8476e401380da004c09f94c920b904fe107801300da01aca6990508027093c107803d00da01ac03484f7027e532418080c3037a3fb47ec90031fca0ff49558263200a402438d871d0d8e4a04939813d0026046c125871711a908de16582368603083c127806d00d601a41d690e7200644a418092aa875b083c12780f3007a01b40358069095a07943b5871f0e860ffc95583ad1fb10ffe03680691fca0eb608b813c8603045c3a0413f89ee093c066806d003606140c7813f01623d7a09fc24f031e061403680cd00d2006c09f80b11e2504fe0c2824f031e01b4066806b003604fc0588f3a827f06f41278117030a009410783f9104a061c0c780f3007a01b402e84031b863704a648f4912064aac434871b0e3a0c0417f928d28ae21b479f808f027e0ffc39984d3085216ac1d6490380da009414e82a128ae43e2412c18700da40ca3f1d2ab053a499a27ec0cd0036069c05844f787d2037c066806d00d213f40de81bb037e3f0480384f7124e157426544f789fa06f4034806d037e401c127813707d2372c8e784f71c2206dc44e44fd87d2037c06684fd09951e26130909089fb083c12780f3007a13f43b5871f00ea0374066806d0036009c16a82391d6253cc972909089fb15ac107824f01e6036c036802503ca06143c48f1d02f60cdc27bc06d049e083c3c4818f1ea20fa427b8f5907f63d847b285850d8e25d227bc06900da3c4c8e786e11ec6163c81a8f60841f083c46043a3831e0e8a201c0cd003602c21ffc08f041a1c1a1d1c0ed0149083e033806d08063b4c1078ea31da90e563a18758841f1414033806d08063b4c1ca80691c8e1f8c2c48ed7038a13f427b847d0a2a235444983ff00ce01b4769824f00d2391c08b806b1d2236bc6d68eb701ba017402586b923b221c4754820f053a03f495092910e120bfc1d187c88fc714141ca851500ce01b473688d50d4201b40338daf1b5a093c1ff86b90fc621cc0c887f08fc7093c025806700da100c76980fb00d2391c0de83950ad6045c40d4789819a006c9d84779831e4de2201c40300ce01b476c472f8d16139a201c24f026e100c2764631808603b480c440380ce01b42508eb70a0a1b1c3f184028b271744200c68f09d50ffe35c952508010e56033806d07d2532ca7d8ed2849f0fa406f80cd049e132c1ff806d00ce0e5475b858b9d6a0fac75d439587fe0e5403680671db20ea676783eb1dd10e561ca824f20710e9e1f58e94849f0ffc1ca824f01ba01b4034806700ba009c39783a70ef20ea47628e6d1c8e38c42c88593038a3b4c932847d1c32011c078845d23b23aa414e8aaf0cce0a2c76d8ea10c620a021d4c3e900d2019c1d48e2f1c8a39ac0e285910b263b2493285151d9e385c0788937008a39f42e7861e875315341f480670752164473a86c70b16399ca6f89750725162e03380690752164471d84fb1c4e39d4363858f07d220943708e590b161e2448348258a9a25d21d4c3eb090e15ac06e806700ba0ea46da8e6f038a13ec9328e1b23b23ab4412808b053a03bc39e4779874e))) (q (ReplayFast.packedGroup 6 0x1e9417c50c58d1614da85dc48d0b29424e08280b2a0f713840bc8536a0df08c4815506d891a1112835c69b27f941a61d784950889417616f84d12385416e36885a320b347ec2e1505785be394a4b5c6d10b4625aa828c48d09ca136c26c844aa09f142c52350478a161ae281cc8731026469a81ac6ad0c1540ce069844aa043077c539501b9b2240662848d76a013104c28d50078132400e8d784e4a003050401b4fffa4921afa7fdc44b091a11d268bcd1f234e345a7fcc6d31b3d3fb609281449fd74f242cc495f8026257a4aec01312b93f96a9185d8923b1a5c34d891c9fc705142754eb18d423ac2371c8130dc53f6609b82f69faf0b7c17c4fc3897a039a7e0c4a11bf13ece0148fb29f7f076c1b94fb9904e21527dbc6a30d753ece06f844a9f5f0edc2254fad8df224fa7d4c4a10cd13e9e37d86f49f431ac42d6860a9f3b48e49b24f958daa1a6ca3d48999132212a7c6c6b10c15384e34f8e1311b13e0e0e7812b02f93dbe08784ca9edb394c35f4f658fe22074439922d1f4a1aea7a4c60d0b5a3d227b1c5a129053d8630690009ebf1b1c7344f598b46388a7a4c6ad0c013d1e7d086671f393cfe88b90590ae2446a214c42906ed3cee3048872899b160c26686be9e530f342f14f27842a175a78fc4a108e93c4e30586030c220f7a788cf830d793bae71a86bc9dc318a435e4edda45a0bda76dc1c701cd3b5e11382fa9223004c4884ed191b21b44a08419783be065a3aec1df0b061d740cb4ecd8812182c30b4ec98daa504a75ad2c50d7d30f636a86d118793ac628493fc9d5b077c49b4eab81e641a2751c0f72679236e2a488da9d4303b495944ff81e613fa127c0f9049d21a607688689d3f03dca604e9b820e021a745c08b258d3a2607981e49d0312749dc470d81ee1c32180c4a1060137260228ff892db25b46e448fd8dbe23f2737c0f126c139b602193da9cd703c49cd488780ca221a440c03b11011fb623c87ec9cbf074c49343a380860e8a72ec2ad23b1396e09594ba90ef018443b485d81d621723d9c6450f6504ce0e98132875b17b41d649138562244a72cc6f721e539460e993769c970abc8df4e498bc21c12722c08d011e5012721ce431d02098c8494e4384be09847554e3b895615ea71cc13709d538de34d86d510c538ce2758e31826e0bea717c5130b2938ae43a86ba9c5307d42cd4e278c1a1b2c30182b5061a175410982549c4708c42e14e2183b60aec1cc4e1f8a26491a70dc22f20553866154825a9c2f084c12c4e13a7fe1ae2708c6910c0d38362d786450ba5382ea1c863c9bf319c4a1d86be9beb1a4c18d4dcba4ee01da6e1c39d07a9370608280b69b6f126415986370cc91c169ef87049b6b083483d48cba29e457c31191048ef3232c794901a86030fcc180453180761de2099c1330a6136ce0278417204136c620a94b69b5f03fc9e74dad842a08f24a1c1d3131d241e2dc80368fdb0e7c227842a8fc717c4a434789843648923bcc0eb253d1d06a7882630f11162e08394c689ff070493e928289fb4ed41b643c98c8e16ec21c863a86330c641e48a9f04622ab21e4c22d045e2b0a18cca87152e08cc5444315813201a418c8315043e1a541db8036875b1a24347821f0552095a149c3c3052612ca1d3c08d023e070493f438b8212531a19cc087010a034c108c02307bd04fe34f85a112861aea009c13f0422004c19c83f500d20fbc7fe433980d2019c72683ed1c8904fe09f82110026372c1c5424f831e0eb209fc2110026093c1f483a7027e0fbc19c803d0b0a16442b5806901be03346db8fc31ffe3c4407981bf260a1de219cc3ef0b0a16440348339079206fc7ff43c980d23f0a19cc3ef0b2201a47e183ef0b0a01ac034805d01e60ce47ff8fd71e22121ca6484fd1fc63efc14e92ab011a499a19cc0f3007a15ac3bc844d1c6d04fe1d385850b2201a40338211027e004c1278e3b1c9e3dbc1e489030b160ce427f8e0a8b17121c03480670036253c27e8e45089a119c71c839d1c9204640c3852108561fb40b444ff80d2019c10883a7002616442c28e4f1ede121c71d824f008603b40c7806700d201ac71f805d2992390414e87350e520eb44b78e3c87931b7c6fa43a78422004c1c5c0691b6a0fbc1f98ffa8423004c036838b04220fbc1f983c9074e162c6fc858909fe3eda2c5c01304220fbc1f983c900d64384127805d0b16532489143a78716004c1f483a687930e2c1f48fa300260e2c1f483a7049e0844449801307de0e2c08b813f01ba01ac02e856b0b0a0f2407984ff21ca162c3f1874089ff3ee400943c980d60174837904f038a121c27d94c91296416a1d4c1a1016508461c5801307d208441d3c9070a3508461c5813f0026019c10888d50d8e0ea4460858509f63bba108c56b11260e2c2828013049e04dc1f480df00da01ac03380291182536c1e484fb09fe13ac35c868b0d1e136443c860b0e2a193432b844b0cd219ac25083eb09520e9c76682110b1239aa4bac5370895241e7dc88ee842311ec1f98117053a241c1e684fb09fe13e4108486980861de21e5c2051d110bfe2ae859a842303ec0de847b022e019c02e873b079621a4948926f0fd207a40f282ff0cce0b340c38191297e4a3c10889751b6236cc8e14975885610b429388170c4d252638986be926f50bc2c149278a66) (q (ReplayFast.packedGroup 6 0x1a3c34985d70ba24854668922308e6068c80484ec99a31a4c1a386490d1e175c90a8095044e137426d842124163ecc1b184e90896123424c92b508ea00dc0d1821309da3e8428286bf10e621247b6868305be18943278cd0a42f12ac2a29278a2cf0bb42d98694a1e7145c30990f28dc7153c37191a6a21704dc68b50cd80c24a6a800c50509d92c6e267868516353fe6368869b28813f6634785b30b6240042754fc1845a0bd276ec5d12216176276bc4cf09c9378e27681371dad36f624e83de91cb19244724da18c9242fa58dcfd909d52c66663854119652b968fb823895a71a4c27549218c923d821bac2cb068e1e3c3df8297013606dc0ed8374852b1a6c40e8863245a1e4417c82950136523a471d0ff19951d9611690fe8dcb1a8c835452d8956028422f44e989d2136433985370eca14b4372475d814236f2372c35302be13ac09b86e50a8e4b3c0cb8a3a8dcb2ac458c8ae504660b2c1b1935d15a514b6274876506a619cc26c853702be13ac27281370a0a14b436286e51242238c6978d6f09561d72490ce2516351b9635585c5067a378a296c4d909ca1414275813706a619cc29b815f20f6026421b86490dca14b44718d2f0eba128423a80551fc5238e2a38e248a5b192409b88e315622c6c57282cb0a591d961a98da118260d4c69382cb0ce62c5426c853702be13ac09b87651ad2152405092cf03351d9626c84e50a0a13ac09b898320f6026421b86490dca369c296c52d006e01547e084748d8b151c2a28afc8a5b19242d9892089d313a4362869b08420d4c6d087650d5617141b184991dba112c369853f076a0edc40e84eb0d2a48b429647659b3e14fc3b24da198263684693823305960d8c9ae8cd28d8b108486686c5088e4b9424c85c50ec91b1686684210c921b1437287659ff21a6c3b246c58c9214fc8b386c51b3d43366d390cd088e45b624c85c58dee1712866c6490dcb3d8437b86ab0dea0d949f846c58dee42fa274c4e90d8a0d4c8b6443189d6034c218848d08ea015486680b10282068c8ff86e528c545b61b18edd0da614fc8b691d98a1229928b6c69b1d693c9e350906a9dbb347c6058d9719960b2c119935c8d8b13a43628f271db9414627586490d2216cc1db92ab08960494071848d256605f2362c4e90d8a3b7622492e5076a389627584e5026e141468bcedd0cea19fca5849219242175a362c6490d8a112c1da83b709d613942eb81370a0a248611393168d8b192424684750862034c7d980990d8a13ac272813700aa14148ec90cd016205040d19463006d1b16324848d08ea039406982d7093213a47d9920b01321084345868f0bae17441138057219a02c48d786dd242e084c1b181a10d8a182c79f916d0d7621cc3ce881305ea345c16f82cb179913a627489209aff46f443986831c4924866098da10466248409b8d7e9b4b19eca724d7f89da14146bf8f6d0d421a0c8de44e99b221b4c34d8da51e4e11246b483b50a8220741a6922d19a60b7c35182f727fa04dc28284e89e4f192437d940e9b4b36443698da5089235a41da85411f4936966098d270596369425090510a0a37e26d2c6491b2211d46d2844b076e4d142eb4da58c921b4c0728f27268a175c34785ad1f4a36942a1869f244a2c529a2c09b1826349c1658227052e1e3c916836321fe334a99ec1370a0a4c5e79d86bea5cb151429f8d60a2cf151c29f8b0c8ecb220c40891668ebf1d7c3b2922d0db219fc17c52cf8d361d7c3b2922d0db219fc17b4dab9b5230746d58cdb046643fca54902a832f151c0cb475d8a8e1d72965c4d10a4947ee11991fa9ad708cc1188b2a9ac7358c2a0853f1ad5358e6c985451ac54b269168932928308cc4a052c78b721a526d1cd990a7e368a638cc5f0a8231c292ac68f0d1649528a7d2ab0d1a182c15a914ea56b02bc23a52b388ea068c27552ab86860ac4140529f98e614fc63d528fa51e2b042a18c70a51f14fc2a38abe9dbb1a5c76e4ccf999e14fc6645283a1aa098c75d4d09a4fa34242a08d18a4fb14fc2a28d06a4ef08cc594525584a6182a91cc13729ad48961a384e509d6141409b81a30d720d0c43982dd29ad480634b93fc9f4b1a5c40e922d09ca13ac28281371f4a41aa8fdc81d23c748b471c82f8974730441168ba2962715145894edda0d6207433d8edca3b31a2434e85d70d72089c79d51d78b4e44825d0c22d1741470ea5582fa9acb35942a2854715f114b609b852ca37f04dc9204ae1a37e34242a48ae0a37f15142a38adca333152454a4d659aca15245885191a322317c2a48ac0a32315142a38abaa31b31842a48ac2a31713648c1c05909d5250634d8940a3030b1c8e6517fa45a43fa793cf270501417629f905ca2f71c4c35d5173a89224aa8b6c69f0d42361a8b5c2331799459e6d38d8b234e367a8b0c23304622c8a81cd0390d71453e12a860a9e4f16cc79351298f4a44a289ac26b068544c616f9530a25319ec17a51278466416a892c3cb1df144861e6850b22421ae2891c7b910e1448643c883f0bc5446e2d0869f2379443e16f86a70f914436a5482faa2171a4490a510599aa441460a51098466415e82b86bc9ca708cc16f8e530d711fde0ef89f88b8b1aac37a446188c21fdc2e251078d3e1aea882c23321ff0b7c17a509d876a427287cc345132125064a086d8a1cb) (ReplayFast.packedGroup 6 0x32746328363033210c464e8c772401334663b8cd098df34bc5004c65991231e46328edd18dd3c7e2d3864f0c4d33466388c81197a480263bc6d30da231da218c6a30d4230921bacf1f086233448008da10df60d8c78f864903321a3c66885d70ba213b4113841308da10841ba8a0113ea1a8435c88731026469c4fb437583322edc6408cbd188a1ae443a83749e3f3c7c7d9c51b09c93c7e6688ee18a3613b271ac9f11ab3141c4fa4d2f93f234b628489f49a1f1a5c75a4cd18c920d1c347869309b6175c90a81a316b132762a2853f18b92466284850d14811e8e06580d503fe52223b8ca450a16297a295c2cb248908de17682ef006d06661a38199046e136433981770aca1394275854d0a76141409b8421244a1114834803525560b741a986f30a563d243b882f70f421e8c422882f123228c62a28e3a9233342c46c8d0c8ee30bdc3d0879d0fea21143de837303b606cc04d87710a8a4fe23b8ca5911b2295a295c50506c614ac71a87711a5e343c36888df8a8a3e923b8c6b90d461a8464e468583fe06ca295c2f70f4a1e7443e87bd06e21afc16689ce846f08dc2a686850d5623bc2959167269613ac0a1814101b2125c24d91ff1fb20ee2295c771068e1a1411b86ab06c6066426781d906a614aa342c8df0ee21a1246fc771046e15341b18199068e133c0ec86eb06a615a437080d311be28c434d8d2f1a42472468748df8d36334409b8f1f03fe0b7c48c815f11bd334634d83471dc2057c6964771a44a08de0cc823709d604dc0a081431ab21dc435585c522ce0d94668869505ba3c7a7d2c69b23f13c7e34d82f70f4a326c36c8d638da61b4453747719ab208dc342c363033213ac09b84e50a0a1a1434d82f71e3e1e94916867510fa20746b186bd19491a1634d867f0d0a0b7c6528fa50ee13c7e34d82f7296248b46b18cb91039356611b84e51b421bdc218851a89d312b48d644318c9213ac0a184e5068e10c211bc36303320d1c267868b06a613a41b382370a574a6c2718ee102be1a6c6ac927d0a5628ca6acc69b1a5b326c2958a6f13be1b44a20452b8da6220c40892d30a5629942138a4e9937151429f8a5091bf329469488831022282c9698a0c846f0d1c1b3836509d21a2c1a9868f099e0d8c0cc869b046e1dc46b1869b1972220c408881d245a1fc43de82df05ee0bd409b822709da175c2ea851b0db6183c37a866501a607fc0d8815f1ab234bc46f8d2c846f0d8c1a984e9033208dc518cc9b0a1228c211bc185046e142453289dd149e15147fc4ee1836206d408081fe99371a6c93e8c9b0d461d1c9fe4c9ba4fa327c64d8c9d19463b762558ee0846f08dc6528d291db935661b88f1f1ab23cfe1658c0c9ab346d49698d589e3f0b2c60e4cb98da61b446cf4771999a331465c8cdb0a9e47223a3c6d30da2347a11bc6a30d7221c43d388730f3a0b7c2df94b121fe012438b917b0606045c12f8205027a1d1c3b882369dc3109c3714edd8d3641ac8e686a105962f0a694c6d30da2332a693c87d27ed349635f88751eda19fc40e4ca58a8a14fc65844e986a6136c349868f06c606641a386491b42175c2e886f7242a2d640d184e909d92d667fd847289d30c8c1a3921502de057c11386490d36141428d88e50826493423682d303fe10842748f3f0da234945ac82df05ea1e843d288450db214fc46c8d9c96b32d641668ca49a4b1afc439879d102643fc6928c9f25a63272692c2cd1371261e08284ca83330d1c0cc898709b219cc0bb856509d614ec09b8421244a111401a83b725560b74346835305ee1e843ce88450f7a29e437b86f31c4e349c46c8d251a123042693cc131a4e3426165837097470a9c1404987974613ac1b181370286261c275813706c61a6c1a98ee10da23ecc16f82f70f4a1e7436c87bd1a120dc41658c050a822fda668c5b10b5a47fc3324987833219246d086fb0dee30544c3898519aa34a41658fd905be175c17b82270f421e4438a8297235a026c78f4ba399a20d4c1b1868f099e066476e869b1dc21b447d9900917454a6e37b943497470b7c368869b0db2237c3d282f5044e17543068ba2a01329a42a08a529f672c645e3944119413b866b48c131b22349c16586d326d13b7634d8d93182a34a46b18e258da65102668c1991b421bdc53c4199868e066426c867302ee139427585650a760d8c2828137244a111401a92ab05ba52c465ec6a10d4632f21e5c3b9006d06660cc84e50a0a0d8c712922519a1066666884cf06c648941a981990a0a4a6a0ccd0090da21a6c0ec86f306a615a47d9847709363b7438b86a31dc206f49fe86b91a1221cc438887d0f3a21943d387c505ea169c1818371048a03e47d08199079548963758da09dd703942b44cd199a24894272850506c6389680486d109d604dc27285051c4a3b747758b18a44b33441a98363244a4a6e276813714ee3ecc92dc2df0d463b1a912c35306c61a3c2678cd10d6e1a6c28290090da23ecc76e86a30d724ff4439851b0f3a219417a85a7044e17543078d8f0a82359a828c883102246d2804c69b1ad2364466986d30a82510a770c6a31dc234249fe4fb396322f1c7fc8ca09dbb1a6c33d82df16324ff2668c6b7068e192466884e509d624c428d84318862488c239841303463b72218c64920a210c42eb925b0895334632486b7068e))))) (q (q (q (ReplayFast.packedGroup 6 0x3696a968bfb852a0b74a6f4295852a2fec53b4d818da215048284cd59b4a170a5fdccd517f60a542d18d8117fa1a8498f8b2a9b032fec1198cd50b460a541b18cbd2379241e2db890699ab0a543a395271b262fec2d186d11b0213441b18cd497f73f346978bfa9f9b0a5463f8bfb052a2edc63486a126752fee14a874719010a5614a917f0a123f345fd853f0da6277428291c58d3208cc40e922d09a60bea8bfcfcd17f60a5429f917f06c63c9e3698f270dca2f0a8bfc6992a41406e41d92d29f9b0a54696836317f60a54729c4310a7e1b4c9fe4ccb9f9a170a5fdc35306c62fea04ec09d10e132ee1ba951e97f745fc14a95271283250436b94430d3232ec6058bc517f6168c16f8509226252c42678e389977510c1198cbb0b4646f265dd4431996406c7294941a8862504a778bfb0a1241aa4a0d51f0a12406c65d86d1128145fe14a87472a4e2ed41ba8c43184e547c882c6bd10f221f438a87c51c670b2c8d6857706ed336e34c823319b620726c5c54d26a5336e9168e32852b0d8ca9487472a5a336c0af829499b714fc369851d0d32362c66d8233180613448824d8b8d02168c8e28d8a99b714fc369851d0d3220748bf947a852b1d1ca94952d0a7e1b4c34c8347068609ac14a85a32a5e08cc5e792f918050a5660e829519b554be29f9412aa5b1d1c500552782ee549aa94c7472a5205dc53855298e8e29c4a93c34709b219cc3789438a8871a843518cbaa39b142452e4d2b8d2e1b44a218c2b1e4e32fa5d3cd2b0da247341638ba6aa4b4b34259551f8d32547ca90c2331a49547e63b9443184d546e34c886aaa2b1f1c3934fcd90723f3282dc6990fe2220c82d8857104e19ac144943ea8fb51f435f533b9a225452898c6a32261471665c8699220a168c8e28d9ea20b2074435884310324b4c6664cd58d32335499d9104aa3314243724eb58d323ad2a8ac6b928fb46eca4953fd8d324ff2a3dccdb198a51f466651a388424fca3c0c83d0f02468a6dfc4910ad132860bb84d928f614ec4988dbe8e8f32843a39511833229ca650c747194229daa57cedf107932861a994af06c61d1c4f08ca105960dc43de88352926344611989f89943168c3688699194234646888c4509a21aa4a87c23305be1f244199492aa132e142a08b96a6771aa416f933aaa0302bc0db54ff8466524aa7dc6610c314bc604c92f0a9f30c7c90c54f3906240aa93bc23124ed0a5611982df0529210e16f86a9108520ee0af81b08fcb1f9441d54f1a82e056401882ef2555539e2d08864a99f12ac49b54ab8fe21ef4201546185964d72a1fc5a30c4d4d861189360a87351849554e258f2620f26dfc437046d1d1e1a9874691c708bc4db4747a87e50e41b18199299e1d1ca55869b11c6278c6df853f14d536fe7128a6a91c736fc29f88e313bd53263ce8b1b10c94d8687f94a92925238e1198a43095a46b442b88350f3a524c4714dbf8d3636fca7394ef095a1fc441488570cd219342e294c926c1539e4ec8dbf8d3608cca7384ad235a510442b867d1b7d53be36986d11815539ea7386d30da23512a73c69b103a48b487f8a06a9571bdc85f86ab068e05dca3d869305ba14ec23481b3036a076c09b94ab06e51d1ea678363033252bc51b87470a7e347c64f8be529cb0b7ca6fc23329b75394a4947478e8e275c34d823329af2074916883129a70bd434185c2a99f0664a5789fb13de533c29f89f6a6134c2433854cf8d3231dca66d44113a14fe69fc8370a993141c4ee54c18da61b446cb54bf820e06daa57d4390d5605dc26c8673291614ec498854d086e23bc11b947aa957502417b51c5a38a4b4aa47c5a70d4e193ca43c2490bc951f69698819280951ee1a392ab06861364a32546f8aca10cc29c543f86c650faa34c4970ad1518e24c909d08953f0e25a8fc2902f205c3125449a9560bd29dbc177276d50fe28b8958a87306641a39438a5f30b7c26892f8a8731bdc32586e0a24f1a64893542f97ca08bc5b5541d87660f9aa09c69920b53fe63508ff8a823184c72c54058da221aa9ffc4ad1bf14fe638a87c09c4f16b471353f78c9a4fc62a685c4a7db1a5ca2053df893e15a29edc12f02b1494e2109252a79f50ec33853cb85960b245b553b9859219aa9dac4ab27630b246fc5273a4e61f5a42dc2cb10b54e764088526a7371b4c3688d60a6f30b345945377859619aa42ac7b910a94db616582c916d94da624b8444a6c315342bd53538c9a1bd29a7c22d173d4d1615b82548f0f081c384878704e94b962d685d4a56706c40da810101694a6e36986d11b2149f62d6941ca48b19fc17a5225859645ea90ad43f0d7547e634b869f0b4e54bc92551b58c924ad28b6c649004602bc5ac51678592256a890c2c9052143ce16f86a30605402616383709ff7024c04c80cb01b251f27fcc5a70c9e44827ecc01311753d268cd90790ae2467a76ec095005a4aaa71dc4ab095a313a668c50918a10dd663c850918cd06661ba86f71b42066466884d90ce605dc272854d0a76141421090690de63d244fc89f30a8a12ac2bd8829109227fc46c89fc99a30dd437b90f31b4206644fc8e35193a27cc25589f513ee1b8c21389fe98df05042754c65892e45b21bac19906ea19cc2a6836318de48944fc8a01086227cc2a286b910f620bc71d437586ea0d8c0cc8c6f19a2) (ReplayFast.packedGroup 6 0x95a4a5c0631295312e132825f1d193076760911d1807098c86d4bf98d363b225f4d0c329aa3a925dec12702521a52569c60d0d5a181a4afc2e105be324a4a9c6c72271248e16684a912b50d3e1a793809223137c222490188ca1b823a3d2470e8d0d9614a850512a50a561a982950d261394014829505ba257c1a386f90dc2192c1b28ad3247221cc35f43658052144c4888bf8852b0d8c491829512be00a41a386f92a4e1b8432583650e8e2402491c029068e248c14a802919421d1c4888365868e3b74014836706ca31fa3a3c4bb09ca13b426d86f90b3a16540d4852ba3e611ba14ac029068e248c1b1852b052a257c3a380290a2624041a38edd0d7e2fa443e87c51f7e300a3a3c52b0b461b444af82950d32332c119823109d6133c8988b1e8a570d8c4af84310d7221d43a38c4b0a562ef23a3c2950052257c28984310d7221cc41a84eb09b61a2ca4989110d6e0c8c1a38edd06ce0d946018747033207cc169861f04b60f8c043915521b63b041808b3904be44723a3c36706ca300c0cc85890e8d0a560148347052a248e3259330852b0d8c09b895f052a27fc7ff82f705f60b7c8b54295868e00a4a78895f0d6e0c8c27181430a263b742b58185183a240414a869d23a644fc7fa86b910e620d4a49804d0462248c0cf9067037a3aac0428ec092470d9c1a3922b06ca1bbc16b819922be447433391549203004c491910912013076014851309c6257c488829523a610c435b832302860d1c76e86b910e620d4a4982271946067c3788c1c99470d1c0148513068648ac1b2878901060b5c4db90db29aa3b0214ac36505293286014834702ee19cc9558343245607642ad80272855322688c91510cce456a642c4db09c9320e538854114b5320630f860092bf00a41a386f90dc2192c4af895392a6257634984e492a70d9c1b2836300520d1c76e8c7f004e4aac4a9819f09d9254e37c859d09761394267891100262574491895312021b444c64c7f8df206645fdc5950b3a15840f6495f80521454289895f068e1be4370864b17f22fea626c5a30c492fe65698693174e1a3437c834706ca0d9c19e922b189a52240d980e70ac22fe2626c6f9255e16246268c1b0de931360d4846e983712649784c158d1613aa5fdc0290a2a306c1a38edd0df21b84325851312be2fec601c36506ce0d1c0db8c1d015a1584a234bfb80520d1c289851506c61be4370864b06ca306c30f823b0646076c2c490a5180631342758029068e3b74289851506c6257c1b381992a4e1be434587470dea2fec60a4c4da5ea214260ec3670df20d940cc859a983700a428984e30a2a187c11d8367068e3b7437c86e10c960d8c191895f06ca066414a86b10de2166c0ed819f03520d0c237826b084230549f988510f8a0dcc60190a4982b36ac6444c03a2c2313214ac029068e3b741b381992a4e1be4a1c8695033e0a542cd84971f5d2fa66258be92212328a5fdc64d28c650fc14a913497f31b84235859a974f157431549958c9e3ca24c6c6a91319264e9ce888292831ab44a0498d8b461a64a8749418dfa1464927492f8dfa1464497490da4e240aa3a3c6f90dea166c33081ec8e27193c82d42958df2066423781a1015a166c2b080e6833312fc25b80e6805300a4a8880290e8e066414a8da91282243429f87131b2d25062848d84921b066401482951b0a06643a38029052a36a43508c830e265304835471383321d1c01482951b52320c4869526852b0d4c14a46858a12298214ac363033200a44a08685052a1b443898c0717922ffc29f95188e270a540cc80290d0a2634667853f1a3635cc28482cb0d7b1c4c35e498d852a066401486d114c2262e34b8eb092831a1414a86d1005206645dc8c47253e4fb2342c6d10052066426c952729160b7434684eb026e1a147d28545119e328452a468586c6549c14a8029033234b46018d2b0a8a318214ac35300521d1c0cc86d118360a546d18c850d362e9a14ac19900521d1c642898b131a1364a9382dd0d1a13ac650813711be35b2014c747052a0b7417380290d0a31fc6d38c1319a608cc17a87a510fa3eda342c2950d260dd43428029052a0b9c16e8693197a13ac09b94b1005227e2342c747005232045fd8c1480530a54349802906eb14142724029852a00a41ba8685121b0b9c16e869309d604dca5886a10d46330a342c37500521d1c60e82950d261a1465c8d9f0a7e336a342c0290e8e30741198993132a0a5417382ed0d1a1a4c0cc8ca106a613ac6b781430a8a0c8c1208ddb19b50dd64ff802986a600a448686d1052a0b9c16e869306ea250429f86851e4e1bae28489dc8d0b1a648fd43758052243414a82e70e8e2744342853f06ea310c8828c268d0b00a4486829505ce1d1c65d8d2d1ca500a648685a3052a0b9c176869105ba1a4c1a381770c5614ec2b2842109d604dc0a18bf91b4a151417b87a10f4a211443e8625220e193437586e10d0a11148348029229e401c65b85050d791a161a3869302ee18ac29d856729161a346508469019a1a126d2c2950d2613ac5fc81370da20b747d24bf9852a0b9c48684311a5e2fe42a289f31807522c34688ad19412fe6486890f8da24802486c7472a5a168c368829505ce1a646d28bcf18061aa4486905d181924363a3890f121a1a3416e8693194213ac5fc813711bd)) (q (ReplayFast.packedGroup 6 0x1d5e0b4875700ed224e24394b88e2f11ec27994b88bbb041c2ce4581812e0abc073457d89020e941e84503823206ec0b444f587f6115c9cc4223850609fc111863a871315bc0df8e88860b04ac72f420b807a4cca0f0c38906fa1b820a9c1c502a5037e2d7863c80bb017446040db8d4619b202ec23f00da01a428181e1115a1a6c16f805d11de396495d80db1306036c47782fd002608fc036806b1ce615c406f84fb117643ac87440df91de1aa4036806b00d2019c8028e4d1fb6373c182900b09ea1ea4a65838f10ca18447f385dd04c623da06dc0db019a543202ec23f04161c5c02e823f0a06235410588ad05be078435482fd01be036c066806d03fe0c8c45c90650b0225fc0ef85692962227472783ab826e536202ec23f04161c5c46a88ad0d36078402e83531c9d082e28488d483c3332c28285030d520bf448e88ad11aa0b7c1058323117208fca58813711e621c4403887310261e7406f80db00d6019c58d84eb09b215a446386d30a9e469c43281e1227a140475f90d9090217749ea420b8a0a235448e85030d523adc4c2805d8a0605240a5823f11e621ec4178871100e1e9c43988130f5e1e7445682df11261aa402e893b118e0d4c369853f09a2469c45a94dd0af615f4432850109020eac879936515a6082c07d82a1009249fa4c2c8ad130a0d4c45a4eb78a0a1c5e46a8503115a0b7c38b45038a06153406d80df0ad23adc45888ef047e0d8c727c8ad11aa393c45a4eb78a06153447780db01be15a445688b111aa0d8c3508985116939ce03680691f8e13ec8394ad38d4219b2281c23f0a06153c00988ad116222ec4638363116a0b845698e4f11aa3964a08861129f9393e28486a1237e19b2569c23f11620d8c45a85030a9e231c4568ad31997004c7ee4ad391aa1a844c2c50510ef19b43a2c1371235140e009823f01b60334034806711de235445688b10a121a84479835906c621cc438887b03fe22e445a879d100e20bc0f0866d257a3f342818049027a1cfc3a2928d0e4201dc73988771c9d260e27884ef0ade3f124bfd15709e6451a315c68b0de218aa2c0c06d00d2451427d8ff083c321f43e2887b105e07842c080fd06ed140e08b84d50a0525f6210863a92ab18dc222493b8a9e231a496c2e1065d027604e88f2922f03cc0f192b700ed2426250841a91eb0fbc8ba48978f3a1b541708b1b0f91181e74685e11d6d08fe11f88f486eb0b94181423f9212245c0098955047e261430383750c1e25f411888971306168ca49931f107a1a8c3d2892d257a0d8c49d48979212195c8f946078d6224221bac23f130a245c484806d00d6181ca68859f12fa08c41ba8cca847f004c4aa8917121201b4034801b004e23bc4bf861112fa08fc1188fd1112e42ca4bfc5ad00da01ac5694909921226144bf801312aa245c4a6897d0b4208c4711883d0f4a4af449d836321fe24b24a6c517282124264bf91f30c9a1a7c35d88790e2a24244a682cd0cd524268f980df01ba19944bf869f0d7621e441f864d10e61e748fd91870bca16844be86450df6245c484940f127547ee1b1893b122e242665c8908a3e748e48f991fb12fe1a7c35d88710f4e0d64496918706060b941a9893aa3ff10042eb51fb80262554035806d0c0a183c4be91f31f1a0d642cf892d0d4647ea8f9c06b00da48ac7d08f8d12fa181400989550c2226141ba91ff23e624b21bac68f06e948ae4a682cd12fe48ac4c292718d3e45ea91cc98524574fc447751ff929a0b3406680dd05b216fc35b806b05fa47fc4c1922b230e185c865522b80da01ac2da8f8ca3ff1a8c2d191fba63e245a8f9c6bf10fa0d643e292bf1299093e021824e9c531c0471451b58c92175a6e4c0ef1b91239e32388e69cdb03b4736517f8a8a5002882c6f72209108e0488422a2d7018494842db820a0b6a8b0c2a12685456e030952a9c4f1ab47135151837a361274fc3f9008201da436ce9f07e61d3c4368015000a4f4a8a7c6990fe144d634c9470a263150440e42ff8df20bfa2dbc5b707bd44163559338a207014404150fb8a261662845d3cf0d75421e37c8598a0bb15842cc505b821e4ae2828c1f71ffd18a631486baa00f0ab4a294fff86ba0d6c0734fcd83be151c2be4fbf8c7a392c3054fa5812602642394f4b92da3bb24bcc979070e11b264ec0ff016931c664e8c708eaf1d5c38e4f41869207d40db4f358a8a262a794c4d909ba1eaa793c1c70f553b7617587aa9d93151459d4eb184e60a4222cc4590c49336e1168cda9cf70a241b846e38a7e1b8a737c4db09d533ae7378cf50a8233aa737c53f0a8a33a2729c095012e0d0a6edc6dd036d237687b88dd210d36ae6d590fb1e960a3484b4dab9b560a241478f409b573cd4145908a8a63099429842a7854e0ab431e4da9a36a4b62196c2730659369e0238e6e9b4b07443d54da380624f926c2c117029d35be1da84429adb4ef418d4d398d1e175a696cebd2232098c86b4d2b856a095a0b6c16d0362072409a4cdba012502495e4cd389c205d466993690a75334e29a8537088a05d48ff4cc382e214da65ec4fb1a7132ee35a8c4b0d292fa601e807692332fa473d94d520f91dc648c877084cf08b41334cb9845a4af265bc31b025e1a52651d11921420a248814c4b85d2328a5f4cc4b17d1328e1758036994312442624c7f856e) (q (ReplayFast.packedGroup 6 0x151c3f85503886a11b2a7eca790956296a8ddd1bb2055528e29991e89ad71a8ca514c0f968231ec1178bb6974335ac5d08c0ea9e31a0c17a54dd8faa202a922c5c7107a1e9492291fc81b7036c53a54d9a61615f2962d2c5220d53560fa8598a93f06fc43454918faa1f2aa43c0f71d3d18a63518628a8f728041198a7e84bb0574018825ca8c30b849b1c27306654d6e2da863ca4ab1a9ca4352158b4e193c90a50cb8efe099a2f2c2df0d4e09247e085e5215f1ee43cd4cb78b6a0bae32b863c81b7036c32b8a77215e283c1758a73138e4d844fc40dba4aa1bdc85782eb14e6271c65b80db0d621bd44f082c921960d4c18f50cb938e27841178a23219629dc712ceb11c4a524a865c5b527b2432c7df863d075e0abc7895255a15e0c9465b50af85d629cc4e3949f13f2271c1ac8a35059a4d6c8574cb785d629cc4e389f9046232dc53b9493107a1e949b08a0f14e6271c4fc8231257a288c1a689e104760b4c51a82cb211d42be1b1947a996f32dc53c86f701b61b841758a73138e27e411885b50cae18f4135833514460b849b150a9855e182a7adc22f292534461da852f089532de4fc82eb14e635ac6bf49538636075465b8156928714ec4a1853481b70bac53980db13c2191c53b89f929be0b8416f8a23119b0d8c5074815846635fa312c21f1a21036e52986db05d629cc35880db099e1a3ca4884d913f2189440a8a770cae1bd44f081d9046615a424b8643244e0d4c1b18a3528c2283a40aca690da6297c1758a730d32168c21388150c9a313442588451086283c1b18e37144520561758a730b4629a452f86b10dea15347c38953102918964fc80db09b229a43698a5f14a6524434784cf0db60bac53986990d62233453b85a3084e3d6c312864d0dea07642a685691f0e126c40a92551086283a7adc2eb14e6168c42589539062388c4e348cd8d62195c37a81d90ad2126c24b860b0436190a120c6570c0108fe74183f5215d036e1758a730d62233411f84e509d6141409b8241004200d42dc869505d208dc4fc8a0f1446036c4a98a7884830bac358824092a7294c28b8a4509860efc254895322e9344615a831104a90906275813709ca141436d8a7313c2192c2da869505ba34440a189f9048208cc17c87a510fa3d6c9288a7911e6297a7adca53148a130c1df84a9215134464f0850514a626ac2a480a11a2229e428b8a4509860efc2548f5b1c9b015405c4d119a223932a68c055006e050405c549f846227e2a39c2b5061a44026f1c2311afd0bae1758de3288f16b49fec6490ba10bae9fe8a79138e27e41758a0f28e60b7c439879d288d0bae9fe8a79047e23345298de30b5a1ac4a68949f29221a5427582eb05d2175402c925d006d53466f994cb86b20ca2a4fd4990d42297aa48c54109b229a29fed3fd28e31bdc92853fd94a6291425493fd28e229e43b88df8a8e34ff45298a450952130c6f191331c4e193433788570f3a51c4169547ba57a288a9fed3fd138d51ce7db8a0ea8e305ac4fc89c7141e0b7ca23cfc113c150e608381fa9c4f1bdc7134de3938e4ff43068a790c1e1dc435f88790e2a29146f18a53280312a43384de38c1a29e42d6860f0ee21afc439879d13f246d428d8de2a7fb0b244f05007893e401a9f8c6570b89432e24f849727b1421635886570c053ace12483749c8f391c7598e869c8f391c13182612131391e84282652195321e02f8e4698772eec61d8273190d391e03080651c8d079e2b881e6a7db017c07a829b01914f9636f81b2a6ff4dfc2e2521b8d42153c90d481b822e06f440d53bf873e10b4a4f83c4993b013c64e4f8789a2524278cd3bf1f0e3c629e9c6490bb14f3e09281290a6d416e04b82b320b54efe0c78f189e2b063c0c38f149c931224724501780820e7c22b9503202b03ac03c4f85891e0f9238cc71923553e06852911d04be436a792c595021e166278dcf1b031a061c7924f1b9e36063c80b4f239e463c0a7bfd35f1ef3008c0414f779e123de40c48f849eeb3dd40c48f7e9e473e040c48f769e333c8c0c38f189f0f063480a4f7b9f0e3c340c48f7aa03b063c0c6901ca77b4ef4615822d17914ef6118822f17514a4601f9290a73b00fc03b53999eba0be29c0c03b01454df608f814ea6d32ef40a25235a3ee48d29a9c11f02d14d0e1a481b2a677519413f533983a20cfc9e253338a3a155a98fc21b0be6095a97cc5210aad4bd628e817ca5e30a2c14d82cea55f519491352958d6e187a2f6c5ed0d294a461328074a47313cc2885233874a12041e9522b807601da8fdc6a30d4232a28f9c0cf01c6131a8dfc4210a69461e05089e8a2af0b9419750eb83a605ea85dc1d702b53c5e047808d1e2d1e56047829b05121e52805c7d30e61401608593be9fcf1bf42ce42af84360abc12a4fdd820e07fa448c495075e0f9a00bc011002e22427edc3f126f93f46245847f0af5037e32280de860f018403183069f8f10ec29d4fc58aba14da75bc2b704b53a262ad90bb0a6935fe6bf8cd58cee33526bfcd7f0d7539ce36d8f609c9f151c44f4e4d8d3251cc33b867520b10ede34785370a760edc9b44dcf892e110a4c2c6471321149e919852693071484811497f8bc2452249dc27b005124760e38095021e4a5247bc1c702f523be1cf804d0e151cde02f8736917700f408c818701e6) (ReplayFast.packedGroup 6 0x553c12d41519e1a38242ed85f30bf23c3c781848902a23bc40e48ef501e61c320a8cf0d0be63c3c2fc8f030912382416c815107af076478542d99c12033c070825504263bdc1328efd05b2382477f826506fe3bf20a8cf0309f63c3c2ed81b905fa05443a987df07ae0f640398011002a45ac1518e5ca6030384abc82569b87370c780455989de15644494785876213aa187c30f0f094bce20391f487af13ec1eb52c788264bba445c2fd055e3bec151808f01c209541098ef70042096c067881f1c12222c78684890bf23c0a948cf0d1c1203cc070930128be3c0c2ed85f31e1e1224386d3d51e0117fe9488ef6843b03dc39b414784363bec04782131dee3bc42ff82b509f63c2c0ec82030bb647a478784890e1a087478281471e0e50cc0888ef51dfa0994445421d81a6086c10e85b9006a4b1c688c52f1c163442386cef71de213ec7858203005a009c01080e70922125c7838f05028e207c7044147874a019401f92f30e1a1f5c0a38706a3d355e401a953d2afe3c0a2ffc21b1df6084c77b8035005a009c1518f0f23b647b478584fb1e0617fca9e51db85463c3c14d8efd2af23b9a72ed5511df51f761578efa8f0b09540188158846b11e41cf842c840b3c34ac08f0323b63c3c72e858b1e120814243847b1e163c1c20b91e0840b3c04ab28ef923b63c3c98f91e9297208d43ee8ef124de1e1417e9319040a3bdaac0c4111d350816102824b04be397677f8e5d1df955fe27d955b8de63c2a773c1111e0e55fc0848e0902223c1c0868ef51dce3be4068955b1e06560412b555b821a3bd40848e09037a023c02f81111e0e03a41f9886d09f64e74785871b0e660a8caad5581806a034c1f3557f88f211ec78288911e053b9e04782a104c23b9c445557daab63c2aabdc4fb0edd46a6aa791a92af317cc786541988123c321f0c4110bf250641f0557780ce0424073557587e60fd478385851e1155cea198ee788f611e423f8f031e0a3c3c7738890aae30104780556f9dfe0c3c77852f98042207a18bd55501f6019423c809125f23bf498f8317254206fcab6cf0b2ad3199caadc6f31e1d4be697c8f0b288a3c0408480fb08f20e2c40f8f09003e3f6c3ff87d90e2e4b7c77852f9a88a03ec23c857109661ffc3ec857d09de0e2c784431788f21f642be80fb00ca024498f83171e1606fc2b884fb01923bc44118e5b25f23bca18bc317037a06ec892cef11cb63bca18bd31f00ca024423c80fb0e6a1fa439987fb062e03ec23c8f09288a3f6a18bc479012210649068ef7224a3c0c18b856b010e3c0406780d323261fb2892d3750bb617e4892531f85320a6c14e829f1df63be498f8f0e82ab097c102829d08f6019407e849f09323c2c782809102aa3bd40df85710e660c5e3fd955508f651142594155812211ec0329555062e1f743ec926f2542092c0e281c305fa3bc40aa8ef2862f556c786425daaaa019477e80fd04ca00fc03c871b2502097477c829d040a52141258f0f05fa127c24c8f0b1e0a516c13ac1c5038609d4778425daaaa3bf407e8265007e01e438d87d52ad2176cab58f0f093e12647858f050afa13ec778831704b955ae3338efcaad34bcc78284992abd559e1bf8efe8edf057477843a7874e00843b78082874f034c1d3876f88223c321d3c03507bd08d6ab28ef9053a041c032858b1e123c041ce8eff2632479c0438ef70072105c102825f1e0e11ec07e8717074e1f5c3ee8ef3254a1dbc937824b05fa08d41c094151df555968ed8f0f056e17cc12b802123cd476e8ed95651df9476e77f839123b555960838087082e5572ab1cf072ac3105c043555f8cce3c3aaaec6671e0d556e2be858b1e1213ccaae51e9aab647a4aaed3b31de147a627984fb1e123c2c2c4891b23d1556e071849f1e1613bc27d8f091de210640ab9559803e0202aabc0f700f155561f58f00aaa7125c6885551855e553e1868efe9f57023c7d5554d85fa552e77d94151de5552604780911df63c14246942aaa8f4794786554584be098c7868ef71c12199c8f28f06a90b03f4152826307e63922429c25f0512214a137c5332415003e001800f04dd3b9e2f88f0c91c30d1c0db4275a82e3bca11ac207051208d413a88e112593b962f794849d973b947738eca9dcb0fac1f78ee499f71b4467d4f7d9e323df2aa1c0f303c533ee36986d519f53ec6aa18fb108ae3c1aaa1c45d089e3c12aa0c1bd09e60542a3cc0eb28f154fe3fe87e9085954f624e83e68b57151c2d5553ba526456ca9cc01507a154de85290db04c23b02a9ad0051c8d54ce4e389bd03be265aa98c13102f554be0859102aa5b0fcc1f58eceaa57042404354cf8a8a533a4a2c6d50da22512a94c4ab0b053dde3248fa48ef31de47bb4977812602549a149658a2613b24b1c97712ca14fc4b149778a8215144bb53118a9e49e240bc427102e1492729c3451ca525ae34c896a9e47026404b93108e3309cc38c40d9868a022206ac0d901aa522c28a85689e3b3c747914ead8a8e3ab206bc0d701aa02241b64e118d1a3842a93c18903c9090635885b50481548628b84ec85e300d401982f0a15316b48544401880246d2a8fc6d10a921fc2963c6b1258d546601984df0a7643ac29a4ad995b233d42a38ad695b3150c29f8ad8aa2310cc2ad8534aa1f025c04c937282730b8c09c82f6aa1b)))) (q (q (ReplayFast.packedGroup 6 0x3bd472e8ef10ab23c1c0a983151dfa4c7c1d68f09083211ec0de806125421f6410889bf0496483477c825f1ded08462ac95551e0d00461028ef51cba3bc42ac8f0702a60c5477e931f08f606f400895552a75004618a8efd263e397477885591e0e11ec1028ef5037a054c008955504210eb623d81bd07e213cc1d680112a750f5e18a8efd0ab255721d6c3f107ad0c56a958f010ab23c1c1028ef508223c0c1d683171e160c547824559882e05421ebc1bd09e6084212ec47b07d64cda125c47b010e02140688f0100420fac1ce82570bb60f4a0aacf031df2092c77b81552abd092e14e806502a611dc06985f70106199c7878499093e3c147858091074a5554892873b0e664a84937871b0fb23c341e8957b09de0bf4784824b278638220aac2bb01ca020c0aa825d1c1109d678784991e0a127c7859555074a0244032815308ee17dc041821b1df60a6c13a92a10fb20f44abd84fb2add09d613a82d9838a55ba15bcf0d22b64a4203cc5af0bad018e01f829f041e392403c8ef90e3601ac3c18083053e506c7248efb0b023be2009c063021638241568efd1e1a0adc77c8263053a083c00985db0be23c0c16c83a78e0a0fbc78042d9874e556a009c063021638241568efd1e1a3bfc00982b71df2098c77a82d9162e3c244df84091e063c043798f0b074e06fc2b7855885b30fa47d1861d0d8e3c2215bc0d10be60b62031c4931e1a020c6e18f0d1dfe0ab477e82b72ac2382414e806300263bd4107849301063c0402082b91146039c1eb809503763bca1ebc4930106039caa4944525110ade2498083056e3be413183d71c11004e2498083040a043c704801304c6370e77c82b7856e17cc4a34013a2c23c24087820f0926004c82d8efb0e361e0c6e18ef9056e4c028b0c10f09264b1a82dc2051c1201f47d1c3fb1e01370e04192811d32176c15c83810cca18848b04013840a382408784930106025c159905b263a01b40098ef11e063e8c78484f300fa4c2c6e14fa388263e8a6e1c57d1e0a36dc2ed8dc2a603020c03585f30b02517c3328efb1dee1884a0d42ad855a4eea72ec5f71cb90aa61549300a8d71eac779545b837e516a1d3c4871e0610241d3488b8222222aa22c5f7005a007401780991e0a3c342408f030be21024a465425892e528a9f7c6fb127d005e2f0954527de005c1ec5371892216142b45301aa9e095297fd3a91df94be6a158efa9d3f3c0474f8e088bef1374275424b80f2001c12545ed8bee17b295ccf050bb622428f4c6ed0d2944960e281c32249456e01a83e7112254f41f1847709363c147878f0b22b63be410d8efb0c463c3420684111e12382478094450ada0e7ca9f8888a2b7126c78584771e1a0fa420684111e12382478094450ada0e7c02088891d461ff413087e91dee10b410a86231df53ec6204935e9dcf11fc24484851e0e3c0c782809910dd17fea2f85fe9cbb020c0ab43ad8ae206fc781847b1e1a10642ac8f08862b02640418497062a0aacabb43158132125c3798f0f1e063c0425080831c12107472e85db0bc23be4a3582a925fe0eb477b805b28da386412b8efb006200d47738d11062a3bc272ec47b02a64f526e5c5f11121222e15692b887af097caa38ef6871f03cc03b4211a2b60f420a8c10b010d020e1c78e0901060fa40a88f0301c6033c108438f81060e3c78383f91e01020e1c78f07010611f41eb470d8e9e1c8444542a5881e47d2041c38f1e0e06e40e58ef503aa07440ec8ef1284a3c2c2b880831e1213c41f0814e81071c34041808d1cb9020e78681cb1dea0e3c783815302a23c0c0418ef9054a3c3c2f88f011b960a8477d81d91b6e3c2c74f8fb10ae24dc26e5cf01071e3c1c0a980831df2018c0dc92a10e3e3a7a152c38f1e0e054c0418ef900c606e415292a10e3e222e74f8f0082a703dc07d815282a305440ea8ef0901f0fac9bd415182a213ec1eb470d8e1a38220a8c38f1e0e072c77a847b01f621b470481511e121c3606794c71e19054644584f3071e3c1c1f8857902a20f863a9880f0a210e3e1c78f0c874f121c1f08f02871f0e3c7048417019e021a1c7c0831df2018c0dc8f0d039607540e881d91dea3bc477994251e1603cc046870d074e3c0c1f08eff071e3bf4780829d04c6010494443e18916120c78783e11e090e9e0e88ef3011a076478581d51de2020c77c81b901c2121c27d894b074d1c361f484091e023c0c0208dcb07fd0f861d787e2874f4eec77e4287a8ca0a1a187c5b50c6e180a107c0f901ea054e77a82051c1105460dc81d503a207647789425041e3c2a041c08301c20c3c77f408382a23c3438682fd23d23c3c77880cf01c20e9c78181530bb6095c010803507c2020a1d3c0e1074e4a462fc8256a3d34c040678021103e054644581511de1222e0e58ef482a338240a880f311163c3c98082131dee00fc03a871b251a06e40e891e9284a053a445ce09111600fc9488ef691170544079888b25ae39760e88ef284230844041470d819e0384a624151819e03840a894c52ade397438681509cbb038412a8021019e207c0a8470d8e1a176c78685f30bf23c3c7818153819e3c0417e956309120e741f583d30fb607440ec874f284a054c785470d819e038497c825687c3081477a841907c2105c7848f011e063c1caa092030e2d0546070815105b3) (q (ReplayFast.packedGroup 6 0x16c45ac4887824a05f2436c05521251f8e09281c702f91f76080878380aa02ca3bbc2312385157e2af8cc28eeb191ca89476f806a09fc14282b307911d463a8876f1cce0984825476f84ca097c7324751a086398c13190408e770cfc099473780a60212386c90b0ba91c1625586688bff20d43ce89330b8517de6398b3f176a386c63a45818cfa46f2217c2cd12910f5e9fc866a875b1a8452e43a78d421a7c6ba43178066008c0a243158132125ca28401180223d3479b82891e850b6625d8474856f074ca3442a985ce3b7214ecc7f0c7909e676583f91da909d61a4834502f509362da85af0c29092e3278668843f193406f420f826e19b20aac79f0ec905361668ede828f047c971411388764e52063c0b101a2041490e8280817f191c0144083820a02c2031c2b928a900e602893ac802f14849894011802243f4146909880230a3c145908c801f03ec9d3400d886a001e32393d8800b003417e80171df239747788005001e001c9308ef723b61f72003c011000e001401c800e801b00440038005001e003401ccefd02260a7c125400d802e3be40028e5d1de2003c0068efb23b63bdc10982a8801b005c77c800d1cba3bc40088e09001e03a410d940d1de64b5c01c803f04723bda00bceff000a0a7497f400d800a003477c829d1dfa4ea477f400d800a031c0064007800a003c0868efd05363bec14f8f0f053a46a477c4005801e0014ab980050022005c007811300c63c14003827480c71214241957c802f00140038f03001e034c068808302223b9c7838f0f08f23c141d793591e19001e24484872af900160038ef9000a0036aa78e5d1de2003c07480d10022382412a825b24c63bdc1328efd1e1a044408685f91e0e3bd4781814710d9001672e8ef1000a09e40028e5d1de2071478580071df200340a68efd001e55a4a194005800e3be40068e5d1de2003c07480111c12017c9448005007e45ac77b82fd002d0036047808d1df63bcc10d940c800f3974778800f01d20044704805f1b7236ec05f836f000e1c6c39081550eda3bd40de954303d21ccc2a3808d12e5001e006800f01d20044704807500c6000c003415587023bfa05fc1551dfa003405f8007001e397477881bd1dea50cc0e2956c80c7003c72e8ef1037a3bd40319432800f055477e800d1cba3bc400780e901a60044704805f0e664a84944894b0e361ddc003807d049a0fa41e685db07ca3c0a05fce5d1de2003c07480111c12023c04680bf1df63bcc476875082ab003472e8ef1001e03a40088e09021a3bd40de87511dfe0bf41bf814d011e0234aa5414d9cba3bc4007810d1dea06f407480111c12017cab89288801b3974778800f01d20044704805f04c63bf477f8111021a0dfc7838ef5037a0034399871b0299003672e8ef1001e043477a81bd011e0234aa6800c829b003c031c0e900223a7a00bc213001e034412a40138b125092006c00f02223c1c72e8ef101d20044704800d0e1a0532007c00f00263c1c00b8f0300da087c72e8ef1038207147798f0b012a47b4aaf400f80263c1c0aa80171e06087c0318ef9053a00447048263041e3c0402083f90e6e003c04892b882c701041fc95568027004c16c80171e060c540b14279837a3bd20b1c2b71e0a3c3c00b8f03091e020c03682d9062e50ac77d862300c63be41068155043e0a740088e0904c617dc74c8775254a1fa413c832b098e1134217851d02c651aa18bc0171e06123c0aa806d043e018c77c829d00223824131820f01060c5c7d592f8862f005c78182d9062b176c7c242d9802e506478142b7802e09d615b8f0282ab055413a8f0682ab055478580171e0601b423f84791e1e3c1404c91ec84eb005c78182751e1e121478282b7a83247d213ac1551e16005c781806d288a47b20aac0171e0601b4041847d0916120c7838f0f1e0a0ae494b40178bee020c0aa80c5002d05560318ef902aa3c1c13a80111c12087c131829d041e0e9a00bc157002d09d62f0824a802f055478380170497004c78740178022382410f80631df23bc40aa8f07053a098c1078e490912005c1f483f509f63c2478582058b0a477a0aac3c7043e018c77c829d00223824131820f010652140aa83f308f63c3c1258efb012e0acc07380691de209d444a82048497018c77c80111c12087c13194851e1e0f1c0aa82b9049609d477893a5012a3bcc0e1955a84eb0714aad424b80c63be4047847b002238241f9821f053a098c107820580be4a62031c2b500d6087c0088e090106092c78392971e0a0814781806304ca3bdc9438efe840b092c783806b0106123c073802f1e1a17e4204838680c7092c783806b043e00447048083040a3c2c248858101ce3bec0098f0f0c4609d41f480631dee517c79188fa84eb12440088e09099655d4478420584963c1c10f85f70106004c7878275053e0e942408091041e0044704805f0bee020c95087d9056e221c10283d8856f0a7c10780111c12017c9f5871b0bb617fa13ac2d9038a1dba125cf0d043e092c2f9955e8497092c781821f0576020cab5825704ea251a125c5f9056d087e77e95672705084610f8256840b55bcabd40119e1a0f5c78780111e06054e20887e300460212008c5591e0e081477a83171e0a397477885f70106004427d8f0b02a602347798e5f0a6623843d54153840a) (ReplayFast.packedGroup 6 0x5262012c1850049231e2a49498917f1a8c84548b99c86420486382651d251cbe28988d51f6e21d43978697047a1c042ce84bb117e44c492388c68e5f08f40fa8025804a006c0a2896484c309847e942d1a4421454397423da75249d44678fd9114622e406e80cd00d6019c00d8027114e0b4411e82c7045e391c308938511a549d602e8ccb1fb249d4a088328a4eb332c93a8fd8a75b193c9bb53a98652332a73dce7b23554e3634f938ca74f20d43ce94f11c454e363278fa2a2631b4c89851f98da247e205dc0bb00ed4e162d094af0b85332e7ec8ccb00da019c46a805d0a262304350841b248e12ec46388bf0da64e0e2a094989d5f145c95d4ccb99964aea1e7cea7079e3aba9c0c54328fd4df62da93678cae3e3299bc7750d1e1b9a99ac2651d2d4c7e13e83429ec71a647b148f589b246c21a0c69506824cea126c6b1049a195c49f936b0c150c061808ee911ea46225aac69f0d462d5298ec63b0c820acc99d428785620a1a180c3012a5a3b62989c2e505c230a26f3cde712b5194632b8e268b2719242c945d3a91e215433544a38ca2128c33445b18b6249742eb45b38b66084c2e9511588a621724b3c9671899303e0ec893e97432e8460750778c46445276dc0951db53ed683b8f6727ba3ed2988d3111eaa03f47a2531181de03c488b4f2f85123cba987cfa706d94be622e804707d60e7412e94910789433604690cc8a5f14bc24b8d6ea59b15c497c4017889e005a90ac47908a612cc96680a69fef46bc2754fefa42a44627f0cfef1fee3f82270c4e1261d3fde3338ff6a61f137c01b530b8d42526209ac68f0269485688984f31fc12dd659882cb16e946669d580e52571439630990be902f15042d3864f102d018e37c859900c61652343c69b0462439434344fd8d3e4852150c545233109de06780d10aba13f2106c20d054209da981c5850985255624c8954a603203c9f093c6a5db023497652ff89e23b4a97cc47901f6516c99a433d83a20cf4a9852f1819e038c26552e3a93a1ae269acd350a922bb230dc61b22b14b5e2ad8538a407480c7694075807a03cc03a52c785a6445a047c08f05364a8295cc11109951dfe3b88a4c8ebf456c981857c84d31dfc134419d8d361d7c0ce52b789420bfa952c5a112494a6621d8006a50f36e430551a98d1e136426d91a908954a0626e8144a4df139434791b49013141c268854f1011498e36986d51869498636f8474a03b12ac3384f658d2e3d92795c65727b13c8680e8f2b030e3c82756c4ad1d59495624c8442a45700ac0a24df588121742293c52722ad0ad615a8df4a3bf03ac9b34f259e4a07e42cc4135826a241a8edc0ed014d47363488210988f31ec56181df188d470e4c085348ff3057c3fc42878d1a1a4c14351b7825a05628d4c6571c1542360dd908c9dfb16d477e4063821e018a8d0cef1005122ee0dd88ba871301041c44437886e54628c2c0ef25e13e1e2a08f86a2d7023c9f64cd38062334a8b1c64908e90d962df8364852b16fc14a47478a261d1a8adc4812a1508d622782349e0b044478251438e025352407c47b101d4496088930ea10b16d4842510d81d648aa80ac03b2029224e27788928a07061c2814e098df238223eec1a90fb943f620a952e8fc7067c3f150bf8c8a4e3278bc08b1e2d060e0e781829d9b3b3430f4d258d363492693c6971a4d14b62a3852c9e271ab47894cd3803e334a389c6d10e25210e34d8842a13347345384dd38e02374a849c6970d3631e21d4c10107510ade29982b68f7701643dd508d81da549a769c1c126f93b2e14593809d8b0acc31b94029cef155c10087669beb1a2c6fa427984f23b2c1fa8e7684f309e476283fb07ee3b4a762d16307fa3b1213cc27922c9416ea839142a0970ad412d45258af6494c29250438d3e4802162c2c50caa19aa2d5c1df0b5541062a295288fcb1f948d0500b8e2a1c12298c5310ce1160e2c1882d0e2a46b22f3c6a9079a168412485e69b171fc4256882926aa362c2bd4eb38d4e3aca10cc6110431094e28b9246844b094c1124fab8e020d249fa49938a8605844c94fa3a87a1aea41dc13710753d362d691b49e6f0fac79b4f438b424952031c49300c53cde2d085e284f309e48c24f0f89b2462c99f4f0d8c1a05aa785cf25098e1652784d10710e6225c4384f07846653a277bc5c329523bda782c49309953c0e2b381d10a713c067ff85650cba3e9a77fc0a10a9246dc14b4efd8cae392c3214efb8d6635b277cc27d04493bde17082f89deb4434815421186360ad41084ef3859a4472778c647217d3b9e0ef930880f3191403c4edf84623aaa76ec6d505ca219276ac859106e495275bc0470786402c0524eab8d36535a2ffc2330bfd3a7e11988350f3a534a74cc50911e506be0db81af068e3ca2733c41309850f2e0a183ca9ccb06f40f246878b421a943434e638a7e141c9884e5d89b210ec4a184ea818f16bc089864900f2239c10a8057018d39262f98eb69c131ac42b086610de9370e0bd818103a614d26ddc09b051623726dcc3b307bd31fe15a9384962f06f47554973820202da4a5c701281d2526243856f09de0f44a6e85108aab120c2b7855487130fec1c492b7071d082e08c820a9267120ca1848fb836601540d848f180b2015c0da48ed84e63c7a470c81d0cfa170244ac5d1271a))) (q (ReplayFast.packedGroup 6 0x36940d84917a43600441a484eb09ba1364126868f294a1bec37081f106b60e047ff8c65122e1bcc32580b50c86008413f4917a43253ec2e2401782f2291c5228a3f0d32533a008d21b06921bec37080110c8e005c0a08c55122e315c26c84e30efe339434581f11902554c8f0846e99031bec1ac86f501120e047ff86610c3531661ac80d71ffd315e90d8011002e050462a8fb2922f486c0088017028231541a486fb0dc2024c93280ad08d652dc7d9868b0d1e138c3bf8c5724360dbc0c2835926423ffc379849b1902185483c91791dda40440de8041122d315e3bf86fb0dea3ffc33086151e92291262ac3490df61b840fa88a3268636945f8c55d05fe11943b048a3a92a02b42358e290ac23ffa00bc3490df61b8400b8ee0849b228c0da4017869207d47a081b108d613ac0998e288023486c00883490df61b843258ee10986061428d877f17e21a2c34984d909b63c9400b824d0c2a0f8c8cd918f22f2465c7b4844f073a03c475b424d9e4e3bf412640178efe146c0a1814124360d2437d86e10c96130c0d187dd016a033c06981571b7215a44608cbd0c2a466c808918f232e40fc00b919e97e300447d94bd18ec23692008d21b06921bec37081f50c9641fc345869d0d661ac48e984eb026e05040a191f30aba3a247e282ff02e21d842829029091a18cc263811118aa004462c8bf10cda2f42008cbaf18ae089c00851f383ea47cc93ac6f11c5147ce8f9894f23f71eac9a1507f86921bec370864b03ea41fc0a08143254647ec2b192750f56138c9a1894f0b3949d6a4a8e4306b64cec34a927506b20bc2951c55d132a18bc3b05275a92a390c8fd85610de6382a8fdc1f51c52253c672cda5268531566728d5118aa47ec336507fa92a0d2437d835b20fe1584951507f8dea41fc32e9274a547158c9515339864a0332994c19917f54c562a7923ca61b10ec9db530184e6193c78f8fb926ed486e5168a4713e227647fec2cb1ff93f4e03185c4991710ec7e94bd199162f448848c2e9aa714fc90d4ce7a3f61ae262ccc571afe339c6a982e129d12fc65f88c58a5af187c8ac52b785e236e262bcc592236315a943c68f0d264a1a951d4a509d607b494bcf2903612fc61198bf0a4eb25ec0f6930d01cd47b60fb859c9fef040c05b401b80363fda76dc01b1db5138600d84e0826b006c09a40638036018a3ddc01b0f753eae00d8faa9e03006c78043cb80360f2a386c01b0e190c5600d831492f7006c4bd49078036241a8e3c01b252d222e00d888a9977006c65d490b8036242a8d9c01b26fd46be00d94d0a007006c8014fff80363ffa828c01b20a1247600d891ca00f006c803434f80360d3a0ccc01b0331312e00d8c4a9f87006c7e1517d8036514a8bbc01b285545c600d93e883db006c0f6516f803647b28b2c01b2629039e00d80e6a25b006c8d94037803600da87ac01b235d43c60ef8402a1db077ca7b50c7880646b40ed92b6a14715743734bfb80361be45fd509f9de20d92488c55d1f8a244429c508ba3ea182a7efd4971fbd24362d086a512193ff61b88e9f0f7932f67fe917122ee4594a2c8cbca10f4f1429c5081803638a444580cca0ff006c07191f312f541166298de316f53a262ae8ccb1e161a2c7445037803638247ff4fdf803615748828dd306ba3ffc0cc8c6525ae38a49e24fbf8b6a3efa7ecc34913090bae32382ea9fa7191c7954fc98d4234ea7d4c01b0df23eb4704864d05723ea44bd4f27848242148e88efc9e4b1a2c6b7852f27253a4e2da86570c85373634f94989a6f45f48b78521206d25be2908d3691ab407c27540b98172233e02a84ea9163215c9bb42ef8876044c99c8538846f157434786890a6a18d44ca417992de05e448d419d83be41020bcc96f1b9a37c409b88d5046e05e402c8055119e01e447389d90dae06720bcc8d512de37346f8823711621aac09b84d90dae0bbc34a814502f2233c2d78fc713b2067651689a3148e28fc52289f1014208cc0ef819c85df0bbc0a24237803637344b78df10d561bdca4584d911621b440bb93b70282050c8d08e930d2a08dc2208a4a9d27522c72183b69be31aac28a8cca9b9b04dc4b784d911aa22c436b8f2723ea3a4c2ae86f9174e3f141b383631cb63c9428283231bd637c46e684fb1a82345c6284e939d2625ba793c96f0ec21574749c51b248d390e00d93289997006c2ae949700c626562ae942092df1b4c52148d586a622c210fc26b043d233e3688a4a9183195c49f48b58aba421a2c1c6d70b0522c636a8a1a915b16d432b863d114f1b6c49f48a39e4e06da44ec6191cb108f636991c680db006c049900280d70cfc0bf406989f64c0202ec6b92876232200dc05d12de006c11e806b00d2332c18e88ad11823f644518941225a01b444e84f31f9208c446786131fbd227611e801b19960c7402e8fd9128244b444e806b21e2184c87a406d92de006c036806b20fe08c4467861321d9227602e851500351cbe1f790e089ff169c4ca401b8036228a123c2df01bb04dc76340cd8e020d24951401b80363f62033ca310e0a15343268fa68037006c02e4027a08a428c2b8909e804b0b941238302803708f42b580dd019a01ac03480670036009c397802511620b5411c88a7115a2274164822d03ea3f2c73c8751069a13fc42688b491631cbc45848d38da6) (q (ReplayFast.packedGroup 6 0x1b444ff4cd38066334a143c33b050d46de18991b68a4b14fc29248978d36225a1e5c4e307954b1634d92c4a5131b544c951af8da25202470c69911c1398e3698e629b77017c94444f5808e13d244ac6491129344615d8dba8aab06fc2aa400f837e003a1dac3b51a21443e04991ae9fb71a6c8874e1d88f63f6a0f3c1bf03cd23be04888ee91671b5445944ff8d4a13fa2e0c9d11c3a27b22d2c3bb0b4a17029eec403176131762a18c5ca7b344fc8a483eb22a9393e34592869ac3142c5324afd9ac22bf26a8cd51088a038c4c78e4ea7871a4c19e8fc4a77719847ff496392c6343a9d4c1990b354e4e29f854716114dfe568854319914dce43e87c51a114d0e5508547178d35a66b08b0d0a822bf26b0c5430a92358258ad4990d421a8c50546c58d8a2c542a48d68a6772d7467d4f4183ea3d040929342a547144c91bc325185d48d636a86d119311a163428a729d933b245a04171819e05c290dcb3b0a822cfa4bdc55d1c121be47d6866312f535760ac92c309ba139a5a6c6a316992be657c85491ab947ce3588cca931319244c451ed8a7e2bda8e9c54317052e1e2a68f86952f2a5c2a48b86a38732d42a48ad0a37f12e42608ffea33f1244249930e997f1a843518cbea33726b42a48a54a32f01642764cd78d461a7c66b518f880e0ee25b2c6d50da22d92660c69f198131be3478c6f12152f562848bd497132e242a3854919650a861508b850a8e2a428bcc059006d44e601180b097132b242a28ace962b1b1458a4a9b9716152454d4a99953215245c44b138a922c4a660c6a10d463302884c5410a8a363a851c54914ad40a63449028a11708b45bc4cb18a92150c6584af99612150457c4d5d8a86357283fc649266141e61169056a08b057c04d9342a07f31142a28c3e9dd7038477550378daa1b445ef50298d1e15748e18994a0231a8434f8c6ca003253c9f24feb8ac2039a7e4d53d100a1bd27d5c0df26e619742214d578d3e355a7cfc05700b206da386c14102861c326bacd570a8a15046be8e1f1ae93e6e38091ca9ee715348df4f698baa1a3c2724f53a7fa164c108c6890d221a3c9b7821087070de41c14f49a8ba48dc2644f098a8615246af429da8da0a72776c9af03be29d24c4c98909c93ade2848a629d13007c05a4ce58daa3392727c331092e35420b8c1eb069205c46c0c8fb016a4d0a111c2230c7d354626c89429a9f49dc59f4d4d8d6e146a6a5c92d137535260f881b09a87136434a4d3582c23602699d0f519750d861b480e686bf0d7c1b080e68c0b142c4e145b78c0a180c24d85b69a6310843b04bfba25a2fea681d12d23da039a673ce0906d207b467340638df2018a673c6f917f616642b1912c887b156c29a95111c5210f421f906c99cb1b446814b3982060332547cb39151e2ba265ec32522b132063d390f28a4f058426885268317062c3144c2f83ea52547d59142962f51fc439465b8cb2196c073403f807e2c5a5bfd08b27b12bc6a328284948f153c72747818f02386a4c6c5472931255e2d0869f0d2e3c22199c273287d00460088a4715e2151c2a18a451be2290a089c26b022500465bf8957002226346408b7f0022486c4ab8cbd131a29342a4854305fa290c26c92470a0a339c43987af066644244ec43339f8a057c1a98c4f185e428c1728333175e09cc4ff4cbda4360d645034c1b826e4002576c833104e50fa4abd21b0022255c5768d511836151c2a18d351a92350c1a984d90aba428c3b08b5d1ba6353c2108505206e384c6a64c1b9aa205e47e49498948f306c5234c818a8e41146a54b7f96fe293260dc179137e3b7c4f8406380c61bd25e8c54329312dfe0bc8b7da93229063508a4096bb1be426c92411f8a15747f54b398a8615246984af18022268a573d43708552ae618b906c951f150457349078d62241c34a498d95e22ae46f18a8e913b151c68742418cae0902426c84d0a92151c699484d95d61514573424187920f7c12041f9a8c611b206ac64706964cc2034d1491eae45748aa8ff500d244fa00bc0d301c607e2008d21b06a6486c00880171fb2035491f89d9197a263206ad21b0022035444e934302be005c4ec8fd906b232f45be8b3916ba08cc426489da4360d2406a80170df602b444e93910731227690d8011296e005c44e81430d56138c99f89d91fb21aaca3986c706fe391c4c6cb7d16722d745bf891785c2537a06ac89d0022486c00b8fd903e207ac9e49265122e478406a846f18ca3ffa48bc5c5220a0cc460d8c59092611ba46fc13317a1227690d8011002e3f6427584cf06b205e452389f11482281c525898d13b11d7e7cd8f9f1ee63e6429084fb0ebd005e90d89170282005c46f84e509b2339490d80110d56237c83f891709ca136437d889d0692050c370835d190215a406980b4997b291c4f88a0726c2292a640d3f10c95237e90d8011122e0d2400b94890286050435586fb0dc2145427188df26860d6c64082b70de6192c99d8e430c8532062e28bd10c5e192a46fc91709c6004428a8017028604dc90d86ab06921bec0bc94b728160e641ad83590d8e440491a8e4716722d745bb8b7b05c2237a00bc0112436005c1c092ba802f486c0fa81db0a0a005a62acc5518af315c229844f1e9d315e89b845d1ea531567aa914b08ae44e248bd21b069213ac26c84dd122e) (ReplayFast.packedGroup 6 0x4e52a6bc6472661510634b92250cea5102a6ac9e10a8e2662a68d2ab01c2221a1a1ce431a850a064d9854714f1038607082810685531602a94d28abf157c07353958b6a50a47258602868707441a15001a82e06c2232c9030b0a119429a4e69a88228f26ead4d113650b5e260859c854f0a9c16b45c38b8609323d5ce69298a41823b7c5912001170e05a80cf0f5516ee2d085e31baa170a220c5bb0ede4e521dcc4410771534e25d864708e9534653c81df147953161f79062a0b3150c6adc5471ab53bb634c905894733bb451c54bf87ce106aa5cc6d30daa33f2a54c6d30daa33da818c1c520614e5621c9394a8ab16ec32152b987ba16d470549518132024c62a89509ae335c41cb50efa5f64ae274bc61528a9329e8778ca69d2b3a5474b4f4b8b3a16640888491098d3b8e2908ee291d323a47a554a387f6383aa4ec249135d523625684a9170952164e7850d138d08462d68210a90302b42655473891e132aa36c49d1f4d517651f84ab14894f0625684a914a54cd68fa944f0f65444e1578e4901bd43be2558caca01b43bc746477fa01a1dfa87bc4e51eee43d2302c605139d40363b8945c91ff23fc8064e8f9d220fb474750e1a3ea13da74ad0f71d2a0fec87050f787fa0fdc74750efa1a20fcc86a50e3a3ea17c43d942b3856609fa864c63d0c7e02647215083a10653ac7428263212d420e8649335210541de74290b507e642c274bce9721c60fe48774d71a0ee098c6b85077a1ee41dc88f50e9a1d23a5a888d11322220fbc752472f8e5e4f02a35ccc1240151a62fa8db8a1d3438c1f790e8a8cb240c0cc864aa7834f0474a496792ce524a9e0ce8f07d63a42397c72f07f20fcc86f472f8e5e439a4b6c0f303d123a64b688e8a14f14141fd83f527a20994853505b82224f0275dd1551d820fe489f44f7a0b613dca8b8ebaa8bb29e42838a66a8b3130c13c54559d8245541f99148a28b4dd4a2785c4a01b451489d44f7a01a13da8a2cebd07de45127afd2051edd3b5676a87049ce339d47af8e709187230c28588bca8a7050c48d4c6f9eee31ba579cd550a862bca884d4530801237e26e88de9e1344246af853f1acd2bee7848afa960f15142a08549160d514e3248e6f16b2015c05880d3020a112c9114fdb93e615044fb4c5d8a1629823fcc7f90a923172683cd070a9215045544d07954e150c5fa4ad595aa15242a08ad695ab33a42a18ad499db1a841d685430a822bca56ecfdb1a0e150c56e4adb99da152456d543d86d61acc1b1855d132a421c24c8445122200cc0bd53838d6626528ebc5430a822bda2a5c54b0f8e10aa68ac69f0d423452658c6a123ad2b266588ac90a822b3293dc89108d932965678543198d2c666528b18a35b12ac8d648e18d7621cc43a883511c13f462558705208228c43388fd1053e06fc93d51ffa96e3a32827cc8110e13f6e2a4854115bd1e1ea038c4d27e60a8c3c34fcd8dbe47fa7d6cd8d0a862c4276bc545160d3a7635b861c9ae33ae476186231d391fe655d8541157d065e7e687f9032d35862688fda8c53455c0c3862897a31ac49e1869496031524a4d4a099122106a385c55d1f591af636885a31dae1f222e0c6d12a19135ea9193d28033006426b8a148a571be4276924709ca12ec26d85950b3a499429544d780321af4532850914ee358452586a30d7621cc3ce89ff294e04dc4b2401980321b4435e850514161a849238a0d09ae2f444ce44d780321af4505850b140e14245078505248e283435086d10e8e4e0c504413989a63d9200cc6bd0272006435186bd0a0a1a5ca1e86bb10e621d43ce84d70a0a51446b594a7044e04dc93792410d2e17042858a4f226229722e0ca3f2262290a26bc9650e8e04dc92394a713ee44c44f940198d7a006409c43a18742547c2a18a50874326a489889a482731a8c35d88730f3a1b44282949b09da491c09b94a723da266a00cc6bd287a04e43a38019060f413c53040198d461aec43987af00320d942e041398d461aec439879d10ea141434b813913f62954a539131026e490453541398d461aec43a85050d2e00644f99131248e27da08ecb010a8635c200cc6a30d7621cc3ce94a71ad6012443887a705be0c1c42486d10d2e168ca03917304560474a4d886502724fa42a183a10e16006426b87d30a160f0aa28c9f10a1627d2a22ca4f0a1628fa9a3c9a70a16268a08ec0490d7621cc42486d10d2e168ca0391730456219408e83a1268e50b2a1ecd2f28771a8c35d88730f3a141426994a6a86f01646d64b8b971644c45ce5433846243fa35ec6bd140a26e435f887d0f8a40244e946bda86650dc16686bca86f1a8c35c887d0f8a34244da54338d461ae4439879d137a275c3b289ee97c70b245f14fa98aba3ea2a18c087296e24f4a5f542b8aee53daa12c1430282242aa10c401236a050c0a08f771215506e3688d0ea83312b4125540b8c9e1c12228c8d908a2092a9fcd52f27eb0fbc76053ed8b4e3f6a3fbc7f7133505b61a3907e82b305640ad812d02d947b62a189f695eb47b457a5021935a408451b53eb8762139279bc64f1e6e092a27ac0eb09e925eea4b897aa7d31a6ca8f4d498692352262cc35318b13f7e1a98fde9d9703ac76545818cea16021dac4970769354e2848d529c3b03ec70e41e781f6079a918c701246101ae0e8806aa7c3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5e44268909194e256a484c50d109a05e4a4d48bf81c2130c4848a9b15fa3fdc15d88bf16c22f1c6598acf195a08b425480a11e652d8628286a30d7621cc3ce8765177d22fe6278c29171622fa54dc0e1175e242454d84c316c22fba5d7ca9b121203845d74a9b81c22a6a696c6bb10e61e743b28fc1171219fca4c4baf8d7e49245a44afd9212038457e8baf17de34b45dfcd630a1a05e4426949b177d358e5558bc717ee15243518df7293604dc3699241180934b635b82c9045a0c948474bef89861afc439879d16922fbcaa084ad1c0634b46874bef95562f1c5f78bf70a921b942548e02975f130c34b91911536313c5c58de705922ebc2868bb6971712a471d8c5295fb038426189090a0a1afc439879d15fa2d245b0cb610a0a1afc439879d169255042568b8b0dae34b65c486a32a592e2e28286b71a1e0c946f64b618a0a1afc43980e10d2e2aac5fb951f00f2304a5a4c22d0eca2e246924afd8a0a2a6e8c88d0f0da201e44ff4a99976e317c25493b09327246c5ce490981c224224b9cb4127c225ca484c2a10d6e0c94484948502f2526c5a44973aa1a2a22484c4c30542343caa0948d1bd921b6633816115790e862c89066861f428475e8265223103860708505061e259403c94ad1ed2491c09b868f0d26137430785d7028a330436f802129a24cec35d88730f3a5514a4c430f81c21414aa18701061e51dc97d905b1e1616741ad917c861f0384aa187010a0a25cc35b83251e3e0c3c1d0850523e60d4c35894eb1186018c2a69445268e264c66886ba87431adc192861d1eae429488e8ec1051e09944da40e18d6e0c94aa18701074225942898079295a21b47b492470d161a3c34984dd0c1e175c0a28cc10dbe008402886b901c20a1412c88790e2a2a6415d92fb0ce250744844a999b5634b46838b6087431adc2df832515324bec7fb82bb1bf21afc43c87150cd62a6c18786b7064a1afc15d8df925f621d44398ff70f0e358c2238c5714b21a5c1d08d0e9537187470c8f5721b60f948a4897f25f244fa54cce0d0d7e21d4439830f0d6e0c94aa187011e3e2a64aa1878706a6358c3ce86971a1e341c56a8cb907422e2a54cc6bf10f21c5443988490d6e18746f990a5223a3b04132946b15362a642288afd16ed383618793e11dae383278fc087127a041c7e683989aa30c5c6a84ed78f0e1fe46874e0d88621adc18793e100ba40a4a84430f8d6e550c70686450c3a252c1874c4f98be14346274d7790ea44c443986d12a3e3b5c3f84a8f95e6142c5474ae995d2142c57f4cd190ea21cc34b91312a3e35142858d7699634e6c82c87f0962711445894afd8c9e3c7c658866b18b62fcc657828920ad017635c887524022a3c02e8afd15f63fe4579405d8d2e1524898805d1616193c5864c6998d214346684ad78daa2b5a634cc690a16314aaa3ce9d1c1955060bc884d1a1d4d9e2d7954126cd551656494a70ff138ae33a8e2aaa8701e400c55418be247443d9553f859a4e32a93c5491519542630e85d49dcb2f4c2a48aa28bf73b942fd8bd1860210740084b7597a22dd204ec6a1013922b62da82eb11590b5e02882d6915b16d44568694a9cf19245ac544385ae24f2504ca0927c54d8e37589e8a57318144df48ad915a14bc74952b38cae037a955d50f19e14a9e15a8256a3630dac1b050e386d20662106d2a7041925ce4b98dc10b392e36538842714b52cc6a9489ce953b2a745c680a116613a463a08e9104be3aa20b2c4ab138101a60b2806896ff16d45bf4bd1859a2f42805c43501cd3406592870516552bb6576949281c34aac07091b084f709ec0734cff91e24aca678c65f0cba039a187c6b10c8a195c795830f23ea3efa677c2e526c52fae5f58cff19e2448c5ee93b519dd33c65ef93b519e133fe6808cfe9a4f52548df8e289a03448c68043dd91820f749a54c99aa4e542264bc6a31f6e3e8c43c8bd920162f4a5f5cc9919263234a058c9697a30b245f5478789b240a45e843bd877a1e1a5a6d4e7144504d6348813495971a845a649938d2e19e435086a32886323c4c98aca861f037c3d9860f055e0c3a1eec6570b6a0f7267acd0f1a4e1f1467a4f8d8c1e438a295c5130a550f761ee84971dfa3e321edc3db2571448e7db9123291d3b9e1668ee6aa7744b42ce54e78a12287a6c4c4d129cd33666c48cc50d4a33626c4c6a70d523622884c91b221154c63228259222616caa78c8b529e2332aa96c89d2402151455346eb8dd62782a94c9c70a12270aa93c53f0a8a2e0a16bd29d05ae207aa91c35d131d291e0ef8a46aa331b4c36a8bd69f470b247d153938a9e08f27d6d3931f592d86a3586d30daa2d82a8bc35b242553ce63f9084a7f353cc40e53d9a29244fc9fc93d89d2f3a5c00845bb879a16eaa2ec4990de90ee61dc803695ef12b42548af69eeb1b4c36a8cde91d723ac3204f1b8a2a4aea002cf1b1eea0012436c7dd10da16729e0c1d102fd3ebe9e0945c89c32d6402a8083016211b40698fae877313841dc470f814a1c3c3984d838d421a7c6c155138d2e541a1a1d48b0685544633b8eecaa17092c9298e12aa0f21d440e86d30daa337c9b98bd6a9f7282423654f18d164f247e24c7f9c9631fc4564cf58daa1b4c5eb8cdf15ae43c467a54eb8da61b5451054e993be150c4cc42ef8aba08dc17754dd8d62) (ReplayFast.packedGroup 6 0xc6e8ec8a7685ef185c20e42e98b025444a4c42b58cf6215c3ce8fc085570b2480e4283a09654da123c963069e2b3a0cec2f12139038602e899301c216b412386b70d2e01e41948363050608941558505248e33ec46184e509b643d4a229257089213b40a1910f033a315c8b392b8855701744c986bf10e61e7443a80e10b5a01e435b824706520d8c141822505a64b942eb86df055633eca89831b06d20dac7048447056a0ba417b94a5012a0074017893d0ede0f7c27b895085ef111c0f682f71e5225f217bc6b50b5a13ac93e8137127a2ef41e582dd05ee17c494889ff1ae2486a174cadd26e6341a15ac5ad044a4534651913b09ca13b4683845509b6050c4828d32855701744c986bf10f21c5407080790d6e0d8ca4592470f123ea428d419d951e33b40ce86ba80bb0ad412386b700ba34bc9b182d3065254a4164822d211d01761558079056a0174014824701c2243c35f8b4910e621d42ea879d0d66114435f887d0f8a21e438a88730f3a00a44878cd31236491c6a18137081a0b7417482f7079627fc61e84211a1e384c81f8c7d1c662eea155c2b50ee21adc30e9547056a0174014890f0555114667d831b8d2e343c6758c71152a32e464c42b580ba091c07086b70d660dac228851312ca52b490483290d260ad418d8257005a2fea228c05d0d6e1144461870c88a31a5c123807900ba03841b186790d7e544c22886b72026076c386809501264f947f2445190f21c54439884910ea1b14570913108a23472570ccdd17c223b4685497d91f643d22cdc6f90dea4f342cd4679a91613649c1855d0cf214d41b4849903d91b1668691311a3d19e69c182ff06d24f3221fc0f124290ede2ad843f0ec1083e326897c80bb0174282924700f201741078679048e0edc57086c51e1254fc15046798da61b4480c929a876f1a5c36c94990f8a1a8434f8d15160a35f48768b92841f017403c824701c21adc1b5943d06c653ac1078965295a04a40a2920906521a4c77d8021254d0b9e43995070f3a1fe43d68ad4841f083c54794990d42355a107c697033a1aec33c86a10d3e0eb45828cf31a6a361a0cec69710ea33448988ae880bb01e412386bf00ba083c3c4819c841f017435f8079048e038435b820f033b06745c2420f85ce1acc1db8d42833b21e438a887310921a5c0ce8b1313fe1b14885891a833b21ec41788751aee44c46c88d1f033a2c3202ec07901c250f41b18cfb1a1e33b402e87f915aa083c4b24b85a7361a5c35f8d0f171221ca589c6d11626343a1dbc3b71cb62e125c4ccb115e92e161948b1496c3153483d4b578e823a4473f4b518a2654ea5a5d29709d52d26347942509d52c5634791cc95fb34e42724acf9b4a3a2409c496383ea0d246c0494589da050c801490fa91625144b147899aa2246a112c2e904490a0e35a87890506470457880e5250d1c3630e82abaa121a3c38684ea848f0d64070413983ea3d048fd40e1848e01e407082ab005248d44878b191a1e141409c8d2e921f091c03c80e1055600a491a890f15fa264c58a9247123633045678505041d2bf626c86b71f652b3e646854519252b062a2895a921f308c60f8c29184a1b5479a48778da61b54648424790ee091c0708079121e1a8c0148cfb1932526254aca950a8a14fc5fa490f81c201e443b824700521a8c5b286bb293221cc3ce891b026e529c764487790ee038403c890e9533057c677490f8a0a006461786b7064921de35186b910e61ebc3ce824701c201e400c887703ea0d241a994a7026e06c40af8d4a90ef1a8c03c8877048e27fc90d890e90ef038403c80190d6e25ca2e0c3472661091e2e0943b048e0aac07080790b821a8c35c887520f21a5c0149037152a21dc5fa853f293121de2a29498848f170435188770a0a091c920487781c201e415585c10d461ae443d882f10f21c5483c8019005221dc5e98bd917d6325c518864d0a9a4fba43bc6a310ed0aae070807905552a56602913117ed25ce4b9855d1a4d170603c8a951a5e01e454a89ff0b822ec462f93b1224638ec4c98c628b831a8c03c8a9513fe006489185c113262b3c9da8bba8b831ae443d882f10f21c542e093b500ce1ac45dd4a9581c20aae00c83490d6e07d49518325019a0aac16a81031e8206cc1a98da512e707d417f905b2671213637d91ca8b832a6462942bb88625262070c2bb01c2213403c85c1132614149238d2917123304a4c45c18b820aec282924700f203844b986a30d7621cc3ce87651a0e53bca4c49738d4614149238079232231dca4c45c1909a264c03c80e116aa1aec4398879152a1c542e08ac100f225ca567d12318f92b065a58a8b27d22d5a2e0cb3b13fe502c5a242bb81c2213403c85c10d461ae443989730f3a264c35b8ac116922bf415d8ace95fb491c68394ef1a1d2b3e192904b159e3e024c9c60f25c9170634b86bf10e61e7457e89930b822d245e68aa127d22f022e0cab30b8227fa57ecb51151617045ab42bb85761a8c35c88790e2a21cc3ce899315822d2433884ab13b52b3e20c832512312b068c88a9ba83627fa4c9c79d0d2e264c5a48c1315564fa45fb49939582317ca8f89fe92e71e743518697054225cca539499026e1b4c3688992952b2d0454a8b8527d22e92484c6a30d7621e445fc715203921360708a9b15fa0aec34b88bf0a1a)) (q (ReplayFast.packedGroup 6 0x38409f844714e5234e58891ad1559231e070813f01ae111c6b288c316061efc6bd81df29ee2e421e5c3cb18d5230e5718d131a461a84284898b0d721b4c439887b1a361f9c4178be7146213647b9852c8e8b077c46143cb98f6311c46385090795111e223813f01c2234c3a28af891a7038409f88d3088e298435086bb29321b4c3a29373180d1d1635987108cbb0bb432e44478e8a038409f8549121e526c3698a6b088e2432487c13f01c22842486c7450a92038409f88d3197e30ac070813f29361aec3df86d310f231cc38a90c717711d16070813f11a62b0c4868af9088f1d14223490d827e03845688cbf027e0384a4d86bb0f7e1b4c43c8b090e2a431c55648d381c2035c09f8a36918f31ac74c8c7a888f04fc070925b238620221b0c6f906c10ede0ef844686c30dac3598cf10dea15841b0413f827e0edc4868815118e2fdc2a38809026e246c469490d81ae04fc1db8c3f1576464462f81df27ba1efe34b87bd0f7e38ac3f849098e8a20221dbc3b706c604fc1db89091bc62a443598711121a1b548e988e0921b2b5447086d319d1242661886d50d661c4462d87f92615234e5f986a111a5231e4638aba91871424223413f876e0d8c09f44518d76168c22842e78b6a32ea09fc8c3076e04fc6f186b312121b5417391910ff21c46814855fa786350a173cde30abe0ba209fc0e1027e20546bf82e70daa255c47085450a92341c55587870e2123864048c1b1a1d0b9e40a80d701c23b944708809077e04dc008891b12ca33d45ea8bd8827f230c34b89090daa04fc8c886d90f8a2a2458e90f1168104fe17388e1027e1fe43c388ac85cf035c0708697077e00444b28513026e53c417386bb0d422cf2484cab517561524a2048c381ae230c6f18ab7185a152436a94990d423102461c0d716b61b54a938d0f0a0a2cdc362c4d310110ede48686c51bc646443fc8787076d1b16362890d12121a8c35d88730f3a50cc4618bb09213378c61146c5921a378c48491910ff21e1c26c94ad0d89242648688e1077e0ba46f180d701c200444a886a329361aec3698909121d254607093bc921b243459d881516492436070890d1afe25442a4831892a324344b988e110120efc09b897d12fe526c369817912a2246c4b28b9692ff205458f497d9516246ca4d86d3152525ce48680d7102a2c8a486c0d701c224342a48a88921b2cdc47083bf0d6e2ccc008949b0da62cfc26c94ad1219254635186bb10fa1f1491d490f81ae1adc4f7890d83fa0c8c3fb8dd691c31a5c47086770cea520a1dbc0e10d6e035c00c87f909b20edca5684eb07ca004430a832327b11b160708011077e04fc36249099212144c92393731769242670f8c4291a7205468388d317e924162d08d608dd71bac40a8d2e8dcb1b94900869f17951d76119875c918f205455348ad98c6152456248099eca19d433f8ec68d8b428c4d746798d6222b232ec5bd1df116e65838af4844b16e411242eb8b6a0baa1dac53f23ad0a8634783b483f3350c0fc406d80aa01b213bc6991219091e369880882e3070486641338df209da06bc35901c20a84463824701c20a8446380e1054205c4099864d0d6e197432b865f06a6035c3798c59120a19e4141c325050519e65aa86790d8a1aec763887310f204dc3d787151a9234040af8e9f065e2d8a482c325210104ce07082a1118e04cc123c0e105421bec35b835b06a6091c19289051e4e0f7430f490581c21adc30b82831be632645aa94988507412c30b828324b23e02123c35301ae0d7409c89051c5215841928b39048d2416082894f12c6007c6d2413381c20a8409988c78c962132099c6fb01c20a840b883490d6e25cc1ad835301ae0c9446386f10aca3c047a481f1073255dc08181b302660adc4828617050642948aa8165174124169578e928507185c14148c78df64c8435b832501c223047d3861720961a2c86d915f1fea457429a8891229225fc27d8a628cf319e436a8b348cf33b2433c476fa18a3e9a0dcc1b90ad119e66e68b448b0309cc61b42a186b20a822afc22f26162eca150c55f0b021dbc6f182a1102a2c7c3518df70e8a19e23b7d19106a60ba4463822f0edd231e59a94b51665230e11782e88b03157c1a988c70b0224143c388151a0e2c84a5a8b1e8b030d4c2c08b3516662cec54486d51601160646383530abe1dbc11785810f0e10c446148c786a6157c4638909102a2c845978b25150e1b542a492c49213231c482cde30abd231e1a9890516aa2cd459d8a890daa231a482c6b701c2185c1a9855f0ede08bc19290a491871fe4a4c476f8d2e2ea45d58bb1153e3edc2a48b168d8b0b7c1708b468cf32054a4c86d31651157e1ac80e10abe1a5c33c86750d4632d45a98ad117924ef41648efe8cf3272433c8d2d13c519e65dc8b4318c231ec61582c91211157e1ac80e10abe1b141a98ce50cf224143b7949b16a51dbe67288c30edd24163c38af89187526c9de88b28edf2b6c386d49b192919e60708cd70cf22a5ca4c46c581c20d4c3628b63152e1b54a4c86a117211b161ac80e10abe0d4c35b86fb011219e41ad8e0911821e1c2b190511e4e2d4430f467981c21adc30b8cd7233652cc5ed822d1bba52622afd18d06a630e436a94990d460d64615445190e6225c438443da92a10f42af44478d7e0f2e43d882f2081) (q (ReplayFast.packedGroup 6 0x146c10182450b160fa46438283023627fc74f90f3179901a606a83cb06921bec97e909f01fa0a2435f8873109220d40f5815b03e202247ff847704864e1c1c0835b06de1adc2df8cc1065e0fa47e182d50d161bc437784eb09ca04dc0a0819f035218541268f170b024c442378fe112560134210849500c231349f980690ca6106410e8f591c2630ea10ec795222e087475242d581aa03f40f583cb06b61bec84f80890b7e1adc1a4838125fa0a241978fc303e23ffc17982d508dd0cbe28d861a85ab03f406a81a105a90bce18a945c85ab03541e586fb213e0d2497e80fd03e202247ff946f19f6330414486bf10e221cc0f5815b0702213422686b70d3202bc0d4846909d613b400d84cf0a36080c1f4832f0de612741ba82d50b4651f408d886505e622aa1bac75f1ed50cbe06a80fd0d6e0f2c0d4884d09da146c1f480af0df6427c044801b040613ac267846906924bf467d81f11ffe0d6c0f5919f19820a2435f887110e6056c1219387070211347d3849b05060b54465811b0832321a16accfb13fe3a7c46186e50a7e302a08dc6bf10e6212441a86990b4651f4495940710ca013408d921f073e0e748a042839e8e3e4a07ec3cb01aa0d2437d92fd213e0d7414480fd0d7e21cc3d7835b01121adc192839905aa02b491481b702be3ca409b81410286093448382dd05060c6e118822f13a10a0e565832f29622cd207ec35b0d6e16fc07e823b05050a2635b8b4d06364d8c48b8d2e81fb03541e583490d7e21cc41a86fb213e0d7497e844d06de0dd4a8e902b01fa04dc5a540fd809a168466088790e2a20fc43986150c9e4e3427e8f3704960a242f1829b01fa538c16787990fa10dd643989fd0f5e1e7474f837517b918564ff8e9f0cda2f7a144c8491d3e0a24a1f89fe8b0316048188fbc8b0307040e18ff28acb1594330893e8a974b0c80043c9879250a413e80368947196c32394290c7624ec8054447a92a38a46e984b71ffd0f2e2df82ba849b1afca3e887313fe182409b891b04990dd63d6883b12590bbe43d882f10f21c5443987e722fe3f42174cacf12c50aee11d80d684f746ec92542298a0a491a0c5c23307950356174822900320aec0c580d50d461aec40a827b29d22054a4d86d313bd035606a818b05761a8c114801905d21aec92d88730f5e3974177862906ea150c5104375a9d6526a177c6a304523dd4a4c8543146503560c582bb0d4608a400c862105d21aec40a8d6b10e621c43d787a71cba111ca4c82ef01aa2b641ba91ab12ae214c8bd40d58452006406a82e885df08a4552418b85761a8c11486bb05d200640c582ef04f647b435186bb10e61a643f886d3188648945da427b90f21c5421d8647243a239c7d284a1020a19a432693371e0618fc2b2827a831708a415d801905d20bbc35186bb10e61ebc72e92632932150c61a8c430316455a177c2bb0d4608a455b9225153d0aee15d881515420bbc5e28543102a2f1436988e085df2054114801905d20bbc9a18908857708a400c82e918422ea416584a30a96309c36982ba89472acc17784a318521b5c0ef87bf06ed128e177843109450eee1dd84308a972acc2a18c2689ab195ca6e4451a43a239c25e934086f312ec7178513295a25942ce955324ca11ba114c35309aa08a41bc86d1102a1144351934311c111461bc84d504522054368845117b2263455144d586a610c41bc822909aa1b44a4c86bb251e21cc26c884909d64fcc210894289ab1b4426a898d0b022eda26acab504e62a7a251cab3131a30a21ddc6a10d4622b45e1422986a608a41bc85a30da21a641dd86a305be1aeca648872877708a41bc86d111c2205430a85430c4e2f12114c35306f210c435d88731092501c43c87150b7e1884174852b002245cc1dd85a3237a01342b586d1089a1a64a4c87870a96150c3138c35176a319c48a84a304e63b7411493f309aa2b9a313c4d91236548c7e2454b9092168c34c8ab5153e2af41398edd09a2189c9f984850a951e1e5598c1f1752150c1398c2727e6157469846159542245c56344478da62b5a1bcc3790c2a231c40a8787088e304c09b854711c2246ca7748c7902a0ba437d8647281e3974a8c83cb11c118561bc82e913fe191c37d940f05d210c435d88731cba0dee947874486f30de440a8de313690de64ff82e90c8e252c38092fd05de110406c837b0a0a185421886bb06f221ca30ac7011182195c358835b1e5638242b18fbf1a0647d21bdc2e90c8e252c38092fd0d7e21cc17784410d6e16fc1bc85b50cae32dc3588f2b1f7e392c9ca838306f63b348fa840d19110de6931843129321a644638543186a309c6338c7505ca168443284cf295a1adc2df801107c618541e683792291231e9318699156a2acc55f8ac5157a0b946c448c398222f1c5fe8905180922b61198cd48f0f205492d8bcc8e8b1a643f8913524c608cca8c444793fe205455843b7994a151c1db43cb879614fc2a18aaa879730142a38aa8876f14fc56642e985d204fc1138d7e85d30edc8c8813f044e0ba21dbc13f044e0f2c1db82e8879704fc113911b115a0ba21dbc7870ff104fe070813f14aa038409f80d7088e359446188c70d421aec43c871529321b4c46983b70e8a36321dbc0e101ae04fc2238d6511860f2c46386a10d7621e438a88d3101204dc9208505076e) (ReplayFast.packedGroup 6 0x432c3b2433596f22b8419a8d3f0d6a34f45f6864f0b4e17941b18ca895c32fb4571833596f20cd45f6908b26ee215c3ce8765257a2b846544335916234ec32286b51a7a193406f826b17da0b2c5758d410dee0dc43de86e10f5e0cd49b28ce095d70b2c93848b18b7e00420a6c14d10c11df674f88b0856b3e8c15a93b88d6b31443be836317da1ad432b8ae39a7e33845bc8adb85922b723becbed16f21df46828c5105921ad432b8d3f15ba0d4c670477d97da2de41648ca918a208b49ae46b595b635046288bed0d6a205469d46b598a22fb4571864501be09ac57586b516fe2de4122822d05924484133877d0f1d2bae6288bed19522bac439879d0eca2de2575cadb1a823edc6544ae7846244843c7922d10623f043418e2295c72de45718d0506b22b8c6828ae700221ac47d08fa709362ba61a98ab495cf32a462882450022389c6a0904f1f6d2b8e166836f0022389c6a0801917da34fc6288add15c30d8c6704add845a3ac49838cb895b7389c0084905920a2b6a11fd077047e0ff41f88e7e95b72dbc1648be695b339e484883f5212d2b5e1848322953b144c37c84bb0b3a14ac27692fd03560d2a4a8c32517022a744a84ad5939e26ec97189b695a303cc03e4acf80ca024424092a095971b6c23a4ac780d20062562ceb91d7e148472b4abd9b3a33341248b9e9577142481c4ab78e024cb255ad2b707bd2ace11982e102be3ca4a3091e30f612ac64f4827314552ab6a4790af294d2a9e22e91d504b90db606880cf06d92a962f8944e9547089c550d1b501c12a7e23c844f11112a5e3e387ec890f4a343ea84fb090e54e41ff497f808201dca4380f320a51d0616482cd13ad0986130874112fe097c74884f31c7d25fe73f84f31c791d063a0826504c653d21d9c3b31f9109864bf84f31f96098472048f78b1223dc29b4a95859a2a92548ca91164e0b2c5b44a91859a2f8a547c087010a0344a614a8ba14e25fc1f68ea6951342748364a87a93a2672523c0870ab2041c7f349bda13a110a2eec087021617724bfce91212125f61f283e301a63de24b9cf511c2a0fbc7a749638dc60f8a4a8cf511c2a0fcc7aa494b9f3238b41f78f9692773c148d9492ba6ea513c37a46dd8dba376c0da81c71fb90176200805c80b7016c00d4915a8f627a2305c68b0c15243e271841a8e73127c39c490da1a2121c86c49098d42411a483c60d0d95241616682cb1659238e4da82cb1379234e28b923e91972bdc57548c79f6a403a461c317294122b636993148fcb0dac1b48e0903321f9407348a391223e1423648658c8a3e6a42ac6d30a9e485a429c6d3148d20ee35c88790e2a542a3f2c0ad24c11e2e02b878a8fa31a84635479589b2462c57247879c0a4d523bad47527710a76109829c835f06bc275475f8cae3efa1aac35524d91d1611894128c0318044f646ed9a9e49dc1178bb48dd7497c6b64603938e270c4e589bf0c062702372c4fd136a08c44e846e3862e1e1232dc7a10f361e449588297208a24b2329c3171cdd18fe84e84488c771b6c36f83988ab7156c21990868c53144c27694c505a9189e36a86d11451186e52f853f14b91856357860b8d1e1a4c4a943b99236050c0a08e430771180e1df87e52549180636a8d8a8b031604a0c40fd91ce03f4a40921c8bff015c04145e388421b8a2dcd1f508e5160642a84fe888f2c1c223454b932e150c4e244fd8466238a251c5470a7e142457f44478b720ed46ad411b8d32046a1e5ce390bfd0eee06984bd297d0e861e68e0086eb5244a714367a96e4c6c197c10b08e90c3e1b590e285ab139494084ec8447191c21c846c807f00fc11185bf05aa12ec00882898a160a2216ac03f0a0a088c03480190c8e035435b85bf064e0b5419780110c3e0c3a16ac223007e14144124289a4ae20544fa403f844601a400c864701aa1adc2df8327007e0b54144832f89da06a416c403f8d6e08ec19382d30ad600640c285130022187c852911d061e401476083a104ca00fc9908ff4861f191c95a80851d750b5635b85bf25ad0a2635b8069064e0b4c111856b0032191c06a85bf22b2187c25d859d0dba0a249938474851308ec8509065030a3af4187803f0a963fc2141d0e108d9093621c8036844701a400c80d50446522c0ba422380d21adc37585bf04760c8c111861f0499088e03480190c8e03547d2821d0dd61adc2df82230506185c2da836709450a0e03486b70b7e08ec191824d9be642946878ba10a7e0932111c0690d6e1afc2df83230032088c2da82d318fe195c35894f31d9a04d4644424d85a649dca178ef3167d05d632384d9261a10ec4988fc70dce05d472187750dda4c72111c87d0f8a21e438a887110e601a43a28223102a093488d8c491c6631f2126c87d0f8a21cc3d7824d0a7e309c61a8e7b1885093643e87c510e61ebc6228c291cf630da111c223176a14fc5db42238dae230c29f8c0912ae2f5a10ec4bd249904d6305840d0c05046e40e92c91dd903f632380e5086a088c3238435092611b2034c3cb01aa1bec426909f00d207d4451844717e2158c09c406981aa03f40f883cb0df6427c0448fff06924bf49c3838106b607ac0ad828900d21ac49dd8565233e0bcc7d38cfb09360eec23786b10d7e21c43d3887301aa113435b80af0352068409a84eb09da006c3058601099e)))) (q (q (ReplayFast.packedGroup 6 0x30e86c800b00d6434c0f180c30e561c7c24590c302120c12061d0d9001601ac86983af0196030c7468109020e430c826829f0536437486089550c6e11349058dc9074641f47c493cf042a45e2061c06b21a6030c08590d508fa078c07487990e361c9410088030966113499991d08f33078c886406b8216435423e81e30f321ffc3fe871f0f9e1fa4394806b2186040c08483051e7101ae08590d5053e0a6c860888f1e72433c3f68da70a3a14840c2806b2045223e07f8e8d03c6042c86a90cf0082113c0b1839f046a0f141328aec8f33078c08590d501d212cc391c44f219d002e08590d521b2002c79c80ff0206040474690c30e46122c8698a9f219d1c8e746904d021643540f180e90007017c3ff87fb0e3e003c00180768917042c86a866721ba372c86d400b8216435486c847d03c603a4045800b1faa01840e287330909002e08590d521b211f4074800b209a041c746805f09164bb472d90228a673a3401d805f2186042c86a847d03c603a40688453087e12cc751828b0ff6246486092ed24260cfc811400b8116042c86a90d908fa078c068848b0f8e003c02f800100163a3408490c30a66434c229843f085a0a3c145862120fa500c860453380be3a348fa841121b5122e0f1810b21aa03a4242c7fb065712cc167c45d219d093e7c486cf21a5078e86d81e307d22a9486e90cf021643541fc8e8d0212199c86141e38216435486883eb219d07765a68734821703a4082810b1e723a3401d81e300ee226c0ee90dd0222430c0858e8d020a3ce40f191df180600ec074807707d22a920f1c1dd21ba042c0f1889b07d22a9486d41e383ba4374087904d09161c74394871b0eaa042c746810f209a041479c8111218603440f18f89031e093c765907d2182484c10a832b281a4cac81141e383c6435c38e87290e361f540ee90dd02163a340828f39021e413408890c3019e0b3c24290d1219e224c86c86cf26463b2c29946cf830a06248118125124d18ce72f90228bfb51e46e4828b0a6741f427acec5218112168fa83af0e461e6438e872903ba43740858e8d021e41340828f390222430c20484c1097a30744aa90c11d9646140c2836f2a650b3e38e872902163a340828f390222430c869848521a20b3c2048c1d219e115c9eb90171b920a2c2df907d286e4302167d0d3090a0b3c868448583c6435c38d87d503ba43742be84ef09090b3e86981e30e421db438e872902163a34087904d020a3ce408890c309ea0b3c2b5896d05964f5c86744f589ea433a167d0d703ba4374a278aa5066a17f43678b7b0a122e020f1c1dd21ba042c746810f209a041479c81112186128407480cb0a0a122c0f18f89059e101c29990d3219e2a946de8e8108ae3074011801112162dda299c0e90942044486181051e72043c826810b1d1a077486e85050916078c7c492f3059d078e390876d0e3a1ca438d805f1bbe37840c7824f1cda0e8c0f281e31d9641f42a282bf21823b1493c945b21a5122e0df84858de64362167d0d103ba4374067871b0de6436424392091fa907760858e8d020a3ce401d80e903ba226c03b81dd21a2122424590d90222430c14f810b1d1a017c0828f390116043c82680e90e360b3c39981bb204507760ee90d709164364867811121860a7c0858e8d00be041479c803b021e413406980cf080e0f7c9b891f507361474869848508ae223c21590230fde0b3c39891df09eb0b249eb448b821e41340df81051e72042c746848b01d20444861829f00be3a2c38f90db060a226c5a8925d1f610c168868e8c83bb433c08890c3053e042c746805f020a3ce401d808b021e413407483fb071e1c6c0ee90d9091606fc39941dd81d2044408581051e72043c82690cf1d1a00ec1fd838f03ba1c74394871f00be430c06980d1059e408c0c481bb09ea3b2c052820b1d16434c860844d1f121224297921328060164868833b0c7218cc6d683af1bea22342e842cf8e3a1ca438d90cf0222430c14f810b1d1a017c0828f390076022c087904d01d20b3c39981bd1faa04ac5a9845721a614cc1828183030a3b2c19f90c096a7029c052828b030a515c86042cf819e03440658489090a434486990950a66066490341dd8e461e6438e87290e3e430c14f8e8d00be246483e824f1b924c8c1478f8908ae06140c482cf21a6408c0ee81251d16397c24590d896a3022c746803b123236ea5a6c1bb037a2d1e8118b459cb63f522d9c5b326892d0e34c8882966b1bdc8d04781858e08b44398b3510f908be164822f0f0115d675884250f1d15ce164822f1c4910a62ba85770ae610a22bacdf90aea4c225a0c6c722552cf698680289677072c0ff4b39845a0b1c42b8861166b1e343ce87c5052e3f0417d92d105c618c2599c0331236110a597c6ad0d912cb621a93250f652c9e955866496470ca43054b1f8d36207232dc2e1045a3f04164865a913f153c29f886b113e20640ed901a962f08b48904b138d3651fa588c0f326a109861309082960f14647e94b058a66373a580c39f08ae24cca8a80a48b87146425d841e8303170c0c04af780424e7a485c90b27f92bd60f880e695d7050c87a4ae18d2e2b82494c34912512b8e03c916c95c31b648949498920f3e743d646b58d5a241a19acc51066a341435a835919511ad65f686b51a7a2de42f2c2c90492) (q (ReplayFast.packedGroup 6 0x11401d800f20fa3a3490790c3057e02a2051c0a71f12002c82680a3019e06140c4848a814f042c86a80c321b2002c826857108fa078c074818f02a6433a005c0c321b2002406980cf01a245c40868f392186029c7c480c90eb20404145800b2182408c0e1822104fe063408c81668203032439580cf01a2034c8b88f39021643549e390ce8193033c06880d322e23ce408382651d19029e00480c9014e085c11c40a7819e034406991711e72041c746803b021a430c08590d503c603a448c907d202a0a3c38e8729059e029a064c10d2186033c06880d322e23ce40838e8d03c6042c86a8059123241f48679015051e4b549e340a38186147419880a3030a0cf400440a38216435406190d908fa00240f180e902023ce4098904d020e043474690c302ba04b47ea80a326a606f481140a38076017c0458759250a1c7c39680c9202a0af405141bd821a430c0838e8d03c6002c440412d825a4eba0aec0c321b200240e181c520463f54189941682a71174a928da68263030c86c81bf021643542b880e903ca030c86c81bf021643542b8847d1ced04261008556820300248db810b21aa030c86c8101209a15c407f8e8d03c603a47ea8e650ed61c7c4bf90ce818700240f1810b01d2042482681bd219e0574746897f0e361c843aa876d0186408c18281531e72042482680c32046061c7c480550012049c16181448187433c0f1810b02120574746897f0e361f1c161800921aa033c098817d1cbe030a0a9d0cf03c6042c084815d1d1a25fc38d87c70586413400490d5019e06240a9902321a604c40be851d0fd90c160f2856b240e14748db8169023e3f52161c185219e042c86a815d1d1a39ac1618f38837b06f48db8fd482a7063c0a9424f9176408a084d0cf0196034c068917d2186033c8b88f39020e3a34004868d0d26078c08590d501d2117408490231cd651e40c6828f1f1241f409380590f764cfc1cd85bf2a09042606780d101a645c479c810b21aa1174065917d2186041c74681e3001651e2061c51d0185002e00486910d1a1a4c068828b0015030e3f690d280170d04860400980120c1479c4009a19e030c06580d300120344005904d22fa430c0848e8d03c6042c86a910d28f21c6c147828b0f8e41f48608667280643743108637046a434a061c0cb01a60024068800b209a45f4861810b21aa030c22680090216435422990d30a5e10fa005d0cf02123a3400590d70076078c1c7872510061c74394810b21aa15e400480cf08ba369c54f83a3049d054e3678f888213042c86a848521a20424861866721ba054c86d44858016435c24290ce8917221c8114485820e413407f8f3903c6042c86a845d008e38743ff87cf29c5002e004800b02bb042c86a810902ba430a195c8b10789002e182800b0656434221fc98123d10cae79c8e8d021643540f190cf221a1c743e6803b08ba538a182c0090587040c861810b21aa0576333806b8de64372005c00901a6436c206946926e9002608590d501a64364004856d21ae002c86890db081a2a941f28e4f0bd5002e08590d521b212ac00590d3019e0344069810b21aa15c482691711e720434861806b051e0a2c83e90c11d8a030a035c0cf01a2034c08590d50ae241348b88f39020e3a3401d805f021a430c23e81e301d2217439587d90e3e40541618aaf0aa6203c867400b821643542b8904d021a430c06780d101a645c479c81071d1a11f40f183a508a6002c88a872b0e4e1f643e3857d0a9e10aa005c10b21aa114c0f180d1051e0a2c83e90c12806188421687eb0e3e0b2480a40098216435486c847d03c6002c86880091e7205748268107021a3a34861803b00d6434c2298533087e0af4751406b820e3a3401d810d218601ac08590d508fa078c074816309663a8c3fe89190e52217414584f482c7042c16790d482bb022c032810b21aa11f40f180e902ba003c242415d80d6042c86a847d03c6058c746810921860a6c860815d0ffe1ff43ec87e90e520c1486983a508a615f4499842b09f6408c28e8fd5067e060a182c10b21aa034431b82cf1b92500c83e415d83c6042c86a80e90966113422990db02ba434a0b1c10b21aa11f40f180e904ca1ffc195406ba1ba01ac8618109021a01940b1810b21aa11f40f180e90caa2a9c867426583c61c7c8864163a09a022c08590d503c6003c38d830480d7042c33390d48013002c86890d90216435408190c3001201ac061c66721b901ae86983a50202413408190c301fe3a34032810b21aa43640f1864d219e11f40208a9f089e3a8c3ff87fd259a09943e787e905360f1457682348013040482681bf0206430c032810b21aa11f40f180e900121c6c392871f0faa200c04780c30966199c860839b089a255486e4009820241340df81032186019408590d508fa078c074806b0966199c22690db21ba0574860808f00121f64061415d92aa36dc2f7909c8013040482680ff1d1a078c004838e8187078c08590d50206430c33390dd08fa03a4259844d1302040482681bf01fe3a3406980cf07a2219c27d85db1faa36dc860916b1046155c28e8d6f08861a5401986b302b901ae080904d01fe3a3408590d503c603a4001810321860a6c860829f21ba03fc746810b02c64352005d0d9001601ac86980c31e72040c24590c282c73b14867891902c5) (ReplayFast.packedGroup 6 0x12cc23e847f08f2436486e90d31cbe02642fe902321864234047904c808f435486d848f11190116867800102164a2c746807f1e7200ec075808b00be011c06290d50b221614247904d21b206fc02290d309060e7c22b8101204602540a387eb0fde1c7c398811f0e79051e8698009085614740e88886823f477c8ed8299057a039c97590c2820306245804045808e01148fa40c5808a011c000928b1d1a00e423c81e280ff00040049340808f00049458e8d21a2011c86a847b0072433a023d0cf02161644826858521b200049458e8d01e643441f7804100ee1c6c243811e808b144c08540398012042c2b581bd290e4ba44444009821615ac0c280091e7201540d481a3209a408c0dd90cf0072435407d81e50ed61c7ca4380451d1900e686780091e7206a482681a3204606ec0d6810b030a15ac00080391d1a010407981e50ed61c7c03b83e907f6226c86b848f098e11ac481403980123ce402a8001271243f486b90cf00123ce40d19023035a042c86883ed0072119c25d846b21a6473c86c853909de25ba01cc0091e72015400080b48013433c00480eb01da04047464009830a042c2b58001018a435c0048fd5008e43f401c910321aa43441f4847b02a5011e02381850ad600047468e6b21aa16448268e650ed61da438f8729221a029444d90db089a123c9604009818a435c08581850ad6000409192df21b201fc7468e6b21aa164482681bf03ca1dac38f800922190316062811fa6de3f52062c505008e0614085856b018a13cc27890d121b2047c0cf904d1cca1da439480a5089a115c84a90d2823f011c04d8185021615ac81181c1023e051c22680a50e4e1cb43aa876d02d2399428e904d03561634a6b920b08dd051e811811f0382042c6178047030a15ac6ef8de1028e0294393872d0eaa1db40b48e650a3a47448698a2f0a3e4bda0a3c45d08ae4354869858d116a4742062c10b0a0a30bc0238185029e1f6c39680c51b4e029486890d5089a115c86991d10a3a057481181c1028d05762478185000242540cf90d9209a0e240ae84c6829f0614085856b0e9e1db47698e652046067c82640c5873a0fb4023856b0e2e224c1ea83d10afa435486c85db018a1224869858d21ba4134750912521860a2c6db90c080fb4434075939680f73a3403d910d183a54dc9548f38802b1f5494683d1002a053a001c1bf01f61ffc40080030e3e1db4886807d273a25b479c82c120fa4aa486141bd8002113422e87831e71058e8818e8c80d72b3c919865500d50436278936b21b1042e1108e8d0216435408690d703ce06f486890cf248e058ca43872510062a7c0f1422183ce000488141bd821a435c08590d507e2079c0de833483cf043486b810b21aa0fa486d90cf248e099486881bd03ce088479c426588223a34a4387251006058c54f90d3112247442f8844d21ba11fc4444221821a491c86790db07d2435c08590d5044243442088e8d290e1c8440681630a21088686783e9021a435c08590d5078e203c20d87db101a14442bc856d209a43640e681a92871079e407804708ba0dd20dec4ef09e643649708fd482c715e42b6904d24224362086c10b21aa0004867810d02c611340de928b1d1906f60de8041290e1c743e694e3014e4342086c1e7089a04320f3c10b21aa433c0de800122063a3402094870e3a1f34a7183c321a20e7c0f1d1f521a506f600083eb07f2434401c8e8c82c7058c08590d5149e12ac52f4163a19e042c86a810d07d2029c868839d02c6059c74680411fd2521a0b3c0012515058e86780a721a2000422d845d089e3ce43ee80550f0641340c281a32046058c40f8e8c82c706ec07d8ddf290e1c6c39087550eda07942b890d925c23f5427c823d26a504c6a43844f073e3fa2086c10b1f5e4352085c0010216433c0869357098a328424981310b8a146a098d0d921a2435c1f684ef066904360858131019204320aec40b1d19043686b83e921a6000486d841708123a3408690d08263042c000848d0991043608690d909221322086c3a509de2524098904d0fba3ce2085c10b021a4344642812d9f62436a086c10b190a435c096904d219e491c1f6839d1292043486c84b5269504c61fa8130825b042c0964131a9b24432096d0d7219e491c8f587e325ba43648118fd509e2480c449410b889a43f474690cf0082042c09690d11136538c3e98725221a499479c412d880e123c7b7410ba19e43f4746800102164132086d35f21a20fb419a84f309de3f5486c81d71b7d042e079810b021a51cc44d410d81e6042c02080770e3a1f34a7183c321a20e6c9af410b80820fa4203807729c24342080d29d209903fe0a2812909c903a686b80c98826436a061c4990153195486e40a7881a436a051d3af1fa9023e23f847d21ba401c86c40458002207a005c001271e433c8118f89030e4b7c86c800b07d2105420790d5121a03ec2b88153001f4c9c79c400b8002021a004d0cf007601bc1f4889b07f247d486a935f1cb6434c18b9023030a2c02000c0011e7203fc74681032186030c86c800b209a042c86a81e301d2003c00490c0801f017c0df857108fa45ac047876d0e3e07a41668ad0801300240688221067609fa000c0c321b2002c826810b21aa15c423e81e301d2022c0b184b30ffa1fec40087290eda028c0f380a50002))) (q (ReplayFast.packedGroup 6 0x1ff439483a300d752dc79c40478026000c869800f21a20e9424087d70fb21ffc01c856b0b0a435407d844f096500e63e680091f12012c00190d3000200e486a8491098a113419540398f9a113c19540138026433c00190d30ad6161486a80411d1a106486d40138192433c1f4800321a6003c86883a50902435407d844f21b61064746948727aa1c6c38f87d50f8e1fb4216851d0c9e437424f81b900d5003e053849b07be0ec400484ea800700247c4814f001e41340018f39031e049c97980031e72003c82680091f12063c09390cf0096053c080844d200a3a3444d807c8007003c826803921b206fc009846721aa00e404681850026119c86a800f209a00e486c857108fa011c86880fb089a053c05191f50966103c0018e8c8073011c868800f209a053c0048f8923ea00e41f4840f081a22448118e8d11761474842920a811b003c82680fb21b2030c2b881e4808f00247c4800f209a02c481181870376046404680b3008e004c23390d5089a433c04c80011bbe3784075829903b2039a075c3eb08f60e7403280fb00961ccc950927f26a21cfc3e587d90aee04ec1e2825d04564fe2058c0b3002611a40a780b1034e1b842c382b68163000405880b38026119c86a90cf07d611ec007904d01f611340048f8921b2030c0df857103ca12cc0c387ff20461f6403f880e808f004c23390d5219e0fac23d800f209a03ec22680091f12125c21990d9018606fc2b881e5096606140c387fb2046121c7c18fd48027003c82690cf00123e24000801321aa03ec02380e308ee125c86c80c3037e15c40f28185030e36bc05990231d1a007ca43817d0e361474084404781d6004c86a800f209a053c0048f890146011c86891d123ea425428e840f204622ec7464047808e327474640478026435423d90cf073a019405180eb0a9a003c82680fb00123e2402584211bbe3784a4393d50e361f543aa880f0d4a011c2b58577056e408c04681190376061c442816926561c0c96584d105c216a491740478026435486794870e421db423d806501d6003c82680fb013200247c48001008e039c14c810d02a6408a086c08d0376061c58840eb801e413400990d501f6000486c81bf0ae2030c0f281850166008c22180091235030e867814f0ed61c7ca438e8d01860a9486840c38ece028c867876b0e3e521c74687d921b2003c826814f0012203c03f84870017002c7ea40a3a19e0fa41f591f521a1004e007904d0202053a007c14f0002004c79c800f091a119c086400f829e435400790d1014e47d2045c51d0895003e867800f1d1a521c38d87d50e3e03dc02f800104ba022c7ea812b0392056c811808d0146070c86c83690629028e23d809900024a8414c80c301cd022e23d814f00f6433c0078e8d290e1c6c946871f01ee017c00083ff21b2162415b831520460a6404681c1254101ee0048f89022a045c051400f801e004e0a780091f12004c811818d024e401403d83e923ea226a03dc009029e3e240099023031a049c8028e8d219e012c03e844d023d004e045814f00123e240958fd5022e004c86c81c500f6247414c812d21a2243427d929301d603bc74690c301e30e2c86d407b829e04ac7ea801321b207140048f89022e018404590cf0096000486a812701e206140b3847d21a212548fa8edb07d2103c206829924ce01ea0b3c3eb08f6058e1ff84fb0ea61f7c9bd412b82564eba0aec58d099102c672f801f0161054e58280230169053e00484ec828f00247c481c9039e093c826412d875e04b2094d4d900ed049e86a80091f12010c8678da70e561d0c09e80091f12045c08c8b46823f00247c49023031a3a340758001219e39ac10590d521ae1234086c5910991042e0048f89022e063c021874922a10406246800102023a3420a84c6820300247c480f302021c843b6810b030a063c6e08f388217123400084c90ad616140f281bf21b1040607980091f1200f4246800100ee0fa4263408f912649cca16407f89f62d12023c0091f12075c0e681d31faa413481181871cc9011620780868083521c9748a9e807347d4448826f081a4212004c10b008a00247ea803925ba209201cc08f21a2123c01c83df011e434402293ea8073023c86880338812436a004c08f21a2433c02290d70012042c2b5800100fe00cc0938129024a408c02381671d1a010401c90d5020201ec38d8721251a1db476992ff021a436425d858d0f0641348468f388203123c204888c8073059c746807f011e4344867803908fe3a0486e40478252049c019808f21a2433c02290d707d20fdc023407fa19e011486b800100fe0fa41fd816280ff0024080902300fe047c74680510289047e82690cf0012042c2b580c50e421db484692691e7101fe86780090216000408f90d90b1a43540de929d1d1a01fc9a08f38823f0404811804521ae042c2b584f107c24bfa080c0450202491c3f141018202436402290d709e2023c86890cf021615ac000904d0b2e047c74680c50e422034288411f80a24e22080c0450012394427240c580820e3a047d0cf008a435c004810b0ad60fb42728129011e3f54279923910161f5494684870afa3b4c86c863321a5023e02284e50252433c1ce90d707da4b74826894925be436203fc04521ae0ff4886872510061c843b6871d0e5203ac004810b0ad6) (q (ReplayFast.packedGroup 6 0x3c0e4800902b6182c2734015801641349d9800fa1a2002c82680011faa005400784fb09e6436486b875b030a4c9c79c9005024d003e00a800f00123e247ea81170006434c86883a509020194005904d0122012c2be80470e961fa4394915b085a1474310804921b21484811804f030a068479c8043014a03bc05587072186080c1388ba32181013e005904d038e0fa4aac817c80931bcc868800321a60e942408fd5001e012c1ec80470e961fa421685a722b615f41f4801500123e2408b8065012200046ef8de121ba0e5c2ef931b20fa01243838209009e148c811404f80ca000c869809100123e2408b83a500921c1c10184810fd210b4310833f0509011e00190d321a23f54007804b0afa0fa41d28481002a00247c4811700ca024400083ff1da64364811931b20fa0124023842d0fd61c241018207281a4302023c001012a45bc0018621008d012e0048f89022e000c86983a5090200043eb87db0fd21d3c21683ff1da6188486c9023012a45bc023c3970e760cfc3788af0802b00247c48e8d007a003c7ea81170006434c86883a50902002c82690cf1136058c02390d909e6435c2c4801521aa47ac28e915b0fd61f3c1e285bf21b6104c0084015801641340e6800321a61204a4380f70e364f543e382350fda193c28e93df21b9003e0048f891faa045c00190d321a21204005904d0002113400790d5219e115c79c80151136058c86c849102b9011e025937b0fb61f7c3a787250176361200ac0091f12045c00190d30902002c826804f1b5e0ea48f781852046435c0e083ed09e650b400a873e807316346504013a8460b6a007c0030e46434a005d0cf0026002c0468f39001e43542b8800321a601048ff4013801e002c86a857101f6000c869848300123e241f490cf00960e7c22782928017003c0df800321a600247c490cf0096002c009803907d210542038e8d21a203cc03b871f159d00e60048f89219e012c007800321a600e48118119030e1484037813c8073004c867800f037e000c86980091f12011c2b580751e7200e40798e8d009e508c0358902807300247c4800321a6003c0df90cf008e15ac03a8f39002600e47ea8db100bd01d622b886880bf15ac00580091f12433c025800321a6003c24181bf0a9a0244746805f16224a840c2871f1f0601dc29a889b09be4d7a01cc0470ad6002c0048f89219e012c00190d3001e120c0df80910002045c40d80392526061479c84fb21a244e49af40478026002c00190d3219e0e7c0048f890096003c24181bf0122000426184cb089a123c8688065008e4a8439a87cf0e520f0c1d1889b1b623ce2035c1a70ee5004e86b90cf0006434c0048f89001e01d4811808f0122120c0df800b00263a34035807f0a3a3e0c0c190db068e076c6d981b6811f000c8698091219e003c24181bf0016004c746839f07d2102c4a490d080ff000c8698091219e003c24181bf0016435c0098e8d0ade01fc405809307d2023c2884093a1ae01fc40580091f12000c869800f219e01d48118091090606fc00580131d1a15bc1cf800100d6024c2aa851110420fb43f490d10856025e24793048127073c2a6800309de505c868848f26be0f941d8941f0a6a0aa203fc00321a60244867800f090606fc00580131d1a0e7c00087d50f8e0804449842b0aaa4344226808f289901d608c81870a4250b4037c3950a05002e007800100ea01bc746808f00163dfc868400b801e0024277807f09f6002c86b408f8816105486884ef21ad01be03a800f00de00cc86884ef01d101be03780030002023c44d90db091e0f942f892c10bea43740038db905460a1c860408f8012433c007808f21a21e149af408f80123e2402580bd00ee1c6c14c800321a6120c00093d5090e176c7ea808f0152124c5938010811f000c86981cf1306051a03ac0bd00123e24867804b0006434c03a8fd5011e3a34049809721a2226c094409785320004247935f005e4e92049c0091f12433c025800321a6003c24183e900ee1c6c39087d5101a4dec868840721ae15bc288408f8006434c867839f001e023c1f4840b082a43444a490d6811f01d47ea80091f12023c08a81192976408a047c0751faa028c86191dd20fa030405e90cf001e06fc00190d300123e24000808f21820a8c10390dd11de4cbc782876d012a024c2b58f1503c9023e03a8fd50146430c14c90cf001e00247c4809703aa21bc86880a7011e03c486b40a780123e240c2818f0ee63ce2051c00105360a7c86090dd012e4cba03ad0cf00123e24007915100ea3a340858f39296e00247c481170006434c24183e90816058c86840758e9e1c843a6876b017a0a640048f89219e012c00781bf000201bc03b807511360fa424784cb0ad607a41b782c12756430a035c0091f12000c8698fd5022e52dc79c803988ae18c2007c00f029d004e02f83fb01e6499c062400fa1b2003c009803901460234035900c814743640098001040900e601c90d8811b00247c4818f024d011e07680f323fe3ce201cc00100721244009808d099500e600190d3001e434424083a50026433c0468039008e0f4c032809121aa03ec22781dd0bb600247c4804b0006434c14c865521ba127c3328621002216fc9df408da19e004c00190d3001e434424080091f1215ac2c290d501f6113c02084b31d1a) (ReplayFast.packedGroup 6 0x7f44ac85050a2e27c44b189f51d5a0f346ec4101821a04544fe810b140227e403a89eb0dee1aac4f786d505ca50d42d0810b14021a6445785050a2e27c44fa82471d5a040208ac10b14021bdc9f88657191600346078568821b27fc4f789d1059652bc7ad89b68217042c35b806900dd042e35b835900dd025e04b8360813b14246a992d30a9e134425284b102e20272084c8e709b2246c0488fc681eb03d44fe89f3128227c46f889f71fb61b4c34c89ef124626da07ac69901ea27c44e881090d56146466589f71fb613f436993f8821303d44f889f30d32042443a91311c3e27da084d107140103d64f789f3254a20d442b80b3895201ac338407b936e04244fe807b0c9a02cc18e89eb1e86210441a8e1b13a102ce0598eaf13e101ee2df80b313e204244fe80f513e61a64757835313da0d644f586ab136e0e04759892f0f5227e403d947e821302cca3889f0816716fc45780b313fa26dc07a89f313a20b2407d89f9095a19c442b88351eb627fc1a98fd919160dea07dc35b0a2a02ec7e98fe70ac60662059c5bf01f6274434c86f70d5604244fc80b3130a3f641a2899b13da151c36a8d591b1502ce4fc89ff01661c4c4f685470052266a084c5bf1fbe27d435281090c8e27fc32780410b7504264fa83cd13ee176c1f491450b7e43e47cd89ed2782266c0b08619207503ee07a89f2811f266c2a1808e80eb22bc2b580fb13fe01d42a285470a7e27cc080c99b02ea27da03ac9ef0d32274408486d500e903ee4fc86b30d32188436880fb020219341ac807b299a27ba084d181136d04064fc89ed0b461a641ac89ef020250fc8d7885110921f1442b8e3313a1040613989d081f727e44ff86d10d3216fc014899b0a8e20744188041292503de1b1806881eb0d4c4db80f506b227ac37d89fb13a2010407b89f124a227f4164824908e240aa07bc04113a208ec07a83590d5622bc1f480f713f214549108a471fa618642b1856105920d6c05d8ab501ce2b640888fe681ef27ec1df89ed0daa15148fe40f593f628041ac806881e3145c4f8407793ea1a84078818501ea01dc35d40f593ea1a844f988ab13f234bc35c80ef10f201ac45f40f193ea1a844f980e10d2e266c2a480f101ea27e469784ab1aa61ae44fb887310f6462c48d947f105e05144f68b610af503d64b2851301e7016407f40f193e6266c2a489f50d2e27c4254890910e621e4a3f871513da19c4035835313dd01de439881300ee27c407089f3115e27d44b28513295a491c92e80590d1627dc96c80631f5615347c389fe80ef27cc07888790e2a2324326807681e324244fa407793e612a435b867100d627bc07889ff0c9e27f4358835300ed03c61f4818511560dbc4328c6913f21afc077c54505dd03ae4f9864911ca27f434f80eb0d7221e438a89b7107627fc03c80ef13a24ee49d8864d094236a406f40ef93e603ac47289fd0d3e192441d89ff0d7221d434b899b018e27dc36980ed8a862072075c50511ca192469784bb08ea4c9ca7d40e98d564882064c68b0d26137437540c5971a2a12061ca5b230e26ca060c91912a101063728040817b245485240bb83ee07bc1ad8e0901cd02ce4768fb9283102c696193db02b102ae322940e81534ff47bb8b48814f06cc47d9422814b4c3c174868b087901fe1ad807e814715146874097897e493204ac4a10842488a049c54f09a21492048c055024a068c0a2408f9be227da046c249000501de500806f0d2e27b44e8835906b627ac03482e513f616b403f89ff28ce01dc4949109236a01649b4407f8b5a191495992130bad01be4fa8a010d4201bc500407b8a8e266c29f89f70ad601dc45789d1167a05d403d89ed13fe280403f89ef011a27ec713930113f902364f689d1136e1b941638e2480ff24a44fd8573136d01ee2a3899b0a7e27dc457807702ea01ec4948359158e27ea03dc9f50d4201ba03bc9f31fb615144ca89f880eb0d8c4f6406f93de48944e8406b859a26da032d2fb1ffd017e7618263223d013e3038ec280971cdc03c4049839650e2023c69b02a9011634d822d0eea087c8dc403d8c9e0b342e9403385a608ec01e8045008e012440a803305960b2459b4049807a0114023804904760b4c194908f059a35fc5d640499afe2c72023c6e5008b241411d82d30652423c020c9e313f608b44e4403d85a608ec5ba891500670ca4847401583da004e15c8994801f096c3589100801754f4178941c80134e4431d4003a19e00041f480091f120054746803d001e000c869813100664352000c013008a435402090cf002a3a34005904d00020fec97790d68027011486a800f00820f7c01180091f120054746800b209a011c5f4910d01ea3ce400990c2808f000c8698047219e0e7c0048f89002a3a3401e871d0f9a0caa023c04521aa003c0008096808b000c86990cf073e005474680f707f2113c45895048083433c00a8e8d001e000c869848f0936435486c83f9290e010419a871b0a9e2a5a00ac14f001e0004022400f808e0054005904d001e072400190d300024ebc095801f025e1d6c0fd902321b214f42c891e70a4240342898a42802b002c826800f0392000c86980091f12061400a8e8d007a011c03d812b02b6408c02485890b22436486a900d0386148407b87568093002c826800106b207fa023c00b209a))))) (q (q (q (ReplayFast.packedGroup 6 0x3dc0558329022e0d8c08c411b9ad6282a08cc06f1ad601bc50289b9059a3db4214867f2085045e03792bd1ad60bd450182dd0d66254a055c06f257a02ac6b58359140502ae37d80aa81ef01bc95e8a2706c635ac50940ef8d7e03bc439887910fa1e7438a87c500de4af46bf8a251ad60bd4508867f069a278c51b8e331315027601f806f00ce141435f887301ee141435f887310f620bc04e40f7906a40ac74f89e481df298c13d8a60807f141435f822710e621ec417803f013b028c03c8a61102601bc282809d0212191c5358d5324a6469a04ec69714aa04fc2a2904110aa2c4c68b81db14d60eac512403f844e01bc1188873014601bc03386970a0a00fc04e8a63144e51fc569853f0251027628280a300ce00fc0378957137500fe03788731d3e03dc4eb89e500de21cc74f887b105e21e438a88130d2e0b144ee803f13b628c442a854d13be19cc09f403f821200fc4ef82fd0139019e051808f00ce16d428286570d62045c0778134822f01bc40a86b1014616d432b8135048a141403386a10d7221c43d38873102643cc4e986b100de16d41b183111dfa350c6f18421234e2712077c24500de1a8435c88710f4e43cc5088359146e10bc4e440678146144c28286b101de293c2558df90d7e21e443d8715105e019c54840ef9916186c52e86d31a1d028e28280ef14ca01bc08b8a630146293c4728a6128fa08c44e140a394ca1b44051411781de01bc53285050d3e492c327887310f220d438a8705022e2984a7f89dc81df141435086b910e61ebc424811901de01bc08d853f0a8e049c08f8a57134a326c46c84d908424edc29d8a1d02be24b208fc505023203bc35086b910f21c54037811b0a7e151c09386d710e61e744388513163604ac096811f005226bc1ac8999275a268208fc6b910f21c544398a272a16192408f412d825a00a451393ed140504b64d793ed133904ae1708b1b15a647e4094c137123629b2093c5130a0a296453789b112362cf409b8ad31451046e03785051a2e262c09b86d30da2246c53740ef8d421ae42a2806f01de0dbc4c5801906c6189a077c54510e62c4c0778a3b06a628a2077c8790e2a1c14439864f27d2234407741198a0a1a8408c86b910f620bc43c87150a8a1ac4033801906c6189c90041198a0a1a8435c88730a26046435086b910e601bc08d8a7d1d3e279a08dc6d100de1a8435c887110e61a5c08d811f28fe2b4c44b853f026e168c48d8a6a823f01bc41a8a251eb226ea08dc06f0d7221cc34b811b0052543474f89ac8237278c14a94d5240104663ce86970a2623944c98a59044e1b44a86806f134a00a495e8a1c822f14145278a650c92239441d8a62822b126ca36410da9d601bc0868a5f14d2288c53a931309a209da086d4eb1936046a080ca73144a29542a288b281ff2d748a192310ac6253c09c40f5931249bc32489290b9603ae276901f01fd01be03b806f00d627ec49480930a0a49bc059c0f309d9024e037807700d627ec4e8807b14021aac4db82c90c923d844fe89f5129a27c41e686fb1256503c4f686d51252266c04989f90a8e12b46c58dfb21de3792049c5151e360e4c895407b80de01dc03589fb0c921beca0789ed0daa2744494899b089a1a5c07594510d7e21cc3d793812a1a27dc4fc84d91cba0d647e289ff153227aa037c06f0126253403d409380d627ec03b86491ec227f44f788af136e0b34049851515fa13944ac84ed09ba0dac02c814506d24ca2049c9f500ee27c403589fb0c9227e42568e350b0219c44ff885710be0424409882f012627da03bc07700f701ac4fd407780ee280435580b3129a488403d89f109863ebc4fa914527f627f203dc94d00f502ce03b8a010c26183405989fd136e0d4c1b189eb00030c7c8258249000102ce07a89f300ee280430989f109521834059810106b2412c1ae835b13fa27c44db86ab115e27d48a283cd021a4c3c8738559055a2d5a080c101136d04360ec835906b6412c873855922ca2d5a059c60d13fa26dc12489eb06b2183430989f113de02cc42c883700f227f44ff84ff13e903d64f980771402184c4f889b701ea04064f7814d016503d603b8a010b9e43e403b8a010c1a184c39b83591c2e26dc4fe89eb0492173c4f986ab020227fc07a864f0b4e145476a89f8820301dc50089b70c1a27f430989f10e6e0d644f582490b9e172c355829d01ea145426193350e5d03d64f689f11d2a130c7cd8ccb133627dc9e081611caa40941fd902681e3136429b891b23163fb2047c60f217d01ee356860d244227c449085ad0c1a130c71385d50e6e0c0492e8dbc80eb1834597406b8216280445786ab00f601d407a810d00d6535c078808f068e332c7e984410ac2158c99480d10cbe25148bb85bd1c1503c60858515140101ae0858a010a2a042c50089ef020201ac07841018da627dc3558cca81e3042c50086990db2256c3e284a106ee076c7f340758216280437b86ab13f201d4a1a89f90216280437b86ab13de1a6428280f1030a040428b89f31f5e27c44fa85450c020454518854d0a9e19cc4fb4115877e1514414882b105a20d43f387e10e2a171c231840509d214c2078c10b14021a6407889f9133627bc3fb8505095a3ab42c189d08203043408a89fd021628044fc80750dee27bc34c92fd020227b41a3899b0fee) (q (ReplayFast.packedGroup 6 0x16b42ae8df10e16198c37c88c123e638243588081292e005c4bd90fd224a0294187836b06c624445449069225a3cf456b83111c221b842e78aa112322dd48888b80814b004c05b8017802600542d686b10abd00562ae93cf00261c2c00a80a501764f0c0a2805109b2005c2fd40bb814a005400980b792f6136400bc0130e16198c2ae86f911821ac404094971f8a07449a48199174e2ae200ac55d0df2004c460870b0cc60daca4b8363002a066470489111e7a51948f940158aba0bfc9e483308027246c26c8013046e005c9e180150d561a5200ac0150026157429a862f002e020411b93cf028a235401940158aba020400985c5270626543458fc5282a037c0194013802e005417f88b5016e12dc009868b1f8a11940e88337131d02de00b801505fe02dc4ca8493002502de17f855d0d162ae429a4013802619944ca4017802a22d417f80810aba1be400b868b0c5614d47e2848d034a119487d86ef0266131a00bc0150aba004c4ca84d90a6a3f140d2859b0c5e4cc200ad4970aba1be448d801703e6067c7e285390d16004c1798014802f491c2ae80170d1614d44488689123602dc6f8929d01021644191851301e213dc74b8aa11499005e0408013132a005c38881090cc902de2ae891b06d60d8c4c783308103525c0409051010215741a980b7017626543b7868b06ba316429a817b131e374c59940bb817602dc2ae8dd30dde1c4205dc08118b102de17f80810aba0d6462c8111019a02dc2e28324816f0294040855d18b2374c814835906a61bbc4268d430c5e02ea052c55d0ec102062ae835906a6039406980e301020bfc24684b70926029484340818df2159407180d301ca15741ac835303ea156c84380b7091a125463282f30b2a1a2c47b8381070a00c400f82591c5e02046d1813f0181036e83a907107de39d205dc2f108890286050854909520efc46d84630cfa1fcc4188924817302ec8df859c81571ba431e40a3881a1d7a04ec6210d3629c406284d12725025628285130a2e00fc53c80ab012a296c518882d0e2a29e44f482ab139d025604e8095007e145c46b806f014629fc5a488e50c9202a48da89e9150608742098227139e488c8b185e50592125c04d8a17052e0d7c3c784251455028e28b8513012a027403780ab007e29e453385050b7e1a640518a710da6134429f891524f208f436c84a108421e949f182fb026e227a051c109150a159c014806f14560b8426c85bf13d22ac448a8ab323c614ec42591a2813b02542898517007e29e40518a85013a28ac3398a710da614fc05c80db2a3629fa06dc03f0a2e144c53c8095013a28ac3398a7113d214fc36980a3150a01bc4e782c90089027601f851701462a142898a7901b6108407b8a71013a01ba07bc0ab0a26145c01f8a7914ce134429f823d01df1a6c03740db807e145c0518a850156144c53c85050ec229c429f80b901b6296c5188829162601ba06dc6d50a2e00fc323846d082621ac85f869914fd02e628b803f14ce1344055851314f2141440c882f1462296c3238524814702ac04a85130a2e00fc53c8a670a0a188436880a308421d8453880c509a214fc01489e9145602e44278827103220bc5a185250c9229fa05cc53f0da223b454188e514fe2d0c199914f1022193441488a70a49028e04a8517007e299c2898a790146036c4278819234e29c4339891b026e02e2051c06f0d361b4405585130a2e00fc53c85050145036e28b803f11b22a0c31088e514fe4fcc55880950a0a0a52055c095007e145c533851314f215342a78a7109b219cc198876100de330c5158421013a2a14055854514b6246c09b80b911b22a0c4728a7f156627a205cc06f113228aa055c03f0a2e144c53c80950a9a299c2a78a7100de19cc515809d150a0cc40af8ab117f1027636a869b0662057c26c86e714b6151444192b11259025601f85170a26025404e80ab0a9a01bc3b08a7f0d320a0448a80b9123610ec09b8a8505f61b443cf40b993d226cc03787610842136434c828114f2296c05c852d0fea218c078875c8157027426c803f0a2e025453f86990a260a0453c850501562a1406d8a5b29fa030c05c92171b8a399c6e340db88a2246a055ca7f0d321b4440e922d123604dc037891505f5028e90b8a5a813b00fc28b8a71007e145c4d9851314f2299c268854f012a29fc34c9289145614144298066812b00fc28b8513050229e45338505013a29c436984d10a9e01bc34d921714b61b4c11e809524f1027601f85170a260a0448d8137013a20a4417879d00de1a6c17d822700f25014542409d9236136401f85170a260a0453c8505013a462c03780f1028a1a6c2a68125146214ec52d842111ca2a0c0638ed11509027648d84d9007e145c28982810a0a264c03c8a83150a02745158943084223644228e3700dd027648d813709b20a044d98a7900de4b3c0cb806786a628f201fc5130a0a00fc52f86a111e621cc43c88710e2a019c53b80db0b4e384c125806f0942028c04e8a72814710842899223112e294c511842727d229a49db89aa80cf1414289803f00ce29cc52f88f310e601bc04ece9f13c1019e28285130a2e00fc52f88f310e61e7403c86450b5e023c113829d0b5e02ac03783291ad6233408b403f8a2e14140518067007e027407786450b5e0a7435f88730f3a) (ReplayFast.packedGroup 6 0x3b40c48a251c4e1934076860d0da215ac0c68001095a02a450e84c30a8a1e1a0c6c94d01d9062607686f713aa048441a885702fa4944000417d895a19c4164806282f305e4510853f02fa0624512417d82f2288450f854f09a2188407688b70b02205c0008a1d0c264f4c8b68da3121505e650f817909be03b449a817c83132754893806e83073194222417982f203b44a6817d8b0200020bcc9d5144a03b435585db0dee3f243528621048605e4037823309b23c3c49a80010b760f348568623211105e62108a2500de08cc327896682433d6c03140ed94561a5c50f86a102f22894090801314421aec43a9131143a03b44cf892913aa4dcc50c40ed945604840098a210d2e287c35086bb10ea53ac0764121943e05e4512806f02f628ac0b882271446048474c417982f228aa0bdc0950a3505e6037881513a904be52e8543134d003609789e50d5a018c37280010dfa05e47ac8e230b8e279c33e8683077e276c28a922109da00346428a47026e0f7c13c82f90c12128491688570c8e19a4326817b1f7d05e603186e502f220f20bdc69b2532427ca74881c82f31e9495e89d50f8a0d4c95f89d6825f018c3728001205620cc41e87b90f4a27742f392bd13a60d8c4ea400180de00440978a4b0b5e00045268aa3000229340bc87a510fa290435d4179800229346b58a07025e292c95e82f5143619ec1a68a2d02522762089d22d10ea247c17a4001825e292c0bc800100de1a6c0bd8a07069a286c17089d9002216bc3228063132208b47e082c9069222cc3d089a30f223bfc2a19121147e044c521417b80de04bc525806313b217945248651002100060bd812f149600443288a4905fa0004031417b80de28b450389d900c60d8c66d8a1a825f04bc503817b00c627649dc88570f3a1d94037412f825e05ee0bd8010825f018c4ec82c9025e05e49dc88570f1a1e74424801102fa29243068f0d145a0b4c6f4885b00de08b47e08b39052e1a0c22c417d93b2018c9dc88610f8a215c42488ed14360d348048a2c82f704bc326864f1c4e2922097c06f149a05e45be801102f6188452688bd025e290c29f8541148a28fc37c892920fe368451680190fca276450d9301149104be0098a450a8a514c51f8c6f025e2a820bdca4d134601bc008817b0a8e150c5228013148505ee0bc8d0f15c214141138171a4de0382031c0e7027a018c4e085450a82271c6f889c480c704f435586f701ce01bc01f89c9114a05c428a801300c6152c2b18561213e26d402093291376034417091772892537c2cf85a1139a50a432b89ca82e304f4073806f007e22944e385470a7e265c4e28b3509b226ec4da804102ea0b844e691e30f620cb209ec9cf00de00fc4e480411afd039e07c850500de039c36289ce81f304f4073c6f7007e272407389c100de03e44e59251137e0efc0209244827b00fc4e480e700de273c692822701ae0ca475a8def1be6025430f40e780de00fc4e480e70da619fc36889c5139a322c4da8f071395039e037803f13920104755403f827a270c07389cf0d4200fc4b294ad026e1aec347887315421e7411382fb00dd04f601f80e7139e1a5c4e189bf0c0a242443a80130df227143699131138204f46d0854b1a1d04f607389cf137e18144e186a10279039e01f80e702cb1464a0840e780de1a6c0b289cb007e004c4e280e7138215044e184d10da61aac45289bf09521454031854d102e27342d7864526aa083c11e416581d200fa073c03f01ce03a44e540e7807e229409889bf0c92176c45180c18c9204c406086ab0a2a3c6c03182790ac2158c25f80f501ce0da418f41318c2624bc9e993190b8500fe4e1803f0d5625344df89c7095a01bc34d8e63138a1e54098803f129a1aac4df89c7095a01bc34d8e63138a1e544e5858100f2273201fcb31139e00fc11389cf00de1afc090c8730f3a048201fc0e1007e49ba09ec06f139e26ec56a866d044e04dc20080e0824338c4276803f807e146a07cc9c3089a176c07c85150a2e180a07cc171089a168435286991142271c2a28165248e271436984d10a9e3d8c456812d027a4d54776862d047a0f0407c829f1032082496981210376108a0b8c6ab0b7e176c91086190026271426888a50d561454031854d102e273435281698d56145403185630a9a150436986f70d32176c7b188630c5a08f438a82dd0842113c27289650cd20ecc347814d0c9a190c20d82b12259059e02092bc82c7089c570407d801a090201dc03b00f9057e729834e82bb1914596415b9c9216ca0acc6a1157505563448b148277038c09d4039821e00e20a9ccc119b1003632c800c829f511c7a9414d80a2510a0a3d367210904f62a2886a827703948cf41338c9200ca098c60d25c903a630680e8825f089c084412d89562b02095c349132104a635d887310f21e3438a8127a34a087c9bb407f86a601fa08fc795154104662d7864500463eac03c921311d603942214117822e08cc16582970d36046417d818f032a52aa08cc7a50f3a1b643de81930805045e119869b0f1e1e4c3c8922d0f820bec17a84030cfe064436c4111862a3bf439c4109a48e4cf448d40f78e82238a060d4b7065e021a05dc269257902de1189398814b46d4194821081030b34a004017877e08c47ae9432802b1834a7c4013923615743b08013002a))) (q (ReplayFast.packedGroup 6 0x9842b78579100a102485b41638476018c0329082823b1bfc9288063247e283c53a85e513c102de94584ec809b0d2437f932c802f018c2768017023a1bfc35686c90c1a21fc308893d062e04dc0378335247e01340b18a0b14c20b7c05b83ef07f60fe4858935f2169013608e86ff0d5a1b24037860d0099058e7428e7d07da0fdc73f935f1d05047691f8163129a04720d5c05105a9058e0378a0b14c6058c53041a780de241c006418b8b9e1862097c001150e0014a518778823b48fc19a8a6314160924825812f12fa0472097d23f1416298c12484d320960cd403b893d02a23e3c7c883f71f1504ae49e84ec802f396400b812f0c22298a00bce59247e005c7ec812b0c92062a026c2310099062e0378a0b13ba2984a728a64802f0cd4097923f14c618340378a0b149e005c530412f825e48fc50585e513b9058e12482df0d4e168471188330f4e0c0a097ce59247e176c825923f184a09242ed812f0c2631ac91f8c25045e2eca097c349066a50c403b811d9f0a3a52085d04b011901de8748e8f07f60fd486f406b8dc60f7a026c22d17fd012e03586d1009a012c28280770d0a05c41138ae11a5d01de03586d1009a012c282807700023174037816302e101de03b852b00d61b44026804b0a0a042c09f94990d4232fc6c1897119cd042e1138ae10fa2526203bc52b00d61b44025850502e2089c570807681ff2b844ff40c186a603fa035c9ff045229bc369804b11c10136025850509da04dc404806a8097047400980c1009601342a0850514b2168c276813702161ddc03140c180960474060874705120002025c505023a03040978747060e1adc7bb817122da012c272900304261c045918018825f01342a09445009a1504282811d018204bc0b884ed044e04dc03b8d6b05f61e9443e86bb0d421a7c657896119ce35d2097c04d0a822952026c505023a030435b804d246e0062026c11d018201343a3812f075a1aec439883514de048492b404d825e0eb453791730d7621cc34b850510e21af441a9493009a168c424812100d62314528889705c611541de412f825e29ac1d686bb10e61e742828171044e13b409b82fb00ed04be060811d0a0a1adc3a3812f1eee05c402584e5128a084c3808b22825f00442858d72818303042df818b023a04bc350850b0d7621cc41a81ab036e524c11381a7027d06de6b4852b15dd06ae2858543035635a42958d448357150c35086bb10e620d42859493044e04fc2958a42825f062c09740c1831614140d581b715fe2c0c2a080c115e506de2a485431aaa03046b941ab83160474282850b0d4206ac09f822709da04dc3fc8f3b0d7506ae06081a78a5600420c5c013023b14140d3811d248e128a08ec1a70a0a08a408e86a100de13b409b86bb10e61e7417d822702e2062c7d641a7834e141452f86a10d7621cc276879d026e01bc01481a98f5a288a0d3c5050d6e14fc92390988343194c2704197a5fa191c2c78282832b420c5ab82610a1e202c3ea857d1171064e2f8936b0b89064648c84f7137d063e1248cb282fb2c941658b6682f34db4595417384be39f20b4d04920aa097c82f40fd979201a45e740f3a7a20f3a055c1731de2390c32380aa81df06b49a040eb8d5a493a060d10901e649ba025cc850c9213b45ac81ad2659003607780eb0002012c5118013144253ac07688b70a2a287c7e984d100de15342b180fd143a32149b580c1144a00340b48233238a28a42a194db133e0b7c9948369140505a6323804b144603b437b86ab0b7e00343af8a2712723c1c16f8a0281fb2884a758541239212a411e8a2926aa108432687b3144a47144ea40eb8096288c0098a2101da1bdc45b8165128214645128a27143e13443528b070a9a028450e91c902d228a2050c52b25fa13b425d82d71411012e50f80ef0096189c07e899f0a8e03b437b86ab01d600044a68a250142018a075c5071b1502860258a2901fa267c2a3817c809703b40258e59012a03b40258e590a0a03f44cf85470dee1aac00084ad217e289434c80a11b162874a758e07191610dc9af8a1f0742289a025c04b02f2289432285af01fa03aa025c04b143a03b40bc8a250c26000425680fd0dee14140638a2100f24bf450f85e311f9012e0768179144a184c00084ad0ad61134261804b0d8e37b40c8404b81da05e451286130096063a0c8c0fd133e03b40bc8a250c2600042b5844d098612b43068a270a8e1bdc35585051b16287c99a83cd1bf5063e2b580ed02f22894309844d0986000425680630c1a289c07e899f0dee1aac3668ee714320c74501911304923a520c4c095248d05e6076817900c61844513818904a653aa0c4c69901fa267c2a3831b27f105e634c80fd133e151c07686f70d5600040508a1d031205e46c541898c8e000407694eb1916287c4518a270a0e0f346ff86c71bd50286000869901fa267c05089d482fb1d1403741798a0e287a07eca1f0312000428384ad02fa289c1e680ed0dee1aac4958179145203bc2b580fd143a130c2a28dfd1b1503f600084ad0ad6398c07e8a20831305f45138179145203b40c48a1d1fb2439450c8a2513aa01bc165818d84664e120c4c17d144e03b44a68a2500c6275470d826d055505f60768179145201bc37b925101da1944512800113aa3a7c42b817c82f306240bc8a268313) (q (ReplayFast.packedGroup 6 0x3b2003c14b142e045c4d98045147a1bec09e88c1000e043452d4007827a011451e86fb0cae23042a68117136601bc1758c8b000e09ac538842126ca150c0b08528821b15340378549021a29e40098a710a4e299a086c5490daa1a6c255923d1f2a04340c387b722ad04f6037814b142e0b7c09e414b808a0d6451e4117808a28f41ac8116827b2a0ca76813c822f01bc50b89e9022e04be54185e5139d045e4f48067001a011451e86fb11ae16d446086b1022e3ffc39c84971df9045e03781f10cb604f2033c04500cd039e0228a3d0a9215144d98f9b14f1020695e800c808b0114542814b14e21b4c037808114fe039c4f489150596045c2ba89b306ca03b2073c08114fe0114542814b14e21b4c037869b14b6320c09780c5110625ac408864d0c9e1be45418a67170e24fa040c045150a01bc4f48081001a2b6c4e7408193d2052c53886d300de0dbc34d808114b639a40a58a710a7e150c53c816d136502064f4806f06de1a6c0a58a710da61504734404581022a0c073806f0d36052c5388c830da6011453f891527f101164e7814b01ce320c0378a710da60b3402289e88103052c0738c8300de1a6c53886d314b61fc442b814d14fe058c307813d010200020b1c14d217e29fa0a6c06f0296039c6418a710da60532073c0e7001a01bc4f482cb06e21ef43ce8073257a04dc11384011229039e0738347029629c4369806f06de1a6c46b816314fe16bc9fe91b5065227a411382cb035209ac13e91b9128a14fc04a920d14f2065c00041a98596037c32683d682c7039c3238347029629c40b1853f266229e20b1c14b02c629c2073c14b14e226cc2a186d300de0dbc0d28a7f13d2039c5ba8044834b052c53889b30a86058e369806f029b3b7c4e7414b802605260bd9246828b08b44e74131812a13b2097ca5b14f215145428a6702f6491c04e412da62e03c63fc8a9a81df12ec28a84e30b0a192425f84b7120603bc09680a901e22252096c64908e6016430e925d274201647bb8141034a4b643dd89750bde037a095c6b30d29047636887f0821b1a6436c410188ce253a07dc69b24d503563238378816f145400540b38a2e002a058c0690b7e029e35b803280db191c2368475015e01b200ec01d24550266710812c80e701bc3d6800c80e306a4037402b864e07f48338dd501aa408200bc02d0056005a036c0990499018631e92550c81009617a806e802f00dc3d1814480174aec1c080170dfe139434586c909b601b4012800b01d6130c09580608017002c2768143069252248018017026e491c038923f00da009482580730cba0104037810d020101ce005806d005201c400584e509da050c1a49489200648fc82582432979005e03686ff09ca2534012812b09b6005c000407189ca08ec00586ff0d161b242e791ca80c300440c982788017002c030805305a901860058071129a0182038c8c3001601b401286ff0002005c030c87f09d9005e03a83e328b1002e95d806106fe005c91f86ab2642018c72c85c51c920d4c0058261035613b2005c1150be2002a030d2bb06fe01b427284d91dd648fc030825515ee13b2030c06d09ca136490384db09ba029c37f801700c248fc85d8063016e0982030c06126d501b695d83810dfe1674036905d004a131c0688017247e3574095807100d63d2c031807300ea096c0598260814f4b9c27640738dfe01b482e80252576005c91f8d5d025601c40358f4b00c6139411d84d91ade098482583531dfa192c1c1407189da050c01280c080db253411d807300da1bfc00b923f257601c44a08063014e0dfc13040a7a47e412a039c6ff00e616740a6855905a101b603683b1295901ce4a6807309d901b64a086ff00d901ce0fa92bb072248fc37f801700e22504031814d062e2bdc43f825904c2391c0308fb111f101b603083e7097223e2012c06f0dfe4aec012806d125e0e3497e837880db0094039806d0dfe139416a868b003a1b2407d861880e700940fa914324620d24a4a8f9b014e074c1ad819880e31e5c85d859880db0094937823b1b4619247cd92bb25ce48fc32490f902621cdc37f80751146385c0318ab71f760e34875859d0bfe0004097807680cb1aac1d940618936201430891f0804b00942768af700c243dc02c926e80c30094276887f00ca01040008af7002e48fc961812b190a018c036806123ea4d7c2374061847e43bca138260804b13b400b83490dfe4cb47ec806500c6047401280110a0e29cc9b08a76804b047409b923f25761bfc8d08f71128a080c00b834901624cb47ec80650256018c11d801100820b7c3548fcf1d0a3f5c030814b02921e843cd800d10721e9c012807113c62b6c53e4071a5623914403807100e61a6c2d286bd1dee171c93f8a770d020fbc2a88500823b04dc37f8349265a3f64031923f277a0bec3d088391422524c50a406580c6005c37f923f129a494427684e5248e04dc26780651fb2468467d811d02c61a6c35482df1fae1e843cd88390f9206dc53d9493150106de16f86870b4e29f208ec22d04624ef460c8aad182d01964a684e50d261a2c27686ff24a2321416a81ab003a0eec032811c82c7284477a8a1280cb48fc961823b15ee09640db8163008201920dbc063002e4aec1c89205283a0982032c017247e2bdc12c86ff0d924b0c03180650ea2) (ReplayFast.packedGroup 6 0x4b420a6cb491541037616f86a31ad6089c07080dd0801052e369938a811b0c8404641478cf60bd480840ed80b22b92049c09302ce03b206bc36301ad047e27b890311fd035e037809710e61e742d68aa1044e4af435b80ec812f1aec35f869d0d421a7c02580d7012e31b46358147023d025e35d86bf00961a7435b814b012e0d6401981479c1216d400992b3028e41fc48991b4828f195c3d98147062226f204bc6bf0096035c35d8d830a0a1a7c3508171012e30020a5c6bb0d7e1a7c350814b1d6e35f20a5c0d70d7e1a1408fc6bf0096023c3b840d78b7e0d640534097844e044c42c878f0d6e19142d7810d024e025c08f814b0ba2187403f8b6d12264cc204bc2270226216406f864d26ee19ac0868149023e16bc32292b32a1e089c35b85d10c3a0fa4084925d00c2035c2a1835902f2025c546414b844e09ac96c805906b20a444b28178821b0ad4089864d0f1e043208fc6b7023e543c0a6850d095a05849d882cb06b2052c36a836316b5052e256850d06b2058416593b1113a343c54685450a7e05f40ba80f4823f1acc0a5850d095a058435f93b1059621e438a866906b22dcc368864f1a1e2dc429f85ad023e03d20a5c14b01c21004052c3590149058628693fe829b16bc550814b8d66089c0a4853f0f2a01120a4cae10cea19fc956410d821a037a0a2c0df0c3d04f689f93f5229102360468a82825f4cb430c41218d8e13da074c10101d229aa08bc88b236503a607480b7008a0fa48a28f1b1466297453683cd05a601144e282cd0dee0fa408b85050bba4f447544117968244ba080c06f13be04047fe8a328203002c28a8a6902020b244e24101808a12b4119867110ae20d43c683cb024240ac148869314de29b4135867881f70b2c5da40c785c2519a04ec0a508010116063809d01ae011469040d7813a03ec03780d7018e04044df822d1ad60d8c6554101806603d408080e124ba0eb407082270d7621cc3c6829104d63eac1b18018820323940808227045a01e408b410191ca11346b583a702020d8c64f410d84d62c5a080c1290d761e0408b40fb813a2f9407a83ad22f5035e063806f000200cc07d810d01c201e407a88e5022e035c605938d1811035e11680d70201045e5ce938d1735043607d8c0d19fa3484165934f0aea01e46cf40fb844e03ec6068cfd1a424af416587a10aea1e4438a81271b3d03ee11380fb01ae2f5a07dc0fb0203337c1d6922481f7089c06b409d80de031c04e8d4700220d4c67180fb01ae089c07091b50c92100432985af09c1035e17080d681f70b84008892901c2089c06bc2f50f4a21f41d686ba813b03ec849809d06b20d4c08b80d711ca24a4080810d044e08b403c8b9715262d545b2898c821b04346b587a5076e04ba06bc0d7044e04346b587a5163204be43b86d8822f0eb435d88730f3a043411380e100f214aa086d2bd1ad63242080cbc524b604dc098409d86b22e7c60682c9013a2a0c03f8d9f15ba0d4c67e40fb81f630345cf8d9905922b9c1358e9f0ef6099c1228359199a2af49b08d9f0cae0f6c9be40fb81f61bb46bf40fb9732301c1168d6b06b23322073c07b18f1031e00086f7129a145c928800b018e310c59f82cd01cd031e28b800b018e03d69e5937917c9031e28b800b1466253437b92510a2e002c06386ab295e03d46048d950efa3d6c5738e230c9a366c135859f0dea190c15084e481eb145ca57894d0dee494400580c720de29aa063c0c71651039e2fb94af1885031e5cc8b9b031a2daa062c0e115c631bc55040c391ba3444146908e8183015c080409fa36a185a04ecccd173e1794606402580de257c012408d998a02345ca4081a57a323c0468b5e800f019c0a48007150a019c53c808114b61514037809d14cd02060338045147a02040228a3d13d21bec0338007150a29fc04f91a1001a15cc4e7409f834a29fa040c17b01e9019e04f80670186001c00980c514b626cc2a48a8501021b4403780c70182169c5418993000212a407d845e8183027c03380c3000e004c0628a7114b626cc2a48a850da2011451e806f14ce13440608965000212a422f87f310860d6450b40c18026019c003809f0182030c4f480c5010201bc72681451e61031e0038067013e004c06080c3018a296c4d9854901022a1453f89150b4611847988e4d018d03063298448813f004c0338007150a011451e809b09d604dc1a98ab1034d026e0fa83490d161a4c31f809b11f60d4c46f409b89ba07d41a480c109c606c41a9818080cf001c542806f00ce27a404d8a7f06ca027a04dc045147a019c1a48ab680cf001c542809b01da011451e8345156e29fc033806f13d2245417d87a11072048204dc01300ce27a4329806f1366001c5428a7102c2150ca3087b10f6a48b43b182fb0336245404d94e680cf001c542806f026e442453f8067001a245c4f440c7877e2594526409f922e0032040c0810f364ac4086806f05c2001c542832d13d10206113806f010201bc1138045147a43fc1a68a16800f04f4113806f025e0034170809f000e29fc32280c714b6039c037812f001a1b5458f40c7822e001c53f80c714e2052c3d28117136604bc006854300de1b5434d86d8829704f4113806f025e020209ec00700f229fa097c00714fe011451e806f069a285c4f4807f025d001e003810d80ce)))) (q (q (ReplayFast.packedGroup 6 0x141c5c781df0a8e43b416687c10f861c54417866f27ee15fa01ec4ad03be151c34d94b902fa24da00ac175002a2e5c037803d0eca301201ec0b31a321e743de92be802b02cc0bc8101002a346c5b58c4302ea0d8ca7c860d1a3a17945f2401582f201141f48101007a05d41b180b3002a176c0b1861929f1058e01e804502c6151c0ef81870d360474537803d02ea01140b181df030e1e7487f818b844e01e20b1c4ad02c50056256801502c73b9c59f401583be29b400a8b9902c6301a00ac0b30029061e3de837282eb05e401e83630166309c64f8cc7169e43b43de87c102ea1c54664894d000213a45e24179807a0d8c0598179030e327c1db8cc7199a1efc8764187830e02cc05380dd00dd061e0bc80b3007a348463c8d9303be058c606417d8a0e35e20bcc03d06c602cc0be8c431a4205e464f417d808a05f41db8cc7199a077c0c0c4ad0a1a13320bec045016601bc0be80a71b26077c2568f3f261105f606e8b9e807b0d8c0598abf159a00f4587817981ba029a01ec363159a2a4c01e8abf02022c243288b0b0bca2aa201ec0b315be2a4c5668b0d007a2c2c0808015161105d611893a681f344f475f83ef228d02ce1ac806900161454534800b01660004282806f135228342a380f9095a05d42a6857b10521e743b289de82eb002c282854701f21a6c2e283530c9a53ac3ba89de82e318749fe416d855e4d6a096c49d26b104a616693a71dbe1ef442b942b0ce1042e2ed810a82434e8c2c941118a2a00a2087c011000d04369dc821f224103fe116810c81fb187405440d98026029a051c6450b5e028a063c2ed263d030e32285c0817b035c604405d82522ed201ccc25186621b48ab401180260062007c3530016145c74d838124320174007803f06b200440c581e08023412c1c28918801f003c02e800b01664dd401c80111d360484180400f8016145c2e2805d06b202241c092190016162c0078fff093a441412d916128960df437d86190dc2173c0c840ada91a26fa007c5c5220a017400780d30cc9017602e85c506b21984a25838118b2486410c81f7020e043c2f9809b80c63ebc941911680bb002c2c4838100ba1bec35a81cb001e03fc0fd405d8016003c0f885890f12481a007c6fb00ba1ac41ad85b511820d6432b83530702026c06980690432003c55a9034801f3bf4297800e81371ac437d865706a63c8c46085b506b604447ff407f91ba030c7978f4480bb017403f809b015a004c11d80bc815b01fc02e8616813701fc1ac832480ff002c02e83810b924862034c013000d017632281e08027004c034809b125201fc05686491e9a2a840d0805c815b01fc034809b125202866d192e7221101fe1ac807e812703b4275407f86a601a403c8069014216bc03f809b0126008449486b727fa18749b481308143026c034807f2a1e16bc35b80a127fa43d402c80570c3a13b42099162814301a42d7809327ce1a5204dc09300d2004c37d80e106a60d6404d86450b5e23ac792819d23ee489c7d5409b86a60d6404480ad00d203840498013018e0d240fa8f9f013647dc05040c7809601a4009835319f60d6407082270172031c90040b98ff2415c56440ad80260d4c03480e12a2e49747d58cfb015a111c0b640ad86b2004c03480e106a6545c92e8fab1b460d240498da5109a173c4788cff15ca138c02581708143213487a85cd09d62ef44544093817202b403480a101c2024c009834906a63e7c1ae8dd1129e49d205cc0690142038492e80690142004c1a980b91f56012c34580e1044e38e409640b980d20284a8b80e0815b01a405080e1012607d434593a309d5028e35b861d0ba1028603480930d621a2449480a10c921adc2e885d70f160b6430e40a18d661bec0498069265a036437d835b06ba1bc49d4409380d2024c03c8da301421a2c8c18fe2814301a437d80930c8a472a049c04b0d3a028404992008143012c3448069002630545508137044e4c5c947892918e1024e35986b100261b4c36893e129de34a46cd85e5173901a61ac80690142024c00994c1015a04dc05140ad81421adc0bd84ec8147012c6878ccf1e224a7a049c09306921bec97e82ba8143024ca4a801305760d741ad8353033204e471480ad1fd5024e1ac817506a6022407e83530126004c37d82bb0c8e0284358817d014602e2050c513014105d607e83530126004c37d83dd00d2004c7d6809307d201143698cd7293103f61a9801301260d6403481750a562be465f80fc82eb012c1ac801301260fa402286d300d232fc7d6920081fb52a4a4c409386a6004c049806901fa335c0bc86ba81274a5435b80931a9a1dfc11d80412179024e07e86fb0d6624ac94a8011012617744744093869a025c439879d0d6e141404940fd86b20d4c009806902ea195ca60864d030203f40c681870e190636a4d8a14830f1a5c13991af0cee012c90040fd8d6e526c07e4181802601a49bf86a300961ae40bcc17910e505d603486b1252a004c37d893f06a616dc65f817d048a012c0c0937f0d7221cc4388c8102e9060602594a9197e48020bec4d51e4d05e600689ad0d2e4e0453541758d2e31cc5619381187103fe32591ca818f1a5c35086a3086203fc64780c7178505c635b8cbc8027491c35b801302f505b60258d0e82cf08346da40998132533a0b1c7652812) (q (ReplayFast.packedGroup 6 0x1824037403b8d2e32fc35c887310ea1e740a58070805f006c0874017802e3e9401d4017828600dc00d86df007600bc0448016807702544a24037807600fc01b80bf1f4a4684275868f09ba011401486e9079101162758693017e08741a392b5015e540425a81b502de057c0ff4037807600fc05f8fa5031205040a18045128a2bac01b80290872088c721918e808b050c05f8fa5068e00d40228b5904fa02ac0634045868e068c0638028807f00ec1a3874712ca12eca69814100da0244063403b803600ec00380110c8e00fc23a801b0022191c009802b09ca0b5434780a7203e13b2015c011002600aa01fc01b000e004404a803e8057104c85f802a807f139426e868f09da191c7d2805501061dcc1e4865729f500ee314852a803700ec00d803f008a00cca90801d097a12d48d8403f808a00fa01dc045007600fe4a68329007d00ee00d8045097612f41f480332a4224d411d8033030a0b4c2268b3516761bdc02381ad00de018c006804101ee02ec01d8f2c808f1b84480846b11be4f92022c8d300d100fe472801b029e104c27280c924dd006e01f801b04a6246c052801b04a6011201fc01b0d661e5200dc05d008e00fc00d80511eee2394324922329f6112c072807b28be0274275860b07060ca204ecda309c61acc3dd407b8c923ddc8da84011692138202ec05100af19242d84051807e0112023c03f264e458c022c359006500fe00d9521126a136c01f8051264e207c819846e807f24d426d8517007e107c20d8611100a171201fc01b007e24d428b86af0d26518c236846f0db64c9c07583b3083500fe1ac8045007e015435983290066027447280c915c9011600d84eb0d161a3c349813303f100fe8b18032803700fc3238475264e01141ac801a808b191c23684392a4224d428b868f121e011ca14401b807e191c236843908ea3e9400d84eb00aa0b9c02290c90c7a048c1948154808b10e43238fa5008a18d4095401b807e191c236843908ea4c9c34794290036138c02e401b8c8e11d47d2807b00ae006c1098b2280f71a3c8da8032807f01ec04f84eb0d165484276864708da18e431b8475264e0d3496d8e4b236a04d401f82f6813f13aca9086471f4a11d404f801b0066015c200409f84362c8a03dc64708da18e47d2847508724c9c02a807b09ca24d4173803f083a4b6c04f407b8c8e11d402a846d0c7218dc7d28439086a4c9c27190f529f6086c78994cb0c1501764878047825a107a022c693119e312a01fc40724f5006602387370032194c023804500ba089c35b807b231602e401f407b81b2011c022801100f6543c2d786450036246c04cc21500c101ee00c93a3008d017602380010a1601ec113811a80a7123c03540458032011c06c86b7014242fc30e90bf064a11340008f8d008a23fc27b856b01de16142ff8591129603e44b9949f0f5500c62dc848f130d006600c80d9002200c443284c30d6e000485f8ee1064a014a018c0d90022006435b8001064e00c426190bf1dc2014e49e805d09ed00c606c80110c8a16bc00c80470d6e42fc0298021006200d410a82170c3a051403085ef0685014e06c8011217e017435b83270c8a16bca878019008e00041dc80990d16136c87a806100a6028c854811f068e0aca04cc047230608e200cc0d90d6e03f406c801101523e3406c801926f901767c69334808f03640708f4d1d3a4f4a022c001064a146c47f403f800e349403740198c8a056c0b64015807e28cc00c8015020229aa00ac0190016018c022801500ba29a42a280fb0002129c0378a0d089a026426186c71c0e011c4ef409980321bfc022810b0d6a29b202ec0b70031005600c800b0a2a0052026c4f70001005600c86ff002a01348d08a50809b294400c8015009a3f6400c810118e633dc5cc8d9715b6301a022c0fb0002006400a805d06921bfc0b5834d063a0d5c04c85db008a4cb405984c3239650c42e784f707c622441f280350046039406992fb04ae02d448c8c55170502ce1a486ff265a033405981388133005400c805d02d60c7437f8357001614141a68349008a4cb43068d5f18ea33e434d86d50132363c0668355027101160228a6a8167040c174405d946600fe01f806e808b040400c4043846204a201fc36f0032277c080803f14d628344ac82cb008629bc3288a6d0bca018a021c01913be005431087190222003201fc043007e2e62021c043008a29a427488570f3a32e41b1800c808703a400cc0690066039c02e80690166011407a8015000e01a400c809710e6037443c87150d2e0614338938d02c212a425780bd0f3a1e3414b811d05f6010c38740dd800e01a400c809710fa1f1468f8d09181502ce00380b30029017600380ff02c601745a780dd167d017600380ff00d2017464f8fb710e61e740348c430eca2f9202ec00702c603fc00a80c5044e049c3518d6b00b9049e00a8007018a089c61381130f1e21640938bc482c701a401940ff93be001c034816300d200cc0038c4301fe2daa0b1c033012e21e438a88730f1a062c09340fb87d20112059c2270189019e25a9502807b12a40004015807a00540748066807b0eb40598a33244a277a00ac015016628ca00aca69002a2afc6338045095a141c07d85aa802b005453489a90a8e077c02284ad030200f40b185ab059a0b2c5944163895a) (ReplayFast.packedGroup 6 0x3c0718517002a13ac4c7802923ea126c02a806c802b001c005801101c6145c37f84db002623d400a936b17a24cb401b4015800e319402a400f800e002c0b58517007e001c0058517002202dc4c886ff25e2130c32489010476010401380710026011400a8125001d009e003800b0a2e02dc00892f100d64f1403680791a6e01a48594011800e002c28b80b70692009c0b5803b0d8650c400880e306a24bc401fcab5005300fc0149174807f00fc76780011db100a68c480691dd10046003805b12ee002c01d86c3004e05ac1a480110052045c1a98b4b06b608ec27191012a6a018a014c0070022002c28b8349007650c4361802702d62f4408a8ae88023001c4268977001600ec361802702d60d2405b86ff265a19145a485d5005200447cf8ae509c6237c0d8405b870200ea02ac0791a6e0194041403f80ca019c8b4403b800e4864013c0070692002c28b80b70dfe0024013812f0985009e003800b0a2e0d24a1886ff0d8e002402691f507ca4dd41f1806d0f0a009c97d8398804f001c28b804d23ea067c013803e806b001c73986b4806342cc03490aa805f452460e919900e900ae003894d0985006e00d8006801f370c00a40098c1a1844356800b016e1b1c010800925e243bc11d800f00e2004c0468088801f002c05b80091cce184487786ff0d8e1ab43068021001e0e641a48653068a18ec978802f01a2034c082847300564c3c9f882430bd2022c8d48695067a00ea015c00b0d8e02dc30880091cce43bc35686ff0c1a008411d800f0c760e641a28349005e041423980d30ca63fec97885db05fa00ac03f822500b604dc2718f3d011a25d400189190c42059c5908907163900be97880310476132c24693c500762b14020802f00d2426a007d1e122c23e9a004c009006a003a01fc4e3033e01dc01f40358c22002c363860d004201348fa800908de49947378054801300d4308860d0042002c36380b70dfe01342fc804d23ea00248e5846d00d64bec04d40358c221834010800b0d8e1bfc06580d101a6013455291f507be01ac01a83492396020403d846f0366192ca069454811b18942f640899232018a013c02f00ca2b12010c00b0d8e02dc37f8151264e3a6c49e808707161cdc042863b019e034c1cc8021003e472c1a2827509d6489c7be801300fe2aac18c9193004d00c601884c280eb01d4760407d80fa3e5a041d03d233a14848ca408183d62bd203bc077229501f671680691f3101ee1cc86e10206002203cceef1dc6398203bd1530a4240ba03ac06722a901c6248919280db004c01f400187d60002034c3ef0001019e1f9800080cb0fe40004061895a000202ec51d02fd005629d801480ab18440c9405180362cd2025c64902421762023c6af200a1b2201cd327010e24f40838033819e06ba00cd0630d8e41ca00bc0db00010046355819d0305001e00880068027136400a401180221adc00980390d66005c01986450b5e2a84028925d25b21e54030401780261adc01980390032005c008805128a6046201cc0130032005c00886b7009600e4a298119006500e602586b70026004401986450b5e01e4113925d25b201bc084806080330064008801700261adc019950f0c8a030c03c804702f600e200cc0110026006435b80a30065005e00c80110d6e004c0198079044e018c037811310b21e3c08685af002e01540a44017802e05c202acd0709b2460c96c80df0c9a19ac54a82cd0a922f8200cc05500321adc15d803280ab005c00c80110d6e187c03e401981ae006404780108097005c00c401181b2019402e8055044e004435987950096005403380f10022035c04b88730f3a051c00a8879107e0bec09b8965000201a42a08af31ad213fc57d4069802a1b4c835406780de0ed40a4406580a2004202ac6b700aa04fa02ec01100ba0314a45814c80bb1acc00986b701ae0ca40648092808f05dc02340518026014202ac649002e135a028c0170c921adc7f283670002035c451861d065204f2023c34711e24d32022c91b002900fe29a801480770cc400a4039802e465c80180350b7a026201bc00126060c02017d13d226e1484816402da26642e41478f668057392c30a92ae8037145495d800b063e1aac37e801b005600dc495402b80361bf4075895d00c9006e031800b05a64aec18f836b005a00ac37e86b7004a006c00080eb098212e40178369000212e4260836b0ad625a48e38194806f38241848db8805f34ac128894680374aec005831f061a006a016c02d1d364a744b2402d9cb23f9c20b952f09d900ae11d802d0056009498c8fe6805b39648f2800b04760b4c0b2800124ba1bf403a838701ee03ca015c6fd00ea05948a2402584f2106c000401b80ee420c5ab8a8b214e0fb40b94017802e145c005801b12b1005e0b1802f0a0a001c00d88e502a61ae443987af0f3a19240168017006e062400a8013002200ac19380792a6211b41138421004a056401c808114c500be324801709ca13b416a868f203d00b601686db01a900b64b282d900aa144c16a8017806e005c28984bb24622a7200bc131003600bc323884d064e087400b802d028605047218067006a4c841538095007600cc472953107ce2dd47f7808c807700dc09b8189002a006c058803f0d0a00ea01fc01b002e00b409b88e5029a054c35d822710e6))) (q (ReplayFast.packedGroup 5 0x14400780770995005e01e805300c2063c6b34009801200b49938005002e162c01994c6802f00749938005001201d460a8036801300b404a893c800b00740118005005a007402a809500860344069825b07ca002403c804d002e43bc0368919183a01642e5805d26d1002601680050086034412d8003012a034c1f280cf003a0154031805f150e002430c840109d601f402685ff11ea3c62021c005003a412c0168095008a017c73783e300c6010c0048619221201342ff815d099501160168055012a0c5c03583e3009a005c87784cb0926013c0364005803a012401a8023000a00d411d804380c64e4448c40058046034c03c806301a600b404a8e6f07be01bc0678055008a013400b84eb0da6041403888f5000a010c4d54079804600b402a8095062e21fc1ef804d002e43bc48c806c804700b402a8095296e24f40438085200a005406780d3003e008c01092f51efa011c237926115964bf40454049805a0254547804880d700b404a8af704aa0344072806b09960132024c02d003a025402f804900f617e402690ef008308ec0208079211d01262d6804927f9017e016809509863ebc010401d803a00b2027c07f0006017c02785e12485014e05684c30041011e03088ca8087010c029402f8c921862004c009005d001e023800680ff002451c407b801253e40034079801203da028c051000d01de004836c80eb002436e407180124082036c0092a6501a62e2800680cf00241a540658dee001a02ec6c1000d016e357800680ab00240fe405380122682025c009146901263068006807f002418f403b8d8e001a01bc6cb000d00c600482d2805b4aec003402ba432001a013d145000d008600480f7258d006601688c6802f001c28280170d8e0064738806920c1007628a8006802b24f402240119e423dea002c0051e3a01a4707400f800e1aac09d400b8c3208ec02090a48013001c0058517001e002401080070022003c0058009241a145c49e8fcc8023001c005800f00120e2c3638011016e1bfc02483988013001c0058517002a011400780090d8e004405b8353228a0d6430c804d00fa412c01586491ebe4bc400184eb2212100402e80630d1e23ac0608f19150d0056003800f0012002c36380110a2e02dc18b8af7003a0f8c695804d002a211c04440159276001a007c0070016145c007893d200a0ce439b84eb0d1e17540208001a15642e400090b2801f001c005800f0d864862007c007016e002c28b801102d6003c1a2802700a6130c025823b00820052013c03f0052038c8fa849b00da4f1402a400f86a6003a00ac0311d0d003e003816b001e04ec003800b0022) (q (ReplayFast.packedGroup 3 0x9c00783df1b720c2c92e80311c8d0006001801b00c600ec03282fd264e3a6c0038339002a021c49e952b010a1cdc01c80cf003e4bd40ab8011061a05a40378001003208c4023916300e1003e330849b00d1002e1868002801300fc00140058006009401d8028800700b404a800306c6006c032800f002e013400484c3000a002c033932c802f00140134009801e000c1b4801b009a130c00280090015003e00d8039004500267bb800300b62d24a10945f24ba03244a989311895000e0018005806a00c40204003805a025400e80050986008400b904b00050016002801d001200ac005802f00ae003c4bc804c801f) (ReplayFast.packedGroup 2 0x240018001026e13941b180730f3a1ef4037800d00c6006c00992bf009614fc7ca400389da000604a800300c600ec00d8001098643bc0028593061a08eca9a40058006006c87780630076016c271800b01da54d2000c0030002018c01d805b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38956 : (runProg 6 (evenMask 217) (s38956,get4 s38956 0) p38956).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4029 := (m.poolC true [11, 50] [2] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6505 := (m.poolC false [23, 34] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [57] 0 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h52 h54 h56 h64 h76 h84 h86 h90 h95 h98 h106 h107 h110 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s38956 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3692,(R (R Z7270 u52 52) u98 98),(R u1 Z3 1)⟩,⟨(R Z810 u76 76),(R (R (R Z4797 u12 12) u76 76) u90 90),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1842 u52 52),(R (R Z5280 u86 86) u107 107),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2660,(R Z6647 u52 52),Z2660,Z2660⟩⟩,⟨⟨(R Z189 u76 76),Z3868,Z7495,(R Z189 u76 76)⟩,⟨(R Z1072 u86 86),(R (R Z4894 u12 12) u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u7 Z1990 7),(R Z5401 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2945 57),Z6800,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4206 u86 86),(R Z7646 u28 28),(R u71 Z362 71)⟩,⟨Z1361,(R Z5022 u107 107),Z1361,Z1361⟩,⟨Z2210,Z5568,Z2210,Z2210⟩,⟨(R u126 Z3306 126),(R Z6893 u98 98),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z650,Z4655,Z7819,Z650⟩,⟨(R u95 Z1638 95),(R Z5136 u84 84),(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R Z2479 u64 64),(R Z5800 u107 107),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3515,Z7075,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3752,(R Z7318 u52 52),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),(R (R Z4818 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,(R Z5314 u90 90),Z1871,Z1871⟩,⟨Z2719,(R Z6729 u52 52),Z2719,Z2719⟩⟩,⟨⟨Z267,(R (R (R Z3977 u12 12) u76 76) u84 84),(R Z7527 u28 28),Z267⟩,⟨(R u7 Z1141 7),(R Z4922 u86 86),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2030,Z5436,Z2030,Z2030⟩,⟨(R u57 Z3021 57),Z6822,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z404 1),Z4316,(R Z7705 u98 98),(R u1 Z404 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5059 u84 84) u86 86),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2310,Z5630,Z2310,Z2310⟩,⟨Z3355,(R Z6930 u52 52),Z3355,Z3355⟩⟩,⟨⟨Z680,(R (R Z4738 u12 12) u76 76),Z680,Z680⟩,⟨(R u1 Z1668 1),(R Z5172 u84 84),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2509 57),Z5839,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3568,(R Z7136 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3786,Z7398,(R u1 Z39 1)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R (R Z4840 u12 12) u76 76) u107 107),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1914,(R (R Z5343 u90 90) u107 107),Z1914,Z1914⟩,⟨(R Z2770 u125 125),Z6753,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z312 7),(R (R (R Z4014 u12 12) u76 76) u107 107),(R Z7568 u28 28),(R u7 Z312 7)⟩,⟨Z1187,(R Z4945 u90 90),Z1187,Z1187⟩,⟨Z2074,(R Z5476 u107 107),Z2074,Z2074⟩,⟨Z3105,(R (R Z6846 u28 28) u52 52),Z3105,Z3105⟩⟩,⟨⟨(R u106 Z473 106),Z4403,(R Z7748 u28 28),(R u106 Z473 106)⟩,⟨Z1490,(R (R Z5081 u84 84) u90 90),Z1490,Z1490⟩,⟨(R u62 Z2356 62),(R Z5678 u107 107),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3413,Z6978,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1731,(R Z5211 u86 86),Z1731,Z1731⟩,⟨(R (R Z2581 u52 52) u54 54),Z6073,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3617,Z7181,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3832,(R (R Z7445 u28 28) u98 98),(R u7 (R u1 Z99 1) 7)⟩,⟨Z973,(R (R (R Z4870 u12 12) u76 76) u107 107),Z973,Z973⟩,⟨(R Z1949 u54 54),(R Z5367 u90 90),(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R u127 Z2868 127),(R Z6777 u52 52),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z330 71),Z4103,(R Z7607 u98 98),(R u71 Z330 71)⟩,⟨(R u57 Z1242 57),Z4984,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2128 121),(R Z5523 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z6871,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨Z609,(R Z4520 u107 107),(R Z7797 u98 98),Z609⟩,⟨(R u95 Z1591 95),(R Z5107 u84 84),(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨(R u127 Z2435 127),Z5728,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3455,Z7018,Z3455,Z3455⟩⟩,⟨⟨Z778,(R (R (R Z4777 u12 12) u76 76) u86 86),Z778,Z778⟩,⟨Z1814,(R Z5236 u86 86),Z1814,Z1814⟩,⟨Z2632,(R Z6411 u28 28),Z2632,Z2632⟩,⟨Z3654,(R Z7238 u28 28),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3722,(R Z7276 u52 52),(R u1 Z7 1)⟩,⟨(R u1 Z819 1),(R (R Z4802 u12 12) u76 76),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1850,(R Z5287 u86 86),Z1850,Z1850⟩,⟨Z2664,Z6713,Z2664,Z2664⟩⟩,⟨⟨Z194,Z3876,Z7505,Z194⟩,⟨Z1077,(R (R Z4905 u84 84) u90 90),Z1077,Z1077⟩,⟨(R u7 Z1996 7),(R Z5413 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2955 121),Z6806,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4226 u86 86),(R Z7662 u98 98),(R u71 Z366 71)⟩,⟨(R u95 Z1368 95),Z5030,(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨Z2248,Z5601,Z2248,Z2248⟩,⟨Z3321,Z6897,Z3321,Z3321⟩⟩,⟨⟨Z654,Z4675,(R Z7825 u52 52),Z654⟩,⟨(R u95 Z1642 95),(R Z5143 u84 84),(R u95 Z1642 95),(R u95 Z1642 95)⟩,⟨Z2487,(R Z5809 u107 107),Z2487,Z2487⟩,⟨Z3522,(R Z7097 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3759,(R Z7333 u28 28),(R u65 Z27 65)⟩,⟨Z871,(R (R Z4822 u12 12) u76 76),Z871,Z871⟩,⟨Z1883,(R Z5320 u90 90),Z1883,Z1883⟩,⟨(R Z2743 u54 54),Z6734,(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨Z271,(R (R (R Z3984 u12 12) u76 76) u86 86),(R Z7541 u98 98),Z271⟩,⟨(R u71 Z1161 71),(R Z4929 u86 86),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u56 Z2042 56),(R Z5445 u107 107),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u57 Z3034 57),Z6832,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4336 u107 107),Z7713,(R u65 Z422 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5065 u84 84) u86 86),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2319,Z5636,Z2319,Z2319⟩,⟨Z3373,Z6942,Z3373,Z3373⟩⟩,⟨⟨Z689,(R (R Z4743 u12 12) u76 76),Z689,Z689⟩,⟨(R u1 Z1675 1),(R (R Z5193 u86 86) u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2522 57),Z5858,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3574,Z7153,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3803,(R Z7409 u52 52),(R u1 Z43 1)⟩,⟨Z926,(R (R Z4844 u12 12) u76 76),Z926,Z926⟩,⟨Z1922,(R Z5347 u90 90),Z1922,Z1922⟩,⟨(R u126 Z2815 126),Z6758,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4020 u12 12) u76 76),Z7584,(R u7 Z317 7)⟩,⟨(R u56 Z1195 56),Z4955,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R Z2080 u120 120),Z5482,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z3118 u122 122),(R Z6858 u98 98),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z509,Z4426,(R (R Z7752 u28 28) u52 52),Z509⟩,⟨(R u126 Z1542 126),(R Z5090 u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 Z2368 62),Z5687,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3422,Z6985,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1767,(R Z5216 u86 86),Z1767,Z1767⟩,⟨Z2587,Z6149,Z2587,Z2587⟩,⟨Z3627,Z7202,Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3839,(R Z7461 u98 98),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z4876 u12 12) u76 76),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1960,(R (R Z5383 u90 90) u107 107),Z1960,Z1960⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z6783 u28 28),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z334,(R (R Z4122 u84 84) u86 86),Z7614,Z334⟩,⟨(R u121 Z1276 121),Z4994,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u122 122),Z5534,(R (R u106 (R Z2186 u98 98) 106) u122 122),(R (R u106 (R Z2186 u98 98) 106) u122 122)⟩,⟨(R u127 (R u95 Z3246 95) 127),(R Z6876 u52 52),(R u127 (R u95 Z3246 95) 127),(R u127 (R u95 Z3246 95) 127)⟩⟩,⟨⟨Z621,Z4548,(R (R Z7801 u52 52) u98 98),Z621⟩,⟨(R u127 (R u95 Z1597 95) 127),(R (R Z5118 u84 84) u107 107),(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R Z2449 u107 107),Z5734,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3470,(R Z7032 u52 52),Z3470,Z3470⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z4782 u12 12) u76 76) u86 86),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1818,(R Z5243 u86 86),Z1818,Z1818⟩,⟨Z2640,(R Z6525 u52 52),Z2640,Z2640⟩,⟨Z3663,Z7245,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3733,(R Z7288 u52 52),(R u1 Z14 1)⟩,⟨(R u1 Z827 1),(R (R Z4807 u12 12) u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1854,(R Z5293 u86 86),Z1854,Z1854⟩,⟨Z2700,Z6717,Z2700,Z2700⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3881,Z7515,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4910 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2012 71),Z5423,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2962 121),Z6811,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4266 u90 90),(R (R Z7689 u28 28) u98 98),(R u71 Z370 71)⟩,⟨(R u95 Z1378 95),Z5036,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z5618 u107 107),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3328,(R Z6909 u98 98),Z3328,Z3328⟩⟩,⟨⟨Z665,Z4703,Z7829,Z665⟩,⟨Z1649,(R (R Z5159 u84 84) u107 107),Z1649,Z1649⟩,⟨Z2498,Z5819,Z2498,Z2498⟩,⟨Z3531,Z7103,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,(R Z7359 u28 28),(R u65 Z31 65)⟩,⟨Z879,(R (R (R Z4829 u12 12) u76 76) u107 107),Z879,Z879⟩,⟨Z1898,(R Z5329 u90 90),Z1898,Z1898⟩,⟨Z2749,Z6741,Z2749,Z2749⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z3990 u12 12) u76 76),Z7548,(R Z294 u86 86)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z4933 u86 86),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u56 Z2050 56),Z5456,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6836,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u65 Z430 65),Z4351,Z7723,(R u65 Z430 65)⟩,⟨(R (R Z1471 u30 30) u31 31),(R (R Z5071 u84 84) u86 86),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨Z2334,Z5655,Z2334,Z2334⟩,⟨Z3380,Z6953,Z3380,Z3380⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z4747 u12 12) u76 76),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u65 Z1700 65),(R (R Z5197 u86 86) u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2541 121),Z6005,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3593,Z7158,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3809,Z7416,(R u65 Z63 65)⟩,⟨Z954,(R (R Z4851 u12 12) u76 76),Z954,Z954⟩,⟨Z1926,(R (R Z5354 u90 90) u107 107),Z1926,Z1926⟩,⟨(R u56 Z2828 56),(R Z6762 u52 52),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4029 u12 12) u76 76),(R Z7590 u28 28),(R u71 Z321 71)⟩,⟨(R (R Z1229 u84 84) u86 86),Z4960,(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨(R u57 Z2095 57),Z5489,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6863,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z518 u12 12),Z4472,(R Z7759 u28 28),(R Z518 u12 12)⟩,⟨(R u95 Z1582 95),(R Z5095 u84 84),(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨Z2406,Z5696,Z2406,Z2406⟩,⟨Z3428,(R Z6994 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R (R (R (R Z4768 u12 12) u76 76) u86 86) u90 90),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1787,(R Z5223 u86 86),Z1787,Z1787⟩,⟨(R (R Z2607 u98 98) u122 122),Z6245,(R (R Z2607 u98 98) u122 122),(R (R Z2607 u98 98) u122 122)⟩,⟨Z3639,(R Z7213 u52 52),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z157,Z3858,(R (R Z7466 u52 52) u98 98),Z157⟩,⟨Z1030,(R (R Z4881 u12 12) u76 76),Z1030,Z1030⟩,⟨(R Z1974 u110 110),(R Z5390 u90 90),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),Z6789,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4144 u84 84),(R Z7625 u52 52),(R u7 Z338 7)⟩,⟨(R Z1282 u90 90),Z5000,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2196,Z5538,Z2196,Z2196⟩,⟨(R u127 (R u95 Z3256 95) 127),Z6884,(R u127 (R u95 Z3256 95) 127),(R u127 (R u95 Z3256 95) 127)⟩⟩,⟨⟨Z629,(R Z4600 u107 107),(R Z7808 u98 98),Z629⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R Z5122 u84 84),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2463,(R Z5789 u107 107),Z2463,Z2463⟩,⟨Z3495,Z7055,Z3495,Z3495⟩⟩,⟨⟨Z798,(R (R (R Z4787 u12 12) u76 76) u90 90),Z798,Z798⟩,⟨Z1823,(R Z5256 u86 86),Z1823,Z1823⟩,⟨Z2645,(R Z6559 u28 28),Z2645,Z2645⟩,⟨Z3672,(R Z7253 u28 28),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,Z7300,(R u1 Z18 1)⟩,⟨(R u65 Z847 65),(R (R Z4813 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1864,(R Z5299 u86 86),Z1864,Z1864⟩,⟨(R (R Z2715 u84 84) u120 120),Z6724,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3955,(R Z7520 u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,(R Z4916 u84 84),Z1129,Z1129⟩,⟨(R u71 Z2019 71),Z5427,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6815,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4288 u90 90),(R Z7693 u28 28),(R u1 Z392 1)⟩,⟨Z1387,Z5043,Z1387,Z1387⟩,⟨Z2285,Z5625,Z2285,Z2285⟩,⟨Z3341,(R Z6922 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R Z676 u30 30),(R (R (R Z4734 u12 12) u76 76) u86 86),Z7843,(R Z676 u30 30)⟩,⟨Z1658,(R Z5166 u84 84),Z1658,Z1658⟩,⟨(R Z2503 u110 110),Z5826,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3550,(R Z7130 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z35,Z3780,Z7379,Z35⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R (R Z4833 u12 12) u76 76),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z1903,(R Z5334 u90 90),Z1903,Z1903⟩,⟨Z2764,Z6748,Z2764,Z2764⟩⟩,⟨⟨(R Z298 u86 86),(R (R Z3998 u12 12) u76 76),(R Z7559 u52 52),(R Z298 u86 86)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z4940 u90 90),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2061,Z5462,Z2061,Z2061⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6842 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z446,Z4392,(R (R Z7743 u28 28) u98 98),Z446⟩,⟨Z1481,(R (R Z5076 u84 84) u90 90),Z1481,Z1481⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5673 u107 107),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3386,(R Z6961 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z705,(R (R (R Z4753 u12 12) u76 76) u84 84),Z705,Z705⟩,⟨(R Z1706 u98 98),(R (R Z5202 u86 86) u90 90),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R u121 Z2548 121),Z6029,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3613,(R Z7168 u52 52),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3828,(R Z7434 u28 28),(R u65 Z69 65)⟩,⟨(R Z967 u84 84),(R (R Z4855 u12 12) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1933,(R Z5361 u90 90),Z1933,Z1933⟩,⟨Z2863,(R Z6771 u98 98),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z326 71),Z4064,(R Z7594 u28 28),(R u71 Z326 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z4972,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5501,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R Z6867 u52 52),(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4494,(R (R Z7764 u28 28) u52 52),(R (R Z543 u76 76) u107 107)⟩,⟨(R u127 (R u95 Z1586 95) 127),(R Z5100 u84 84),(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨(R Z2426 u63 63),(R Z5723 u107 107),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3445,(R Z7009 u98 98),Z3445,Z3445⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R (R (R Z4772 u12 12) u76 76) u86 86),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1791,(R Z5228 u86 86),Z1791,Z1791⟩,⟨(R (R Z2612 u98 98) u122 122),Z6323,(R (R Z2612 u98 98) u122 122),(R (R Z2612 u98 98) u122 122)⟩,⟨Z3645,Z7220,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z164,Z3862,(R Z7484 u52 52),Z164⟩,⟨Z1049,(R (R Z4887 u12 12) u76 76),Z1049,Z1049⟩,⟨(R u7 Z1981 7),(R Z5395 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2940 57),Z6795,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4171 u84 84),Z7636,(R u7 Z342 7)⟩,⟨(R Z1312 u28 28),Z5006,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2204,Z5561,Z2204,Z2204⟩,⟨(R u127 (R u126 Z3293 126) 127),Z6888,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z644,Z4631,(R (R Z7813 u52 52) u98 98),Z644⟩,⟨(R u95 Z1633 95),(R (R Z5129 u84 84) u107 107),(R u95 Z1633 95),(R u95 Z1633 95)⟩,⟨Z2472,(R Z5794 u107 107),Z2472,Z2472⟩,⟨Z3505,Z7064,Z3505,Z3505⟩⟩,⟨⟨(R Z805 u76 76),(R (R (R Z4792 u12 12) u76 76) u90 90),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1831,(R Z5266 u86 86),Z1831,Z1831⟩,⟨Z2649,(R Z6619 u98 98),Z2649,Z2649⟩,⟨Z3679,(R Z7265 u98 98),Z3679,Z3679⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3696,Z7273,(R u1 Z4 1)⟩,⟨Z811,(R (R Z4799 u12 12) u76 76),Z811,Z811⟩,⟨(R Z1843 u52 52),(R (R Z5283 u86 86) u107 107),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2661,Z6675,Z2661,Z2661⟩⟩,⟨⟨(R Z190 u84 84),Z3873,Z7497,(R Z190 u84 84)⟩,⟨(R Z1073 u86 86),(R (R Z4896 u12 12) u76 76),(R Z1073 u86 86),(R Z1073 u86 86)⟩,⟨(R u7 Z1992 7),(R Z5404 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2946 57),Z6801,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4210 u86 86),(R Z7648 u28 28),(R u71 Z363 71)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5023 u107 107),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2212,Z5573,Z2212,Z2212⟩,⟨Z3317,Z6894,Z3317,Z3317⟩⟩,⟨⟨Z651,Z4658,Z7820,Z651⟩,⟨(R u95 Z1639 95),(R Z5140 u84 84),(R u95 Z1639 95),(R u95 Z1639 95)⟩,⟨(R Z2480 u64 64),(R Z5802 u107 107),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3517,Z7077,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3754,(R Z7322 u28 28),(R u65 Z23 65)⟩,⟨(R u65 Z856 65),(R (R Z4819 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1873,(R Z5316 u90 90),Z1873,Z1873⟩,⟨Z2735,Z6731,Z2735,Z2735⟩⟩,⟨⟨Z268,(R (R (R Z3978 u12 12) u76 76) u84 84),(R Z7528 u28 28),Z268⟩,⟨(R u7 Z1145 7),(R Z4923 u86 86),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u56 Z2036 56),Z5439,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u57 Z3022 57),Z6826,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4322,(R Z7707 u98 98),(R u65 Z415 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5060 u84 84) u86 86),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2313,Z5632,Z2313,Z2313⟩,⟨Z3357,(R Z6936 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z683,(R (R Z4739 u12 12) u76 76),Z683,Z683⟩,⟨(R u1 Z1669 1),(R Z5173 u84 84),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u57 Z2512 57),Z5841,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3569,(R Z7145 u98 98),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3787,Z7400,(R u1 Z40 1)⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R (R Z4841 u12 12) u76 76),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨Z1919,(R Z5344 u90 90),Z1919,Z1919⟩,⟨(R Z2771 u125 125),(R Z6754 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4016 u12 12) u76 76) u107 107),(R Z7578 u28 28),(R u7 Z314 7)⟩,⟨(R u56 Z1189 56),(R Z4946 u90 90),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R Z2077 u120 120),(R Z5477 u107 107),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3107,(R Z6847 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u106 Z484 106),Z4404,(R Z7749 u28 28),(R u106 Z484 106)⟩,⟨(R Z1498 u125 125),(R (R Z5082 u84 84) u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u62 Z2358 62),Z5681,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3415,(R Z6980 u52 52),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R (R Z4759 u12 12) u76 76) u84 84) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1734 u42 42),(R (R Z5213 u86 86) u107 107),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6075,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3618,(R Z7194 u98 98),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3833,(R Z7446 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z976,(R (R (R Z4871 u12 12) u76 76) u107 107),Z976,Z976⟩,⟨(R Z1950 u54 54),(R Z5368 u90 90),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u127 Z2869 127),Z6779,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z331 71),Z4106,(R Z7608 u98 98),(R u71 Z331 71)⟩,⟨(R u57 Z1245 57),Z4985,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u106 Z2166 106),Z5524,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u127 Z3243 127),(R Z6872 u52 52),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨Z615,Z4524,(R Z7798 u98 98),Z615⟩,⟨(R u127 (R u95 Z1592 95) 127),(R Z5109 u84 84),(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R u127 Z2437 127),Z5730,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3456,Z7019,Z3456,Z3456⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z4778 u12 12) u76 76) u86 86),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1815 u107 107),(R (R Z5238 u86 86) u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2634 u52 52),(R Z6455 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3656,(R Z7240 u98 98),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3725,Z7283,(R u1 Z11 1)⟩,⟨(R u1 Z821 1),(R (R (R Z4804 u12 12) u76 76) u107 107),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1851,(R Z5288 u86 86),Z1851,Z1851⟩,⟨Z2665,Z6714,Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3877,Z7508,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,(R Z4906 u84 84),Z1079,Z1079⟩,⟨(R u7 Z1997 7),Z5419,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2956 121),Z6807,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4235 u86 86),(R Z7663 u98 98),(R u71 Z367 71)⟩,⟨Z1369,Z5031,Z1369,Z1369⟩,⟨Z2250,Z5603,Z2250,Z2250⟩,⟨Z3323,Z6898,Z3323,Z3323⟩⟩,⟨⟨Z656,Z4686,Z7826,Z656⟩,⟨Z1643,(R Z5144 u84 84),Z1643,Z1643⟩,⟨Z2488,(R Z5812 u107 107),Z2488,Z2488⟩,⟨Z3524,(R Z7099 u98 98),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3760,Z7337,(R u65 Z28 65)⟩,⟨Z873,(R (R Z4824 u12 12) u76 76),Z873,Z873⟩,⟨Z1893,(R Z5321 u90 90),Z1893,Z1893⟩,⟨(R Z2744 u54 54),Z6735,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨Z272,(R (R (R Z3985 u12 12) u76 76) u90 90),(R (R Z7544 u52 52) u98 98),Z272⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z4930 u86 86),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u56 Z2044 56),Z5446,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6833,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u65 Z424 65),Z4340,Z7714,(R u65 Z424 65)⟩,⟨Z1447,(R (R Z5066 u84 84) u86 86),Z1447,Z1447⟩,⟨Z2320,Z5641,Z2320,Z2320⟩,⟨Z3375,(R Z6944 u52 52),Z3375,Z3375⟩⟩,⟨⟨Z690,(R (R Z4744 u12 12) u76 76),Z690,Z690⟩,⟨(R u1 Z1678 1),(R (R Z5194 u86 86) u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2524 57),Z5864,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3579,Z7154,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3805,Z7412,(R u1 Z44 1)⟩,⟨Z938,(R (R Z4845 u12 12) u76 76),Z938,Z938⟩,⟨Z1923,(R Z5348 u90 90),Z1923,Z1923⟩,⟨(R (R Z2821 u86 86) u120 120),Z6759,(R (R Z2821 u86 86) u120 120),(R (R Z2821 u86 86) u120 120)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4022 u12 12) u76 76),(R Z7586 u52 52),(R u71 Z318 71)⟩,⟨(R u56 Z1197 56),(R Z4957 u107 107),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2081 u120 120),Z5484,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z3119 u122 122),(R Z6859 u98 98),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z512,(R Z4434 u107 107),(R Z7754 u28 28),Z512⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5091 u84 84),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R Z2370 u42 42),Z5691,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3424,Z6988,Z3424,Z3424⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1770,(R Z5217 u86 86),Z1770,Z1770⟩,⟨Z2590,Z6151,Z2590,Z2590⟩,⟨Z3632,Z7204,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3840,(R Z7463 u98 98),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1023,(R (R Z4877 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1966,(R (R Z5384 u90 90) u107 107),Z1966,Z1966⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z6785 u98 98),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4136 u84 84),Z7615,(R u7 Z335 7)⟩,⟨(R u121 Z1277 121),Z4995,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),Z5535,(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122)⟩,⟨(R u127 (R u95 Z3247 95) 127),Z6878,(R u127 (R u95 Z3247 95) 127),(R u127 (R u95 Z3247 95) 127)⟩⟩,⟨⟨Z625,(R Z4592 u107 107),(R Z7802 u98 98),Z625⟩,⟨(R u127 (R u95 Z1598 95) 127),(R Z5119 u84 84),(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨Z2454,Z5736,Z2454,Z2454⟩,⟨Z3471,(R Z7043 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z787,(R (R (R Z4784 u12 12) u76 76) u90 90),Z787,Z787⟩,⟨Z1819,(R Z5245 u86 86),Z1819,Z1819⟩,⟨Z2642,(R Z6543 u28 28),Z2642,Z2642⟩,⟨Z3665,(R (R Z7249 u28 28) u98 98),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3735,Z7294,(R u1 Z15 1)⟩,⟨(R u65 Z840 65),(R (R Z4808 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1861,(R Z5294 u86 86),Z1861,Z1861⟩,⟨Z2706,Z6719,Z2706,Z2706⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z3895 u12 12) u76 76),Z7516,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4913 u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2013 71),Z5424,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2963 121),Z6812,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z386,(R (R Z4278 u90 90) u107 107),(R Z7690 u28 28),Z386⟩,⟨(R u95 Z1379 95),Z5037,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u106 Z2279 106),(R Z5619 u107 107),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3333,Z6910,Z3333,Z3333⟩⟩,⟨⟨Z667,Z4714,Z7834,Z667⟩,⟨Z1650,(R (R Z5160 u84 84) u107 107),Z1650,Z1650⟩,⟨Z2499,Z5821,Z2499,Z2499⟩,⟨Z3534,(R Z7118 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3775,(R Z7370 u98 98),(R u65 Z32 65)⟩,⟨Z882,(R (R Z4830 u12 12) u76 76),Z882,Z882⟩,⟨Z1899,(R (R Z5331 u90 90) u107 107),Z1899,Z1899⟩,⟨Z2755,Z6743,Z2755,Z2755⟩⟩,⟨⟨Z295,(R (R Z3992 u12 12) u76 76),(R Z7550 u52 52),Z295⟩,⟨(R u71 Z1171 71),(R Z4937 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2052,Z5457,Z2052,Z2052⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z6837 u52 52),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u65 Z431 65),Z4356,(R Z7725 u52 52),(R u65 Z431 65)⟩,⟨(R Z1472 u30 30),(R (R Z5073 u84 84) u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2336,Z5656,Z2336,Z2336⟩,⟨Z3382,Z6954,Z3382,Z3382⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z4749 u12 12) u76 76),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u65 Z1701 65),(R (R (R Z5199 u86 86) u90 90) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2542 121),Z6007,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3594,Z7163,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,Z7418,(R u65 Z64 65)⟩,⟨Z958,(R (R Z4852 u12 12) u76 76),Z958,Z958⟩,⟨Z1928,(R Z5356 u90 90),Z1928,Z1928⟩,⟨(R u56 Z2829 56),Z6764,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4030 u12 12) u76 76),(R Z7591 u28 28),(R u71 Z322 71)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u120 120),Z4962,(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R (R Z1230 u84 84) u86 86) u120 120)⟩,⟨(R u57 Z2097 57),Z5490,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6864,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z519,(R Z4478 u107 107),(R Z7760 u28 28),Z519⟩,⟨(R u127 (R u95 Z1583 95) 127),(R Z5096 u84 84),(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨Z2408,Z5700,Z2408,Z2408⟩,⟨Z3430,(R Z6995 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4769 u12 12) u76 76) u86 86),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1788,(R Z5224 u86 86),Z1788,Z1788⟩,⟨(R Z2608 u122 122),(R Z6255 u28 28),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3641,Z7216,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z160,Z3859,Z7470,Z160⟩,⟨Z1032,(R (R Z4883 u12 12) u76 76),Z1032,Z1032⟩,⟨(R (R Z1975 u98 98) u110 110),(R Z5391 u90 90),(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨(R u57 Z2935 57),Z6790,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4154 u84 84) u107 107),Z7627,(R u7 Z339 7)⟩,⟨Z1296,(R Z5003 u107 107),Z1296,Z1296⟩,⟨Z2198,(R Z5554 u107 107),Z2198,Z2198⟩,⟨(R u127 (R u95 Z3257 95) 127),Z6885,(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩⟩,⟨⟨Z631,(R Z4603 u107 107),(R Z7809 u98 98),Z631⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R Z5123 u84 84),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2465,(R Z5790 u107 107),Z2465,Z2465⟩,⟨Z3498,(R Z7058 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z799,(R (R (R Z4788 u12 12) u76 76) u90 90),Z799,Z799⟩,⟨Z1825,(R (R Z5259 u86 86) u107 107),Z1825,Z1825⟩,⟨Z2646,(R (R Z6563 u28 28) u52 52),Z2646,Z2646⟩,⟨Z3674,(R Z7254 u28 28),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3742,Z7303,(R u65 Z19 65)⟩,⟨(R u65 Z849 65),(R (R Z4814 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1866 u98 98),(R Z5301 u86 86),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R Z2716 u84 84),Z6726,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z247,Z3966,(R Z7524 u28 28),Z247⟩,⟨(R u7 Z1132 7),(R Z4917 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2021 71),Z5432,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6816 u52 52),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4295 u90 90),(R Z7694 u28 28),(R u1 Z395 1)⟩,⟨Z1391,Z5052,Z1391,Z1391⟩,⟨(R (R Z2293 u76 76) u107 107),Z5626,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3351,(R Z6924 u98 98),Z3351,Z3351⟩⟩,⟨⟨(R Z677 u30 30),(R (R (R Z4735 u12 12) u76 76) u90 90),(R Z7844 u52 52),(R Z677 u30 30)⟩,⟨Z1659,(R Z5167 u84 84),Z1659,Z1659⟩,⟨(R Z2504 u110 110),Z5828,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3563,(R Z7131 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3782,(R Z7381 u52 52),(R u1 Z36 1)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R (R Z4834 u12 12) u76 76),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z1905,(R Z5335 u90 90),Z1905,Z1905⟩,⟨(R Z2766 u125 125),Z6749,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4002 u12 12) u76 76),Z7561,(R u7 Z304 7)⟩,⟨Z1182,(R Z4941 u90 90),Z1182,Z1182⟩,⟨Z2067,(R Z5473 u107 107),Z2067,Z2067⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6843 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z461 u12 12),Z4394,(R (R Z7744 u28 28) u98 98),(R Z461 u12 12)⟩,⟨(R u95 Z1484 95),(R (R Z5077 u84 84) u90 90),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5674 u107 107),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3388,Z6964,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4754 u12 12) u76 76) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1715,(R (R Z5203 u86 86) u90 90),Z1715,Z1715⟩,⟨(R u121 Z2550 121),Z6031,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3614,(R Z7170 u52 52),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3829,(R Z7436 u98 98),(R Z87 u98 98)⟩,⟨(R Z968 u84 84),(R (R Z4857 u12 12) u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1935,(R (R Z5364 u90 90) u107 107),Z1935,Z1935⟩,⟨Z2864,Z6772,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z327 71),Z4068,(R (R Z7595 u28 28) u52 52),(R u71 Z327 71)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u120 120),Z4973,(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R (R Z1234 u84 84) u86 86) u120 120)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5504,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u126 Z3201 126),Z6868,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4495,(R Z7765 u28 28),(R (R Z544 u76 76) u107 107)⟩,⟨(R u127 (R u95 Z1588 95) 127),(R Z5102 u84 84),(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨Z2429,Z5725,Z2429,Z2429⟩,⟨Z3446,(R Z7011 u98 98),Z3446,Z3446⟩⟩,⟨⟨Z758,(R (R (R Z4773 u12 12) u76 76) u86 86),Z758,Z758⟩,⟨Z1794,(R Z5229 u86 86),Z1794,Z1794⟩,⟨Z2613,(R Z6363 u28 28),Z2613,Z2613⟩,⟨Z3647,Z7223,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3863,Z7490,(R Z165 u12 12)⟩,⟨Z1064,(R (R Z4889 u12 12) u76 76),Z1064,Z1064⟩,⟨(R u7 Z1984 7),(R Z5397 u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2941 57),(R Z6796 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4176 u84 84),Z7639,(R u7 Z343 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5007,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2207,Z5562,Z2207,Z2207⟩,⟨(R u127 (R u126 Z3294 126) 127),Z6889,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z646,Z4644,(R Z7814 u98 98),Z646⟩,⟨(R u95 Z1634 95),(R Z5131 u84 84),(R u95 Z1634 95),(R u95 Z1634 95)⟩,⟨(R Z2475 u64 64),(R Z5796 u107 107),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3509,(R Z7066 u52 52),Z3509,Z3509⟩⟩,⟨⟨(R Z806 u76 76),(R (R (R Z4793 u12 12) u76 76) u90 90),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1833,(R (R Z5277 u86 86) u107 107),Z1833,Z1833⟩,⟨Z2651,Z6633,Z2651,Z2651⟩,⟨Z3689,(R Z7267 u98 98),Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3703,Z7274,(R u1 Z5 1)⟩,⟨(R u1 Z814 1),(R (R Z4800 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1844 u52 52),(R Z5285 u86 86),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2662,(R Z6681 u52 52),Z2662,Z2662⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3874,(R Z7499 u52 52),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1074 u86 86),(R (R Z4899 u12 12) u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u7 Z1993 7),(R Z5406 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2947 57),Z6802,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4212 u86 86),(R (R Z7650 u28 28) u52 52),(R u71 Z364 71)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5024 u107 107),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2242,(R Z5589 u107 107),Z2242,Z2242⟩,⟨Z3318,Z6895,Z3318,Z3318⟩⟩,⟨⟨Z652,Z4666,Z7823,Z652⟩,⟨(R u95 Z1640 95),(R Z5141 u84 84),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨Z2485,(R Z5803 u107 107),Z2485,Z2485⟩,⟨Z3519,Z7078,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3756,(R Z7324 u98 98),(R u65 Z25 65)⟩,⟨Z859,(R (R Z4820 u12 12) u76 76),Z859,Z859⟩,⟨Z1876,(R (R Z5318 u90 90) u107 107),Z1876,Z1876⟩,⟨(R Z2740 u54 54),Z6732,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨Z269,(R (R (R Z3980 u12 12) u76 76) u84 84),(R (R Z7529 u28 28) u52 52),Z269⟩,⟨(R u7 Z1148 7),(R Z4924 u86 86),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u56 Z2038 56),Z5441,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u57 Z3032 57),(R Z6829 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4328,(R Z7708 u98 98),(R u65 Z418 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5062 u84 84) u86 86),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2316,Z5633,Z2316,Z2316⟩,⟨Z3359,(R Z6938 u98 98),Z3359,Z3359⟩⟩,⟨⟨Z684,(R (R Z4740 u12 12) u76 76),Z684,Z684⟩,⟨(R u1 Z1672 1),(R Z5174 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2515 57),Z5843,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3570,(R Z7147 u98 98),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3789,(R Z7401 u28 28),(R u1 Z41 1)⟩,⟨Z917,(R (R Z4842 u12 12) u76 76),Z917,Z917⟩,⟨Z1920,(R Z5345 u90 90),Z1920,Z1920⟩,⟨(R u126 Z2803 126),(R Z6756 u98 98),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4017 u12 12) u76 76),Z7581,(R u7 Z315 7)⟩,⟨(R u56 Z1191 56),(R Z4947 u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2078,(R Z5479 u107 107),Z2078,Z2078⟩,⟨Z3115,(R Z6856 u98 98),Z3115,Z3115⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4408,(R Z7750 u28 28),(R (R Z487 u76 76) u90 90)⟩,⟨(R u126 Z1530 126),(R (R Z5083 u84 84) u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 Z2362 62),Z5683,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3417,(R Z6982 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1735,(R Z5214 u86 86),Z1735,Z1735⟩,⟨(R Z2585 u54 54),Z6083,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3619,Z7195,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3835,(R Z7449 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z982,(R (R (R Z4872 u12 12) u76 76) u107 107),Z982,Z982⟩,⟨Z1953,(R Z5371 u90 90),Z1953,Z1953⟩,⟨(R Z2874 u120 120),Z6780,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 Z332 71),Z4108,(R Z7609 u98 98),(R u71 Z332 71)⟩,⟨(R u57 Z1248 57),Z4987,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122),Z5526,(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122)⟩,⟨(R u127 (R u95 Z3244 95) 127),Z6874,(R u127 (R u95 Z3244 95) 127),(R u127 (R u95 Z3244 95) 127)⟩⟩,⟨⟨Z618,Z4528,(R Z7799 u98 98),Z618⟩,⟨(R u127 (R u95 Z1594 95) 127),(R Z5111 u84 84),(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R u127 Z2441 127),Z5732,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3458,(R Z7020 u52 52),Z3458,Z3458⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z4779 u12 12) u76 76) u86 86),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1816 u107 107),(R Z5239 u86 86),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2635 u52 52),Z6505,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3658,Z7241,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3729,Z7284,(R u1 Z12 1)⟩,⟨(R u1 Z823 1),(R (R Z4805 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1852,(R Z5290 u86 86),Z1852,Z1852⟩,⟨Z2694,Z6715,Z2694,Z2694⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3878,(R Z7510 u52 52),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,(R Z4908 u84 84),Z1082,Z1082⟩,⟨(R u71 Z2007 71),Z5420,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2957 121),(R Z6808 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4246 u86 86),Z7668,(R u71 Z368 71)⟩,⟨(R u95 Z1372 95),Z5032,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2259,Z5604,Z2259,Z2259⟩,⟨Z3326,(R Z6899 u52 52),Z3326,Z3326⟩⟩,⟨⟨Z657,Z4688,Z7827,Z657⟩,⟨Z1644,(R Z5146 u84 84),Z1644,Z1644⟩,⟨Z2489,Z5817,Z2489,Z2489⟩,⟨Z3528,Z7100,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3761,(R (R Z7354 u28 28) u98 98),(R u65 Z29 65)⟩,⟨Z875,(R (R Z4826 u12 12) u76 76),Z875,Z875⟩,⟨Z1894,(R Z5327 u90 90),Z1894,Z1894⟩,⟨Z2746,(R Z6738 u28 28),Z2746,Z2746⟩⟩,⟨⟨Z288,(R (R (R Z3986 u12 12) u76 76) u90 90),Z7546,Z288⟩,⟨(R u71 Z1165 71),(R Z4931 u86 86),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u56 Z2047 56),Z5447,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z3046 121),Z6834,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4342,Z7715,(R u65 Z427 65)⟩,⟨(R (R Z1469 u30 30) u31 31),(R (R Z5067 u84 84) u86 86),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨Z2321,Z5645,Z2321,Z2321⟩,⟨Z3376,Z6948,Z3376,Z3376⟩⟩,⟨⟨Z695,(R (R Z4745 u12 12) u76 76),Z695,Z695⟩,⟨Z1680,(R (R Z5195 u86 86) u90 90),Z1680,Z1680⟩,⟨(R u121 Z2535 121),Z6001,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3589,Z7155,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3806,(R Z7413 u28 28),(R u1 Z45 1)⟩,⟨Z940,(R (R Z4847 u12 12) u76 76),Z940,Z940⟩,⟨Z1924,(R Z5350 u90 90),Z1924,Z1924⟩,⟨Z2825,Z6760,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4024 u12 12) u76 76),Z7587,(R u71 Z319 71)⟩,⟨(R u56 Z1200 56),Z4958,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R Z2082 u120 120),Z5486,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R Z3120 u122 122),(R Z6860 u98 98),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R Z514 u12 12),Z4442,(R Z7755 u28 28),(R Z514 u12 12)⟩,⟨(R u95 Z1580 95),(R (R Z5093 u84 84) u107 107),(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨Z2401,Z5693,Z2401,Z2401⟩,⟨Z3425,(R Z6990 u52 52),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4764 u12 12) u76 76) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1773,(R Z5218 u86 86),Z1773,Z1773⟩,⟨Z2593,(R Z6195 u28 28),Z2593,Z2593⟩,⟨Z3633,(R Z7207 u98 98),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3841,(R Z7464 u98 98),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1025,(R (R Z4878 u12 12) u76 76),Z1025,Z1025⟩,⟨(R (R Z1971 u98 98) u110 110),(R (R Z5385 u90 90) u107 107),(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨(R u56 (R (R Z2901 u52 52) u54 54) 56),Z6786,(R u56 (R (R Z2901 u52 52) u54 54) 56),(R u56 (R (R Z2901 u52 52) u54 54) 56)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4138 u84 84),(R Z7616 u52 52),(R u7 Z336 7)⟩,⟨(R u121 Z1279 121),Z4996,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122),Z5536,(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122)⟩,⟨(R u127 Z3254 127),(R Z6879 u52 52),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z626,(R Z4594 u107 107),(R Z7804 u98 98),Z626⟩,⟨(R u95 Z1600 95),(R Z5120 u84 84),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨Z2459,Z5741,Z2459,Z2459⟩,⟨Z3472,(R Z7045 u98 98),Z3472,Z3472⟩⟩,⟨⟨Z788,(R (R (R Z4785 u12 12) u76 76) u90 90),Z788,Z788⟩,⟨Z1820,(R (R Z5249 u86 86) u107 107),Z1820,Z1820⟩,⟨Z2643,(R Z6551 u28 28),Z2643,Z2643⟩,⟨Z3666,(R Z7250 u28 28),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3737,(R Z7297 u28 28),(R u1 Z16 1)⟩,⟨(R u65 Z843 65),(R (R Z4809 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1862,(R Z5296 u86 86),Z1862,Z1862⟩,⟨(R Z2713 u120 120),(R Z6721 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3903 u84 84),Z7517,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4914 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2016 71),Z5425,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6813,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z387,(R Z4281 u90 90),(R Z7691 u28 28),Z387⟩,⟨Z1381,Z5038,Z1381,Z1381⟩,⟨(R u106 Z2280 106),(R Z5620 u107 107),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3335,Z6919,Z3335,Z3335⟩⟩,⟨⟨Z670,Z4716,(R Z7835 u52 52),Z670⟩,⟨Z1651,(R (R Z5163 u84 84) u107 107),Z1651,Z1651⟩,⟨(R Z2501 u110 110),Z5823,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3545,Z7121,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3776,(R Z7373 u98 98),(R u65 Z33 65)⟩,⟨Z885,(R (R Z4831 u12 12) u76 76),Z885,Z885⟩,⟨Z1900,(R Z5332 u90 90),Z1900,Z1900⟩,⟨Z2757,Z6744,Z2757,Z2757⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z3994 u12 12) u76 76),Z7557,(R Z296 u86 86)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z4938 u90 90),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2057,Z5458,Z2057,Z2057⟩,⟨(R u121 Z3059 121),(R (R Z6840 u28 28) u98 98),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z436,Z4376,(R (R Z7741 u28 28) u98 98),Z436⟩,⟨(R u95 Z1475 95),(R (R Z5074 u84 84) u90 90),(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5657,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3384,Z6955,Z3384,Z3384⟩⟩,⟨⟨(R Z703 u110 110),(R (R (R (R Z4751 u12 12) u76 76) u84 84) u86 86),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1703 65),(R (R Z5200 u86 86) u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2544 121),(R Z6021 u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3595,(R Z7165 u52 52),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3826,(R Z7421 u52 52),(R u65 Z66 65)⟩,⟨(R Z964 u84 84),(R (R Z4853 u12 12) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1929,(R Z5357 u90 90),Z1929,Z1929⟩,⟨(R u56 Z2832 56),Z6766,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4042 u12 12) u76 76),(R Z7592 u28 28),(R u71 Z324 71)⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),Z4968,(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,⟨(R u57 Z2099 57),Z5492,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6865,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z540 u76 76),Z4486,(R (R Z7761 u28 28) u52 52),(R Z540 u76 76)⟩,⟨(R u95 Z1584 95),(R Z5097 u84 84),(R u95 Z1584 95),(R u95 Z1584 95)⟩,⟨Z2423,(R Z5717 u107 107),Z2423,Z2423⟩,⟨Z3441,(R Z6996 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R (R (R Z4770 u12 12) u76 76) u86 86),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1789,(R (R Z5226 u86 86) u107 107),Z1789,Z1789⟩,⟨(R (R Z2610 u98 98) u122 122),Z6271,(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩,⟨Z3642,(R Z7217 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3860,(R Z7472 u52 52),(R Z162 u12 12)⟩,⟨Z1044,(R (R Z4884 u12 12) u76 76),Z1044,Z1044⟩,⟨(R (R Z1976 u98 98) u110 110),(R Z5392 u90 90),(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨(R u57 Z2938 57),(R Z6791 u52 52),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4162 u84 84),(R Z7628 u52 52),(R u7 Z340 7)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5004,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2200,Z5559,Z2200,Z2200⟩,⟨(R u127 (R Z3258 u125 125) 127),Z6886,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨Z632,(R Z4614 u107 107),(R (R Z7810 u52 52) u98 98),Z632⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),(R Z5125 u84 84),(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨Z2467,(R Z5791 u107 107),Z2467,Z2467⟩,⟨Z3500,(R Z7060 u98 98),Z3500,Z3500⟩⟩,⟨⟨Z800,(R (R (R (R Z4790 u12 12) u76 76) u90 90) u107 107),Z800,Z800⟩,⟨Z1827,(R Z5260 u86 86),Z1827,Z1827⟩,⟨Z2647,(R Z6611 u98 98),Z2647,Z2647⟩,⟨Z3675,(R (R Z7255 u28 28) u52 52),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3749,(R Z7305 u52 52),(R u65 Z20 65)⟩,⟨(R u65 Z851 65),(R (R Z4815 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1867 u98 98),(R Z5308 u86 86),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6727,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z263,(R (R Z3974 u12 12) u76 76),(R Z7525 u28 28),Z263⟩,⟨(R u7 Z1135 7),(R Z4919 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),(R Z5434 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3018,(R Z6819 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z396 1),(R Z4306 u90 90),(R (R Z7695 u28 28) u52 52),(R u1 Z396 1)⟩,⟨Z1427,(R (R (R Z5057 u84 84) u86 86) u90 90),Z1427,Z1427⟩,⟨Z2295,Z5627,Z2295,Z2295⟩,⟨Z3352,Z6925,Z3352,Z3352⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z4736 u12 12) u76 76),(R Z7846 u52 52),(R Z678 u30 30)⟩,⟨(R u1 Z1663 1),(R Z5168 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2506 u110 110),Z5830,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3564,(R Z7132 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3783,(R Z7390 u52 52),(R u1 Z37 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z4836 u12 12) u76 76),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1908,(R Z5336 u90 90),Z1908,Z1908⟩,⟨(R Z2767 u125 125),Z6750,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4004 u12 12) u76 76),(R Z7562 u52 52),(R u7 Z305 7)⟩,⟨Z1183,(R (R Z4943 u90 90) u107 107),Z1183,Z1183⟩,⟨Z2069,(R Z5474 u107 107),Z2069,Z2069⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6844 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z4396,(R (R Z7745 u28 28) u98 98),(R (R Z462 u12 12) u42 42)⟩,⟨(R u95 Z1485 95),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R Z2347 u125 125),(R Z5675 u107 107),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3390,(R Z6972 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1718,(R (R Z5204 u86 86) u90 90),Z1718,Z1718⟩,⟨(R u121 Z2551 121),Z6047,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3615,(R Z7178 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z88,Z3830,Z7437,Z88⟩,⟨Z969,(R (R (R Z4868 u12 12) u76 76) u107 107),Z969,Z969⟩,⟨Z1937,(R Z5365 u90 90),Z1937,Z1937⟩,⟨(R u127 Z2865 127),Z6773,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z328 71),Z4080,(R Z7596 u28 28),(R u71 Z328 71)⟩,⟨Z1235,Z4980,Z1235,Z1235⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5510,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u126 Z3203 126),Z6869,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z545 u107 107),Z4498,(R (R Z7766 u28 28) u52 52),(R Z545 u107 107)⟩,⟨(R u127 (R u95 Z1589 95) 127),(R Z5103 u84 84),(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨(R u127 Z2430 127),Z5726,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3452,(R Z7012 u98 98),Z3452,Z3452⟩⟩,⟨⟨Z761,(R (R (R (R Z4775 u12 12) u76 76) u86 86) u107 107),Z761,Z761⟩,⟨Z1797,(R Z5230 u86 86),Z1797,Z1797⟩,⟨Z2629,(R Z6395 u52 52),Z2629,Z2629⟩,⟨Z3649,Z7224,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3864,(R Z7491 u28 28),(R Z166 u12 12)⟩,⟨Z1067,(R (R Z4890 u12 12) u76 76),Z1067,Z1067⟩,⟨(R u7 Z1986 7),(R Z5398 u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2942 57),(R Z6798 u98 98),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4200 u86 86),(R Z7641 u52 52),(R u7 Z344 7)⟩,⟨Z1341,Z5008,Z1341,Z1341⟩,⟨Z2208,Z5564,Z2208,Z2208⟩,⟨(R u126 Z3302 126),Z6890,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z647,Z4650,(R (R Z7815 u52 52) u98 98),Z647⟩,⟨(R u95 Z1635 95),(R Z5132 u84 84),(R u95 Z1635 95),(R u95 Z1635 95)⟩,⟨(R Z2477 u64 64),(R Z5797 u107 107),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3510,(R Z7072 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R Z807 u76 76),(R (R (R Z4794 u12 12) u76 76) u90 90),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1836,(R (R Z5278 u86 86) u107 107),Z1836,Z1836⟩,⟨Z2656,Z6635,Z2656,Z2656⟩,⟨Z3690,(R Z7268 u98 98),Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3716,Z7275,(R u1 Z6 1)⟩,⟨(R u1 Z817 1),(R (R Z4801 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1849,(R Z5286 u86 86),Z1849,Z1849⟩,⟨Z2663,(R Z6683 u52 52),Z2663,Z2663⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3875,(R Z7502 u28 28),(R (R Z192 u76 76) u84 84)⟩,⟨Z1075,(R (R Z4904 u84 84) u86 86),Z1075,Z1075⟩,⟨(R u7 Z1995 7),(R Z5408 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2948 57),(R Z6804 u52 52),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4218 u86 86) u107 107),(R Z7660 u98 98),(R u71 Z365 71)⟩,⟨(R Z1365 u28 28),Z5029,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2247,Z5600,Z2247,Z2247⟩,⟨Z3319,Z6896,Z3319,Z3319⟩⟩,⟨⟨Z653,Z4668,Z7824,Z653⟩,⟨(R u95 Z1641 95),(R Z5142 u84 84),(R u95 Z1641 95),(R u95 Z1641 95)⟩,⟨Z2486,(R Z5807 u107 107),Z2486,Z2486⟩,⟨Z3521,(R Z7080 u52 52),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3757,Z7328,(R u65 Z26 65)⟩,⟨Z864,(R (R Z4821 u12 12) u76 76),Z864,Z864⟩,⟨Z1879,(R Z5319 u90 90),Z1879,Z1879⟩,⟨(R Z2741 u54 54),Z6733,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨Z270,(R (R (R Z3982 u12 12) u76 76) u86 86),(R Z7539 u98 98),Z270⟩,⟨(R u71 Z1158 71),(R Z4926 u86 86),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2041,Z5443,Z2041,Z2041⟩,⟨(R u57 Z3033 57),(R Z6831 u98 98),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4334 u107 107),(R Z7709 u98 98),(R u65 Z421 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5064 u84 84) u86 86) u107 107),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2318,Z5634,Z2318,Z2318⟩,⟨Z3372,Z6939,Z3372,Z3372⟩⟩,⟨⟨Z686,(R (R (R Z4742 u12 12) u76 76) u107 107),Z686,Z686⟩,⟨(R u1 Z1674 1),(R Z5181 u84 84),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2518 57),Z5848,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3572,(R Z7149 u98 98),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3801,Z7404,(R u1 Z42 1)⟩,⟨Z922,(R (R Z4843 u12 12) u76 76),Z922,Z922⟩,⟨Z1921,(R Z5346 u90 90),Z1921,Z1921⟩,⟨(R u126 Z2806 126),Z6757,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4018 u12 12) u76 76),Z7582,(R u7 Z316 7)⟩,⟨Z1193,Z4952,Z1193,Z1193⟩,⟨(R Z2079 u120 120),Z5481,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3117,(R Z6857 u98 98),Z3117,Z3117⟩⟩,⟨⟨Z506,Z4416,(R Z7751 u28 28),Z506⟩,⟨(R u126 Z1536 126),(R Z5088 u84 84),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u62 Z2364 62),Z5685,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3418,(R Z6984 u98 98),Z3418,Z3418⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1765,(R Z5215 u86 86),Z1765,Z1765⟩,⟨(R (R Z2586 u52 52) u54 54),(R Z6095 u52 52),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3620,Z7198,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3837,(R (R Z7451 u28 28) u52 52),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z4874 u12 12) u76 76) u107 107),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1954,(R (R Z5382 u90 90) u107 107),Z1954,Z1954⟩,⟨(R u56 Z2888 56),Z6782,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z333 71),Z4116,Z7613,(R u71 Z333 71)⟩,⟨(R u121 Z1274 121),Z4991,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z5530,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨(R u127 Z3245 127),Z6875,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z620,Z4535,(R Z7800 u98 98),Z620⟩,⟨(R u127 (R u95 Z1595 95) 127),(R Z5116 u84 84),(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨(R u127 Z2443 127),Z5733,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3469,(R Z7029 u52 52),Z3469,Z3469⟩⟩,⟨⟨Z782,(R (R (R Z4780 u12 12) u76 76) u86 86),Z782,Z782⟩,⟨(R Z1817 u107 107),(R Z5241 u86 86),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2637 u52 52),Z6515,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3661,Z7244,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3732,(R Z7285 u52 52),(R u1 Z13 1)⟩,⟨(R u1 Z825 1),(R (R Z4806 u12 12) u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1853,(R Z5292 u86 86),Z1853,Z1853⟩,⟨Z2695,Z6716,Z2695,Z2695⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3879,(R Z7512 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,(R Z4909 u84 84),Z1088,Z1088⟩,⟨(R u71 Z2010 71),(R Z5422 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2961 121),(R Z6810 u98 98),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4248 u86 86),(R Z7671 u52 52),(R u71 Z369 71)⟩,⟨Z1375,Z5034,Z1375,Z1375⟩,⟨(R Z2263 u42 42),Z5606,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3327,Z6900,Z3327,Z3327⟩⟩,⟨⟨Z663,Z4695,(R Z7828 u52 52),Z663⟩,⟨Z1646,(R (R Z5157 u84 84) u107 107),Z1646,Z1646⟩,⟨Z2497,Z5818,Z2497,Z2497⟩,⟨Z3530,Z7102,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3762,(R Z7357 u28 28),(R u65 Z30 65)⟩,⟨Z877,(R (R Z4827 u12 12) u76 76),Z877,Z877⟩,⟨Z1895,(R Z5328 u90 90),Z1895,Z1895⟩,⟨Z2748,(R Z6740 u98 98),Z2748,Z2748⟩⟩,⟨⟨Z291,(R (R (R Z3988 u12 12) u76 76) u90 90),Z7547,Z291⟩,⟨(R u71 Z1167 71),(R Z4932 u86 86),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u56 Z2049 56),(R Z5455 u107 107),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u121 Z3048 121),Z6835,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4344,(R Z7716 u52 52),(R u65 Z428 65)⟩,⟨(R (R Z1470 u30 30) u31 31),(R (R Z5068 u84 84) u86 86),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨Z2332,Z5648,Z2332,Z2332⟩,⟨Z3378,(R Z6949 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4746 u12 12) u76 76),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1698 65),(R (R Z5196 u86 86) u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2538 121),Z6003,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3591,(R Z7156 u52 52),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3808,(R Z7415 u98 98),(R u65 Z62 65)⟩,⟨Z943,(R (R (R Z4850 u12 12) u76 76) u107 107),Z943,Z943⟩,⟨Z1925,(R Z5352 u90 90),Z1925,Z1925⟩,⟨(R u56 Z2826 56),Z6761,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4026 u12 12) u76 76),(R (R Z7589 u28 28) u98 98),(R u71 Z320 71)⟩,⟨Z1203,Z4959,Z1203,Z1203⟩,⟨Z2083,Z5488,Z2083,Z2083⟩,⟨(R Z3121 u122 122),(R (R Z6861 u52 52) u98 98),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R Z515 u12 12),Z4451,(R (R Z7757 u28 28) u52 52),(R Z515 u12 12)⟩,⟨(R u95 Z1581 95),(R Z5094 u84 84),(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨Z2402,Z5694,Z2402,Z2402⟩,⟨Z3427,(R (R Z6993 u28 28) u98 98),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1779,(R Z5220 u86 86),Z1779,Z1779⟩,⟨Z2599,Z6219,Z2599,Z2599⟩,⟨Z3635,Z7211,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z141,Z3854,(R Z7465 u98 98),Z141⟩,⟨Z1028,(R (R Z4879 u12 12) u76 76),Z1028,Z1028⟩,⟨(R (R Z1972 u98 98) u110 110),(R (R Z5388 u90 90) u107 107),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),Z6788,(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4142 u84 84),Z7623,(R u7 Z337 7)⟩,⟨(R u121 Z1280 121),Z4998,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2194,Z5537,Z2194,Z2194⟩,⟨(R u127 (R u95 Z3255 95) 127),(R Z6881 u52 52),(R u127 (R u95 Z3255 95) 127),(R u127 (R u95 Z3255 95) 127)⟩⟩,⟨⟨Z628,(R Z4598 u107 107),(R (R Z7806 u52 52) u98 98),Z628⟩,⟨Z1606,(R Z5121 u84 84),Z1606,Z1606⟩,⟨Z2461,Z5748,Z2461,Z2461⟩,⟨Z3489,Z7048,Z3489,Z3489⟩⟩,⟨⟨Z794,(R (R (R Z4786 u12 12) u76 76) u90 90),Z794,Z794⟩,⟨Z1822,(R Z5251 u86 86),Z1822,Z1822⟩,⟨Z2644,(R Z6555 u28 28),Z2644,Z2644⟩,⟨Z3670,(R Z7252 u28 28),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3738,(R Z7299 u98 98),(R u1 Z17 1)⟩,⟨(R u65 Z845 65),(R (R Z4811 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1863,(R Z5298 u86 86),Z1863,Z1863⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6723 u98 98),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3939 u107 107),Z7518,(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4915 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2018 71),Z5426,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6814,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4286 u90 90),(R Z7692 u28 28),(R u1 Z389 1)⟩,⟨(R u95 Z1384 95),Z5042,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R u106 Z2282 106),(R Z5621 u107 107),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3339,Z6920,Z3339,Z3339⟩⟩,⟨⟨(R Z675 u30 30),(R (R (R Z4733 u12 12) u76 76) u84 84),(R Z7838 u52 52),(R Z675 u30 30)⟩,⟨Z1652,(R Z5165 u84 84),Z1652,Z1652⟩,⟨(R Z2502 u110 110),Z5824,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3546,(R (R Z7129 u28 28) u98 98),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3778,(R (R Z7375 u52 52) u98 98),(R u65 Z34 65)⟩,⟨Z887,(R (R Z4832 u12 12) u76 76),Z887,Z887⟩,⟨Z1902,(R Z5333 u90 90),Z1902,Z1902⟩,⟨Z2761,Z6745,Z2761,Z2761⟩⟩,⟨⟨(R Z297 u86 86),(R (R Z3996 u12 12) u76 76),Z7558,(R Z297 u86 86)⟩,⟨(R u71 Z1174 71),(R Z4939 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2058,Z5459,Z2058,Z2058⟩,⟨Z3071,(R Z6841 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z440,(R Z4386 u107 107),(R (R Z7742 u28 28) u98 98),Z440⟩,⟨(R u95 Z1476 95),(R (R Z5075 u84 84) u90 90),(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5672 u107 107),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3385,(R Z6957 u52 52),Z3385,Z3385⟩⟩,⟨⟨(R Z704 u110 110),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u65 Z1704 65),(R (R Z5201 u86 86) u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2547 121),(R Z6023 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3596,Z7166,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3827,Z7427,(R u65 Z67 65)⟩,⟨(R Z966 u84 84),(R (R Z4854 u12 12) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1931,(R Z5358 u90 90),Z1931,Z1931⟩,⟨(R u127 Z2862 127),(R Z6769 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4044 u12 12) u76 76),(R Z7593 u28 28),(R u71 Z325 71)⟩,⟨(R (R Z1232 u86 86) u120 120),Z4971,(R (R Z1232 u86 86) u120 120),(R (R Z1232 u86 86) u120 120)⟩,⟨(R Z2105 u42 42),Z5494,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u62 Z3182 62),Z6866,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4492,(R Z7763 u28 28),(R (R Z541 u76 76) u107 107)⟩,⟨(R u95 Z1585 95),(R Z5098 u84 84),(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨(R Z2425 u63 63),(R Z5720 u107 107),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3443,(R (R Z6999 u28 28) u52 52),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4771 u12 12) u76 76) u86 86),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1790,(R Z5227 u86 86),Z1790,Z1790⟩,⟨(R (R Z2611 u98 98) u122 122),(R Z6311 u28 28),(R (R Z2611 u98 98) u122 122),(R (R Z2611 u98 98) u122 122)⟩,⟨Z3644,(R Z7219 u98 98),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3861,(R Z7481 u52 52),(R Z163 u12 12)⟩,⟨Z1046,(R (R Z4885 u12 12) u76 76),Z1046,Z1046⟩,⟨Z1977,(R Z5393 u90 90),Z1977,Z1977⟩,⟨(R u57 Z2939 57),Z6794,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4170 u84 84),(R Z7633 u28 28),(R u7 Z341 7)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5005,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2202,Z5560,Z2202,Z2202⟩,⟨(R u127 (R u126 Z3291 126) 127),Z6887,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z635,Z4624,(R Z7812 u98 98),Z635⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5127 u84 84),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2469,(R Z5792 u107 107),Z2469,Z2469⟩,⟨Z3501,Z7061,Z3501,Z3501⟩⟩,⟨⟨Z804,(R (R (R Z4791 u12 12) u76 76) u90 90),Z804,Z804⟩,⟨Z1829,(R Z5261 u86 86),Z1829,Z1829⟩,⟨Z2648,(R Z6617 u98 98),Z2648,Z2648⟩,⟨Z3677,(R Z7256 u28 28),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3750,(R Z7310 u28 28),(R u65 Z21 65)⟩,⟨(R u65 Z853 65),(R (R (R Z4817 u12 12) u76 76) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1870 u98 98),(R Z5313 u90 90),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6728,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z266,(R (R Z3976 u12 12) u76 76),(R Z7526 u28 28),Z266⟩,⟨(R u7 Z1139 7),(R (R Z4921 u86 86) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2023 71),Z5435,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3020 57),(R Z6821 u98 98),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4308 u90 90),(R Z7696 u28 28),(R u1 Z398 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5058 u84 84) u86 86),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2304,Z5628,Z2304,Z2304⟩,⟨Z3353,Z6928,Z3353,Z3353⟩⟩,⟨⟨Z679,(R (R Z4737 u12 12) u76 76),(R Z7849 u52 52),Z679⟩,⟨(R u1 Z1666 1),(R Z5170 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2507,Z5833,Z2507,Z2507⟩,⟨Z3566,(R Z7134 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3784,(R Z7393 u52 52),(R u1 Z38 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4838 u12 12) u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1911,(R Z5341 u90 90),Z1911,Z1911⟩,⟨(R Z2769 u125 125),Z6751,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4006 u12 12) u76 76),Z7567,(R u7 Z308 7)⟩,⟨Z1184,(R Z4944 u90 90),Z1184,Z1184⟩,⟨Z2071,(R Z5475 u107 107),Z2071,Z2071⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6845 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R (R Z464 u12 12) u42 42),Z4400,(R (R (R Z7746 u28 28) u52 52) u98 98),(R (R Z464 u12 12) u42 42)⟩,⟨(R u95 Z1487 95),(R (R Z5080 u84 84) u90 90),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u62 Z2351 62),(R Z5676 u107 107),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3412,Z6975,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1724,(R Z5210 u86 86),Z1724,Z1724⟩,⟨Z2560,Z6053,Z2560,Z2560⟩,⟨Z3616,(R Z7180 u98 98),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3831,(R Z7442 u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨Z971,(R (R (R Z4869 u12 12) u76 76) u107 107),Z971,Z971⟩,⟨(R Z1948 u54 54),(R Z5366 u90 90),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u127 Z2866 127),Z6775,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z329 71),Z4092,(R Z7605 u98 98),(R u71 Z329 71)⟩,⟨(R u57 Z1239 57),Z4983,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2126 121),Z5513,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3208 126),Z6870,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z599,Z4506,(R (R Z7768 u28 28) u52 52),Z599⟩,⟨(R u95 Z1590 95),(R (R Z5106 u84 84) u107 107),(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨Z2431,Z5727,Z2431,Z2431⟩,⟨Z3454,Z7017,Z3454,Z3454⟩⟩,⟨⟨Z774,(R (R (R Z4776 u12 12) u76 76) u86 86),Z774,Z774⟩,⟨(R Z1813 u107 107),(R Z5231 u86 86),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2630,(R Z6409 u28 28),Z2630,Z2630⟩,⟨Z3651,(R Z7225 u52 52),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3866,Z7494,(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1070 u86 86),(R (R Z4892 u12 12) u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u7 Z1987 7),(R Z5399 u90 90),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2944 57),Z6799,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4202 u86 86),(R Z7645 u28 28),(R u71 Z361 71)⟩,⟨Z1355,(R Z5021 u107 107),Z1355,Z1355⟩,⟨Z2209,Z5567,Z2209,Z2209⟩,⟨(R u126 Z3303 126),(R Z6891 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z649,Z4654,Z7818,Z649⟩,⟨(R u95 Z1637 95),(R Z5134 u84 84),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R Z2478 u64 64),(R Z5798 u107 107),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3512,(R Z7074 u98 98),Z3512,Z3512⟩⟩,⟨⟨(R Z809 u76 76),(R (R (R Z4795 u12 12) u76 76) u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1839 u52 52),(R (R Z5279 u86 86) u107 107),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2658,Z6639,Z2658,Z2658⟩,⟨Z3691,(R Z7269 u98 98),Z3691,Z3691⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38956 ok38956)
