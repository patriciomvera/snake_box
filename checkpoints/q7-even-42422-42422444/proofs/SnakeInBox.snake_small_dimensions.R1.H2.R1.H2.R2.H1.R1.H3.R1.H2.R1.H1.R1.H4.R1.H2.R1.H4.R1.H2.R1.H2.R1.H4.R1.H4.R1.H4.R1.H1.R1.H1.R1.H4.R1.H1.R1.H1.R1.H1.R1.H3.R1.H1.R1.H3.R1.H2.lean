import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s22342 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1035953267681312868) (lf 155653) (lf 155653)) (node (lf 15503646887) (lf 1116991671687921716) (lf 15503646887) (lf 15503646887)) (node (lf 16040714443) (lf 1103475376589717516) (lf 16040714443) (lf 16040714443)) (node (lf 3244303) (lf 8781650069469870669862) (lf 3244303) (lf 3244303))) (node (node (lf 385041) (lf 864774697110732824) (lf 385041) (lf 385041)) (node (lf 1450033) (lf 8265006136212335362102) (lf 1450033) (lf 1450033)) (node (lf 15101305051) (lf 138002669584458) (lf 15101305051) (lf 15101305051)) (lf 3490133)) (node (node (lf 7822122132367603810436) (lf 819740902544556060) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101717107974297) (lf 136347495776314) (lf 101717107974297) (lf 101717107974297)) (node (lf 1108016365720846502) (lf 13154680868) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 1008889888475185176)) (node (node (lf 6375612447) (lf 981879282807029804) (lf 6375612447) (lf 6375612447)) (node (lf 125907840311491) (lf 9150612001129799385178) (lf 125907840311491) (lf 125907840311491)) (node (lf 2056419) (lf 118756651302924) (lf 2056419) (lf 2056419)) (lf 864791193341919286))) (node (node (node (lf 1204363) (lf 126453166358630) (lf 1204363) (lf 1204363)) (node (lf 90067113590792198824411146) (lf 8265096207105371308084) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5839167571) (lf 1130500273828397082) (lf 5839167571) (lf 5839167571)) (node (lf 3277083) (lf 130855038550126) (lf 3277083) (lf 3277083))) (node (node (lf 1695919) (lf 83569997955096) (lf 1695919) (lf 1695919)) (node (lf 132504104607917) (lf 8855464076158700388406) (lf 132504104607917) (lf 132504104607917)) (node (lf 123710025195679) (lf 14496661516) (lf 123710025195679) (lf 123710025195679)) (lf 3490145)) (node (node (lf 711652314142883974) (lf 864776898818342940) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 16711622809) (lf 8412724209487914467392) (lf 16711622809) (lf 16711622809)) (node (lf 1630361895557480490) (lf 122057199960106) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1026906486276390940)) (node (node (lf 53330676293661) (lf 864785694911365164) (lf 53330676293661) (lf 53330676293661)) (node (lf 1663051) (lf 1080989263351119972) (lf 1663051) (lf 1663051)) (node (lf 8523800679) (lf 101165002129428) (lf 8523800679) (lf 8523800679)) (lf 125353654517818))) (node (node (node (lf 1237127) (lf 702645113209454616) (lf 1237127) (lf 1237127)) (node (lf 97318390292621) (lf 8486511179185817124916) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510599237781) (lf 1130500274499485732) (lf 121510599237781) (lf 121510599237781)) (lf 3309873)) (node (node (lf 14161191059) (lf 8855473066865280729112) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 105560230330426) (lf 1482805) (lf 1482805)) (node (lf 123709958095064) (lf 93468555034646) (lf 123709958095064) (lf 123709958095064)) (lf 3359091)) (node (node (lf 118759605084310) (lf 1008892086894460956) (lf 118759605084310) (lf 118759605084310)) (node (lf 1564735) (lf 9150666030031676768320) (lf 1564735) (lf 1564735)) (node (lf 132507192058031) (lf 122058542137406) (lf 132507192058031) (lf 132507192058031)) (lf 1035922481624170540)) (node (node (lf 12013887651) (lf 1008900882987483180) (lf 12013887651) (lf 12013887651)) (node (lf 182524098199564) (lf 16442900502) (lf 182524098199564) (lf 182524098199564)) (node (lf 1121531563521802424) (lf 828755799991205910) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 105562445267008))) (node (node (node (lf 80999653353768227677749252) (lf 8412526029114077249560) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243499) (lf 1080962875072053300) (lf 4228243499) (lf 4228243499)) (node (lf 1117015867454554264) (lf 1130534359763107882) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3342663)) (node (node (lf 99516071190675) (lf 810733700605444124) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107957911) (lf 1117012562409111610) (lf 101717107957911) (lf 101717107957911)) (node (lf 1099008066820260036) (lf 13154598938) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3408255)) (node (node (lf 981871590588432522) (lf 8043591158634331406380) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 35738356162593) (lf 1008926169741606998) (lf 35738356162593) (lf 35738356162593)) (node (lf 132507124760752) (lf 7453151215494289850380) (lf 132507124760752) (lf 132507124760752)) (lf 954862082686615563)) (node (node (lf 15369281669) (lf 7084369478396991160372) (lf 15369281669) (lf 15369281669)) (node (lf 130305886822541) (lf 2007236) (lf 130305886822541) (lf 130305886822541)) (node (lf 3219847) (lf 7010528444612839030810) (lf 3219847) (lf 3219847)) (lf 126452897726550)))) (node (node (node (node (lf 286739) (lf 1117018060974129252) (lf 286739) (lf 286739)) (node (lf 12416589991) (lf 8043645206227906461748) (lf 12416589991) (lf 12416589991)) (node (lf 132506252353743) (lf 1130488178931875862) (lf 132506252353743) (lf 132506252353743)) (node (lf 3178773) (lf 972881984525680682) (lf 3178773) (lf 3178773))) (node (node (lf 1187975) (lf 9150449835259330035736) (lf 1187975) (lf 1187975)) (node (lf 91882494649641645491191824) (lf 9150449851752004452406) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 15101305045) (lf 81373255860236) (lf 15101305045) (lf 15101305045)) (lf 3424599)) (node (node (lf 7822230220957885309060) (lf 1026906483658801180) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12416639129) (lf 8265060184905422045248) (lf 12416639129) (lf 12416639129)) (node (lf 8121098343) (lf 104464745218086) (lf 8121098343) (lf 8121098343)) (lf 1116976279532273688)) (node (node (lf 4228112407) (lf 94565114003500) (lf 4228112407) (lf 4228112407)) (node (lf 125907840311429) (lf 1080983764853407834) (lf 125907840311429) (lf 125907840311429)) (node (lf 1859763) (lf 7010555458514021908492) (lf 1859763) (lf 1859763)) (lf 1035927979182309430))) (node (node (node (lf 1597587) (lf 1117024658312331376) (lf 1597587) (lf 1597587)) (node (lf 783720904639398026) (lf 981883680853770292) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14295916739) (lf 138002669191194) (lf 14295916739) (lf 14295916739)) (node (lf 3244321) (lf 122059750834270) (lf 3244321) (lf 3244321))) (node (node (lf 3288473613) (lf 8486484142194890063896) (lf 3288473613) (lf 3288473613)) (node (lf 16174686353) (lf 8855473083357955145782) (lf 16174686353) (lf 16174686353)) (node (lf 1008928926708908190) (lf 9932374036) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3506533)) (node (node (lf 1253401) (lf 8486457122796149047324) (lf 1253401) (lf 1253401)) (node (lf 3959775259) (lf 9150593972437638709312) (lf 3959775259) (lf 3959775259)) (node (lf 15906676941) (lf 13960085552) (lf 15906676941) (lf 15906676941)) (lf 1080949681804935196)) (node (node (lf 87046201075363972919787536) (lf 8855355984270085161004) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 99740291179273090748661770) (lf 126452293779558) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986798647) (lf 7010528441314304147476) (lf 7986798647) (lf 7986798647)) (lf 9329000506))) (node (node (node (lf 221195) (lf 8264916047727113371672) (lf 221195) (lf 221195)) (node (lf 130303739076749) (lf 8486529193584326639668) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834406036) (lf 1130500274633703462) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3424567)) (node (node (lf 12013756563) (lf 774704901707366428) (lf 12013756563) (lf 12013756563)) (node (lf 1098979476296319140) (lf 981896874993221690) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1859683) (lf 13154566166) (lf 1859683) (lf 1859683)) (lf 3252619)) (node (node (lf 50031738740763) (lf 8855473069064303984668) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823216705591) (lf 8855473095452583051340) (lf 69823216705591) (lf 69823216705591)) (node (lf 131957436039342) (lf 1769668) (lf 131957436039342) (lf 131957436039342)) (lf 1080958477897957420)) (node (node (lf 55528894341157) (lf 9150611975841031946284) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912724082885) (lf 2056224) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056413) (lf 118759605059606) (lf 2056413) (lf 2056413)) (lf 1035940071326973963))) (node (node (node (lf 86321394720901) (lf 810731504266543128) (lf 86321394720901) (lf 86321394720901)) (node (lf 7449600047) (lf 100061329965110) (lf 7449600047) (lf 7449600047)) (node (lf 1794139) (lf 1130534360165761072) (lf 1794139) (lf 1794139)) (lf 3260747)) (node (node (lf 117110136283283) (lf 810733701947621404) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107859607) (lf 1117015860944044090) (lf 101717107859607) (lf 101717107859607)) (node (lf 1099008066820014244) (lf 11811553312) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 105562176487435)) (node (node (lf 15944730714125) (lf 8855247897879028072492) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115624272048) (lf 1117012562409111638) (lf 106115624272048) (lf 106115624272048)) (node (lf 811091) (lf 6493929530858903093260) (lf 811091) (lf 811091)) (lf 981883684142137396)) (node (node (lf 8412526040113556504708) (lf 8486322028001467220020) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8707854109071898083468) (lf 2007248) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 3318163) (lf 8191210137324945391642) (lf 3318163) (lf 3318163)) (lf 136348770959446)))) (node (node (node (node (lf 1138821) (lf 126453166194790) (lf 1138821) (lf 1138821)) (node (lf 11812520100) (lf 864790091615698996) (lf 11812520100) (lf 11812520100)) (node (lf 132506252353681) (lf 1130500273559961622) (lf 132506252353681) (lf 132506252353681)) (node (lf 3227927) (lf 972881984928333872) (lf 3227927) (lf 3227927))) (node (node (lf 1302667) (lf 954846689658306584) (lf 1302667) (lf 1302667)) (node (lf 132503030849709) (lf 954863185017077814) (lf 132503030849709) (lf 132503030849709)) (node (lf 14832803997) (lf 90169349013516) (lf 14832803997) (lf 14832803997)) (lf 3440987)) (node (node (lf 47832447000599) (lf 7822284264148849655836) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115288703129) (lf 981890277923536960) (lf 106115288703129) (lf 106115288703129)) (node (lf 925797) (lf 14496874534) (lf 925797) (lf 925797)) (lf 810733698323546123)) (node (node (lf 12819095707) (lf 7527136367765052981292) (lf 12819095707) (lf 12819095707)) (node (lf 1026932878448541828) (lf 1035951068054077536) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2007269) (lf 7010438369321756573716) (lf 2007269) (lf 2007269)) (lf 105557411708939))) (node (node (node (lf 2483134469) (lf 7526974227183351070744) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 1080962874132316212) (lf 1417261) (lf 1417261)) (node (lf 981901281160872082) (lf 138000118136864) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3211559) (lf 118760410693694) (lf 3211559) (lf 3211559))) (node (node (lf 14027202705) (lf 8486511163792654336024) (lf 14027202705) (lf 14027202705)) (node (lf 3959857203) (lf 1116992771602710582) (lf 3959857203) (lf 3959857203)) (node (lf 23623114846) (lf 13154549780) (lf 23623114846) (lf 23623114846)) (lf 3441003)) (node (node (lf 101715094462613) (lf 1080949679992782876) (lf 101715094462613) (lf 101715094462613)) (node (lf 483373) (lf 8855464081656258527296) (lf 483373) (lf 483373)) (node (lf 1957999) (lf 1704120) (lf 1957999) (lf 1957999)) (lf 864785695783780396)) (node (node (lf 2886000675) (lf 1080958476085805100) (lf 2886000675) (lf 2886000675)) (node (lf 120410282221763) (lf 1117024657037197418) (lf 120410282221763) (lf 120410282221763)) (node (lf 16577781943) (lf 118760410349588) (lf 16577781943) (lf 16577781943)) (lf 136348770959418))) (node (node (node (lf 1269899) (lf 774702707247513624) (lf 1269899) (lf 1269899)) (node (lf 1062944631225090188) (lf 1026919679543509044) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7986667543) (lf 1103512761730449446) (lf 7986667543) (lf 7986667543)) (lf 3350935)) (node (node (lf 29139004497941) (lf 8412490002516081475612) (lf 29139004497941) (lf 29139004497941)) (node (lf 1098979476296204436) (lf 119852807929914) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 15504023779) (lf 122055857782806) (lf 15504023779) (lf 15504023779)) (lf 3449251)) (node (node (lf 85232590957989897410068490) (lf 9150666010240467468316) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 864796144030826654) (lf 8265123246295321624660) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7584210993) (lf 14497169482) (lf 7584210993) (lf 7584210993)) (lf 94567329153068)) (node (node (lf 15369281699) (lf 1035922480751755308) (lf 15369281699) (lf 15369281699)) (node (lf 112713566560397) (lf 16845684774) (lf 112713566560397) (lf 112713566560397)) (node (lf 137455329968348) (lf 8191210135125922136086) (lf 137455329968348) (lf 137455329968348)) (lf 116557292945492))) (node (node (node (lf 95118293049477) (lf 864774695634288664) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040468655) (lf 1035927976698921014) (lf 16040468655) (lf 16040468655)) (node (lf 1558297154224209946) (lf 16846094520) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3391821)) (node (node (lf 99516071190661) (lf 819740897981153308) (lf 99516071190661) (lf 99516071190661)) (node (lf 7010591510958326464662) (lf 1080989262411497530) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 843815) (lf 13556596768) (lf 843815) (lf 843815)) (lf 702645114081869848)) (node (node (lf 120956816408724) (lf 7084369473998944649260) (lf 120956816408724) (lf 120956816408724)) (node (lf 614467) (lf 125352782102614) (lf 614467) (lf 614467)) (node (lf 2056437) (lf 882790198755409932) (lf 2056437) (lf 2056437)) (lf 98963160465419)) (node (node (lf 1324114368627269666) (lf 954862082686664756) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 7449731147) (lf 16443490398) (lf 7449731147) (lf 7449731147)) (node (lf 3383707) (lf 1071961172301299744) (lf 3383707) (lf 3383707)) (lf 1035947767908483083)))) (node (node (node (node (lf 1138823) (lf 1117019159478976523) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 8043699249423435006004) (lf 1400875) (lf 1400875)) (node (lf 8855446076609906966672) (lf 137999044313114) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3522841) (lf 118760007991358) (lf 3522841) (lf 3522841))) (node (node (lf 1433735) (lf 9150539907251877609496) (lf 1433735) (lf 1433735)) (node (lf 12953460909) (lf 8486484158687564480566) (lf 12953460909) (lf 12953460909)) (node (lf 69825498701915) (lf 104463000387596) (lf 69825498701915) (lf 69825498701915)) (lf 3318163)) (node (node (lf 87421443301523) (lf 8486367050803601473564) (lf 87421443301523) (lf 87421443301523)) (node (lf 136901614280857) (lf 105561572687936) (lf 136901614280857) (lf 136901614280857)) (node (lf 61030076604459) (lf 12349423658) (lf 61030076604459) (lf 61030076604459)) (lf 864776899690758172)) (node (node (lf 14966841503) (lf 8486367059599694495788) (lf 14966841503) (lf 14966841503)) (node (lf 712771) (lf 9150621013826612281444) (lf 712771) (lf 712771)) (node (lf 8523817079) (lf 7010456383720266088468) (lf 8523817079) (lf 8523817079)) (lf 5771837451))) (node (node (node (lf 13221601413) (lf 8486204919017992585240) (lf 13221601413) (lf 13221601413)) (node (lf 3020251173) (lf 8855419039062914973748) (lf 3020251173) (lf 3020251173)) (node (lf 186922681647124) (lf 138004682096672) (lf 186922681647124) (lf 186922681647124)) (node (lf 3309867) (lf 999917877283504190) (lf 3309867) (lf 3309867))) (node (node (lf 1812127763) (lf 8855464059666025971736) (lf 1812127763) (lf 1812127763)) (node (lf 12148170899) (lf 981890277923356730) (lf 12148170899) (lf 12148170899)) (node (lf 123710025212121) (lf 122055723565076) (lf 123710025212121) (lf 123710025212121)) (lf 3285391)) (node (node (lf 101165338640532) (lf 8412724189696705167388) (lf 101165338640532) (lf 101165338640532)) (node (lf 532509) (lf 1035933475868033088) (lf 532509) (lf 532509)) (node (lf 69826438324327) (lf 13154893886) (lf 69826438324327) (lf 69826438324327)) (lf 1008900883859898412)) (node (node (lf 15235063971) (lf 981879283881033772) (lf 15235063971) (lf 15235063971)) (node (lf 981896882577490058) (lf 16442818572) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 136905775325369) (lf 8191048005539336503318) (lf 136905775325369) (lf 136905775325369)) (lf 1035933476472012864))) (node (node (node (lf 24740957921293) (lf 7822230218754297856024) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288719399) (lf 1035926878798266420) (lf 3288719399) (lf 3288719399)) (node (lf 136903762026649) (lf 138001058709546) (lf 136903762026649) (lf 136903762026649)) (lf 3211591)) (node (node (lf 46732801187861) (lf 6715425576528734748700) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512784544503578646) (lf 8456421434) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15504007331) (lf 93468823470106) (lf 15504007331) (lf 15504007331)) (lf 3219847)) (node (node (lf 711654513434574986) (lf 810742494819418156) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 864796144030826654) (lf 8855473099850629562452) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 132507057660081) (lf 14899937374) (lf 132507057660081) (lf 132507057660081)) (lf 864790088797028363)) (node (node (lf 11611185285) (lf 9150666019036560490540) (lf 11611185285) (lf 11611185285)) (node (lf 114912724033677) (lf 16845766704) (lf 114912724033677) (lf 114912724033677)) (node (lf 1720444884563509310) (lf 107762474549274) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 119855827861590))) (node (node (node (lf 7526974222789667537028) (lf 1080947480969297944) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819226791) (lf 100064014319670) (lf 12819226791) (lf 12819226791)) (node (lf 9224371956933029675162) (lf 138002669486142) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3375445)) (node (node (lf 117108525670533) (lf 8486322014807327686684) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651826838) (lf 1080990361923141690) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108016365720846502) (lf 15972810784) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 83571943882776)) (node (node (lf 1302559) (lf 9150404810258172526636) (lf 1302559) (lf 1302559)) (node (lf 14161633475) (lf 1117024657037197398) (lf 14161633475) (lf 14161633475)) (node (lf 2056439) (lf 101164465258508) (lf 2056439) (lf 2056439)) (lf 1116991672695062580)) (node (node (lf 12282290339) (lf 1026919677798334516) (lf 12282290339) (lf 12282290339)) (node (lf 14027448523) (lf 1130488178260787212) (lf 14027448523) (lf 14027448523)) (node (lf 3260685) (lf 118759605190694) (lf 3260685) (lf 3260685)) (lf 1035951066443415563))))) (node (node (node (node (node (lf 286725) (lf 1035953265466703883) (lf 286725) (lf 286725)) (node (lf 8486322024707295297670) (lf 98964502691892) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040845519) (lf 1103478675124649996) (lf 16040845519) (lf 16040845519)) (node (lf 3260687) (lf 972874287944171562) (lf 3260687) (lf 3260687))) (node (node (lf 647215) (lf 8412580072309605793816) (lf 647215) (lf 647215)) (node (lf 62126769446957) (lf 8412580088802280210486) (lf 62126769446957) (lf 62126769446957)) (node (lf 14832853205) (lf 1130525565817438282) (lf 14832853205) (lf 14832853205)) (lf 3539285)) (node (node (lf 7822230220957885309074) (lf 864776894657544220) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953526455) (lf 8456585274) (lf 12953526455) (lf 12953526455)) (node (lf 7584145509) (lf 13959987236) (lf 7584145509) (lf 7584145509)) (lf 1026904286984699928)) (node (node (lf 2080595991) (lf 1008900880973905964) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182403) (lf 8855473103149164445786) (lf 125908377182403) (lf 125908377182403)) (node (lf 2056403) (lf 7010501415318493364236) (lf 2056403) (lf 2056403)) (lf 100064618528822))) (node (node (node (lf 1335435) (lf 131948912394251) (lf 1335435) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 8486457135990288580660) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107603027) (lf 138001058578458) (lf 6107603027) (lf 6107603027)) (node (lf 3293467) (lf 114362766786634) (lf 3293467) (lf 3293467))) (node (node (lf 7600842271574581133446) (lf 83571340132376) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 132503030833297) (lf 9150611981338590085174) (lf 132503030833297) (lf 132503030833297)) (node (lf 123160269373646) (lf 122055186694156) (lf 123160269373646) (lf 123160269373646)) (lf 3514795)) (node (node (lf 819738705199775878) (lf 8265060165114212745244) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9150449853405433594008) (lf 8486511185782886891584) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 16175177957) (lf 130853293113386) (lf 16175177957) (lf 16175177957)) (lf 1035913685262712860)) (node (node (lf 53330676293657) (lf 918828887755554860) (lf 53330676293657) (lf 53330676293657)) (node (lf 58829979623499) (lf 1117018060370149476) (lf 58829979623499) (lf 58829979623499)) (node (lf 8523800663) (lf 855765297221861396) (lf 8523800663) (lf 8523800663)) (lf 126450682773515))) (node (node (node (lf 1368199) (lf 6641602569237720039448) (lf 1368199) (lf 1368199)) (node (lf 95119232770189) (lf 8855446060660679245876) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307415701) (lf 1130514568150859812) (lf 119311307415701) (lf 119311307415701)) (lf 3522869)) (node (node (lf 10403111059) (lf 1035911485635477528) (lf 10403111059) (lf 10403111059)) (node (lf 1387137825643986964) (lf 1080969471201902650) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123709958095056) (lf 96767089967126) (lf 123709958095056) (lf 123709958095056)) (lf 3391859)) (node (node (lf 118759605084308) (lf 8486529180390187106332) (lf 118759605084308) (lf 118759605084308)) (node (lf 35738356244535) (lf 1080969472141819968) (lf 35738356244535) (lf 35738356244535)) (node (lf 131957436235982) (lf 130854635290686) (lf 131957436235982) (lf 131957436235982)) (lf 94565113888779)) (node (node (lf 15235113123) (lf 8486529189186280128556) (lf 15235113123) (lf 15235113123)) (node (lf 182524098199564) (lf 16845553686) (lf 182524098199564) (lf 182524098199564)) (node (lf 136905573990584) (lf 855785094336987158) (lf 136905573990584) (lf 136905573990584)) (lf 1116998270033264704))) (node (node (node (lf 81000833945388945089052676) (lf 8486313005409049673752) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468971) (lf 1116991672091082804) (lf 7449468971) (lf 7449468971)) (node (lf 136354006204568) (lf 138001058758704) (lf 136354006204568) (lf 136354006204568)) (lf 3162443)) (node (node (lf 117108257235091) (lf 8043591149838238384156) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015777091751) (lf 119855223881786) (lf 105015777091751) (lf 105015777091751)) (node (lf 1099008066820260004) (lf 13959905306) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3441023)) (node (node (lf 1286173) (lf 8264952087519248678956) (lf 1286173) (lf 1286173)) (node (lf 1441187619047604256) (lf 1026940568519524438) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 132506990543024) (lf 972858892767887372) (lf 132506990543024) (lf 132506990543024)) (lf 954862086377865268)) (node (node (lf 125906229502117) (lf 7822239241346715402292) (lf 125906229502117) (lf 125906229502117)) (node (lf 8707854109071898132676) (lf 2056388) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 3227907) (lf 7010555466210603302938) (lf 3227907) (lf 3227907)) (lf 126450683002891)))) (node (node (node (node (lf 548899) (lf 1117018061242564708) (lf 548899) (lf 548899)) (node (lf 12416589989) (lf 8265006135112823734324) (lf 12416589989) (lf 12416589989)) (node (lf 132506252353741) (lf 137998775877654) (lf 132506252353741) (lf 132506252353741)) (node (lf 3227925) (lf 909834888277475370) (lf 3227925) (lf 3227925))) (node (node (lf 1302673) (lf 864774699795087384) (lf 1302673) (lf 1302673)) (node (lf 11216124835161333678096) (lf 918834387998048310) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 15101305037) (lf 82472767504396) (lf 15101305037) (lf 15101305037)) (lf 3490135)) (node (node (lf 1237015) (lf 85769020981276) (lf 1237015) (lf 1237015)) (node (lf 16711622839) (lf 918839885556187200) (lf 16711622839) (lf 16711622839)) (node (lf 925799) (lf 13154697254) (lf 925799) (lf 925799)) (lf 1116976279800709144)) (node (node (lf 6375596055) (lf 1080958476085575724) (lf 6375596055) (lf 6375596055)) (node (lf 125908377182341) (lf 9150666044325327929434) (lf 125908377182341) (lf 125908377182341)) (node (lf 1728691) (lf 972874285930905612) (lf 1728691) (lf 1728691)) (lf 100064887128118))) (node (node (node (lf 1597603) (lf 136348771008632) (lf 1597603) (lf 1597603)) (node (lf 95669055742090) (lf 1008905279020646452) (lf 95669055742090) (lf 95669055742090)) (node (lf 14295916691) (lf 1130525562596212762) (lf 14295916691) (lf 14295916691)) (node (lf 3277089) (lf 122060287705182) (lf 3277089) (lf 3277089))) (node (node (lf 3288604689) (lf 981868288764755992) (lf 3288604689) (lf 3288604689)) (node (lf 132504104607889) (lf 1035927978309894198) (lf 132504104607889) (lf 132504104607889)) (node (lf 123160269275294) (lf 91269397528596) (lf 123160269275294) (lf 123160269275294)) (lf 3178857)) (node (node (lf 18143619768341) (lf 8855392004271011168284) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638576050203) (lf 1008911878103760960) (lf 34638576050203) (lf 34638576050203)) (node (lf 15906676909) (lf 12752191550) (lf 15906676909) (lf 15906676909)) (lf 810742494416699403)) (node (node (lf 1335331) (lf 9150503889449974857772) (lf 1335331) (lf 1335331)) (node (lf 99740291233317385788735498) (lf 9150666050922397696102) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986667575) (lf 118759605043220) (lf 7986667575) (lf 7986667575)) (lf 131950724382778))) (node (node (node (lf 352267) (lf 8412490000317058220056) (lf 352267) (lf 352267)) (node (lf 792728653582860428) (lf 1026919678201331764) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9003002017000365523092) (lf 1130507971215212582) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3506487)) (node (node (lf 14161240211) (lf 7084324429206577840156) (lf 14161240211) (lf 14161240211)) (node (lf 1098979476296319124) (lf 1117004865827602490) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6913040483) (lf 111060741341206) (lf 6913040483) (lf 6913040483)) (lf 3375481)) (node (node (lf 85231410240267290920763402) (lf 9150620974244193681436) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 96111964126363120197550110) (lf 981901273039814740) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1080995317645164718) (lf 14899773534) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1116987274648551468)) (node (node (lf 10773132750418740527108) (lf 1035922479409578028) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 121510062301387) (lf 16443015204) (lf 121510062301387) (lf 121510062301387)) (node (lf 2007277) (lf 999900282413105174) (lf 2007277) (lf 2007277)) (lf 1080976069815566412))) (node (node (node (lf 95118293082253) (lf 819738698957897752) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702699) (lf 981884780365168694) (lf 11879702699) (lf 11879702699)) (node (lf 52232909840411) (lf 138001461477438) (lf 52232909840411) (lf 52232909840411)) (lf 3293515)) (node (node (lf 86321931657349) (lf 8855247889082935050268) (lf 86321931657349) (lf 86321931657349)) (node (lf 135802102669463) (lf 123153758814266) (lf 135802102669463) (lf 135802102669463)) (node (lf 1892455) (lf 1507360) (lf 1892455) (lf 1892455)) (lf 126452897726475)) (node (node (lf 18143888187405) (lf 9150395803058917769260) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953567416) (lf 1117015860944044118) (lf 12953567416) (lf 12953567416)) (node (lf 679987) (lf 6272586616372495335436) (lf 679987) (lf 679987)) (lf 1026919677798285323)) (node (node (lf 1368103) (lf 8855256909476329340980) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 2056400) (lf 1695823) (lf 1695823)) (node (lf 3449251) (lf 114362363887642) (lf 3449251) (lf 3449251)) (lf 9060728918)))) (node (node (node (node (lf 1204357) (lf 1080990361923141643) (lf 1204357) (lf 1204357)) (node (lf 12349391012) (lf 8855301945472603127860) (lf 12349391012) (lf 12349391012)) (node (lf 1080987069898670284) (lf 1130507970141470742) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3277079) (lf 8191210149419573297200) (lf 3277079) (lf 3277079))) (node (node (lf 1433739) (lf 8043735262827291246616) (lf 1433739) (lf 1433739)) (node (lf 12953460911) (lf 1026920777310191670) (lf 12953460911) (lf 12953460911)) (node (lf 14832738461) (lf 91268860657676) (lf 14832738461) (lf 14832738461)) (lf 3473755)) (node (node (lf 10256632915856673923090) (lf 864776896133988380) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 136902151184565) (lf 1026926274868330560) (lf 136902151184565) (lf 136902151184565)) (node (lf 991333) (lf 122056931524646) (lf 991333) (lf 991333)) (lf 810733704162213916)) (node (node (lf 14966579355) (lf 7822284272944942678060) (lf 14966579355) (lf 14966579355)) (node (lf 1026937276495052932) (lf 9150666047623862812768) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2007253) (lf 693635708623208468) (lf 2007253) (lf 2007253)) (lf 105562444922938))) (node (node (node (lf 2483200005) (lf 702645110525100056) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131685) (lf 1116991671688151092) (lf 26941055131685) (lf 26941055131685)) (node (lf 1744981) (lf 138001460477984) (lf 1744981) (lf 1744981)) (node (lf 3227943) (lf 999906882167226430) (lf 3227943) (lf 3227943))) (node (node (lf 1204243) (lf 8855446045267516456984) (lf 1204243) (lf 1204243)) (node (lf 3959873587) (lf 918839882200645690) (lf 3959873587) (lf 3959873587)) (node (lf 193520556818464) (lf 111060607123476) (lf 193520556818464) (lf 193520556818464)) (lf 3457387)) (node (node (lf 119307280507029) (lf 1116978477548617756) (lf 119307280507029) (lf 119307280507029)) (node (lf 483357) (lf 1026926276613275712) (lf 483357) (lf 483357)) (node (lf 62129856929895) (lf 1769656) (lf 62129856929895) (lf 62129856929895)) (lf 918828887084204043)) (node (node (lf 11208532131) (lf 94566456410156) (lf 11208532131) (lf 11208532131)) (node (lf 8043708269824413548682) (lf 131949851967594) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136356019617974) (lf 936859783100186644) (lf 136356019617974) (lf 136356019617974)) (lf 9329164346))) (node (node (node (lf 1400971) (lf 6715425574329711493144) (lf 1400971) (lf 1400971)) (node (lf 1062946280693858444) (lf 1035926877456089140) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12618104422856248672278) (lf 1130534359494672422) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3506497)) (node (node (lf 46731190542357) (lf 8486276978811053899804) (lf 46731190542357) (lf 46731190542357)) (node (lf 1499191) (lf 123151745466426) (lf 1499191) (lf 1499191)) (node (lf 15369789635) (lf 130851950936086) (lf 15369789635) (lf 15369789635)) (lf 3506553)) (node (node (lf 87421711769747) (lf 1080949680932519964) (lf 87421711769747) (lf 87421711769747)) (node (lf 105565935550638) (lf 8855464092651374805076) (lf 105565935550638) (lf 105565935550638)) (node (lf 202317723713584) (lf 122059347443786) (lf 202317723713584) (lf 202317723713584)) (lf 819754091852234763)) (node (node (lf 125905692565667) (lf 1080958476085968940) (lf 125905692565667) (lf 125905692565667)) (node (lf 130305886871693) (lf 16443064362) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826438225983) (lf 765696601867157530) (lf 69826438225983) (lf 69826438225983)) (lf 1035944471588290644))) (node (node (node (lf 112710479093893) (lf 1008889885857628184) (lf 112710479093893) (lf 112710479093893)) (node (lf 11745452199) (lf 100062672142390) (lf 11745452199) (lf 11745452199)) (node (lf 1558295504352788506) (lf 138003608961118) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3440973)) (node (node (lf 117108257235077) (lf 7084369465202851627036) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653869361651925158) (lf 1117018059967332410) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7449927719) (lf 1703968) (lf 7449927719) (lf 7449927719)) (lf 810731504870522904)) (node (node (lf 120956816408716) (lf 8412535047308448284716) (lf 120956816408716) (lf 120956816408716)) (node (lf 13624713411) (lf 126450951569494) (lf 13624713411) (lf 13624713411)) (node (lf 2007267) (lf 7453178237092054122508) (lf 2007267) (lf 2007267)) (lf 98965375500340)) (node (node (lf 1324114369164197927) (lf 98961818337332) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 778319) (lf 16846143582) (lf 778319) (lf 778319)) (node (lf 3178765) (lf 972870989006585892) (lf 3178765) (lf 3178765)) (lf 1117012563684425818)))) (node (node (node (node (lf 1204359) (lf 1117019160754192486) (lf 1204359) (lf 1204359)) (node (lf 58827831877675) (lf 9150503893848021368884) (lf 58827831877675) (lf 58827831877675)) (node (lf 1080987069898670224) (lf 1130493676758532122) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3162395) (lf 999903583229689918) (lf 3162395) (lf 3162395))) (node (node (lf 1695879) (lf 981868287690981400) (lf 1695879) (lf 1695879)) (node (lf 11879686289) (lf 981884782781349942) (lf 11879686289) (lf 11879686289)) (node (lf 69825498701911) (lf 13154484236) (lf 69825498701911) (lf 69825498701911)) (lf 3375457)) (node (node (lf 100615582834835) (lf 864776897476165660) (lf 100615582834835) (lf 100615582834835)) (node (lf 12953526425) (lf 8412697187890150195264) (lf 12953526425) (lf 12953526425)) (node (lf 1630363545429098570) (lf 104465013653546) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 954848888546885643)) (node (node (lf 53328528793629) (lf 864785693569187884) (lf 53328528793629) (lf 53328528793629)) (node (lf 712783) (lf 1035953267077333092) (lf 712783) (lf 712783)) (node (lf 8121147495) (lf 7453178241490100633620) (lf 8121147495) (lf 8121147495)) (lf 119852807700491))) (node (node (node (lf 11074183301) (lf 702645111867277336) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 9150566944242804670516) (lf 24741897609229) (lf 24741897609229)) (node (lf 22817710100) (lf 1130494776941264932) (lf 22817710100) (lf 22817710100)) (node (lf 3178801) (lf 1071975471321563198) (lf 3178801) (lf 3178801))) (node (node (lf 10134659219) (lf 9150611964845915668504) (lf 10134659219) (lf 10134659219)) (node (lf 12282388643) (lf 1008911876090232890) (lf 12282388643) (lf 12282388643)) (node (lf 123710025212113) (lf 130851816718356) (lf 123710025212113) (lf 123710025212113)) (lf 3309935)) (node (node (lf 118757524684948) (lf 8486511165991677591580) (lf 118757524684948) (lf 118757524684948)) (node (lf 434221) (lf 1080969471202246720) (lf 434221) (lf 434221)) (node (lf 69826438291535) (lf 111063425695806) (lf 69826438291535) (lf 69826438291535)) (lf 1026915279751708683)) (node (node (lf 11476983971) (lf 981879285223211052) (lf 11476983971) (lf 11476983971)) (node (lf 981897982089117834) (lf 16845471756) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136905708437720) (lf 6272631657866327261206) (lf 136905708437720) (lf 136905708437720)) (lf 1035933474257109003))) (node (node (node (lf 42333143965709) (lf 810731501582188568) (lf 42333143965709) (lf 42333143965709)) (node (lf 4228259887) (lf 1080962874132480052) (lf 4228259887) (lf 4228259887)) (node (lf 136904298930329) (lf 1130507971483648042) (lf 136904298930329) (lf 136904298930329)) (lf 3227975)) (node (node (lf 83417800140907063963435012) (lf 810733698726395932) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11437512780695877238806) (lf 1008926169741606970) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1876069) (lf 96767358402586) (lf 1876069) (lf 1876069)) (lf 3416479)) (node (node (lf 8043492070650799079562) (lf 7084360466799689891884) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015575691422) (lf 1035944470984310868) (lf 105015575691422) (lf 105015575691422)) (node (lf 132507124990160) (lf 6272559594774731063308) (lf 132507124990160) (lf 132507124990160)) (lf 864790093830291508)) (node (node (lf 15369347237) (lf 1080958477025542188) (lf 15369347237) (lf 15369347237)) (node (lf 121510062301325) (lf 2007224) (lf 121510062301325) (lf 121510062301325)) (node (lf 3162371) (lf 909811792090497050) (lf 3162371) (lf 3162371)) (lf 119856096297046))) (node (node (node (lf 7527046280383705464964) (lf 1116976278525132824) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040452263) (lf 7822284278442500816950) (lf 16040452263) (lf 16040452263)) (node (lf 9224371956933029609626) (lf 138003206357054) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3391829)) (node (node (lf 117110136348821) (lf 819740901202378780) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653868811560468630) (lf 1117019159478976570) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 130857387704486) (lf 93469494558756) (lf 130857387704486) (lf 130857387704486)) (lf 864774700399067160)) (node (node (lf 2214846491) (lf 819749698637578284) (lf 2214846491) (lf 2214846491)) (node (lf 15235375299) (lf 136347898544214) (lf 15235375299) (lf 15235375299)) (node (lf 2023651) (lf 855760899175350284) (lf 2023651) (lf 2023651)) (lf 1116991671687872523)) (node (node (lf 15503515811) (lf 1035926877187293236) (lf 15503515811) (lf 15503515811)) (node (lf 14966989007) (lf 137998104789004) (lf 14966989007) (lf 14966989007)) (node (lf 3293453) (lf 1071957877524906022) (lf 3293453) (lf 3293453)) (lf 1117015860944044043))))) (node (node (node (node (node (lf 286731) (lf 1080989262411497483) (lf 286731) (lf 286731)) (node (lf 11879637157) (lf 7822284277342989189172) (lf 11879637157) (lf 11879637157)) (node (lf 123709085573325) (lf 138001058463756) (lf 123709085573325) (lf 123709085573325)) (node (lf 3293455) (lf 118759605223466) (lf 3293455) (lf 3293455))) (node (node (lf 9961593105864873607178) (lf 8486367048604578218008) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 11215908654132681342992) (lf 8486367065097252634678) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14832853197) (lf 1130534361910591562) (lf 14832853197) (lf 14832853197)) (lf 3359063)) (node (node (lf 7822230218758660702340) (lf 981870486714007580) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106115288719513) (lf 1117024657037197370) (lf 106115288719513) (lf 106115288719513)) (node (lf 8121016421) (lf 14496858148) (lf 8121016421) (lf 8121016421)) (lf 1035911486239457304)) (node (node (lf 4228112411) (lf 1026915279751823404) (lf 4228112411) (lf 4228112411)) (node (lf 125908377247941) (lf 9150621008329054142554) (lf 125908377247941) (lf 125908377247941)) (node (lf 2056371) (lf 972867688861040652) (lf 2056371) (lf 2056371)) (lf 1035927978913873974))) (node (node (node (lf 1597579) (lf 136348770959466) (lf 1597579) (lf 1597579)) (node (lf 90068884532267570048622602) (lf 8855392017465150701620) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6107619411) (lf 1130507970409906202) (lf 6107619411) (lf 6107619411)) (node (lf 3178785) (lf 118760813297738) (lf 3178785) (lf 3178785))) (node (node (lf 1187857) (lf 8265123213309972791320) (lf 1187857) (lf 1187857)) (node (lf 12953460881) (lf 1026920779055136822) (lf 12953460881) (lf 12953460881)) (node (lf 1008928926708908190) (lf 82473304375316) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3424613)) (node (node (lf 819742003801809030) (lf 9150503880653881835548) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 4228341803) (lf 1008911876761583680) (lf 4228341803) (lf 4228341803)) (node (lf 16175177933) (lf 104465416306736) (lf 16175177933) (lf 16175177933)) (lf 1035913683047514123)) (node (node (lf 87045020344130017658339344) (lf 8412634126500250615852) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 58829979639883) (lf 1080990361923174502) (lf 58829979639883) (lf 58829979639883)) (node (lf 8523800631) (lf 909808493555613716) (lf 8523800631) (lf 8523800631)) (lf 126453166161978))) (node (node (node (lf 1138699) (lf 774702702684110872) (lf 1138699) (lf 1138699)) (node (lf 97318390243469) (lf 9150593965840568942644) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510330671253) (lf 1130525563267301412) (lf 121510330671253) (lf 121510330671253)) (lf 3359031)) (node (node (lf 12013723795) (lf 9150666008041444212760) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740197) (lf 1116998268757737530) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709958062288) (lf 12349259798) (lf 123709958062288) (lf 123709958062288)) (lf 3424627)) (node (node (lf 1269787) (lf 8855464061865049227292) (lf 1269787) (lf 1269787)) (node (lf 69823350956091) (lf 1116998269160849472) (lf 69823350956091) (lf 69823350956091)) (node (lf 131957436235950) (lf 13557596234) (lf 131957436235950) (lf 131957436235950)) (lf 94567328989228)) (node (node (lf 8338730055520019054755) (lf 1026915280154820652) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 182524098199564) (lf 16845586458) (lf 182524098199564) (lf 182524098199564)) (node (lf 2056411) (lf 107764488781846) (lf 2056411) (lf 2056411)) (lf 105562445430848))) (node (node (node (lf 81000834017446539126980612) (lf 8855247886883911794712) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243495) (lf 864791188308705334) (lf 4228243495) (lf 4228243495)) (node (lf 136354476007576) (lf 1130507971886301232) (lf 136354476007576) (lf 136354476007576)) (lf 3195211)) (node (node (lf 99516339626131) (lf 8264952078723155656732) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015777091735) (lf 1035951066443415610) (lf 105015777091735) (lf 105015777091735)) (node (lf 1099004218327990436) (lf 122056126218266) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3473791)) (node (node (lf 18143888236565) (lf 8412526040109193527340) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691389105) (lf 1035947767908483158) (lf 106115691389105) (lf 106115691389105)) (node (lf 974931) (lf 6051207673089068548108) (lf 974931) (lf 974931)) (lf 98961818288139)) (node (node (lf 125905692565637) (lf 819754093999734836) (lf 125905692565637) (lf 125905692565637)) (node (lf 8707854109071898132620) (lf 16443326538) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 3252619) (lf 114361558581274) (lf 3252619) (lf 3252619)) (lf 131950455947350)))) (node (node (node (node (lf 9518817198302440800260) (lf 125352782102539) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 101166882275492) (lf 8412580087702768582708) (lf 101166882275492) (lf 101166882275492)) (node (lf 123709085556881) (lf 1130494776001740822) (lf 123709085556881) (lf 123709085556881)) (node (lf 3162391) (lf 999917875941326890) (lf 3162391) (lf 3162391))) (node (node (lf 1433745) (lf 918817892639277080) (lf 1433745) (lf 1433745)) (node (lf 11879702701) (lf 8412670160794827784246) (lf 11879702701) (lf 11879702701)) (node (lf 15101304989) (lf 84671790792716) (lf 15101304989) (lf 15101304989)) (lf 3359067)) (node (node (lf 30238247673875) (lf 1116978477548388380) (lf 30238247673875) (lf 30238247673875)) (node (lf 136901614297241) (lf 8412670166292385923136) (lf 136901614297241) (lf 136901614297241)) (node (lf 991335) (lf 111061815083046) (lf 991335) (lf 991335)) (lf 83571944439832)) (node (node (lf 6375858207) (lf 1116987273641410604) (lf 6375858207) (lf 6375858207)) (node (lf 1026937276964839618) (lf 1117012562812010586) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 9224480056518695862450) (lf 7453340366678639755276) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1116992772475125814))) (node (node (node (lf 7158066364012550996100) (lf 6641530511643681980440) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 94569476931722) (lf 1026919677798563892) (lf 94569476931722) (lf 94569476931722)) (node (lf 14698569923) (lf 1130534358689366042) (lf 14698569923) (lf 14698569923)) (node (lf 3195173) (lf 130856380727406) (lf 3195173) (lf 3195173))) (node (node (lf 11879456909) (lf 8855419023669752184856) (lf 11879456909) (lf 11879456909)) (node (lf 8855301943827497320592) (lf 100064014712886) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122610177917086) (lf 96766955749396) (lf 122610177917086) (lf 122610177917086)) (lf 3359083)) (node (node (lf 1261025489527685140) (lf 9150539909450900865052) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 532539) (lf 8486529200181396406336) (lf 532539) (lf 532539)) (node (lf 15906480301) (lf 1605816) (lf 15906480301) (lf 15906480301)) (lf 810742500255236140)) (node (node (lf 2617548835) (lf 8265096202707324796972) (lf 2617548835) (lf 2617548835)) (node (lf 113813212455107) (lf 1080990362862747750) (lf 113813212455107) (lf 113813212455107)) (node (lf 16712130791) (lf 7453340371076686266388) (lf 16712130791) (lf 16712130791)) (lf 136348502523962))) (node (node (node (lf 614411) (lf 8486276976612030644248) (lf 614411) (lf 614411)) (node (lf 1062946280693907620) (lf 8855464075059188760628) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9003002018649834291348) (lf 1130514568285077542) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3522871)) (node (node (lf 7748434236364146507923) (lf 7527046286976412385308) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 1008922871206674490) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7181475939) (lf 13959872534) (lf 7181475939) (lf 7181475939)) (lf 3408249)) (node (node (lf 85232590831888008332066826) (lf 1035913684658733084) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691372719) (lf 1008922871206690900) (lf 106115691372719) (lf 106115691372719)) (node (lf 131407076245678) (lf 15973515374) (lf 131407076245678) (lf 131407076245678)) (lf 1116987274916986924)) (node (node (lf 11611185315) (lf 8855473077860397006892) (lf 11611185315) (lf 11611185315)) (node (lf 130306155323595) (lf 16845668388) (lf 130306155323595) (lf 130306155323595)) (node (lf 2007261) (lf 1071957876451164182) (lf 2007261) (lf 2007261)) (lf 1080976068271767563))) (node (node (node (lf 112710479126669) (lf 7084369463003828371480) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702695) (lf 1008906378532044854) (lf 11879702695) (lf 11879702695)) (node (lf 1558297154224275530) (lf 138002266783818) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3342667)) (node (node (lf 99516339658901) (lf 9150395794262824747036) (lf 99516339658901) (lf 99516339658901)) (node (lf 105015642841239) (lf 1035953265466703930) (lf 105015642841239) (lf 105015642841239)) (node (lf 909415) (lf 12751192096) (lf 909415) (lf 909415)) (lf 702645113813434392)) (node (node (lf 86322065875085) (lf 810742499382820908) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953567408) (lf 1080989262411497558) (lf 12953567408) (lf 12953567408)) (node (lf 1666396739890462770) (lf 828747003226963980) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1026919680415924276)) (node (node (lf 30239724199971) (lf 819754096684089396) (lf 30239724199971) (lf 30239724199971)) (node (lf 647243) (lf 2007256) (lf 647243) (lf 647243)) (node (lf 3514795) (lf 999917874867585050) (lf 3514795) (lf 3514795)) (lf 9329164374)))) (node (node (node (node (lf 1335429) (lf 1080990363735162982) (lf 1335429) (lf 1335429)) (node (lf 12349472934) (lf 9150449850652492824628) (lf 12349472934) (lf 12349472934)) (node (lf 1008921229322190992) (lf 1130514567211335702) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3326231) (lf 999917876343980080) (lf 3326231) (lf 3326231))) (node (node (lf 1695883) (lf 8486457120597125791768) (lf 1695883) (lf 1695883)) (node (lf 16174686383) (lf 100064014549046) (lf 16174686383) (lf 16174686383)) (node (lf 1826911) (lf 93467883945996) (lf 1826911) (lf 1826911)) (lf 3490139)) (node (node (lf 10256777031044749778962) (lf 8265006121918684200988) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 12416622745) (lf 1080969471202082880) (lf 12416622745) (lf 12416622745)) (node (lf 991345) (lf 130853024677926) (lf 991345) (lf 991345)) (lf 85765799510027)) (node (node (lf 12819095703) (lf 8265006130714777223212) (lf 12819095703) (lf 12819095703)) (node (lf 8412670172895966150788) (lf 1117015861346893920) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2007221) (lf 6272586620770541846548) (lf 2007221) (lf 2007221)) (lf 112159514787898))) (node (node (node (lf 10000375941) (lf 8264843990133075312664) (lf 10000375941) (lf 10000375941)) (node (lf 3288703019) (lf 98964502921268) (lf 3288703019) (lf 3288703019)) (node (lf 22817710162) (lf 138002265882656) (lf 22817710162) (lf 22817710162)) (node (lf 3309863) (lf 972888582937722942) (lf 3309863) (lf 3309863))) (node (node (lf 1543675923) (lf 1008889887871205400) (lf 1543675923) (lf 1543675923)) (node (lf 12282405043) (lf 954868679756480570) (lf 12282405043) (lf 12282405043)) (node (lf 193520556818464) (lf 13959856148) (lf 193520556818464) (lf 193520556818464)) (lf 3506539)) (node (node (lf 119309428007063) (lf 9150566931048665137180) (lf 119309428007063) (lf 119309428007063)) (node (lf 532533) (lf 1035933474525855808) (lf 532533) (lf 532533)) (node (lf 69826572574827) (lf 14899675230) (lf 69826572574827) (lf 69826572574827)) (lf 954857688331354156)) (node (node (lf 11476967587) (lf 8265123224305089069100) (lf 11476967587) (lf 11476967587)) (node (lf 927853687049044106) (lf 136347898544234) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2039929) (lf 972888580119150612) (lf 2039929) (lf 2039929)) (lf 105562176667712))) (node (node (node (lf 1663115) (lf 810731499703140376) (lf 1663115) (lf 1663115)) (node (lf 1433647) (lf 8855473082258443518004) (lf 1433647) (lf 1433647)) (node (lf 136904298930389) (lf 1103478677137915946) (lf 136904298930389) (lf 136904298930389)) (lf 3547567)) (node (node (lf 29138736029701) (lf 774704904928591900) (lf 29138736029701) (lf 29138736029701)) (node (lf 34638307581975) (lf 126450683002938) (lf 34638307581975) (lf 34638307581975)) (node (lf 15369789603) (lf 10335027226) (lf 15369789603) (lf 15369789603)) (lf 3539321)) (node (node (lf 120407194837147) (lf 1116978477951549468) (lf 120407194837147) (lf 120407194837147)) (node (lf 105565935550622) (lf 9150611997831264501844) (lf 105565935550622) (lf 105565935550622)) (node (lf 132507192107217) (lf 1769680) (lf 132507192107217) (lf 132507192107217)) (lf 98959939239947)) (node (node (lf 125906229436579) (lf 1116987273641803820) (lf 125906229436579) (lf 125906229436579)) (node (lf 121510062301381) (lf 16845717546) (lf 121510062301381) (lf 121510062301381)) (node (lf 1720444884563640414) (lf 101165404782618) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 1035944469373550603))) (node (node (node (lf 112711552966797) (lf 1026904284635545624) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226795) (lf 1080963973643714614) (lf 12819226795) (lf 12819226795)) (node (lf 122610245066907) (lf 138004682702958) (lf 122610245066907) (lf 122610245066907)) (lf 3457357)) (node (node (lf 117110136316053) (lf 7527091322972686172188) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653869361651925142) (lf 125352782102586) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135805726941351) (lf 1769504) (lf 135805726941351) (lf 135805726941351)) (lf 810731505138958360)) (node (node (lf 990878240020267148) (lf 8486322023603420708908) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14161584323) (lf 1080990361923141718) (lf 14161584323) (lf 14161584323)) (node (lf 2007251) (lf 972862191302819852) (lf 2007251) (lf 2007251)) (lf 1080962874132037643)) (node (node (lf 10847144912193109418018) (lf 981883680853540916) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 909391) (lf 16846274670) (lf 909391) (lf 909391)) (node (lf 3195149) (lf 7010555471708161441828) (lf 3195149) (lf 3195149)) (lf 119856096591962)))) (node (node (node (node (lf 1335431) (lf 126452897923174) (lf 1335431) (lf 1335431)) (node (lf 58827831894059) (lf 954862082821095476) (lf 58827831894059) (lf 58827831894059)) (node (lf 1080987069898653840) (lf 1130494776270176282) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3195163) (lf 1071961177267748926) (lf 3195163) (lf 3195163))) (node (node (lf 1433759) (lf 1008889885857857560) (lf 1433759) (lf 1433759)) (node (lf 16174686381) (lf 1008906380545622070) (lf 16174686381) (lf 16174686381)) (node (lf 69825364451415) (lf 111060070252556) (lf 69825364451415) (lf 69825364451415)) (lf 3408225)) (node (node (lf 100615985488019) (lf 8855301932278463594524) (lf 100615985488019) (lf 100615985488019)) (node (lf 16711688377) (lf 981890278997311552) (lf 16711688377) (lf 16711688377)) (node (lf 1630363545429098538) (lf 111062083518506) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 85770967367708)) (node (node (lf 35736342732825) (lf 8855301941074556616748) (lf 35736342732825) (lf 35736342732825)) (node (lf 843863) (lf 125352782151780) (lf 843863) (lf 843863)) (node (lf 8121147479) (lf 972862191839690772) (lf 8121147479) (lf 8121147479)) (lf 119856096297018))) (node (node (node (lf 13221666949) (lf 8855139800492854706200) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 981883683269722164) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307530437) (lf 1103475378200330276) (lf 119311307530437) (lf 119311307530437)) (node (lf 3211569) (lf 114362766884938) (lf 3211569) (lf 3211569))) (node (node (lf 10403094675) (lf 1026904286380720152) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 1026926274868150330) (lf 12282388627) (lf 12282388627)) (node (lf 123710025179345) (lf 84672461881366) (lf 123710025179345) (lf 123710025179345)) (lf 3375473)) (node (node (lf 972878684850667668) (lf 8855446047466539712540) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 434205) (lf 1116998268758081600) (lf 434205) (lf 434205)) (node (lf 110620845065368920025317422) (lf 13960200254) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1026915282369413164)) (node (node (lf 12013854883) (lf 8412724198492798189612) (lf 12013854883) (lf 12013854883)) (node (lf 1679437) (lf 16442884116) (lf 1679437) (lf 1679437)) (node (lf 136905708437688) (lf 6493992586751244533782) (lf 136905708437688) (lf 136905708437688)) (lf 1035933476740448320))) (node (node (node (lf 42333143932933) (lf 8043591147639215128600) (lf 42333143932933) (lf 42333143932933)) (node (lf 7449485359) (lf 1116991671688314932) (lf 7449485359) (lf 7449485359)) (node (lf 136354476007636) (lf 1130514568553513002) (lf 136354476007636) (lf 136354476007636)) (lf 3260743)) (node (node (lf 83418980732527781374738436) (lf 7084360458003596869660) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11437512784544503480342) (lf 119853881704506) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 195719848542244) (lf 12349292570) (lf 195719848542244) (lf 195719848542244)) (lf 3359103)) (node (node (lf 981871590655615114) (lf 7527082324569524437036) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1581121) (lf 9150666041026793046100) (lf 1581121) (lf 1581121)) (node (lf 132507124990128) (lf 828743704692031500) (lf 132507124990128) (lf 132507124990128)) (lf 918833285130780683)) (node (node (lf 12148056197) (lf 1116987274044571692) (lf 12148056197) (lf 12148056197)) (node (lf 130306155323533) (lf 2056376) (lf 130306155323533) (lf 130306155323533)) (node (lf 3187075) (lf 118757590827034) (lf 3187075) (lf 3187075)) (lf 123154362794070))) (node (node (node (lf 7527046286980976582794) (lf 83571339903000) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040583343) (lf 864791189785149494) (lf 16040583343) (lf 16040583343)) (node (lf 9224362949183415074970) (lf 1130525565012131902) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3424597)) (node (node (lf 117110136283269) (lf 8855256896282189807644) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115288719541) (lf 126452293746746) (lf 106115288719541) (lf 106115288719541)) (node (lf 135255434215590) (lf 96768029491236) (lf 135255434215590) (lf 135255434215590)) (lf 83571944112152)) (node (node (lf 2214846487) (lf 864785690750566444) (lf 2214846487) (lf 2214846487)) (node (lf 1017928978064244931) (lf 8486511200076538052698) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 2023635) (lf 107761535025164) (lf 2023635) (lf 2023635)) (lf 1116991672963498036)) (node (node (lf 12282355879) (lf 98963160514612) (lf 12282355879) (lf 12282355879)) (node (lf 16040730831) (lf 1103472078054785036) (lf 16040730831) (lf 16040730831)) (node (lf 3162383) (lf 882809991709835302) (lf 3162383) (lf 3162383)) (lf 1117015862219309152))))) (node (node (node (node (node (lf 548875) (lf 1080989264223535204) (lf 548875) (lf 548875)) (node (lf 12416508069) (lf 864790090273521716) (lf 12416508069) (lf 12416508069)) (node (lf 132505178595533) (lf 138001863835668) (lf 132505178595533) (lf 132505178595533)) (node (lf 3326223) (lf 7453340383171314171946) (lf 3326223) (lf 3326223))) (node (node (lf 1187979) (lf 8855301930079440338968) (lf 1187979) (lf 1187979)) (node (lf 11216124826914795126800) (lf 864791191127326774) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14832853149) (lf 138003609157726) (lf 14832853149) (lf 14832853149)) (lf 3408215)) (node (node (lf 7822230220957683957892) (lf 1008892084880883740) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 136902151184567) (lf 136347898544186) (lf 136902151184567) (lf 136902151184567)) (node (lf 843877) (lf 93469628776486) (lf 843877) (lf 843877)) (lf 1035911484024225803)) (node (node (lf 6375596059) (lf 1035922479140782124) (lf 6375596059) (lf 6375596059)) (node (lf 117111747289221) (lf 1035947769519194202) (lf 117111747289221) (lf 117111747289221)) (node (lf 1859795) (lf 972870987395973132) (lf 1859795) (lf 1859795)) (lf 1035927976698888203))) (node (node (node (lf 1335443) (lf 9329164394) (lf 1335443) (lf 1335443)) (node (lf 90068884532267569981440010) (lf 9150539922645040398388) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14698586323) (lf 1130514567479771162) (lf 14698586323) (lf 14698586323)) (node (lf 3211553) (lf 14497218744) (lf 3211553) (lf 3211553))) (node (node (lf 2214731789) (lf 8412697165899917639704) (lf 2214731789) (lf 2214731789)) (node (lf 16174817457) (lf 1035927976967716918) (lf 16174817457) (lf 16174817457)) (node (lf 123160269373598) (lf 84672327663636) (lf 123160269373598) (lf 123160269373598)) (lf 3457381)) (node (node (lf 819742003734659206) (lf 8043735265026314502172) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4228341787) (lf 8855446067257749012544) (lf 4228341787) (lf 4228341787)) (node (lf 16175177901) (lf 13154779184) (lf 16175177901) (lf 16175177901)) (lf 1035913685531148316)) (node (node (lf 87046200935750735069642768) (lf 8486421102795223040044) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 99739700883462732043010058) (lf 1117019159479009382) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7986798679) (lf 118757188173844) (lf 7986798679) (lf 7986798679)) (lf 7114014731))) (node (node (node (lf 106507) (lf 774702704563159064) (lf 106507) (lf 106507)) (node (lf 130304007577741) (lf 1008905281033994292) (lf 130304007577741) (lf 130304007577741)) (node (lf 9003002018649834406084) (lf 1130496976098770982) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3408183)) (node (node (lf 14161207443) (lf 6641602571436743295004) (lf 14161207443) (lf 14161207443)) (node (lf 101716973625493) (lf 105561572507706) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709823844560) (lf 104463671476246) (lf 123709823844560) (lf 123709823844560)) (lf 3506547)) (node (node (lf 50031738724379) (lf 9150611967044938924060) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823350956087) (lf 1035940071327055948) (lf 69823350956087) (lf 69823350956087)) (node (lf 1080995317645164718) (lf 1704132) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1080958476085461003)) (node (node (lf 1351717) (lf 8855464070661142249516) (lf 1351717) (lf 1351717)) (node (lf 22280773644) (lf 2007072) (lf 22280773644) (lf 22280773644)) (node (lf 2056429) (lf 114361558548502) (lf 2056429) (lf 2056429)) (lf 1026932871938015243))) (node (node (node (lf 81000834017453136398098442) (lf 9150395792063801491480) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7449468967) (lf 954863182198292534) (lf 7449468967) (lf 7449468967)) (node (lf 1117015867454554264) (lf 1130514568956166192) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3244363)) (node (node (lf 117108525670547) (lf 8486313007608072929308) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802505339063) (lf 123152416636986) (lf 135802505339063) (lf 135802505339063)) (node (lf 9003074083391570215076) (lf 11140382752) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3506559)) (node (node (lf 18143888236557) (lf 8486313016404165951532) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115624272048) (lf 1080983764853276758) (lf 106115624272048) (lf 106115624272048)) (node (lf 974899) (lf 6272568601973985820684) (lf 974899) (lf 974899)) (lf 981883680853491723)) (node (node (lf 125906229436549) (lf 8412535051706494795828) (lf 125906229436549) (lf 125906229436549)) (node (lf 8707854107422429315212) (lf 16845979722) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3293443) (lf 118759605092378) (lf 3293443) (lf 3293443)) (lf 136348502523990)))) (node (node (node (node (lf 1106053) (lf 126450951569419) (lf 1106053) (lf 1106053)) (node (lf 101166882275492) (lf 8486367063997741006900) (lf 101166882275492) (lf 101166882275492)) (node (lf 132505178579089) (lf 1130496975025029142) (lf 132505178579089) (lf 132505178579089)) (node (lf 3211543) (lf 7453340386469849055280) (lf 3211543) (lf 3211543))) (node (node (lf 1695889) (lf 8486421091800106762264) (lf 1695889) (lf 1695889)) (node (lf 106114751783085) (lf 8855392018564662329398) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832804045) (lf 9395503116) (lf 14832804045) (lf 14832804045)) (lf 3391835)) (node (node (lf 30238650343447) (lf 85770363158556) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953526453) (lf 954868682575216704) (lf 12953526453) (lf 12953526453)) (node (lf 8121098341) (lf 13960003622) (lf 8121098341) (lf 8121098341)) (lf 774704907143184412)) (node (node (lf 10671579287) (lf 94566456180780) (lf 10671579287) (lf 10671579287)) (node (lf 954875284410613892) (lf 8486529217773582450784) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2040053) (lf 999917873928060940) (lf 2040053) (lf 2040053)) (lf 100064887291958))) (node (node (node (lf 1409392645) (lf 7084252369413516525592) (lf 1409392645) (lf 1409392645)) (node (lf 95668988559498) (lf 1035926877187522612) (lf 95668988559498) (lf 95668988559498)) (node (lf 14698569875) (lf 137999849668640) (lf 14698569875) (lf 14698569875)) (node (lf 3162407) (lf 114362364182590) (lf 3162407) (lf 3162407))) (node (node (lf 14026940557) (lf 8412724187497681911832) (lf 14026940557) (lf 14026940557)) (node (lf 3691421747) (lf 9150666024534118629430) (lf 3691421747) (lf 3691421747)) (node (lf 1843297) (lf 12349243412) (lf 1843297) (lf 1843297)) (lf 3391851)) (node (node (lf 153933305790484) (lf 981870486714236956) (lf 153933305790484) (lf 153933305790484)) (node (lf 483381) (lf 1026926275271098432) (lf 483381) (lf 483381)) (node (lf 1080994217999302828) (lf 13557497930) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 94567328596012)) (node (node (lf 2885984291) (lf 981879282807259180) (lf 2885984291) (lf 2885984291)) (node (lf 120410416455883) (lf 1117019159881777254) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712130743) (lf 8191210134026410508308) (lf 16712130743) (lf 16712130743)) (lf 136347495383051))) (node (node (node (lf 1155211) (lf 9150359763266782461976) (lf 1155211) (lf 1155211)) (node (lf 1062946280693907596) (lf 9150611980239078457396) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6376054807) (lf 138002669289510) (lf 6376054807) (lf 6376054807)) (lf 3277119)) (node (node (lf 1220629) (lf 8264916049926136627228) (lf 1220629) (lf 1220629)) (node (lf 1098977826827436180) (lf 116556688949306) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 7181492323) (lf 14496743446) (lf 7181492323) (lf 7181492323)) (lf 3424633)) (node (node (lf 85232590957989897477251082) (lf 1116978477548781596) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115691372703) (lf 1080980466318360660) (lf 106115691372703) (lf 106115691372703)) (node (lf 1974385) (lf 13960298570) (lf 1974385) (lf 1974385)) (lf 94566456066059)) (node (node (lf 12148056227) (lf 9150620983040286703660) (lf 12148056227) (lf 12148056227)) (node (lf 114912724082829) (lf 16443031590) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941725) (lf 972881983183503382) (lf 1941725) (lf 1941725)) (lf 1117004867103031372))) (node (node (node (lf 112711552868493) (lf 819738703521300504) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819243183) (lf 1026920777309962294) (lf 12819243183) (lf 12819243183)) (node (lf 1558297154224275482) (lf 16846028984) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3375437)) (node (node (lf 117108525703317) (lf 810733703289798684) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015642742935) (lf 125351439925306) (lf 105015642742935) (lf 105015642742935)) (node (lf 7449927719) (lf 1605664) (lf 7449927719) (lf 7449927719)) (lf 702645106632753163)) (node (node (lf 86321998758028) (lf 819749694074175532) (lf 86321998758028) (lf 86321998758028)) (node (lf 12953518256) (lf 1117018059967332438) (lf 12953518256) (lf 12953518256)) (node (lf 2023669) (lf 7010456379322219577356) (lf 2023669) (lf 2023669)) (lf 1035926877187244043)) (node (node (lf 1324087980348203042) (lf 864790088797077556) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 6375989323) (lf 2056408) (lf 6375989323) (lf 6375989323)) (node (lf 3547567) (lf 14497021984) (lf 3547567) (lf 3547567)) (lf 1008926172627337306)))) (node (node (node (node (lf 1597573) (lf 1117019160485757030) (lf 1597573) (lf 1597573)) (node (lf 12349472932) (lf 864790092957876276) (lf 12349472932) (lf 12349472932)) (node (lf 1080978823360118928) (lf 1130534358420930582) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3408153) (lf 114361961480254) (lf 3408153) (lf 3408153))) (node (node (lf 1302663) (lf 8855392002071987912728) (lf 1302663) (lf 1302663)) (node (lf 132504104607919) (lf 8265123229802647207990) (lf 132504104607919) (lf 132504104607919)) (node (lf 53332690034775) (lf 96766418878476) (lf 53332690034775) (lf 53332690034775)) (lf 3277151)) (node (node (lf 10256777044239291965458) (lf 8412580074508629049372) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 16711622837) (lf 1116998268757917760) (lf 16711622837) (lf 16711622837)) (node (lf 1621361844068073572) (lf 96768432144426) (lf 1621361844068073572) (lf 1621361844068073572)) (lf 85771235573788)) (node (node (lf 14966579351) (lf 8412580083304722071596) (lf 14966579351) (lf 14966579351)) (node (lf 1026937276964839556) (lf 8855473108646722584676) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 2023543) (lf 828747003763834900) (lf 2023543) (lf 2023543)) (lf 116557561364538))) (node (node (node (lf 11074117765) (lf 8412417942723020161048) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131661) (lf 8265123228703135580212) (lf 26941055131661) (lf 26941055131661)) (node (lf 186922681647124) (lf 138003608223776) (lf 186922681647124) (lf 186922681647124)) (node (lf 3195179) (lf 118761216000062) (lf 3195179) (lf 3195179))) (node (node (lf 1812111379) (lf 8486529178191163850776) (lf 1812111379) (lf 1812111379)) (node (lf 12148170915) (lf 105558888153146) (lf 12148170915) (lf 12148170915)) (node (lf 23623114784) (lf 14496727060) (lf 23623114784) (lf 23623114784)) (lf 3211631)) (node (node (lf 119309428007061) (lf 981870489130188828) (lf 119309428007061) (lf 119309428007061)) (node (lf 532525) (lf 8855473088855513284672) (lf 532525) (lf 532525)) (node (lf 69826572574823) (lf 15973417070) (lf 69826572574823) (lf 69826572574823)) (lf 981879286095626284)) (node (node (lf 12013838499) (lf 8486484153190006341676) (lf 12013838499) (lf 12013838499)) (node (lf 981897982156300426) (lf 1117024657439916144) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 25233924214) (lf 7010456384819777716246) (lf 25233924214) (lf 25233924214)) (lf 1026926277485690944))) (node (node (node (lf 1155085) (lf 7084360455804573614104) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 9150620987438333214772) (lf 3288719403) (lf 3288719403)) (node (lf 123709622493337) (lf 1130500274902138922) (lf 123709622493337) (lf 123709622493337)) (lf 3162439)) (node (node (lf 46732801155093) (lf 9150359765465805717532) (lf 46732801155093) (lf 46732801155093)) (node (lf 11437260579116744491030) (lf 136347495612474) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15504007363) (lf 91269800181786) (lf 15504007363) (lf 15504007363)) (lf 3187075)) (node (node (lf 120407060603027) (lf 6715425585324827770924) (lf 120407060603027) (lf 120407060603027)) (node (lf 105565935485086) (lf 1026937271729553492) (lf 105565935485086) (lf 105565935485086)) (node (lf 132507191877809) (lf 14899871838) (lf 132507191877809) (lf 132507191877809)) (lf 98965375107124)) (node (node (lf 12148121765) (lf 94566456573996) (lf 12148121765) (lf 12148121765)) (node (lf 130306155323589) (lf 16443113520) (lf 130306155323589) (lf 130306155323589)) (node (lf 1720444884563640382) (lf 855768595756744730) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 1117009265149542484))) (node (node (node (lf 6346382602072256233604) (lf 1035911484024504344) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040452267) (lf 1116992771199549494) (lf 16040452267) (lf 16040452267)) (node (lf 9224371956933029675210) (lf 1130514569895690302) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3490125)) (node (node (lf 99516339626117) (lf 8264961085922410414108) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076626847213796245654) (lf 126450951569466) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135255904018658) (lf 14898937888) (lf 135255904018658) (lf 135255904018658)) (lf 819738704125280280)) (node (node (lf 120956816359564) (lf 819749697295401004) (lf 120956816359564) (lf 120956816359564)) (node (lf 15235326147) (lf 126452293746774) (lf 15235326147) (lf 15235326147)) (node (lf 2007219) (lf 765688905285763084) (lf 2007219) (lf 2007219)) (lf 1080962875944468532)) (node (node (lf 11745419427) (lf 1008905279020417076) (lf 11745419427) (lf 11745419427)) (node (lf 7449862223) (lf 1130485979237498892) (lf 7449862223) (lf 7449862223)) (node (lf 3244301) (lf 972874287541518372) (lf 3244301) (lf 3244301)) (lf 1035951068658057312)))) (node (node (node (node (lf 1597575) (lf 126452293746699) (lf 1597575) (lf 1597575)) (node (lf 58827831861283) (lf 8043735278220454035508) (lf 58827831861283) (lf 58827831861283)) (node (lf 1728595) (lf 1130496975293464602) (lf 1728595) (lf 1728595)) (node (lf 3244315) (lf 13960249528) (lf 3244315) (lf 3244315))) (node (node (lf 1695903) (lf 1035911484024733720) (lf 1695903) (lf 1695903)) (node (lf 106114751766673) (lf 8486529194683838267446) (lf 106114751766673) (lf 106114751766673)) (node (lf 105785658223678075989245982) (lf 13959790604) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3440993)) (node (node (lf 6715326495144419672198) (lf 9150449837458353291292) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 136902151184537) (lf 981890280339488832) (lf 136902151184537) (lf 136902151184537)) (node (lf 1630363545428901930) (lf 13960036394) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 981870486713761803)) (node (node (lf 53328528777241) (lf 9150449846254446313516) (lf 53328528777241) (lf 53328528777241)) (node (lf 1468229559387799618) (lf 9150666049822886068324) (lf 1468229559387799618) (lf 1468229559387799618)) (node (lf 8121147447) (lf 765693303332274196) (lf 8121147447) (lf 8121147447)) (lf 123154631229498))) (node (node (node (lf 13221798021) (lf 9150287705672744402968) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292645) (lf 8412724202890844700724) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510599237829) (lf 1103478676735262756) (lf 121510599237829) (lf 121510599237829)) (node (lf 3244337) (lf 14497218756) (lf 3244337) (lf 3244337))) (node (node (lf 12013707411) (lf 1035911484293300248) (lf 12013707411) (lf 12013707411)) (node (lf 819754100241744018) (lf 1035933474257109050) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 123709890961617) (lf 91269531746326) (lf 123709890961617) (lf 123709890961617)) (lf 3482023)) (node (node (lf 972878684850667668) (lf 9150593952646429409308) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 368669) (lf 105561572851776) (lf 368669) (lf 368669)) (node (lf 132507192058063) (lf 14497071166) (lf 132507192058063) (lf 132507192058063)) (lf 1035922479140667403)) (node (node (lf 15235080355) (lf 8486511174787770613804) (lf 15235080355) (lf 15235080355)) (node (lf 22280773706) (lf 16845537300) (lf 22280773706) (lf 22280773706)) (node (lf 1121531563521802424) (lf 6494019608349008805910) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 105560230330379))) (node (node (node (lf 42334217805837) (lf 8264952076524132401176) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154468903) (lf 9150666023434607001652) (lf 3154468903) (lf 3154468903)) (node (lf 123159866671256) (lf 1130525563669954602) (lf 123159866671256) (lf 123159866671256)) (lf 3293511)) (node (node (lf 86321931657363) (lf 7527082315773431414812) (lf 86321931657363) (lf 86321931657363)) (node (lf 101717107957927) (lf 1080983764853276730) (lf 101717107957927) (lf 101717107957927)) (node (lf 125909316706469) (lf 104463939911706) (lf 125909316706469) (lf 125909316706469)) (lf 3383707)) (node (node (lf 981870491076804746) (lf 810742496698466348) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 4362592289) (lf 1080980467258097748) (lf 4362592289) (lf 4362592289)) (node (lf 1085498367919390896) (lf 7010429357724455305228) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 918833289358835764)) (node (node (lf 15369412773) (lf 819754092120686644) (lf 15369412773) (lf 15369412773)) (node (lf 121509793800333) (lf 16845881406) (lf 121509793800333) (lf 121509793800333)) (node (lf 3195139) (lf 7010501423015074758682) (lf 3195139) (lf 3195139)) (lf 123154631229526))) (node (node (node (lf 7527046286980775231620) (lf 7822284261949826400280) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8781505959783715651750) (lf 8043645207327418089526) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9224371956382669815962) (lf 1130534361105285182) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3473749)) (node (node (lf 6641530511650192507012) (lf 9150404801462079504412) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416639157) (lf 131948912394298) (lf 12416639157) (lf 12416639157)) (node (lf 135255904018598) (lf 104464611000356) (lf 135255904018598) (lf 135255904018598)) (lf 981868287690473483)) (node (node (lf 4228128799) (lf 954857684640153644) (lf 4228128799) (lf 4228128799)) (node (lf 117111747289283) (lf 9150593986731289870426) (lf 117111747289283) (lf 117111747289283)) (node (lf 2023603) (lf 909804095509102604) (lf 2023603) (lf 2023603)) (lf 100064886734902)) (node (node (lf 15503581351) (lf 1080962874132086836) (lf 15503581351) (lf 15503581351)) (node (lf 14966972619) (lf 1130494775330652172) (lf 14966972619) (lf 14966972619)) (node (lf 3211535) (lf 8781559997477323096102) (lf 3211535) (lf 3211535)) (lf 123154631475296))))))
set_option maxRecDepth 524288 in
private def p22342 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ac5e441ef97ea07bc28c8bfb17b217fc6274641966a190429b8b3e83df07bc7578bd483df2f54767804f04623a9c5fd8bf507e201345ec85ff0b8e17142c0857904ea08bc01381ab1d723b740f780ab1832157427c855109de2e0c7698ba5074601d45a44edd82fa060c60c4ea797f62fd41f8804d02922f642ff8ea7181e014c13a822b045e08c401381ab18163ae40558c0902f607ba753c519189d18f631e8286989f171c2c085790aba13e42a884ef17492fee2ff8bd093a302ac62f49b789e631320a4c9b7029117d636c85f4937f3a9c14349b789da2fd23a0c0a9189e3ad45ff46319d6a157a317c03700ed178602581b11d8e0ca61118631046b1b6431b414997b218bc11a814883373aac5d24149829218bc02585ff032a30145fa8bd904ba066c60e81b11d8e18c42f08637044614646138eb51851066e5f5862f029217fc2bc85810a022fd475a8be70a320ca457b41498c5e012c2ff85790b0214040ca8c0517ea2f6412e85c90b8e1714767817307ea274411b80a9136e261c4e581491372234c10f80a10abe051c3a08c1d183226fc0cd81ee93a3012c5ff8bf917f63b1c055817b1d611d062e28741136e261c4e589b911a614642058147076e309a4dcc9cb13a214d44dc414984ba17144db89871396274429a81488c5f17fc3178bd49db705ec0b3808500c63b662fe86d70be518be0298275045618bc7674ed5815208f41434ed38b8a2e0c57c814712913ad61fc8eb48cb71804042462f809e065413a822b06b6090c172820c8bbb1b2432d4149832a30141ab835b06ba0b4c145863b0bba17f4317808503e6052460e4ec7836207c275ac04f0b8a3ad2755c21b15f131ce2c2857905ee31be1b7835298db0dc4227839e986b028c0108120980b014475549db8b8a12b22ffc2790bfe05e476949b9939a276c4e945ff97ea26e42ff8c048e831d443a285390e81276e29c89da980b09e461a836f06ae066463182630096301411b80a918e60fdc62fc0850bfa177431d8551050d30d6171835306ba0fd45ec8bbb009608dc0548c34937317fc7678eaf04f22fd462c82e313720d6a144c2890109311628c8c6c988717d431ec6d90c7930de02a83f9014517fe2ff820717b917a62f4808496871b24308464196862cec29c8b368c0b184436486008bd3180c30981128513181414485e90c8130d612e8ea8971301240258c1e8bff09e42ff8ed48c1b1b5c30645ff979a2f645fa8279009e3b5c5c489b9035e06440cc8179013e171c12680430b0215e411985ff05c613dc10145ff809e171463785ff1d6a31b24dcc191033205e462b8c1f18be30c412e804907ee02ac04285fd0bba18ec62c825d05c60d4c1ae85510515188635c86208bff098c02585c507e214644dc82230c6e17842ff8085015630642358c369713009c75c802b002a171c13c804f1dae09345fa85c503f207ec1a98ea306b60d7403b809f02f206640ca8163077615746218c350a322e244eb89d30a6e272a5c4c5190b8a2f641198c1b188a11ac2a88b8898873b1c6074c3584c6012c6338c43186a320c11980ab07ee3aa2763cc3118ae307c62f8c5d0156097402480b907ee11ac7634ed7837608ba2f2c2e306a507be12c80851d5218041ae85e506a618cc16981ee9dab0d6c1ab82e306dd3b4e1ad8eb706ad3b4636c861c9d9f171c12782531d97014c13a8eca9d9b094c765c1b5045d195e36b86569d931b642ff4ec7829a18742f08ec58bfe0212761c6210d7219a2760c625034d3afe2e28ebd80a2057275dc35b04de0dba75cc1911d393ade181836e9d5f014c7574eb5879e0eda759c5e90c691abe36d86ae9d6318d404285e90c093aae2e28eaa9d5f09d41154ead836207ba755c0c302c13aa61428ea7810a3a9631d86d70bf93a8e045808d06b53a861b783569d3f077c7344e9d8b8a0d56028816086a70d5404e83529d3709f42a6809f06ad19362e3834d054e17be2ae856307fa15320dfc5ef0c9906f60de81bf0b1916f62c7831d0b793a6619988d08dbb10dc34085b70bdb17b436945f18be21b7274bc5990bb13a4e2ca8e928be317c436585b69d2b16bc2c783070b793a4e15a82ca9d2306641ab80a109553a3e4cb832d13093a362c785bc8b77163c2dd4e8b8b3216da744c1b700593a1e33e84369d0b16942ec46458dbe1912741c4b11d0319ec36d869c9cff044416c4e7d8b1e0c742df46c58d8a15b233ec6d10cf91a361b285608c931b7c34645eb8bd6192416c4e7b8ada1a4436886c48d0b19e436f868485570db414bc2ab052e028a73cc49300da05ca73bc5ab1ceb04442294e738b0215cc7284e7184e608a2737c57b0ae611542dd46bd8dba1b7c35e441d8d9e1b4434f44138826023c20e4e6d884210d2735c01300520e3a734c595061e0b22733c2871ccb18bc36b863a9cc71974309c6b90c2506e604a809b005906de0db81b90b1939862ad856304e2397e20180a28863030421845c18b5a170272ec52d0ba1170e2c785c29cb70fec20d4e598976174272bc3fb0836022c2544e5597ce11ac5f94e538b2a077c27444a780aa0dcc72944a3894e027c2514e5387920fe41d94e5189261742727c5d71c9b1b2c725c6df0db939262ce85b68aeb15f42ba830d08b616fa723c59f0b6d3916214842b0059390e0dd82730405390624b842508d9) (q (ReplayFast.packedGroup 6 0x1a3e138855a8cf7315c1958c648c9b014c139423f80a608fc116422186560882320c425092e11ba31ec1910c6709bc1ab462f809608822fdc32d13f917be74e80bd02ed17b631c86990bf5179e02780ad048a18ba139c1bb04e608ba2f0c6990bcd15c62ab85488a77108c36e43f78bda1a02194c36506a50a1636d868e84ab1b4436742238d161a8c37341618db619ea0aec5c50bde15c4326853b050a30141948c65182630cc055817d02ba027404f819318fa058462d822f1dae00ac62583bb04b231dc02683ef137e153c2a4855118fd0586055804b04ae058463f85490a9e3b7a0b0c3f70c6505766028329182630cc0be8c650a7617242e2816102ba009c00d8029017a05dc12a8c5b0446178463f863307d60fc41dd8c768c67095c02589d08bc317841fe8c788bc3171c0518549015e158a111cc6518b6095c02580ab0a76171405083bb18ee18cc13d8c4b0bc206c427582230a8618dc2a7863c8c67319462d8257009602ac3198c7e84ab3014609817d01561714777822f00ea028412a8277076e31fc63b804d0c670fc462f4329980a1904194853b0b0a15e42e382fb05ea07f476b82070606093431946418a7616142bc85c706ba18cc3a282fb05ea07f476b8640850b193461282850e821d161ae8a8718c62c0a3a0c5710c9a3094142832986da18fa142c2850ae230843268c2504b617bc2c2857905a607f460e82f306060ca413b8c2d183205fc1b080ab0f7e0fd475446339312275c1a2899a8653307c5c481b106523ab2142c64d0ae217bc3198285183918ce612853b1dae18cc3a0898913ae0d144cd830306d11d062e387408c6730942e386330e8309341038c228c7f2a1c5604633955a2622142c5710c9a07ac1b682848a77171c029804f049e1d12142cc190c9a30742b88c21184a096c2f7817f06c202ac56087bf167e0a1475483490c7e0fac364863303e63ba429d8c2c8c9b15c42f78eed029219346108977183a09643a0835306ae3a6c169809f09d6152460c81f30a9e02ac73347418ae217bc3268c2112ee05241b78eed0e81271604f8ee892ef31bc767804f1dda171c76b8ee10c83081c12645718bde16142bc86411dda15c45e28c051de60644769835705ee0a64153820113a6151477589ca8ae3190477685710b0a16042bc85c713ae0a7414c8bb306a60d5c0ca89c5165e0bda320caef0ae216142c085790b8e2bfc6128977053a0a645438641068a2ecc4e282f3165f081410084e31752140c5ce49c58ae216042e3820b0616138c5da850f173919065778aff184a25dc14c8a87051a0a742c285790c82080459782f28c8315143208c2c92ef2bfc6128aef0ae216142c085790b8e275c1a28349133625dc153830313a60bcc102820109c6272c28189c4955b275c1a48976950f2a1c1a18349167d2a1e5568345150d2bfe57f8aef065a2cbe2c085710416171c2718c41041215e44cd8b2f053a2cec28184fd1669310614c831d054e274c4e2850f13a92bfe6028aef0b0a15e417a8aff0532275c620897695ff16142bc82f515de2bfc5438b3f18830d246354aff8b0a15e417a8aef18d60d141a18aac95df16142bc8b0313120a7414c828d15fe2b046208ef9180a2bbc17a8efa95df2bfc2b885810af2171c104820b09c62bbc28184fd15ed3be658185710b02171c612834714e6308c105830b09c62c042878aee98830d5c0c88bc48bdf16142bc8331160617bc6208eed178a301477981911da60d5c17b82a704022bfc57b85451dd531062f78331160615c42c285810b8e31046128c230416306c2718aef039227f473482ff1582318e1a38a7298832c0c2c28579180a310417a8a7306d63be45604c418ae216042e3820b09c62bbc19b8ac1063a0a9c580850f15fd17be1988b030ae216142c085790b8e318c5e28c051dfa17bc632836d15820d1c53982fb05fe081c4fe8c4109c6072457745ef9dfa17bc560830f067627f22f7cc05160616142bc85c705062bfc5ef834714e60bec10081fd0bdd3bf66028b030b0a15e41b482f515823bee5398ef9868e31aa77bc40b0abd318e5e2864d9dda06443268ed318c53bd62d1849b0bb13bbe0288eee9de73bb4778c19106b53bbe116822b004e027474e4c05831e30120b6c0510b8a02f40b6815e9ddb09f413781489dd714dc5fa464d832230142c285790502052413e8ed306b60d5c32682f69dbb307c28c8c269cab39545e24ea18ac61522637cedd050231bc76e8ee10502052413e85850af20bdc0ca8ea09dd316042bc85fe9dcf0ff40514ee584ae09646234ee3880612a2770c28102920dbc770464d840219342a24ee186a6080474d4edd9d5e0a040a4827d1da6027c0bc8191033215245c4854f17f63b7276fc3f3137d3b765ea8257137e0fcc5f94c738b0215e427e4c09817a3ae24dcc35b060a0d5a3a0c5810af23b4c04f85ff89fa153212ec281029107be76e8c0902f6302a0cdc6c90c6505262ff8bf50b0215e45ec814903de26e46268c0d0e8214046398edf188e30bc02583f504ba171c0be855d0aa213b40cd89be937305242ff8c7303de2fd45ec85ff0b8e16042bc8ee10aba13e45f384ef1dc626e40eb855115f20cbc52a4ee389de3b7c2a8819b17a93b862ff82109dbf01542e28275045e00ac1dd809f1da70d5c753c30306b5313e04f835a97f7) (ReplayFast.packedGroup 6 0x2f445f38bc917860994026817f05aa39945fa83f10a322f54777823f048209ac1178231179a2eec01380a700621b3c74e83a303262a6c2e98bf2803b2f145ef8be7003a07cc1b6864d0b8a2f545ec8bc9035617fc195826906c2100c5608ab918be0e8c55983d917c507ce5ef8be71cca07cc00e864d044e2fd45ea8519044a1b6435b8beb07e2098c2a784ed0a79098e2e28e57097a2fba0f9cbdf17ce3994131401d83e63074613804d003a30946198c2102ba30640bf836101560d2c1458a87185a014c1f880850bfa1b5c31d8ea913ae08c42998c4b04590a2e61283ed009a0c9c055817f05150d2e00e81f3184a30746198c21183202ac613804d02fe30ac1f980850bfa1b5c31d8c2913ae153c1a5855118590d2e1fe85490a8609dc2758b0283e707cc5ef4327880617142a78549013a12b20f9cbe7136e0274048801d06da07cc2c285790b8e24dc0cb82fb13a60d2c11588f906be30bc61c8c0b05aa0c9c3a283a30c3a29e42ae853514e90d7e11885850af20bec4e98c33030a01241af8361015618fc1d28ea886bf16142bc82fb189227441af83268c3b274c0a3834511e201d4545434b8b0a15e417d836d186619ec1a58c2f186230e460582d50c390d2e4e9818500920d84055863f074a31a404286030d72193c1a58519138a311a1a5c18518a6318416a834a8cf7319c33d89be926f007449b8bd8936f00745ec89b7126d271616a8327864e29924dbc5c5095a0fec5f54937803a0db40f985c517ea2f2472a8bf306c2174c58f48f980a6171c766822a8e830cc4481426997ea2f545e485190656316a0f9c01d03e609dc4e2805304ee08ac11881b5186606140248bd917922fec1b08ea883e71d0400e85850af20db4134819705f607cc1958bd117b22f245e1836105aa29920f9c1971866315c6238c31181e0d8405582d503e517fe2e3824f17aa17fc5ec474197d60ff42e284ad04d117fe5e48b2f17750fd6301808484d300741b681ab8b8a2f545ec8bc91caa0cac556401d803a024404e808b013e05e40d58c25184e3074026826504d22a1c616823f048208ac1f88c1b17f208c401883f50d9e029c60c43f5877a30a414e841684d3319461442638b922fd472a8bf3179231dc5ea824102e624dc5dd41ab97be15e400e809f0bfe1604280809d012216140d58c4d190a26dc553809f0bfe32144db85790b0214042e485c5032e320c2e98b89170e0cac0a38c5d129a09040b941ab803a027c2ff82690af2160428083f5009205e404e80910b92161460982fb0e822b4410c823f048208ac1178173046206ac47c8af7181a30bc5398c3b06e202e40b38031014e0034131806095ef0b546058bf709e6029c57748f989da17145388a99028e23e2568c5790b0214045688c11188e0cac28c8af68e8315e42c085010b9217146298c1705aa13c45388a990e82051c120817311f1304e00e809f0bfe065c63e4aa785f6305416a8a71154e2aac19583450a6a31745428c631551304616a8c110656303a568cc130c3b0cac30e401d97be2b44029826b045e00747338ea117d523c648088f1068a23ca750c0b107f6028a733ce6518fb15e42c085010b8a2f445fa8e5518fa2fca732cc6517d5098e13185f68d9f1b3c0324c8191e20d1c4814c1185aa305c6348c10982716042bc85011cca0c9c5384ad197aa2b446098a8698f30a4c0514c6b852a028a609c5810af22f445ef8be717ea0cac28c8c1295a3319461485ff18ca2f542018c79190231ac19585c9098611ac568463d8c7a272c1b282f698d3399c60b4c6798ce315c28c8c689ccf14646074e6598c213cc6234c6587fa3192643ced10cb12ab61b08ab893a7274c5564c7f86c22ab20dac3eb036931f62e984f3170d317e2e38c5e98ef171419585d315c531ae20183fd190d2b462e28ae315b6126c5684c6584e215c2631c2a1045524de0b3893697ff1964332c6d90cc90ede02a83b694e7311c1208bfe8c0b021430281148c6f17141ddc0550775187628c8a72844b187431b822498bf09ec7504c5b86c22b022ffc5810af217fa112c32b04c2061402482248bff09c42ff4c4b83562bba620c3fb095930ce12d8265189106d62e382770a9206d42b14c23880612b257bc4ed15ed304e2808c1189e62bda120c26b04812e2664285810af214044db8afc836b014c117801d03692cbe11b8b2e836b171c029822b045e028c0da8b88976708cc6374b9d881e028a5c4c0af04a52cee0298277045e00ac2e284010775181e303808484c71b242f14227844e316c1318c7e950f057476e8c2c926f17142e9846b126d089e1308a86844b1464113822500120cfc0a543f587ea0fb46424b358bfa0212597c361065625f2581cb89183e06c4577428b810a0d84752828a84d32c0c133826918952c0e629826518fd2bbe75881f083e7027c04e854d0a9213ac2a78aef03e52bfe12c809f013a15342a484eb0a9e07c4577ce6505151b0e36d86c30ad9274e2e289d306860d1c5714aad8b8a29fc58f834915710d2e195834a950f09a463049d786c20a2a4e9c5c515360d1453549d198ca0b5460849cb84de3bc24dfc7451581177e00680851d92177a31cc6990c710ca6172832892ef09c42a647418e8230b211fc1b5047d1efe050841a8e830cac63046618ca21982120c04f048208aa367ced90109))) (q (ReplayFast.packedGroup 6 0x1122290c5210d9a30c2290c52110061abc56e45218ad230c436682850a421fe45fb8c4d0f922cd43578c53170f16442e84b35809201342e28b870fe20e1459a4c53903e013402585231866204a626cc310d9a18fc5814c4b83c60b3a5c3c049009a160c2e2834b170d312603a8176988f0c441684521809a30c436682850ad218fc62387d50d5e058402585210869311e40f8049009a011c23984710fe2120c1a5838518770f043e44c0d854e157258fc2a706cd2bde0ef82d094f3161c270847f007e0dd41c74569965e2c7c2b487f1019e03ec61087d48ad30134023856915ee204c53c85250d6a30343e445698ad21fe43d184810b8a0cbc3b78c398b2a174257bc50f15ed30ce407851f8a6a147a5fcc3470f7515a60678bf90faa01340258c310ad21b32618ce8b103d30be2fe866e9857058424d8c298d3a12c25fccc2b18521c940cf8bf89857207c2cc84b7083b10742db4c2981f62c7a612c4d500592fe619e8bf888e3126423844738092013420f842708e53086024804d04ea1a7e2118e870d2115a60b086af086e14862b48521101d1596153836e84d3164413442558d3a1a7c0b08255086e15942db4c1b834612da60cc4d509a600b260bc42708ed305656e880288e711cc3f84c138816130a556caad0ba1304607d82ce981f1ad4606c6110785302e0ef82c897f31c1c07a876e97ef0124026848109122e1a5c4c31b06dd2e1e3f88b3584ea1f52597c72506661e8a58fc76f065e1e8a58ec6010d252ab62938aac9607013402383c295ef200c2958aac95bb203c53ac04d009629d2568c52d155b1cfc553c3310f452a6e14c8368951709542db4a8787f610440514a79809a012c2918803101e29d6266852084eb108c23941f184ea3bc2002c65f0bba3acc32d800503e129ce2498e790146275e027817293a7121423e418d807201e20c2c1850306274a0c2c1851b6e062c6f44185831206140c68db893a7061c0c28dd093a3113c32a8e63022d27162468176937f33c40538c9c936f09c42ab83fd0a8d24de064815891f3062416a811282db05b40f848f1832a04823a2c4bf0ba1129623484a48dbf0fec25546db891e1b662c985d08daf12442e846d18cea0e3a367c30906a11b2615a82c88d8f183476046c58ab21742360c0a108291afe29285d08d770cac0c2814a8d73149c12846b784de066475046ad83321ab2359c101021202fc16446278176049a139c195008209ca0d3c1a700c617d431346ad84fa397a353c60b0bed1a9624784488d4700ac1c846a18b1e174234cc0e5039e00b234bc19502491a5612485d08d17123c2e841b7836e07a2344c5950b1e0c8a340c0bb023d19ee01380c5059607a233bc0af07b201ea33ac37706ea1632338c62d096119b608282f9892205ca06dc32f01b50bc6178857f05f1198e0538eda8443012c110465587de31b20f9c17d03e5052e024814a80cb011c032414d809205320a8c04902a101860238060875301341d4414f8092053a1d3c04d074d018e023806280cf011c03343ab809a0eaa328c6d10d89193e36886888c871b44352463f8db619c2006c6c90019182e364860a8c7b1b5c59a45bf8dae16fa31dc6d70cc518d632a86428c33195430c462d8d461a82315c6a30d291876351868a8c371a8c34046118d4619da301c6bf0d65180635f86748bff1afc35345c18dbe17022fec6df0d59178e34c86ba8bc31ae434b45db8db218b22b6c6c70ad91706360856c801b178c00645bf8bb60032274c275045d098e0bd826289cf3bb476944e580a639c2271c58f0b810ece02a83b280ff013c03f407b809e01ea270c59109c50b362ca82cc859f165416743b580aa0ed21dcc0550771080e0218202845f014c117422980a608a2115c053045508b6029822c8893164c22444798b8a11e223dc5c508f511f62e2847c88ef171423b411f8082047a093c041024d01e6027807880ef013c03b407d809e01f2090c041024111fe2c884e0889b1644274444b8b221392223c59109cd0e962c9844c86bf164c223434b8b26112a165c59505950b462ca82d08593165416443298b1e16fa0adc05102b50566028815882bf01440af43278b8a11fa042c3a101090c962d685ba8517010c721427384fa3b9a134c5290ba104c6098824084c7012405b81650295090605d81238082048a092c0410249089e113816702ca3582113cd7f02d23692042c01d0b0a15e40428c050c7907be24d89ae82ff1944336408597ba021400e826f06ca0d5c0cc85c51caa2c741968adc810b021400e826f06ca0d5c0cc832903de01340bf823f04823abc1188bc5179239545e68bbb017200c40b380a700c205342f981a98dae186a0bfcbd50a3239945fa4085803a0ca45e1401d803a05fc0428be682db00342f08634810b01340a2815d180a01442c2857917be2f645e1825b03120db45fd8bc9010a0d84777827304620bec75483a518fd02160268c0517b22fec5e18bc903120d840b68bbf016a04ac113819317e60fbc04285fd0c021b5c36486250c2206a4089811505a6125c4e94227809a171475f8163034a18ac35c8603010a0fac1f78225895a2fca0b6cbd517b2171c0b68bbb049e08dc192897c83e702d4095811282ff05fc1048bdc82ff2f7c00e8c050b0a15e417d817e8357311463a417f828a057460280510b8a) (q (ReplayFast.packedGroup 6 0x12ac37c83411ba51be670d83490df1374e74286718ce21b9a37dc5af1d191bce2dc83170b7a1bec19a86f29ba314943454db98bda0e4a6dbc3d50ba136962f6870297ef121c2e8468588a61a1421a47838e0a0e7437e46238a56078c5fb82c88bf30e743c145ed8086178e26884fc8a7b035c3dd447584b22bba1d4c08f011a153205bc0b702d205320a5c47506a9000e1d4853d0bc619aa000c32b046e000c0a58001001217b2001c6230c4218e42fc8221000601820a8c46b02a117b612b85ec822f060c05c81169b470dec2c64da18112021c1b9803d005907d612f81f49b3f031c0934d978312045a6cac5951cb93626200837b0769360e181836a986b010461a4d81891a130a6bfc3011d2535ee5fa827d0a8900d60b98171006a01ea59ac4e108fe00fc59a4d77857203a41674d6b893211b26b0c03900fd357e02780530a56078c1284d5d809e014c14c81d70495356e0eb82d0990b11641944c7f854e0b0c1b74c758a7237323f6c0d30f751f7e1ad83688fb71f6c3ef84990fd9318602a8051090e11ea3ffc2c3012602441ad836a8feb16b474647ef8ffe1fbc24d87f48fff125c24e87fe9893122c624456d8ada186c21a4c578a4617423e2cda11b2e059c6ae42c3863a315c63f82c30f8a0c3c197872c9893149463a47c58daa1454187832f0eed18d60ed824a858731fc397831d18ae1dfc16186350e2d1b56027805305421f1231ac30f18910b0e63081c71906033c1638757055e0b0c31a86d51c8d320e027805102dd31fe198830f06761d5a63ec23b0466362263bcd83046e37d263ac055009e102c1f2478f80a61e3c63a816702d2367a63ac78f009e014c6ad81651aed31b62c482ce98d30e8c2364c6380aa01442418c6298cf16ac73f4c5798ae1ec2336c04f00420044028866d02dd315e1878c5698c7109c23e4c61809e014c028825118bf173c0b947c58a4e093a3c7c04f00a601446b58dd302d636523c0c7c50f1e0d143c047c586860d243e24c3b83ae0942619c04f00a20b6616c8c331b4605a46bd45eb8bd61b8a16ccc3b1bad06fe16c81bf0da9317620d83e498b7013c028848d02e5315e197877c98a70084048812698930cf43ab4c3b9b3205ac6b74c3382ca059c6af4c2f82d236025ffc4990f39070e01c807a838307040e1858c87570fb41b8839f17fe0eaa614c1ad0b7d305605480ab191d2cbe07882d0960706440ac4567965a0cdc4e142dd899a137216bc2d70ace0b722f6c2370bd92b4601d81048bdb01842f6862e850f310c1434aad831e030c0934aa7848e207e056807a9033124c624481384de0d6a3e4c36b0f920dba407c9cb02e1200e3dd849b0cf2392c2ea47f9866a280a3f8ca030676263a3d1c31f0f451f8e18f87d588b2170a3e4c6b7098d1eee21084368f47116c2e1470788421c1a3b7c49b1dea1cfe25987258c5a1b9a383cef5086e19f633e86e28dd7123426046b585320dba357c31d0b851a4e07682ca8cdf075c164462b81da0c54165461181ea0c4416545fd89121742290c48906bd11c62cc853a821302f40ac41038212004c08143978a6a175a13acb2f04ea0e5a1e1c58708fd09d61e187f104ea11c43fc42758a4220641e187f10bfa1eec40f8049009a116c22a87070fc61f542d1849d04ea308431580d70dce1dbc2ec831306820daa2fec5211032207c024804d08e21fe422a87e30faa168c24e82750c561b9c2ec83450f4511c640f8049009a12642388285850a30a2222c6b50c222c0a1e1c4870b8a148440c858f07862ab440943c3890e171429088190b1e17441e1804d008e2b4461d441f88aa15a21e1c81f009a012c33785fd18650e5e40f8049009a011c22287f9072e1a4c3ea848f09061f241e187f0872f0e5c20f852110321abc3ea835f0e4a15f473e87ba8d5f1114553873f072e148440c858f0d5e1fc42e285d10a5a149c2098e3e888b148440c86eb008a30bc222873f066e0cec3dd876f0626131c260836f0d6e0daa222cc2f072e148440c858f088a200c29585d1182a160c1af87d4888b30bc29088190b1e013402384450ba214b43e483c1101d30be24486930fa911162908c2f10310e5e1cb8c570faa107c2228aa70e7e14b46294c57872e2a9c39f852d182b1a4c29088190b1e1abc3f885c50ba11abe024804d0d5e09d23c3c5230ac50e5e3e48787009a011c1e2866f0bfa0e5c1c18c14872f1f2420f8787088a00f41c8839718a7148440c858f0ba230be2bc85ba8e4b0ce419a872501f61dba3c3c7c9009a011c3c387d4872f01340238c0f18a50e361c68017072d0f061e08c2f14e931362c085d0986302bc03d4bf980720f4459ac373071d2b762dd857b09c1107e20f87d50d26148440c858f0092013459a82750fe2171456e85d097ef16242234add883e1f54026804715a22b7259ac41f0faa1abe35786908d27012402680470d2609d43f8848515bb1f243c3c3c10ce61abe33e8e6d0fc51a4e02680470d2618042ba87f1090a30ea2bac6910cfa11ce2118434883f207c024804d008e15a43f8841f091e12243e487f9078711c434986010785107e2b487f1103e112420f84730fc61a4431582850b46127432786e70d3a114c2ec857509621fe22bac57d0a4220641948521103215d4383811106161e1a2bac5211032207c2ba831f17f21e1a2b4c483084e) (ReplayFast.packedGroup 6 0x2d0c31481a502c605940ac8ce28ab333bc0948d3d063605f405a86e90ab218940d243618392349c0898cef06c2182c69e46258036058c0b28b0319c5182e1ae8099012e1b3a2f9c0b50c7a182473345598c5218945a1863d07370e6c08a41c98dda044c6a38be1097e155c02184fb0ab20c8414e820b062a113440081c91a0112fe04d8089082e106c30584bf0a5a17ca305c09901120c6c15645f3902e1742220c09b0112007c007841508ae0e3a0d4c7050881036e23a86a707da0dc42fb85f30c162d0c0d4863b0fca036c1d349db82d605946ba47e18c5a12da376c007019e01044ed813b0dda0e6c37e46ed93b6001c0678041027633d45f680431a222fbc04d80891aaa35243f084411aa232841b8800d02d60ef437689c50829194e316865293b7001c3fbc12b19e9044e00380cf1bae044c69847e788ae1bf2089cd2d00862f6c5ee809b01121fdc1ea87e71cf2106a006c02f008e02d40be8475014e17dc2f98b43001a18f40f681128fef026c04484150fcf01046628007019e04e437e8d33089e12f469a44418d16026c04483d9082a11042e8474b803e003c1ef874a8fcb062c22781148fc3007c00783c9094e15a41c747dd841613823a5c43f071d1afe25f87e088eb05ac23a44ff805e11d605380628883007c00784890e9509a624586be834f05ac0d34255814e1a9a005c47f0b0e0d2a003c44104aa09a43ee87e50fce1fac04d80890836010c02083f31962342c66481370316113c2788cef000a349c2ab84fb1a9a13fc3fb400589e209640558005073e001c00584748fcf09a469647e584d2351a3eec2690fba34b23f0ccb50ba11f7612a8269177e11043ee84950086276c2618beb08aa2024278844f0fc21f9c27d85150aaa1f9265ac09b01120f7473e841697d709a465882550036003c09b8105062e118a5dfc01b001e12fc244848d196a04dc08049db88821f6412a89db0ba11f6624a809b012e010400f801b0b8a2f0c31b8e9d089e39543ec49db8036003c2ca8593177a04dc0824809808233223eec2690fa3010c6854065847a019218cc52309a211fa163c44f0df909a612a8269003e003c1c78443177e10fc3828809196909a61348255003e006c007831908862fac09b8393020a0b1c27081370b02341218ccbbf0e0a32d43458db684d309541348443195d09a618c8bdd04d11ed638285d08633095400f800f087e0e3c1ea8d3084ab34cc4ed801b001e09542468489196e041c18a810084ab32dc4ed85c90b9e355404d8089082a124c24784410082006c0078e87020e0c641888255089e333a12ac7dd0fa21c743f387b504aa068425b49db9aaa2fb45f788091a91097e12f8ec690131744345c09b01120f5c404841688831a2c2208d548e97122c1c7444188821a2c6ac89db0112026c20b874b09762fb42e888091a9139f60078c311cb3149c2e849db8d163524220868b1ab21d2c1eb87051cb11d2e04d809713b51c1600f800f0b2616441c9468b88821a2c00f800f0e9612f45f98d35026e1c12682c4431a091c163828d4a8e971d2c3454e718f721742682cbeb1d0d2ece5d98bd497d7110c3dc48178136010c00f8637010b02145f3474b803e003c6a38beb0e9634c23dcc01f001e0e4c294838e8e0b110c1c98705071d1d2e2218393071e04dc382c5291d0d09a600f800f072609a41c746f98b2214a4728444188821a2a36cc16108751a2e65c868b0db217e42328cb68db31b6465b468b9972010409d868b0db312f465a468b8df232e2324c4f11002205a27fc531008613b427d8705034630343dc444189fe39f4738874b0bf21a2c32484670882351c3a587eb0db11a2e04d8089003635545f68d05082a1fac163868b15a139f673881370df23562738cd330bf239c46964da58e1216dc28685970e0a144c6d2481d89a2138227fce7d0fd6026c0448415038e010c109874b0bf213fc09b84670b262072400c50d0a26200227fc4ff17da174227fc01b001e123c24984ff1d0f006c0078105020239fe2ca8e509cfb355469885f90c92351a331c0490cc513fe18a810689f713fc2bd84fa9cf31b1410a4e7188861172733c0dd08661172353c16b0d4d1f2e2c885d10a52148c3e54e658b321752731c52d00ea0fa2654c5f908b9202600f800f0a4a148c1c84649826e110c2334263812e006c728815a81b7108c21a86790c9211bc0b280db04c51de624185d08e97026c04b85c509522fca0e4c74b0ef207244044ca79cbe32a46448167194d397e72f8c8f02d2335272fc16b02ca3232259c62d09651a9e03186a701b9395e29283b49c870c2c37d4e1b8a4611fa087c2a106dd0436087810d0bbd380629585d09beb0c842e145f98df217e46ac4de98a9213fa2fcc6f90bf1375e6758caf0082374e0958cc48e4739443914785999a04ac65a46f98136025c25545f98bf21e145f9858f1aae1be43f5881d888217423f5c09b0112106c29284148f0b17e4094845e8df301046688cf7025632e2379c4f109da38022fcc6f306421bec3fa86f90bf21e1237cc7f50df6025c04d84ab01321be41ac8e1b103a16a41ce87ea903b1ee41a3881c8df33a342d686f906d51fae3f587dd0fc212c434d8e4b09da175237cc3411ba60e743f586f90fb9374e40e87f70df3165c37bc6710bb11bce04d80970e021c3437986fb0dee)))) (q (q (ReplayFast.packedGroup 6 0xcd419e832f1205096e12d8339065a236a1f8c9fd066623a212dc8dd066627ba001c3f10005000612d800089ff065c09344e583ba1a62053c0bb0cf50036053800c897f025c3e544a598fa31da23ac5a31005062e0c589d080cb00c40324151830e0542110c261044111162498e6288830c7c64243f7868e3a121b0c30f15ed0126024804d184e012c60f864d183a2cec61685810af20d82112c5c502be00a475e809f0776064400e4097812e171404d87d9044903760c980dc878303b46bf439b806e07a2023c39b008e0b1a1b0c4f30a0209d2023c33b07ee0d84026804708821d1c29183c10e7511061b0804d008e14ac29383c110090fde41185270e850f6e19a832f0f210e6e163839b065e1e9a1eac53d07ee39221cdc36106760e6c29583d5009a012c53a851f10190f56222836087370134023804b0e9e303c28f439985320db21b0c3610a5614a41cc436186c21f1c296833b0e750d8628883610736149419d874687370d841ccc33b0e650d86293852d0f990b1e0268047058e1dd429285230ee21d741e0876a858f14443b5852b0e560cc43aa42678b5a16f2132c58909f9098e0928627028509562018199095107d60d881f483e70cbc196885683db00ec08341c9867a0cfc4b541a993b630bc6ee41a7891211220d2c0b1098905b6288850b0a2a2e620a5c0ad048a0ab2089c4d109ed0376065814a81b7109c23c409989b200b2044c1bb09c9020e2468e58810306541ac40418366080a00fc54301421512007c03900ed0016002800f0082333a007c01f000a026c0448041001e1054666400f800a010400f8ccd0fd6003c1ea8cc8801f01045e0800e8087124c0bb401f803e01040028bc31782010c3a24063874e3b0c0a640438d16202200fc041000a3332007cbc30ba1001e247834a800b001c0078005025633ba002c0050dda007c04c8464803f003c00286ed1a8e1bf425e844f1a95003e00286ed0226001c0408063001e1a2c679400f801e10fc5e487b4801f2f24382801f001e0e4c1c787b9008617b42dc84628087010c04184f119cd020e3e980d30e45018e00286ed00c6020c22a80988107044c37680630b72001400f800f0105018e00286ed00c6118a055c5790ba1018e00287090102018c3808da50fc21b4a040c0050dda02042578465010212bc003812b000a026616385f88103001c09580050dda044c00f800f0e0202042dc8455010736e43c14081800e04ac00287010dda1c24231806380c600141c285130e05018e00286ed0086007c007838f08aa1f9c3c18709089e114427d85310e1a00ce2f885d4801b00bc0d34005800e044c37680050106026409480b5003e003c06d8393072210cc22b8459077a003403181a91a9e33cc026837101ba02040558d290416340c2788033035a05b206ec17d06e20fb402680b5034a34a41058d0309e200cc0d68c2915de182413280dd0c4a34f20d2c17d06e20fb4026809b012e09641318361089e19940d28d568353026409480db003e003c1c9845708b200340318391077a02d404d809703523274647804d07da0dc41cc817d192e02ac12c826306c2113c3328ca3034b12941d340638086343c0d48c92801b003c00f8391077a0e4c21980b5008600bc006825519cd003602b800f003e0e441de809b012e02240068cf319e2106c1f681a5039233a460a8063031612ac67b41c98086155c27d8648834b09641338ce90aae33e206dc129016a010c00f800f034a011c01780db1a9e343c67983ed06e205f40b580a7001a0ef41c7843308ae116406e85f30c1218342df81ed03e5036e0d280990e0a04a422083bd07aa0e140e4802f016a010c1cd8ce71a1a029c06d439b80ae00346748cf1182a09641f68063031633dc25e8ca880c700340178057008e02d400d85e906c20b542fa8ced00c6058c5818e5e801b00bc02380b502fa029c0068474834b026409480b50136025c02181a50352110464e8c8f19260ef402683ed06e205f41cc8c97015609641318361089e199465183a7097a12921ccc44107aa1c140e4c6c5097d069609480b50086353c6878cf3193e0fb41b8817d034a045430a866109e20e7a0d2c099089e06943a5870508ae39c20d2c74b0e0a022400785f908ba0e14700807a8107026c00f83b50dda00140d28129000e02d402183bd07a2072464f8d0f19e605f40b580a709fe00362fb85f516860d8408a8083073200320e4c047193d06961e48440800b1bb40948007016a026c0448043039206941cd800519de05f41ed8415077a0f3c6858d2719360964055816b09fe17d41b043db82520e6c67780b5097a05f40218d0b1a4e352c12c80ab089e0fcc3024005800a3512131c17d01561812002c11301321bb40d2839b039204a4003809b01120f6c00284150fd60f9c2e68493090a123c1318e5f0ab217e4227871c8ab311743764005897a00140be818b19ed00161f680431a1633bc6938d4b089e00121edc3ed016a010c1ed84bd0d7e2fc45e38bcf17ae062c22780ab04b218121edc09b011210543f583db17c2174204cc099012e26e400e439b8136007c026839b0c6e2f9a1cdc39b009a15641ed83cf07ba2f942e845598136022420a8be10d7d0e6e0238c9a86c3183c1cd8ec4834b07246938113000e0d843e8825919de02ac0be8129016a025c00d855911f2) (q (ReplayFast.packedGroup 6 0x2da2001ce2d1c0a38941b884ed0a32000a73ec331158939e627f81389cef13842c482c89ce313842c484d309aa0b3c6bbc0e50059270615b82b9005926ee1c18d7685770aec7384677807219da4d9c9c11376125c4d94e7587fa1052738c2bd0059399e1fd84149ccb355c2ae8e9b003931f62cc8c7c9cc71b3436581611c9629ac2eb8a0514f60cbc2398ab8806716640194d7781f635da5b4cac506922a225a6c49b16d118163028b4c9c9f0bcc72782f69cbf2b1c1978a169c9f06541ab4d779aee0b3c15b802c9c832c0429c8afa9c0303ec16845d582a6037c0b745cd8bae17541a485cc94d7175c53585d49bbb1244722802d01ce1122535c69f068a29b424c8a6a96a303b41684a69868a0d1c534487d868621f25a6cb4d093a2d4253aca75114a127444e48a3892e228a53dcab5069229ea6ebc347068a29da060c48d0d4102fe05f80c10b1936e61aa816e9b6f121c23b42b185620abc5364c29957230a455a45cd8b9a2aea6d2cca90d42121c1d94a0b817a05ca502ca0b141228146d1c499185135fe21784789aeb27841a489ee9ad7076c1284d57891a1742327c3cd0ba111b62d5842507461274682864f08d93546556817086b3023404583589a9f144452f4d298a0e2eaa682c49d1a09349e18785649a1f0cd44ae4d05884a39d2681c5a304461752680c31306d5303e18e836e881b023c2564405881a101405149e7892211224b9c9e712e5135e14b836e8133135c04c49ad89b2303a238c471135933b61bf834a8e07168c08883f70447088c22946e39dea1c0c3714ccd839e077401643c580ae0f12662c31b0ac910ee21d82dc93cf0cec4f34cb58a5e174258ecb1d077d20064008a3699631b840b087ba80e701cc0214651855e16ac328473f8e7e1762654c493135d328619d89cc993f0c347464c9b81f60b2a0f7c49903dd324e2d185a513c9323e0778459089129d624c849b1135173624c8a748a3b1734266851c990b10041bc83ba8d070e8c1df46198d060cd430c46838d062832425c1a31095169e15785a7084215b25e0cbc108f931f672785b698ef027c20a4c6b818e048a62ec64f1c81315e1ff83b6985f077c2254c2d81ee079c1674c2b985639b2614ce8308e5309e18e8564984b109424b8e76983f15fc7464c1d811e12aa60ac3ff0769303e0fd84fc97e313442254beb8a46207221ac5230899108e21183a3086a0efc300867e97cb0054015838e97af078422647eb8702111a3f3c7eb0fcd2f3e0278055010e025462e459b8b32167c2cd8aaa8c8313540e88446850b190424b828497830ffc2554bbf89fa13dc0ff8548975b2eb451e849714692eb624d849914512e861b5820b06d92e6628a8a5a914301440278174911b22841d1888c95c70e8c57143e987d20f9a5b5c26b04512c462c88c5696070dcc1da4af7840e3a32571c497050a3902545c0ef02ed29d624d8b10945715f421e85ba93e3127473249db8b46175a4e8c37b08fd26e6088831d1b951a461b983b88c9f193c34849af8a4a1a824bbc33b135d23e619a8b2291d30cd459648dd8a8213ec136855c8fcf1f9c50a48d3893a12645b545c18b82259a466c33b133122be077800a905f072447648238676234a40bc4d503a21382406c4010ac1202601f880580760d2a330c5230cc11e0e291855a8eeb148c33083b88ebb1d7419a833d0f051d763ae87749007283c19b89668fb30fe43ec47eb866a1faa400c33b13691fae19d899e8fcf0cdc4b547e58fca0cd419d89a08fcb25b419b8a168fc30cd459047d988160eda3e9c56f0ae613da354c68f0e6510ee21d86a88fa30cf446647cd893617522e0c33f11cd16a615785a90b811f2e22684e107123092347c68f0ac51f1e4bb85628c37186c73647b98b620bda3dac4d10e9716c43a546838676265a30cc33712c904b608886830c3204b23d3c40b0ab51e461548c6a8f070cec4654775918e0cdc46e4771806e01fa3b5c33b11ad0de61bc8da28ebb0ce419f895a8e9f00dc03c474b840213f23a3c29d0e5510ee30d843a8abf0fe42af474387f20ed239dc29d0ac51cce200854c8e57076c1264715867a0cbc38a47238e220ccc3aa471b867a1c6a38ec0d918411c361fc841a8e1306840ce88ae8c770a6410846298c7618a21f4c3bb07f20fa22acc559122d1c1604f83588e0716645454701975a141c5d046fd804e00a411780a10775192604e809f0c911bb60c883568be70cbc2f946e98052005c08246e5865a27d22f6c9f7065a282a2a1c543065e17b236ec5911ca11b3e1978ab88d870cbc57146bf828a05ca353c29d04a51a7e2d283470bad1a6624e8a2a8d170ccc471467b8c361aa2330c37b06e611fa324c22f00560eea31ec18f0186056a31dc33d066a247a314c8ed06722852312c49d1265185634f85fa8c1f1344306451f8532147a2d0c5a10a6e1752306c5ad09ed182e18f836a8c1314d429c8b588c0b126424d8b4a8c0714d429c8a548bf7108c6b545f981b2035c41745f7807e0e4a2cec4210b39157e200855e8be70cd4562426384c605022f8c5fb142117b619a8ab48a8727c41968a0487e3150c1f8459d81b2167436e45e9899a1b0a2e6c6030dca175a0f2c38903ca111a2dfc33d120d147e0ed825284b7147c12d4559833e220a14dc29b04a5151619789068a870cf4197890a8a3f) (ReplayFast.packedGroup 6 0xc8c1a98e051c3237247158c710ba6012c13081890b1a150427a853f1bf2028c1f981b1014a2bba0bac4a30a46205c11684e10b2205d4178827f0dda09e414a8eed042a0b9c2c6427f8a4606e413f42f18a621fdc53a80331d9109fe2b0827f156106e610582f082eb0c8c2d98c710b1904fe0168b4d190501b604d84930a4601b41c288ae80db001404d822b0a46205c09f847f0b0e1624269806d082a00b40dc809109563182036c523027e11fc26985890b0e205c04d81f90456124c1f4804f00da00b406f85ef019a046c08c845d0fca128c1a9852308fe134c1f4804f089a0c6440b822d02ea166c74586cb1c9617ec1f1840701460a5413f8531006629ac2e68a7e84ff174c103827e8bf7148c23f857b0b12160422685910772321410585d28bdf037c061845d0275105624980df1afe055c066847d02320ebc25542f582360bda09fc09b027e160429186dc827f026c249813f047f01444eb417591a639f46eb8e38827f026c1158523102e0e0401680df092604fc217815713a62fe40ba413f813608ac2918817070200b406f84e103f2124c2c8845d05ea08fc184811b027d0ed62be857f01990bd606f8bf9077205d410580c3027d08fe2498353003a1742115c52307122f5a0fcc4930a4616441538e730ba2158c23f83d9012d026e29185910136076c14e881d0bf613820e2c4d3070611fa000cd8f1c1a38546f68e3901520002077c44d09c2134c1c7409b8a46164411f809b0922071407783190456158c75281f8845708fc2c88523013612442f740ef8136148c115823f0b22124407782f4875304ac66142f58a46158c20485911cca355c33086368457148c04d83a8838b148c1c58bd681df30342f7856308123a841b6409b8a46026c40e820b17ba08fc2488b8681370aa429182a7052a03bc0e281c3047e124404d859103f3025c6ab41c5889a11fc102820b16fd026e077822b055208fc04d841503f2110c6aa409b87160e0c14a82a70a46025404d809f05760d5c0e2809b07060e2c04a81b91bba1194184811b05e30bc410284e10b1215ec17a41f987160aa4248886a838b13540e881f9038903be1da81d103c208fc2488523000a29e423f858709a60d2c07380ef0cda00b253cc3b504160784154823f092221ac2218d3290d701ec0bb43b5852a0aa4153823f0a46113427081c309aa080c1da86418646084a1dac491151508fe291823f06320ed42c8847f0bf716046ab83a8876b148c11f8bd7054e11fc26985810c8229e42c88d57000a17ec60a83b5037200b4277c091095508fe11f852309de158c33b8e6b10d62d344e2486b847e148c27785630cee12342c88d8a89df08fc291859109de137c1028b35010a355a3bac34510d513be11f85230b2213842c08d56847f148c277823f0b2217be73a8563011602bc2f744ef89de082c22e8d328bf71f943f385fb066e37ca277c23f0a46164462684e0847f148c6dc823f0f6a0ea211fc5231ba6121c15482951c9e074411f820504161dd470184ee975316c427e44ef8ab613ec63b8e6706ae11747168df90ba6389470284ef0a322ea2727c2a903863b04701c5571bef11746aa4db98a46374c24385c90b2236e42ae83a90a6220740f08e030fc936e62918dd3090e172473585911b720e3c01584d3057e138436882050fca380c2988df69c0739ac1c7802b057e1b442cb87e71cc63a2a6fbc4fb0b6536e615481c3052a148c6e98487002a078440e820304260c8c760854d013e36e26e9c2a71cea0234045836f1d4e0db24ddc38b13752e76213842b06a9074e26a81d309c12dfe2c4857b1c9d2b460bb8173017a2b425a6c03d02092ac62038b9c91a7234c5a68b7e940b2ac45a2423f847e08bc04680a104ee28126c5cd57138a05cc2f785c501be3b3404f8c29876e0072502c4150ac117ee502832f15762ae424c8c28852309441298291045d15d62ba85fa81cb05dc0b980e51b1533ae196895898df33ac6e98cae97772f646378bba9be73a2c3658e4b1be60d141978e9712c612644b04df3866a25626c5c0510059361e76f84d309c1203602a8ec6877319841dc83bb080e20326c2cd851c06362c11d8df69b0b3614119823d1b0d36166c282371be525be1a3834512dd2ece5ec801d17662f3276fc4e1089a1624616838e9dbb015429187cb02ae05ca76dc34313d93b662be84fc9aff055c6bf422b84d608aa2f7c5d10bde05ca76bc4ab08f531de0458c76875339d41d4855c831f063c0904ed3807e11fa6dcc01301d636e2637ceaf18de08dc5ea411f831e030c08f4ecd83220d52764c87b065e219a04bc09702e605dc0288ebf017a302401e801d1d8f0dcc01644478772134c1b984469d870cec197898292db0cc4197896c9d83124c243852309c211342ad855d09a639ac0588415071e027c01e8db88fef1fdc65b40b5816a04523fbc7f7199d2ece7578bb29d7f00ac01385c506aa3ae404f8eb18c6e0072478c2f711e20bca756c58708f91036045840c9d4b102c6184ea184fa153274dc15302e12ac65838343156139f673e899e94ff29fc24c8a80982b121c60a45d39c3238ac2e98e2c982b10bc0ab83b5182a11f21dac4871b6e11e41da8157037105560aa84789d0f157c1db4e758ac639d42ae41bf8b3206fc7454ac786620cdc5634e838b620aec2c64b699bae))) (q (ReplayFast.packedGroup 6 0x1eaa545c4bd0726351a53fc76d0a221dda53cc05300a233646608d210caa321c0a84a75992a33ec11e8d1694d7025404884ac9017141c40547cb8a521f2a4e9c57f05910afe0158029057d1ac6294847e8ca3149c350451b884a0e8c32886b10a350566014842d13a6056423b49d78a562e1a4dac1d704991f863f08a3e93670f640c6492d925a035c47648f991f229024d5c347028d26a62a0855c9123216c41980d91121269e1878b1e934b0c7454d46d78b261b5a4d1c2a506dd1a8e00a86a29323076c29584e092bb123c1c2835e8ef3171c1268bb28bb3164c2e287788447168c11185d8927f10842d18ef50936088a491c037186123962128c689103100c420486b91ca21ac44049158a521132489c49106951b2617f86c891cb05ac44048cf96722afc1a48a8484ef09dc11748af88aa16ea0b4c4f109da37fa0b2c8af02d205946be48af9ae205ac6ec41679ac636740b38da6910335e40b28d6c90d705a46ea484184fa1522400c5930bf91f9613c82108e970f243a547d1891212f40cb8449085604820adc46902b51f1e045809f082d1d2e1fc8b028cc3004c3304733865e262a0acc19302b11b760cb812487530ea465646bb86b60db2330c029072119060158029057e19d209ec31b08ae04f2317c93b1072068c48c418f8a222522061c0c3031d187e24d861f03460684419461f9102067c48946058c0a2cac445819f124118163028941033a22d2302c1a3034221022fac52318191736293824c8a7b058429e45b381ea0b4204dc5f5135617342fa89ab0b66257428989a501361f422fdc03f03d117d62fa831d132216cc68745f59d1a268c2d6839d134d16ce2d989ab0ba6269418b8e8d0b5a141c4d345d3862e077c60f82c88b6716cc28689a68b370c542cd45b38ba616ca2f7c9c1005a038416545d383be2fac2e6c515135116ce28989a48b37148c0ef88171ca613841668377007a0384016456181f63a4a282c9150ac216cc282893f184e24f449d859b124614a42e9459b877a303c14c88cf0a9e0c742978e8d0afe3a7c2cd45058b6624ec2b085050a1224f2282c5230a0a24e22d9c561122a16cc2e645eb84020d6a2e6c915127a099c28a893e8b67149c4678d270b3512fe0ef84be8ac324542b085b3127a173449f85090a1e24ec40e89388b9b099c18e8e8d127615ec27085d28b6715842cb89390a0e144c49d8267127d165e1538beb0ac615741fe854d04f608422b0c561119e165c49d85b3127a309c49f85050b9916ce2cb893b0ac2233c2d985d38a0624e22cbc561119e165c2e6c9390b67077c2cdc33b11c9165e13385968ac30a642b08939181e165e289893e8ac30a640ed824d0a7624fc27084d10a1a24ea29dc267063a3a54145820e85fb0bf474944bf85fa1b2211ac2a106d9051e2d285eb1d09019e1b883ed009a060c3038ec502fe08d42fa83a70c5e051c03340db8906036a238c5b508c910c62d185eb1de9105618d814087d316242bd82f68773149c150855c875f01e4129430d9752162417d42f1838208ba05ac12b01690b9e2488c8e85c7148c5eb41e58a5a0792032c0a900c90aee2438d7e83a714ac0e9427f8b5e0c3413f40b582fa02d2147c29d03ae085a13fc45b065107f601e838e83f30ae416541ef8a4613820dcc457034d05d622b84c0827f1f1c2ad411984a60944147822e81bf126474240cb807200f40b740b3811a023c2a440a5813a027c2a440018a4600040ef84e10b1230b416780fb1b0e124c11f806d800a39c2000c5230136000403a81db0d4d000604d8493077a153c00080a5097e0e1403640a58a46102c347855b06321ccc1f1406d8a46026c249800108163124263822b102e0e0401684630a46158c154868f0ab6037c2618e610806054c08c83b50a9a2074268820509f9000604d822b0926148c40b8001070a071423f85870696039c0018063800a00b2001c04f00aa0f9a000c005000201b42338d48800301b404d81f90456124c29188170b220e0409f80030b0e134426f800102ae11f45fc8edc80030294116857b0b1216042c3813f08ce05d40dc84a30166119c1de8163000238ac7128de707e60dc4235818700c5000624980cb0926033400082e304221b142338d548003033c251846702c60bec0c282091aaa0f646c280011366234c0f78471136906e62498bf902e505d62bd85890042054c061817505f61bb414a821082eb07f45588d54814b0c8c0528295042d02961018640800701b4001809b0926148c40b822b03f20e0409f842f02ae11f41d783c91afe05d43a580a482eb148c27080a509563a4404e811d0a9a06e42b040a588ce0c8c7134003813607e4036846700061d2c1918d328007148c40b80a5013608ac0368381027e124c00180cb817605c2001c09b0702128c2918817014a138411581f900da04fc059802108ce124c1de816300060aec065843102e1032e2338591019a033c0658bef0b1a0b9c69940cb8a4613842c881b9077200742c685970fca119c2518d590c0a234c286853b100230ac5b240038646000c6e4844f1c55000e2918817045a153c19183531bce38146e48e1904c21aec30f8b431b2e0b546fc820504060ee413d8002814b148c40b809b045607e40368381027e02f406580c90186054c01084670fca128c2918817045a16440ba84eb0e96) (q (ReplayFast.packedGroup 6 0x1dcc1d1821c8007072c00485b5009e00840088051189214940d4871301fe059c113876d0006119a113c5130011088619c833f06661e4c6ae872e835300242da850d0a2606a439083330f4106a62928c49009e00840088051000604042338167043e1c9a0b3c1a902cd087e0ef8bea83970cf40e5421d80aa013c0288227043a376c0b58d7283eb013c02882f88397072c027805103ea05bc10f41f58582008400881f4843f0cd419d87190daa1c3a10ec055009e01441138d9a8397002428a81ca8007123c1c2800283eb19b407f41cb85820cf43368728835f14ac28f419b83361cb4198875683370cbc19d872e8317013c02986b883130cc43d5418780121d24287873c830b318c00c804f004a008400880230202041424380e483070a740f4417f812a024402a80511dad054614e855c829b392c4ed41158a5a3942086c3170fe9019e104824a80bb15fc2c484f680630d141a3877e805f1d142b14009805e390c0048067022e00c4029882510361d3402e87b10436043202ec00900ce045c3a688250f62086c02e82070395019e018802f012a024c02980671d2a0a9c14c882510361ec42a388290e9a086c2998d2280cf00c401780091c86209440d8067053a1d343d8821b00a613b469189b71a3d019e0498087009e014c03382ac806300bc3da8008805f0024018802f0ffe1344049809106a226440498087055a2fac10581510f1a1f0c577882a821b13c468340b98a56013c0298d6a80cf14ac6b54031822a00c202ec04f00a6011653a8045192208cc64b4045846e08ec67e403180aa013c022805300a21ffc018878d104a1f0c62987b10686337c68d8c991a763494663821d0436087c05483ed06e2060c05c806707ea177c1d1862100ba0532018c0090ffe024c011803102a2080c3de879309e2043468440318012025404981510a9a00c40bf85230ab905fe04980950a9a20544108789102214d41a38d4282a30254049860f029e148c2a4403189e200c20a7c4d10b5a13f457b881c822f013c0298634822b024c04887ff06a102de2bf826480b3024c04883568013016400480b71c86202a086c05300a2341c1958cd6816f390c40d4059801200ba018c0930046080c04a809100a601446838cd70062152c1ad8d0918fe0cac3c9877f068e1eca018c0930046080c02a8d0d00a6016468a84ed102100be0498023040602441ad802f0f16204441387a909e20d24684402f98a6024c0118203012a014c2a6802f00620164278878910420d243d240599a0e146468a40319a3614646a1402f8126008c10180551a76332c686816905aa1e22004c0930122002401785b106b500be017803100b20022018c095012637a2017c03114d600bc0048341012602441ad8e4300aa20ac3f988250fd211442278d5307461f3c62486f70ff9016604980910bd500c6004809301220154028805900620c9a02cc009021a024c048805500a2120423e80318afa161c2f584fc805f0094008802f006229ac6318393199100c60048095012201540108051024e12ac25682ef09023ab45d4402f801201540298051005e336468e8cc11a4211ac02c402f805e002404880210062049c02a82e51a5d00c600480590122008401883a3024e16c41728e8d104901660488021024e015402885b105ca0bbc5d48587064e3a343f9403186e20fb400484eb012200840188059074e199c0cd812705a60bbc0fa8d0a80b30144670846b1a9500c600484eb006211a400484eb01220094010801100a20e4405b865f1d66016205bc37107da13ac04a8093012200841cf812705ca0bbc27d854918921fbc69a4059824e0b4c17781f519ae11ac689403186e20fb40488025004200441d386670336049c090839305a60bbc63181f51a2211643f9402f80aa013c012801100a232f46458cd1199611ac1f9818706e200bc1d386690c4202dc6528ccf1992110c1c9402f804a004402c400980aa013c02280250022014c0288031035e314c0c58115030a00bc65e8c8b19823344665846b07e60dc400483a700b30ef41c88cc880130984235832b0cd619a40bf86390c42181c0a8814f00b20024110402f835e1fd4629818b00a6045c690826100aa354c1f6805119ca013c6518025002235646a5839107260ef42218cb9005e198c67b41178b5a01540128011089e045c6a2839318c622bc3ed411789d6013c02886550cb23b4408b825f191a0cac05c8150822f195432e85e10c26113c1f9818900a6014466c80b908d6045c53c8349093d097e27586550bba0fcc0c4809501260114028826100b6196c0548cdb19c608242b884fa831713ac02a804f008a014c0288c991a76337c68d8115198e016c6a041158b5a0094008810d115e2a2c2dd410d812a13ba02dc18301720dc41f6844f08d6062c32a83ab0cb2197476886650c2605440a683a7022a087410f805b00ba04320e5c0531a3106be2d6830b156100c604a80930122021c58180310b6208041848ba90b1230d417d4031960620ac275878d05861f0c1a38031066a1df2018c0551a760dc41f680531a36013c64c878d05820c54629870b198e04441cf86590cbe176c759825f1a12081c1048cff094a00c40d781ca960720ac5818b1f8b622ac2581c78d15de1ffc3e14aef868e34aa558c20109fa162417942c386060b0a54dc7a10a22) (ReplayFast.packedGroup 6 0xd144ef476d9db6280a3b4c5131a9d1d8e1a2834312011d7e20585628eb72cc41968af084cb22cc44381a11079097e12f82648eaf15fc2bb85850b160bc227cc0c505f907062c4857f0b0a162c0e0864d04ee13e2343c32f147517a62f486868ea3164c6e840f391a62e32071c0e301e600b23a6c5a30f9905661d881588b2f148c2cb4731804e1cc23a4c5871db10b9611882e48e8f123c67647419d9e2eea2e6c2a10b991cf62418c168e7315e42c084fd003d1cde05789b28523149c14847359cae3692398c01318291cbe2d18d04814f004c05343958a561d1a10ec21d04290a1e01d8e8881530fe41ca406181520a1c030472d81f2039c04c472b8b8a2fda394c5270dad1c8608887208def126437b47278b5a207410385e28e430d2415984308e33392438bc61b0da51c4e1598c668e1f048413f81268c4f367c31384488d7b12343e445f1891a131a1f8c3f10e1e1c4c2f845538bae1af42a9471387e2296c285826714a51c3e5cc8a5c8e17116c6fa46f58912130a1f8c9fd065a0fc450846e988aa1aba1f8c3f1184e29721f8c3f10b6a00042898a4a82eb12240ba46c38916304a35cc52b05321caa353c6a7175614e45d846a78a6a14dc5d3467d975e2edc2998bb489b313641174393862e18d20d4c4430725015e02b81a91acd19b618482ff02050b6e08882da820b00f42218e6b020919ae13c82028cd311542e14667865e2632331c34913190eae1d584f886af00143318357033209f41ad83031345199652f832f16090d5e13e819906ad198e0cc86ad00a205cc62d84871dc5197e06880d71221197632e88cb065a232232ec3370e81196e19f833313190e4e01e86e90725015e02b81a91b7608f46df4659802a009c0804639804e00ac5f287cb0725059e0b3863901a603644314639912a034451145d98a4e176231acc1f059518863028dee8c2b29a453e461391a62e520b6c16d0c26144c2868b968c2705b45cf84db02da34a2259c31516a111d62d187cd1a0611d4373812b0965183e24789ae8c0f149c0ec86a68bd7149c15085628bc3270416745df98da112a2eec387000d0c0615a830101e20b322edc1d70d9115c629682528a8f122426340ff8052005c07f451f8a3e034c06b88ea8a3f24ac0688a248a1f143c49380d1143d143e06980d711c513be56f832f147112fe3618a3c894b22045fa449f87462c7447241bf86920acc08881be815715bc0554451866227da1facd5102710fce0cc84aa87db00b4722837f12250eae2c4857b05e50e9e29581db10390886094810318dd045e08b8221068e0d24438439f879e30c400b874286e3105c1b88e5c872b0f2420b4371882e122c20d4271816209c4773432b8b9e158a193c48906950bf60ca812685f7397c19687f885f3267c196898c85df149c14e89b485cb062c198833713dd0b5643587c48587233c57e8343155509965528b3306862bd212fc25f15060d2455e425f868e0d145374239919e0d1c1a28a70844f089c4b8897d06922682113c96f12f60d0c4c74221822e21f4445421d8082085a08bc11710dd07ce5b48a0483972a041a48aba835306a411d82331ad106a66b282371b79066e196897e82ab121c0aa418b866a0cec197897c831307cc438833510a9041e01e8106830f13c42768c5082cf20e449480d711cd045e3ba886c81cb0d141a38a6c81732a445678343161d014e56c8a9506862c62018c5af193d006633e84728013005401583928007014c0188523000600240ef83151ced00260298031001216d400080b900321d7205cc03118fe014c01886d5097e066a029c0090a26014a049c0fb0125014e029876d01720cd43db40b980a61db401886d506761cf2029c7a1006206a4198873c806300c4029409b84020852018c031017206243a4409389222282029c0090a2614544034019853a045a001c0190006002428a87aa8033006400181cb00621ddc6af83310e9100c628a80088033000c0048a9b0062143c00c83330e51006600180191536013c02880528063000c00c8a9b009e0144018872100a7317c0b38331030d00c600183331535006600181cb14fd000e0188003013606a4196872e800700c40018d27066e1f02001c0030022013c0118019004a00c4072849300a205bc07d8185019e024c02983310126000c018809b009e01440b780cf030a03ec0088023003200940728493065a014a04dc1a904bd014e0088025072a015402987970f3a1e543d0843b0746382c0e3823903161cba049c0030022013c0118019004a00c40728493091a01440b780fb030a033c04987970f3a1e7c3ca83a30c2a1eca049c0030022013c0118019004a00c407284931abe1234028816f01f6061406783310e6e026c39c8735074618543a840318cda000e0e5800300621c4c049875b0daa0cfc396409398c61d8c37a8757033a0d740c280930f1d00c60018185044e088410e803104c30bfc7494093830a024c048804f00a2034c6c9832b06ae0b62018c185012602441a88c3300621ecc0c2809301220d443c08c32843b000c0c2821d0443089c38c82210f1d089e17e87fe84431e4c0d4825f04361f02001c003044e06a412f822106621c5a12fcd270e61089e0018221043b0cb438b41a9809e014c2938c3a82cf013c0298c3a8007000c0e58021002203fc3b487130ebe))))) (q (q (q (ReplayFast.packedGroup 6 0x355241cc1411a6516762868839112a218c2ce889e8713000c1c443c3870a0f0c4ae438980c61fe41c08e1a828311c408dc01b11160e241c080030a46205c031811b061216d4441845d0281232e24b8b90911716d400d852311061174001847f05c60c243fc811b0281220e00181c5070a002c23f84d501c5103e2078407014521be3da801a8fb30a7404185270b8a158c3ec8e648d530c34292840b0d52003a436c33510051e9e4cc8331157d1d263d389188cf70cc455e401b8a1a006a2b3caf5065a2cca00dc51300361d244748a490bb6159a26ec67b09b920861968337130d1ff619a8a588f4f0cf4507477d890217423a4c88710411bb622b8546852f000c14b89a901451b2e1dc853118fa0d0411a465d869e0daa319c08b1839021604287408977164c3e087fc8893197419c833f066625f21d5c337130503f62e784bb0ab503a607e80e8874b123c1d2844906be0dfc07143a5891e10a43e080e3070e0e92195c4ab032611f2186c5250f4d06960d2841106561302180c51316190a1e143834a806700fc108401b9042221c00d80330602144c50643019042221c00d803311d6080427d853118fa0d1417ac51313f100ce10085b10c65006e4108887066a222c00d8201060200cc186853105e90c3674586cb1c96238c2d88c7d13e20d043be886d090211e4061830c8067080424a88cb00650c064108887066a238c445801b04020c24437877d09f6150429f88830612080400184810e920eac250830087571bb423c42f5840213ea00dc2010b6216d446882f508ca006c1d58633856a0bfc31943ab91e2233c480401b91d6006c47242f591a2080418482f511d623c41d589018a2628fa478c513145923ae2898a5091cf0ce447048e585fe1882468c201066a222c46888cf11c7144c58948d18a262c82467ce8b0d96392c3a688cb8a6213ea45ec51316ad226628988bc9127126c3388ef49117144c599488786061592319c2f305ee0654319821481370a9c04d488386122c7a180c79101350bd618482010b620bd4001830101322ea2437c5b110de16245d4421b84363812410c513104121f619e894890e321c419a832d13fd21c6561832f142520ae19a8a3081d303a403148218a2a2bc4415882090df127421282f305ee0d04085822290db161c5d442f5857a0bd2415c5b502da145400d882a907f0cd45164797866a220a0abc1570f2d006e2d883c1056a000c00d82ff040223c2415c82b14991b8e1a78120875716c4371883f0a620d041d5486b867e270a180c1dd060120fe24d803290570cbc57848299492209e19e894290430ccc4a2481b863603d240ac2b910291d7e292875e902b12344e2808304d2248c73c84c29023024c1f1480d80ea124c0b9480b8a4a39fa35ec1110861083614c820c8917122c6ca40f598b61af437540058cc20012003c0f5000d033606685dd00c5201e32083908f7b047c0b84247848e08423d5c1910f7a36041ee8c5e815b0a943f7407d815a01f2002c0050f5510be002842e850f001414343e3800a0f8a071c00501c51cb6002872c8d7b001435e4791800a1e422f0c0050bc118e600286388133001404c42ab800a0aaa3ffc005186d0fb600283ec8ffb001474147f9800a30623f7c00518f1166e002859a8bdf00142f747e9800a20323edc0051bb91f3600289c08f9700144dd4405800a101226bc00509ad1f260028a728f8b001454346ad800a1ab235bc0050d6d0a5e00282968f87001473040a3800a028a3e0c0051c8909c60028d8104e20dba3dec7c71b011eb629686a08f4b14b403a82508d4f149c0a8467385320c3c1b7436786360d9a329c00501ee35da321c31106d518462c887448ae303ec608858b1225139607d8912834f22bc22a857d034d110603a857086c7194c1b1416581f6244c2c582ca80ff149c61c405f8f4a373a016c5111725001e18d8d5b0f7a017c22c8007005a0c6c6ad87bd000e0cc4199851311a1017e07a8311028500b619986a6800f18442bf84410572162c07a8c47062200b41a58913000e120c0af8d5b03ba01fc2728acb121a263402f81651911139607a8c4703be0c446ad86110b1600b44898513078d00b618880f51ab603d4623803f06223a4c3ff861105721394016806307061ef41e3c985067e2422016c0f5188e00fc1888e930ffe18442bf8441038e0ae42c584e50a2626343d6802d0e8e1ef4565890d00be0f1c339864305ba2c023dec0f506223a4c3dbc49107e9139615b8610801714a41c2848f0015098624883a4803700a400d826109ca1b2234ccbad0d3228da3d8c529103918964aa862512691eae722834a8f4b113c71c442f8b8a163421787a48f5312340b847a5885a00b2252c4a5003906361ef818c8f430ccc19788ec8f3b022475782f28f2f10bc0664795832224da3bbc08b013e106a3b1c7770ec6243a34cc699148d1e4e7238e4d0d3d1e3e74684628f1b147c41e80d910c91e2e32d890d0d4f0cc446b467d8162106a1f2c6a70cf9003e245840b0ac60f94056800e87c7162c214842b199a3042007c3e5001e0f8a032c06518863b523c4c3fd08351dfe0ed829d086a1e1c39b82528efb144c58d477799021d8e3b187771241041e73581068eef0d24479450f8a1e224c06c885c8eeb1dd449680d301a2289a3bac899107e03644334773868e) (q (ReplayFast.packedGroup 6 0x1f2a286c50d13360cc4560450d866e0cb44c4429b95820ccc48d428d8a4e2002037c52d00de0a6a128c253051a094225dc7a508820a36146822e817302e453d8347065a299a259c58b0e8e12ae15b80e90bba1f32238c3490e2510562468a0b13890fd643688cd10050f1e1e383311d310f1618d83f483ab03ec2b8891303ce075201dc03b0787091440f4263862a190c131819508290ebe14c8b888713000c2be8369935a1f0217fc82b16290bd6516833516250b961fe8548858701c430341cd802a07341d7423984720b0a166ca07065a27ca15ec8210f4d0aae1538217042a010413c836882131e540c8810905950a5e1988aba851725b43f84287851607740e7828685170b2416880f70f990a1e32987cd05950716046808b011e0d6c155411b83160b94675895a818f264c1988ab48017031c08d85b502da002c00d80030a2a143455481c503a626442c484d31896391c06780e90d9a1b645ac41c58236031c28a850d139a0cc41e1411b818e002c0e2800302360a1c29181df00da07bc2c48c2c850f144c063850d001607144e1833115d9071600d81af85de075c14e828b0421046e063811b0016077c0f785891d3e112208dc50d0a2621ac4a1400b818e16d4289850d00160b3452480010a26143452482eb0a1a1702005c50d0a2a144c14380c700360a5c5cb8aa9174a167c15e800b16920bd429581db038a046c3988b83074616dc19a86cd166e18fc1e281ae85eb145428680c71941002e1c2800a857b031c286851510fa0a5e06382970a1a144c2da800105e90a5e14b80c70579047608e824c850f0a5c06385130a2a14341438b9714aa2644264801b15520abc2cf8b590ada10845ba42bd8a4e1dfc2868513104d0a1e14b85270a1a144c063828705fe292414e81db08820af412942ff8b6a00042868513018e0bd61978aec850f031c143829705d7149c3bf4297818e143417f8388850f14342898828836306c473a41d583aa1f020a8c52d0db504064d8833f1261031e0a883a70202031c33641d983be12ca080c151020207640018287041f0d8474f8383056e03a20ecc515018e0baa0dfc1df0b65054606385150a2605443ad80c70a2a144c57880c70a2a144c17a4151818e06fa03fc07f05de2cec00e40c7818e0e9c0a841b1815e093a0a8c0c702a2144c00d825f0d4e14c463e856682a3031c087810102a2081c0d88c730e5106c6063810f0772150410385eb0a7e0a84080835d0a4e07340ec822f049e02bc03c82970ea22f545e88bd903622fec57f41518b9a193431d40c78202054410780c70a46071400d8beb097614fc1a98eb11001031e10781510202148c18c85b5000213440638d61054e20043a0836c87ab0cfc421420f82a22fac0ef81510b6a0f54107444d832612aa1eac15117d6040426880c70a4612ec2a0801b054e1e1c63b86ba82a3166c6938513089a144c238410182a20e9c08083d50cdb14542fac5f5065a0cdc4c545f5933a0cc45614101820217d40a8866d03be16d41878b5108c603d2080c15107aa17d400d81df1cd20c3c15c8bf109a20b444e9803d0202190c1b784f7052619ee052835a8cdb17d41ea815103be207429484130b6a37da315c1df0f6117d61ea851505d512ee2ae820509f50f560a883a702a22fac2da800103be0c06180833106660cbc46343018602256419e88c886030cfc19d88da85eb19cc1978a4c82a30544289851516da2d4c17a875b053219cc52683d5171222e217ac151037f145428989c70a26145425d41518a2606fc293801b05ea17d454688bd02a20c022fac513003617d45b8866d154917d628981bf05ea17d4315866d8e2e391a315c52702a22c4a2fac01b0e322a4a2efc1611cd90bd63658cc50ce60bd20a8c7930a6205420dfc513037e161a2cec3150b2a18ac07684b30b0a20520dfc1bf003616744d341bf8a2618642898cc500360bd44b98471037e23c217acb71117a23ac1ea8898837f0bd40df88608b0f161c747459d9a4e0d4a2cdc5131d1e144c2c3c3370cf5135e4e384bb86622bc2226c44d12c911c6197833b1309113619882f4889704dc1b543c38a1a2be215ec07101dd05061c086b0807700dc01d817681cf0e0c15e40c7870a1ac200dc0e7018e006c0a087b5059b14541e1428783be0b32073c5150895002e24885290016245407382868897143443780c7065e2be21e1c50d14a90e264b3833113f50bfe19d832f130d0bae1758969066227fa175c33b0e65038e3e080e2859b000c22585df09a6135407442bd89a20e2c25d40b381661e22071c0e303710a1e0e28591000611fc2c385810af60a1a063c5b500360004291877f018d08ae17086d0841f00043ae40c78036148c06385b500021ed4354820f110e1d720a0c1df0d91031e00d8523018e0504107c81700060bfc15a81df1ca6138416684d301d207f20a0c5b500360004107886f018e08ac286814108e233d40d0c62f033a0684458422b8a46000c18182a70bea158c63b83fd09ad083e00d8cc50b6a000411583090eba148c14e81db049a1934107422b80060ad42cd41418a1a1d2208ec74f049d046e001844d09c20e2c3fc40c790de16d400d80010a46164408d81410786205c1158389057a20e417f866d0b3a2fbc3fb811d018e0ba4175858d1106084426fc4df1a91220e0018295081e) (ReplayFast.packedGroup 6 0x1432029c05900a509b600b802b00aa10bc1db417f80420154143817f06e635220bfc02100aa0a1c1b9816508bd016630a834914d22ada010c2b50cde16244c882b50cde15fc74682b5004219bc2c2848b056a01640eb85b3000e0d4c1c682911a7103ce00581f280430ad4337826d000e01640bf82b70042075c2d983530522002c22e84a301e638e2148c25f0a2607ca136c059056a075c2d9866f056e001c1a9817f00160a440f9838d082638ba0bfc1dd165d056610b826d042500860bf8159004217ba188cb5d17262de43838bb685db0274176821c80b30164699428f80161e2a116ce351c12146471d405980b20ad4337857f0f1d086e2e2877c81d307cc1f28e1c80b334cc0748058830b2224196887a81d3001c22a809186a6002c0f98d2a80b3001c07480590436061404a8091095234ac69a87810f3e2ffc3d9421b98a6013c0288c6f022e0b6437840e9800e002c15a866f0afe03a4194831081d3117c15a866f0afe03a4194821a81d30ad46ad866f056e03a42218d310cde075c2c5828f0b1208b410b431186a638645b48620861f16b4232422d882608b433e42ed813a022c15642d18342221215ac007089105fe0ac848502fe018a131cbc108f108b61d6837c81e7234c30980f3092e2dea107cafb0662273a0bec9c906622bca0bdc9c90a222762049c36d17b208b412e403b82f605f45e28c05178500c626384c101621b141fd8416800f001c74a80311a4e0bb4003803b041e0c4c049845f06d60dbc1378e8d0af20d6c06080f783321eaa049c09304c6059201dc031000e0c4c15a80f706de1234168803b138903de0038e95006203dc00382b506260dac1b7826f091a0c3c1e18ef102e50c3e189836b06de0b242c280c1154e272c62f42b58062001c107831305da117c15a8164800f0bb4018830f000e12341b7836b041e118c07d8561101d001e22e800708c90bb66a4803105da2fbc6aa83d71cfd0bb60188d27061e03d414042dd8922124c1c6420f81da083a15ace8d0b8615fc22182ca8063349c018419b879a0df2018c00b06ba00c40cd429f89e213b46fd420f8622083c1b542818826355213ec745080a14ba116c27d0cf5083e16582ed027102ee1fd84c0806300c405d830f045a12244d18bdd187234c4107828085370a6c2888b6f170212745d1429b96f22e2c24e8bb685030dbc14982e51c420f9402e84fb040a0b22107c67307ae105c2978095041d098e221837f095508b618780070437119469941f9870a104a0f1cd491aaa040620983d70db502ee18985c30176099c00f8e9504ce0c4c00381f91d1a15fc165844304c502ee33981011a0219cc13383131d2a3abc00381f9017620f41998878823316241be40bb823204446e0839d017504661ce8aa881773aac4e6403180620c3c0f1811908c60a6c19f821b056a16c405d421b83f237242888b6f1176044455141e38232118c1878b5d118a25440698dab0cb219cc4ec8b05045a086a08cc1e30231098e7108dc50a6614d45bb88c302222aaa0f1c5d30ce614441e341198232099c2e9814d96ea141c5b641199d2a0c4c0fc814d023223f4088826712a6007c63a894882333a5408c814d0fda19fc2ff83130ba63a34339857f0592071c16e84d6829b099c2e988c10a0e22e208ccb4f16be225c18981f9151e0444133801f0c123732084c88105ca1312018c03103c6098c321834106220dbc1408109023224cc4aa85350b46154a08cc26306220dbc5ee81190cb5042614f81090a22251a084c3410212033c1d58511086e2dbc5d186790a6a05321d5c4210a222dba14fc51116a907964a3833315e5078e13182f082330c44311852b03c6079414f811913ad098e13f845b04c500c6188803107560fcc22e8e27082602cc71685350c5614445d143f388ba2edc5c98b79093638ac3198e5b1c4d0eae188845d05350bc64a88333160900c618885c300620c44178831107020dbc33e8d308703028462742f1889618d20c6c19907e602841ad411997ca063408c429b87ca15c2084c2d10212179c16a419b853619cc0cd426b88821e9413582f085470cbc1f84291854601e4148430d95060cb453741e583ca357c0f18623059203c41c041e583c614b416781e50b121faa0f2c1e31abe0b3c2f0858903c90a5e14b832d075505063678a08801f312417585230282003c186875f08021e441dd84a10d850e061c087cc852f0a5c4ca44ab89560b2a2dbc337066a210a2cfc19d0ab116762fc865f10fd166e0918c6e8547149c04682a30eae093228fc78d0a3e225a2b8c01f1c5901b66af852b09c21624036426d84da080a036cc2d00d9139640884e48adb0cd454241d583be075203fc52703ae0a74129848910020d4c00e807f0c61156648e81a3127914fe19e83f0837f06fc3848559164112ae2c584aa8783115c40d4361878216720e0c5770381008e011836083ab14fc04981d482b312140ac44f980521cc204bc5c9012d0506269814085db0bb427c442988521d1a02dc04d00b50d8600a863885ef18dc39a424184821ef2179c7c7024906fe48b8837034624e2003c30f037e001a05dc20105ee3a4c05d86e305e50cfe18784d103be30bc1b0803d0d6507e612081f90245066e0cd833f0662242a0cdc98906662352063c0c7066e066a1f1c1f501f60f8c4f3453f8126))) (q (ReplayFast.packedGroup 6 0x9165a0833514bd08fe12282128433120c10c421f88b2138a10cc42704c5083e0c986de840b027404f854c81d701d4249881901d605ca0faceed06b507c675d836a81d702f45a6407381d601ca074c0e912c1079623185f083c707ac27d41df8606043a0e6c1cd04ed038676180e083bb0c843ea41d98bca2f72066c4290199075e1248246836f00840db41a186ba06820eacc5b04e1073e0b1850e839705cc0bb80bd1d99071e1978acc838307c462f41af857e0de20cdc48d13ad02ee05d84c6830b041c09d4035891a00d20bfc02106010596182836e82af164410d410d832e036a079c021023503c614c814881d30cc44fa40e5865e2602070c45112c5031e029839d047102962478bcf0f8101fe07080f100c500de01b83c2805305dc0148170804301fc18b86fb004101fe00580070042176c05c4071875233a2033c2050ab900a601c80288043001c0108317001602e40388067043e06ba038c021062e001c079806700e2001c1a98595014a0a74293807f17be09a41c6802f1c6102960038021062e03ea038c06700420c5c003800b03e603a405c82ef04321934038832d14ee2bcc58385a50a3a14c427d80a480e3001c010831700160c540c281f315122d145628b2905661af458b406d82fe03940e5406780420c5c003800b018e001c03381df00420c5c038806d01f501c60038021062e055c038850b021901c6005807082af019c0108317074e0a3a086c00b0672252a07dc00b017101c60388ac481db213419b888481d32cf41968b0080e30ccc48f406780420c5c0b68021062e001c2ca810d01d203b40eb80fb059e0d4c2c585850afe162415b82b9001609ac0f9838d0382019c3f4805d177e100c6a0873d0535019e038806709f903b6076810d091a008418a8317000e165407d88a10336002c1a981f317be071c0e781dd040e0b1465a88a107da3a6c092815702ca308c27d41c797be165416784b31969066e076810d01d203ec0038021062e002c0f9835303360c542318e3681f704340108315062e001c07d846300160d4c0f98d3e833719dc4e240e9821a001c00584e500420c5418b835303e603a2086c00b00420c5c086417d83f608420b2c29b1a810466486832d123d04360f2851105e103b60108317062a11940038021062e0d4c076800b03e62f7c0f140ed80420c5c003831508ce0d4c1488d3e8173043417c4091902e056202ac70d07cd008602a802103be071c00383530172024474686690afe0b2c06782b51a5500a608c81768043001c1a9802100aa12342ca802900160d841648e010b0a15fc1348b111d1a07cc1c680e988c638c2014c02100aa123407680b900aa03a4014842d0b2a086c2e9802b000e0d4c0b281591d1a075c2bd852f02fa385a0b2c25f0a0e08e2014c0e90c6a015407485d3000e0d4c05c8021019e03ec0b2866f0592071c15a8bdf018214bc74682ed0afa15ec014817d87ae066a014c02906aa14bc6a383e118bd059660f80e98172007c003800b06a603a208cc07b01160d52086c331066e2b12076c23f050d02e6086800701210166050870480ab008402a8287047e002c249848703ea02e441287f30f9e108c3eb405580b2015433782ef038206ba02ac0070042016408c800100aa002c0f9835301da0ddc0b2817d0a0e083a0b2c05d09ee1a4c1878e1882333a3405c857f193503b6003800b06a6059405c81f308ba38c205cc5c31d1a02e422f40a59c822c1a02cc05500b2008401581d501da04640038353014a387208cc0070042016400581f30ba600ac0ea80ed023107560eb84ba8233097c11c85030be903b602a8021000e002c1a9810d03e613ec02e82c90d260b2c1028465019e03ec7088e3b0aa20c4205cc57f0d2502962fa850d0a660af202cc00706a6029400e80210016015402c80ed023207542e981d903e60f9405c41198042001c1a980a5003a01642ca811881db165402e8c0b0cde14bc1894059814a0084003816501da19bc16482cb038e077c067805882330b741c680fb1ab632d2076c58b023102e62338e3a814b01541bd80a50c1a174c010837302ca00ac00385950172075c0ac40b988260d4c2978e2f07421cac05c822706620cdc56382970aea2ae2052c373014a0082063cb41065a2c12052c1650826117471f4055800e0d4c01080c700aa007440580a5021a007a052c00706a6015400e8021018e124c73f800b014a07cc07683e10042031c02a8493047e0a1c0b9802906ea0ca41aa40ed80420cfc34980ed0b161624450837d050d0cfe010816508c2386202ac0c700420cfc02a8ca90af23a3202ac02100aa0a1c0158277018e0cfc177800700160dcc249835303e60d0c0768177073e38ba1a1c021000e031c02a828700160dcc0b281f3067e14941a9846718f639fa19fc02100aa0a1c1d8802908021524052827b067e1ce473f433f86aa0f4c62f40c7800e008406385d31d1a15fc33782c90596071c06780fb00b10ca62438db708fa100c22642b584be02e411c80530842132c26e843882ff2bac59583431539031e010817f018e1a4c2c4858b01da076415a837d00060a1a189c2dd0ba10ad63db838c82ff0084232817f07c60004140c38d1a9105fe2328280818f00840bf80c701da0e4a063c02102fe03b40a1802100aa0a1c1b9816508b901662c380c70876) (q (ReplayFast.packedGroup 6 0x21407780419c860102077c017004a148c01f80790022003c3488591017203f404280ef05da227c2788d0c81df005c0128523007e01e40188011001e1a447358591017203f407780cf0b92007475c8e5502e200840e7892e817339ac38780b9032a007207ec031041a003c0128691002e0044042839d01de22fc454888f093e0e8c2278cca81df005c0128523007e01e4067800f071e16443fb8c6f004216e47218640817339ac09186fb0b5e08aa05ac2e1024502560b3839d11210216291814e80fb0414260848d0912040a01fc00f004a005c0088e6f1cd600fc7218122807f00fc01280171cde003c26981fd09a21354018807d19723294227807f09e213b46558085197501fe5b98b6507462d1a03ec03f001e004400b84d509a201f403f84f109da02540958ce7010a33e204accd3197e021613d8e43040501fe00b857b00420094737800f0b2216042c486d10072134c0fe84d1002227140b3407d85da0e7445f88a90746223a01fc0170af63a3401080251cde003c2c885810b121b4401c8e6b09a607f42688691002200c4257803f0e1e030c09180cb05d208140b48167196500fe4df8cf11aa632cc64e8ccb030204ac22780b4804b005c291859108fe16042bd80250b75005e007800b006200fc6c08017001e0084291803f0ab6158c03e80110062360400584c309121dd40818db280fb148c2238691030500fe000800b007e003c00bc021002e01f429f83a3067a286a03ec33d147500fe291800f056a002c010801100fa1dd401f407d8a46003c15a8be70b2217f201fc10308c636d200bc94f126a0e8c4924011802e00442bc85230af601f400b8457001e148c00885790af6138423f8e6b007e002c22d81db017100fe2918591000e355c0f6807e8023003c291801708ae116c00884e108fe39ac01f8007000207b418d807f82720a9c1b3816505f900fe00b85230022138401f82070bc6003c22b8b3508b600c4000807f044a39545e8800b09e22e1203fc52300fb16443ee802e807f148c008800f002e115c59a84e108b6076c000807d007e00740ec8084807f164400b85230e8a34c2008c0170b02003c2c8858908ae004436880170a461644012c7451a8d004617185810a4616446ab803f0b2e005c22d800f001600e4269845703fa004409c863d05aa0462008c00f001600e4269801708ae07f400984c90a46116c012855b0a620044184809502be329a012c0170b02148c30840178a46009403c857b0b76148c01280790062005c26884c100260054244848d098a1024007807f001610d406f873703fa04ec0a1831b061218f409382fd013a153410181f30de60b64312407f83c2009203cced309c1004600b8011002a079c03f8c6d09c1009629180ef08fe003c01884c109120e3c01281a5091a01e426282b5004237d466281070276050c31e87dd06121574005827303e60b644a78935124a0e8c71a40ef8062130400784890a46137c0774095929e24cc4768935124a146c47f40318592148c04a80310002170c56e832504160c4a018c00f18ae148c04a82c9030a00c204ac13f012a12b2018c523001e16440cc8205003a157407e8030830b003c2918817062a0b245f58319064a1ed4001813f032e34cc0f0802106460a440c243158592008435785970002076c18042c9897a12e400785230ab6100c2c88c2303320b22189c2050ab904fe2068c410f85003e361840b0a46003c3c1813f0d1e100c393854c801f0004007431180422792182c4d104ce215c4c885b6838f00ac00b81e880cf00840e38a208083010413d806685f30cac25142f188d20eea177c469094d04fe291878308061fd409f42ed911a226a0b5c00b01bd02d60b586c7016903c613382b9134a007c07842d18b5a118a14dc5910a560b740ed891503a617441ef825084cb0a6c13241a183420b4201dc03b17910b762c08990859f192474e42c99852174206fcafb065e0b2200cc01901bd0b2e18186b48593008452b42c58792129c05484130d460e343308da1083d060e2008d890766386c015801703050afe24d86710e990a962218b4c8527283c43181a31481014618d82a705260a94698836b03321adc62d8050809f1ab40278356857b11a4251405180a202543e484188393072441742b9863a043a10fc321043d0ade3318978856b1d0c3a589d0834304a431781a1033e2c8a14dc559033e167c5934261865a262a014c4910ad2279c130842b00510a5e6978d3508d63372147c6190a0e0fd213ec49b084211d2123c353003908365f9844f178504861e5864e818f0d4c0638bde8213023436040a7932e212c4de409b8016091a00dc01b01360c0c106828e8137360c18182970b620a6c35a809b04020d3c1a68e951d6e02b405387b907d215dc090827d0212140213ec46304fa1bd2090c4030a01029e6c1834f02420a5c10083030d6a029c10942979d2a0c0c14b42b3804e004c0f4429b9d2a11941818d32852f15940b6426384c617cc500420d83b61ae4326820c8523122422b80e30f820e0c1af407d80fa1dc410b428f9c86091a143c49b09621c942d04271892a0aec34c426b83d217ec40241c983921daa02ac0550825098e196832f1429086646b80d1109d03fe07f8428821b030c086821884931e84500833d1219091e123896b06622802123c33b0ccd) (ReplayFast.packedGroup 6 0x104c71440e181d20384133850b03b10586074816104ce309c0ec850316cd0586074813501e2128c0b6849b0a0e05841338a9882c3037c0b68067025203a435780f108be124412089b880cf03c4074816102ca1f8c305806716960d04449813482cb03c407482671152141c45381770269058607880e90d5e10cc22f800702c228a41d7897682c303a4305831f01ca10cc07883bd02da39b40b0869d02ca153c285841302f239ac3fa82fd16fa371c22784b082cb03a4613816482f303c407283bd0826387a078c0e9184e03a406f816d091a0c741b581f101ee02ae05585bc81cb05e406f80e90926039407887ac81cb001c072417b8df215e42de4179800e06520bbc0e90082229444d88ad00fa22aa0b6ce4301d104de19a8176823314d41f840e9801603a2070cb6300822d9a06fc02101be0cbc34540df920a0cf44fa401f80422942006cbed17d2163c2c9845d001a16442c9840b071a2f82006cbe9003e066c108800d17c20f6406f400d8b2200342c9828081bf172c0cd82530b22163c005808901bd00360068be081bf037c0bd400d8b22164c1c683d9077a007c0cd858f042e08440b681ff00060384094813717721174257840502f22ef40068bc681bf066c08c8c0317fa08cc600401f97b6081c2b7857309fa163c00580df003e061a0cdc1e10ae615bc27e819b0b22163c0b6855717d1066e0cd81e184122f6a0cdc7d3033616442c7816d030e0a7406f85131385066e2c885930b2a08c40cd81c70bee2f820cdc23103362fa45dc867717c1066e0cd823117c2164c0118b6a83372f4c11d8bca829f2c1c58285351601006e010801a81e70b740cd405180a22e22020c041054e03ca09dc129054a166a020c523029e010418e80f280830854020821681e704ec07941cd80020baa08ec1cd023907660108a2f065e2b52023c0470511074e0238ea8827331bc09c802483631b0c35681b082ef00843724165804213ba074cae100421a1a072c0e501d10506010814081cb0cec0724135804212fa08fc4131b8d046608c823b047a315208ccc3d046e30fa070c5930b1e118a062c3c903f902d609a86890169030609a811e80f315ac111404d80ea2712012c02502c90046010801080970f8462f8177017a0a92023c00b008d01260078118808f011c01083db0eb20cb43aa404780f207640038047009a012c06085c500922f545f386fd0189011e03c81d90d5e001c22d80e103a6011c16380170e221a84069848118421d9a023c6af000e116c02341d3844a0122023c58f008e086c0e986ef0e3a1bfa0e9c0d718420cf438f40e180f207643578455000e1c6c3b040c1808e030203cc0e103a6076401081e703da01e4197826704ea0e743cc4079809a005c3b280790ea60c1c0f041ed8ece0cbc3cd41e7863e07b419781e683db07843b241e78f3207861ce87f504e903863fd8021021a03820ecc02103b1074e01081d303b31dec19787ae83a700842c781d3058e1cac39141d38042011c2c7872b0e29073e55b832f0042281a0e2c0210a8507064af833113e506c62928ef6834b1e14679419594320cbc564418f843225aa0c6c4271881062636e84c0816b31ac05a858c811b02343df4011802e0cbc008418584a60704125418387ae104a06cc94d01b22d6a0c0c10d020d05a6010810681fb149c39d4031866a041a008c021002221d40b2803101fa0622008c0110a0e21da008c02100220596005887a82bf0cbc43a415784ce390c1a94155853a1d7a062c5c5059d02d606280b48287002c52f40a5814a1a92043c087038903d618f845b01e904fe35e856b0e0504ee0e986a704ee0e5208cc1d30a560a6c08284e90469043619780b8820f03840058a4481c317b40838a4305720382083c0e10a2228fc0838a45074e1424520410781c2144451f85ed01fb0a6435c81db0a7503be2d685e2817303bc72180ef004227dc083831d0d5e03f405c845e820f2aec010833513ed03be0058ae8817321cc05c80ee820b0a840d885ea81fb2b4c22c8067000e27dc18f8e950fea29b457280fd0cf239b207ecad300ce10842d484cf15cd03be07e8a6d15a6044409486dd01dd03f65698a6d022204a42df8aeb15a6124407e8adb093a09046e540fd821a03be6e1836b00d902e6158887314da2b4c08883410d2e319c323853d067a019c483818d1b962bac1a9849d15b6109c0aa81f0810b02140c78942810b141c285894480af263402b8ad710f6044453b407f863a118a03ec535057d01e662e8c24804b0cbc012403f865e21da018c01706762112012c021002f005c43280250a2a219a012c01710ca00942888860804b0c1443180170a16219200bc03110d2009400b8860804b003c01240318062217c005886708aa1abc0c4403190d2005c43080310002216c42a8893068a0d2401f88568063005c430803110ce216c18282bf10c614e41f840318b32107441683d509621264018403f9d2a214a018c5d910b9009642c885b08be186c36980251d16219a012c325073a218a00bc0170a0e218a00bc00b10ce00461338188801f148c0ab8031002e0214007848908aa1302007c523002e00fc0f78025001e0104077859100221a4403c80b90b6a00c426d854f004201f403f839d0a2e1aac32b8cb319721954652407f996632ac278807e81df005c291803f03de)))) (q (q (ReplayFast.packedGroup 6 0xb4209804f030a079c01081fb019a16ac24b8425028603cc0a2846f055e133473d40018002008403581c88067072c027402989f6155c0194001800200a416180fa80530b0c01c80f9070e33144e2846500510006001800109220084007805903fe08040fd87c1018e13d4055837306fe03cc0cd867704d608a40f782a7198a021c01a8c77061e0d6c022822d041a06da01ac0351de20db2063c00f00b207ec10081ff0042000c05580978e9605dc123803b0cee025a055c0010722018c3ed840b07b2103c2ea846480b3124400784fb07fa15042aa8ee9026d003e02c800f046207e40e680e5046101ae03581ec80bf126c1a3813e80b30164020823b05a6003c01081dd0482017c05580c70f2e005a063c0c7073a28b2063c2f50ace1f8408882af05a6097c21840ab83b22e6c5c78a49116e2cb424d82af022226aa02fc50703b20b4c063805f04662ce202fc8f90936017c0d084b50d36392c1fb81d7067a246202fc49b05a61ca411c8ef50dce18b425a8293055e1af40764059801e104c24781830156003c209848f0eee07e411d82d3046a08f41218059048a1b7c313805f0299091611d8235001e07e438085a50826123c1628777087a116436f814d009e109424e86f70e0622ca121c235001e07e411e823b068e1c0211ecb370a0e2cc202cc35900b2106a11dc235001e08f472181f904762a8211ece43047a090618e82aa847b0104186823b8a0e08d47218aa9004227a4613856c846b08d42a7800f0a16144420983851c862a7a11ac54f001e142c288877708260e1411a8459116e2e6c0108a4903b20abc5c7849b0d7a1b7c69a8347063a2cb211ac5110a16008452486af11d108ce01087fc83af008450741a7809a04c619e81d6801f08cc3858233115e15e43748021091204c40078651051d04c611986e90cd200840d388af0b5e04c422a8e6f046a076411d823d066a005a11ec1d9199e04445548511153e264419b89748477221454282378222333a11ac2330dd200842858870846705ac2858105804204120dec33b037908c60b585070015039e007838501ce0bca115c46305a23a32111c335039d086e03e81c8843311a475e421188d20d52033c47900cd082e23d806683c311f403341df890e019a0e5c48300cd061e24080668303171403340c586e6031201ac04d0069041608282188003010400040578496015a0a8c04d030105261bd818680fb01f4082814280fb06640fe820b009a041c03e80f2823b0cc40e5407d80fa0782087ce0f1bc611ac70941058416012404d40ff8042082a024c5270092013415085eb07721d7c208811c809301ac024810f08ce03fc01d8115050103fe003810f00d6119c0f98103196d01ae0ef806b0bb2001c36a82a10a4e041414683af01fe3a8c0a486ad0d86047207fc01d1d0e157c07f8eb0821f0c6c0874105846a04140a882a1042206ec2744151846a3b2c082c2350bb2019c03582a10a4e093c2f583b9020a0f3c12a8151044a39520cdc06b0415002e005819a81d3002c074418f8016063a10cc00b0cc9015e0058056841b002c15b420b8016098a102c00b0489072600581c883fb002c124402d801600b20f9c00b0ee907be00587e683db002c31441e780162de20f2c00b15ad07860058a3283af002c4a841d38016235a0e5c00b140106f600589d8836f002c4ee41b580162c1a0d6c00b131906660058a62830b002c557414f801625520a0c00b12d5046600588ec81e7002c07940f586063a8a079cb0100420a8a06dc021054e036c14c833b001627644ea853513b9036e0058a630232050a037c2bb00cd0156296807508821114037829d00a9024e213806680d700ec394404f88ee019a025c0db00cd011e35785250b9e171c62d80f500960dac1b780f71a8e09bc202403b808e171c14c824d0c9a08c41ae8bd9179a2f4412c81ad00760db45fd825d03a62bfc0da404797ba0e642e485c50b8e08c41ae81cb06ca081c01d806b00ea090c5ec8ee504ba2fec0278bf30126153c743804707de2f9a049c35d10820fac0e9404d81e60b2c14c836d07020b2c14c836d1d46050414c836d05961ad40268093010617642938e871de6139c03381991ca9024e165848d009a0a641b68c5b0126210420b81371b0203dc05184ad04f2053c0eb89c4829f013427c8021075e17c415286b5063a002c0cd8d4d029e0cbc3b441418d6a0ebc246829906da0c741658021009a0e345f181950282061403581b7082e07920dbc48d063a118c05d412d81a604b43f64005804e00120cdc19b15e506be2c2879d18b1066e1978021149d05060a08ad0801b00340d74197801a201a090c00d024106560068e58830f0034136402f801a00ba0c0c00d0fb1020e006808282ff00341344179801a0dc20bbc00d0c8104560068114817f003405f416d801a355a0b2c00d0379058600686c48283003434a413d801a19d209bc00d0ba104d6006858c823f16ac16d40b785be02da078c021030103a651980d112650396000817e81c3003440481b6809700340258d5681bf05d40cb813c809b0034296804d022a01d44068ebf18122e84128406780ce04dc0a0406781be05b4033812901d21abc078845f092209040708a9716c2044407880e5077a03a418e8c27023d038609a80f1094603941de80e902c2038424d831d184e) (q (ReplayFast.packedGroup 6 0x26c01682c103fa041407f801b009a0cbc05c81b500160e9c0b58537057e0792005c00b0a22041201cce811cd900d60ec849d119500b6010807c8053077c09b4005800a388a012cc6b00cd007601080010052000401081fc80370cec19781ac8003309c18e8001091a316c1b7836b17ba04dc00d80f710250006374831d00420004007c103195d00060078001003a0c7413387a30042059c2b2850b0a3d0076000800f004207cc1d781c8802701e40a3400f819e2714026848d0026130c0078171004a05142bc815d1d6a00740c88ef3069a139c0d782e5035500960098c5b004a0c0c32e801b06de075413f80db1a6d0096067848d002605c400083c5004a064475d807f0dd5009624680cf078a004c375800100fe0daa009c00f019e12340b881450002064c028802d004a0dac1b6831d08c6004a016c051009a316c181836f015a0ffc00d857902ba129462281ae804b033c24681711de6033c0b68025004200a6026809a804b008402689c5063a1abc4d18047097a070c6a34013938a17c42468171032602ec0578c5b0fdd003e067848d02e2013462d89c5001e064c153836f06da004c0bf802512461f943e24025819e271400782a706de0db462d802500d21ab43464025819e2714026848d02e2003c153836f06da004c0bf80f500f5004e0c984e6801f12340678171009a27142618ea5073e004c00781611d720072007c48d0986033c4e2804d0d86248c204841102e2316c1b681910fca028a000c0cf09121ba400080490052003c4e28171004a130c33b83270b062e740b0819106d9009600080cf0052003c3748025091205c462d89c5009203741a582a706060db404381b1038500a60148174801f0004374800e8003033c00080250dd2008401a8175005900d606786e9000200940148021005b086c19d86b5031d00a637681b901be0632012c6e909120f040b880c30271000601086e9019e122418d802d09860c0c00080c318d60494025834b0116027c01c81790135000601686e9019e0c6c012802100020c9c049803d005200d201ec3270912130c2c189c50dae05c41ee87c717390006244802d09861ba4000402981d21274014403599a204ac67b402d863600b418186dc805b033c18d86e9004a00b425e81a4805b122426384c10fa21fda007c025000e00b4068800e805b1ba4024811d0281003e00386e902321ba4024800e80530664068814e801f0cec0e940059c5211ac6f24003801e00042d688af000601040fc40038002390c0008035005200f4248800f0b5a000c01680a1011e027c1fe860d0b020264396800504ce0f6420384d910320ab4022402d806a00a4248800f000600b404c872d000a0f64021404585ce124445783510166038402282271a4a013c130899c809f14442a880a71be100b60008035005200f41738491001e16b445784eb000613dc27e853104f6015c0108267009e3a3404b854f0b76155c10380630e9608bc17c8391088620641238033077a0f6401680b502a60164022884910a20afc423405986a60114113810f00b2016c6a0816304e203542358e071b1a095c030405b9bbe37846b7825700c901666448d911b5e36b46cc805b1b51013e02e8777009e016409a405d86fe104a02cc49100c6032405f800507b205ba02bc02b02ca06ec0d9863718ca1de201ec00f000216b40018368806b000400785ad115e00d41fd803d087a10fc3a582f8807b0004192800e80731d2c72a4035807a000400785ad006a000410f800e806b16f4000800f0b5a22bc01a8038807b00f402582ef19ee33542358cf0807b0894000800f0b5a22bc01a8100807306fc2888264806b000400785ad115e16ec515843f0e9600d40f0820f006500d60078003006a00e40ad802d0cc100e600780010b5a08944578038806b000400785ad115e0af43a58e55006a00e63078c76806b000400785ad115e0af43a58e550fea00840148003005a0e440cb80b7027900b61eb88dd081d00a60008e430002003c2d688af070e104c5158c77007a1b7c3a580330b76116401080390026099c01481eb005a0844065402d82b6329c016883b106620d45718830805b00b446f88e111de236423683f0805b088c01688f711ea2b8c47d402d855e047c325861d067a30943978940800300040168035071600f401c800b004214440a189c5026100d60108035001e1ed401a800f074e19dc1c1802d0006015c058805900c610540e4405983a205f202bc001006a0e143e3804f001e0e9c33b8383005a000c054841707f60ff41c484fb022600cc0fd808900c6038c073841504320ed42218d330412081c02b8045065e0502027c74b03ea007201ac00b0a2200040108143037a000401680210286069c102402d806a000420983d9070e0f240fc800b005a14440078389009e079c24780590d7e0a1202cc0210262050a027c1cb05f200ca01ac00f07fa13ec100809f000207e40058035004a013c22186810a22061411b81e6809f003c1fe84fb009e00040078183082607ec1c380a4809f119401ac035001e0ff427d80010886013a01ac3fb000207e4005803502162ab402580210a2200b40c281e702860abc2d58497084a03cc2f48452806b003c1fe84fb000200d4027c003082607ec1d24035801e0ff402e84fb07f60fe400081f90016000c21e843f0a22) (ReplayFast.packedGroup 6 0x14c00e84af005a009c014800d092e352a006c0210302008c00d800d0146010a01bc01d095e00a415e81810c66396c3a88e66805300840148491017500a60168051003a00dc0568cf31a8e067c22180b5034a00a40b84037805634f200ec03700da007402780990afa000c2904037806e03c4001804f005638c201bc01d02d20074086403183460d8c60d4007808a001a012c025000d00a60608006804f025c00340158b0a03240a48eb0801f00ec0034009865e021a003c029002a141c003800f1a6600fc099803d195e01440108a5901b200246964015800e009c01e800b16e20e745cd4007804e00f40058015000e00dc0188a93073a2a7a01bc015000e009c699803f0136002c03e8c2b00f100c6699803f013600840188347002a001c00780270016042c010893f107d0056699803f00a20012004c00f1a6600fc0998aad02de009c028803d00160084004838d02b220641cd4007801e34cc01f8aad0266026c0108057020e001c00a82150426179c6538544802b001c0138d33001e00fc099809b007a002c010805b155a0a7415482950406141c00a893b00ee329a003c027001e34cc01f8aad0266026c028803d001605bc003806b052a080c040800900da34e2003c00f1a6600fc0998aad02de009c02e857d0136014401e800b004208541098069052a00dc02581c70102124c27f85f700da019c71980071bf9015e007803d0216015c28381d880d7009c01e800b0042087410b81f704f61a9c1cd405b843a085c04e827b024e1a9c159403f804e00f4005800f00420494091804b013a0a7410e4027804e34cc02d809b1a620234209806b0a52085401f807280d7003c699805b013634c43bb81270826023401e802702662ab401082150426012c0508819194e0212013c03d1a66003c02d809b00d6049c0138203011a34c2035cd3301361ddc6984069847e085202dc00f0246009c092809f013a1a5c02e80930406152c14f80af1a55015e2d1842109361a1201fc1db007d010e0908412807f00f4048400f801e00fc0ed8042807f003c01f84e10af6017201fc00f004214ac05c4019874e0a2a007c021007a006400781d90a1602da007c00f00ae006401f803d0042016c615803080b730ac044807900d2016a00cc03f007a015c007801900fa01ac615808900f2016c26585a680d700841ce806a803301742bc803f00ae003c0108335020e30ac1888347003202560e08339032a077c470407583be065201fc005004234cc0288075002e057c0108d3300a201d400b803d0a0e00fa03ac0211a66014463781a91a59015e02b833500ea00842838a5080eb015c01e823280af015c03e40698842008426585031cda01a42d4867880af00f41ce805680e702c4039406f814e029202ac07501d62b4402a400f8196003c0378d33009e026c01082210129003e0108d33009e026c007806f805634cc04d806f015a34aa037cd331a5a34c425e804f004231bc09d80c5017a0a5c03740cb9a66013c04d822a806b00d43b680648087008405c40018002010a020c00103ad002e020800a8193000412340c782ae002a036c00100d9014e0008052817f00042ce40bb8002096a05cc001023502de00082fe816b00043b140b39c86002a057c001047102b60008116815700040c540a980020bea053c0010c3d0296000860481470bdc005408180020202050c0010295026e22d800a813316ec00540978b72002a049c5ad0015023e0008b0a81170004479408980022c8a043c001156501fe000892080fb00040e7407b80022c2203cc001164101ce00082ac80d7000450740698002284a032c001142d018e0008b2480c300044f0405d9d1a002a02dc001150101660008b3e80af000459c405188b2002a027c455001501360008902809300045324047800227ba022c00b041203ba01dc321001500e600082cc806b00043b98d74804b002c185832101821b74012402b80020d4a014c6fb0015008e04f808f01420fec024401d801611542a34005838a0006005831d0d6a159402b8001000a00744a4839d1261007602b80010072142c4114005867a00e2000c045000a00042098d30800f13c401a400580160074005803b09260dac0228021000e1e8c039805102f6013c04f8777032205cc014800503d2071c0048046800b002c028836b009e0644249817300521e8c0228777013e01341338007000a19ac0158023008f0bc402340298926060401483d304150016005849306d6013c0c8817304ce1e8c0228051000a0f441e98d4b026e00d46bd84f317a10016005836b009e064402287a30eee0144002404f83e2013674a800a8073002c0108267008a00e40ec850b146100e601c8045984e002a01cc00b0042099c02780390016099c02640398016008402287a3020e099c003849b050e12c401c8a22807700ec08a405784ce002a027c39d14a90006000800a809b0084530850b14b10116005801d800e007435740018f46000200ec01d08bd001e005831d0d6a011400383008097009c159815880931ffc00d404580160c7402240479a9638f42358dea808b34c4005849117ba3a543748045135e05840848c770fbd01160058e950dd21ddc0f840439462284c530805f13d500f63fa800a806700cc45188b48067127424c889c805b35240018d548037024c019400b8042))) (q (ReplayFast.packedGroup 4 0x340078017020e02cc02f89e304fa0cdc29886a712ad003600180b300c2003c00b800500ca01f473686790c8a11c4023400b80160002003c18100e9000600780110042000c000800d0035000601280a9004e001c088800102520b4c009849d030e00740158cc6800f000c00081290036033c5188a1d01a62384285800701861ea2003c1d900fa144451683a7000e01c4141895e8003000c083801b0002068c0028065005201f2000c107004e000428884b70d36392c00c850b00822964011869e8033041c25b869b1c9600b400c801e805b16941cb83f080030b4c0004029927e04ac3b740278052009c05989e4805302cc4f640278006009c05989e2804f0fc42d18027072e02cc4f540278bbe1b8200dc003003602cc01083f1006a02a4649802713d6278c4f28cb1072d009e0018005004202cc00d83f1006a02a4649802702221eec33c8e4b0c8a175c16b853103c6180a013c021003600e2012c0b30069008e2a8803080370cd400d80b3065e012200ec0250311006e0018335000a01f4088853d0c2e04ba006c0d70009000e0598029000600dc014802d00a2009c0158cef003602b46a0801d095e00cc006806e803700b40148cef006e009c00e84af0056068c0cf807d0036008c00684971a81008e026807f0e42022a00dc0b5006e) (q (ReplayFast.packedGroup 3 0xc293800d001e0a7405f81031b62301c01740058006001400680b300fa39b433f860100120efc1d080c9010602aa003c00100060014006801100f6018c05c833d0a0a108c00340118022000c0028013011d004605c800d067a000c0028011000e01fc009cc2b00f90046001800508e619fc30086831b460162006c0a9001a0044000400d817202cc00080fd02aa102400681510106024c0638014801b000c007801701660034002801313da28d4477819d0259004e00688e7000602cc6498001000a1a9c2988e6d0cf2392c01a85d6802300340078017020e068c0598c9300220c441a3873f0932060404a40118006) (ReplayFast.packedGroup 1 0x84005800d066a02ec00080050172000c007849302aa0152002c0070002000c1c680050602))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22342 : (runProg 6 (evenMask 217) (s22342,get4 s22342 0) p22342).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  intro h28 h30 h35 h36 h52 h64 h68 h80 h84 h93 h99 h100 h107 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u34 := (R u52 (R u36 (R u35 Z1821 35) 36) 52)
  have u40 := (R u52 (R u36 (R u35 Z1824 35) 36) 52)
  have u44 := (R u52 (R u36 (R u35 Z1826 35) 36) 52)
  have u4 := (R u52 (R u36 (R u35 Z1828 35) 36) 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have good : Claims4 f s22342 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4674,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z952 84),(R Z5338 u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u71 Z2019 71),Z6054,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3385,Z7631,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z305 7),(R Z4829 u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1182,Z5436,Z1182,Z1182⟩,⟨(R u126 Z2377 126),(R Z6656 u40 40),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3713⟩,⟨⟨Z488,(R Z4965 u127 127),Z488,Z488⟩,⟨Z1423,(R (R Z5582 u93 93) u117 117),Z1423,Z1423⟩,⟨(R Z2665 u99 99),(R (R (R Z6798 u4 4) u34 34) u68 68),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z4022⟩,⟨⟨(R u7 Z714 7),(R Z5227 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1744,Z5826,Z1744,Z1744⟩,⟨(R u121 Z2958 121),(R (R Z6942 u44 44) u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4320⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4708 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1044,Z5375,Z1044,Z1044⟩,⟨(R u57 Z2086 57),Z6252,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3446,(R (R Z7747 u28 28) u34 34),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4872 u107 107) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1223,Z5496,Z1223,Z1223⟩,⟨Z2431,(R (R (R Z6727 u4 4) u44 44) u68 68),Z2431,Z2431⟩,Z3762⟩,⟨⟨(R Z541 u107 107),(R Z4990 u127 127),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u84 Z1440 84),Z5632,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6826 u4 4) u68 68),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4100⟩,⟨⟨Z774,(R Z5246 u127 127),Z774,Z774⟩,⟨Z1871,(R Z5861 u127 127),Z1871,Z1871⟩,⟨(R u57 Z3029 57),(R (R Z7072 u28 28) u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4400 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4750 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,Z5398,Z1105,Z1105⟩,⟨Z2175,Z6360,Z2175,Z2175⟩,Z3550⟩,⟨⟨(R u65 Z422 65),Z4895,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1288,(R (R Z5517 u93 93) u117 117),Z1288,Z1288⟩,⟨(R (R Z2503 u80 80) u128 128),(R (R Z6752 u4 4) u68 68),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3833⟩,⟨⟨(R (R Z597 u68 68) u80 80),(R Z5041 u127 127),(R (R Z597 u68 68) u80 80),(R (R Z597 u68 68) u80 80)⟩,⟨Z1553,Z5650,Z1553,Z1553⟩,⟨Z2858,(R (R Z6853 u4 4) u68 68),Z2858,Z2858⟩,Z4236⟩,⟨⟨(R u65 Z854 65),(R Z5297 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1946 u34 34) u40 40) u46 46),(R (R Z5962 u4 4) u68 68),(R (R (R Z1946 u34 34) u40 40) u46 46),(R (R (R Z1946 u34 34) u40 40) u46 46)⟩,⟨(R Z3121 u116 116),(R Z7228 u28 28),(R Z3121 u116 116),(R Z3121 u116 116)⟩,(R Z4456 u117 117)⟩⟩,⟨⟨⟨Z268,Z4793,Z268,Z268⟩,⟨(R u7 Z1143 7),(R Z5416 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2291 u107 107),Z6492,(R Z2291 u107 107),(R Z2291 u107 107)⟩,Z3651⟩,⟨⟨Z469,(R Z4943 u107 107),Z469,Z469⟩,⟨Z1370,(R Z5564 u93 93),Z1370,Z1370⟩,⟨(R Z2607 u116 116),(R (R (R Z6771 u4 4) u34 34) u68 68),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3882⟩,⟨⟨(R Z651 u93 93),Z5200,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1614,(R Z5789 u107 107),Z1614,Z1614⟩,⟨(R (R Z2929 u116 116) u128 128),Z6895,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩,Z4275⟩,⟨⟨(R u84 Z906 84),Z5314,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1969,(R (R (R Z5998 u4 4) u34 34) u68 68),Z1969,Z1969⟩,⟨Z3320,Z7334,Z3320,Z3320⟩,(R Z4602 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4686,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1001 84),Z5344,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2064,Z6172,Z2064,Z2064⟩,⟨Z3412,(R Z7656 u44 44),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z319 71),Z4836,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1206,Z5441,Z1206,Z1206⟩,⟨(R u126 Z2386 126),(R (R Z6713 u4 4) u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3719⟩,⟨⟨Z492,(R Z4973 u93 93),Z492,Z492⟩,⟨(R u84 Z1428 84),Z5601,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u52 Z2671 52),(R (R Z6809 u4 4) u68 68),(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z4042⟩,⟨⟨(R u7 Z722 7),(R (R Z5231 u93 93) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1757,(R Z5832 u117 117),Z1757,Z1757⟩,⟨(R u121 Z2962 121),Z6983,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4352⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4724,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1072 u117 117),(R Z5382 u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2117 121),(R Z6276 u40 40),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3471,(R (R Z7760 u28 28) u40 40),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z337 7),Z4878,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1227 84),Z5500,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2451 u127 127),(R (R (R Z6733 u4 4) u68 68) u80 80),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3782⟩,⟨⟨Z546,Z5016,Z546,Z546⟩,⟨(R u30 Z1455 30),Z5636,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u126 Z2815 126),(R (R (R Z6834 u4 4) u40 40) u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4112⟩,⟨⟨Z783,Z5265,Z783,Z783⟩,⟨Z1894,(R (R Z5865 u117 117) u127 127),Z1894,Z1894⟩,⟨(R u57 Z3033 57),Z7109,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4408 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4777,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1121,Z5403,Z1121,Z1121⟩,⟨Z2185,Z6408,Z2185,Z2185⟩,Z3575⟩,⟨⟨(R u65 Z430 65),(R Z4923 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1336 u94 94),(R Z5534 u93 93),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2507,(R (R (R Z6756 u4 4) u34 34) u68 68),Z2507,Z2507⟩,Z3854⟩,⟨⟨Z615,Z5048,Z615,Z615⟩,⟨Z1566,Z5744,Z1566,Z1566⟩,⟨(R (R Z2875 u117 117) u127 127),(R (R (R (R Z6859 u4 4) u34 34) u44 44) u68 68),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,Z4244⟩,⟨⟨Z882,Z5301,Z882,Z882⟩,⟨Z1951,(R (R (R Z5972 u4 4) u68 68) u80 80),Z1951,Z1951⟩,⟨(R u126 Z3198 126),(R (R Z7253 u28 28) u44 44),(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4535⟩⟩,⟨⟨⟨Z284,(R Z4798 u127 127),Z284,Z284⟩,⟨(R u7 Z1149 7),(R (R Z5422 u93 93) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2295,Z6532,Z2295,Z2295⟩,Z3666⟩,⟨⟨Z476,(R Z4948 u117 117),Z476,Z476⟩,⟨Z1375,(R Z5570 u93 93),Z1375,Z1375⟩,⟨(R Z2612 u116 116),(R (R (R Z6782 u4 4) u68 68) u80 80),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3923⟩,⟨⟨Z657,Z5205,Z657,Z657⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5794 u107 107),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u57 Z2945 57),Z6906,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4284⟩,⟨⟨Z915,Z5322,Z915,Z915⟩,⟨Z1976,(R (R (R Z6010 u4 4) u40 40) u68 68),Z1976,Z1976⟩,⟨Z3326,Z7367,Z3326,Z3326⟩,(R Z4616 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4696 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),(R Z5348 u117 117),(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,⟨Z2076,Z6192,Z2076,Z2076⟩,⟨Z3425,(R Z7701 u44 44),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z324 71),(R Z4859 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1212,(R Z5472 u127 127),Z1212,Z1212⟩,⟨(R u126 Z2393 126),(R (R Z6717 u4 4) u68 68),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3737⟩,⟨⟨Z503,Z4981,Z503,Z503⟩,⟨Z1432,(R Z5617 u107 107),Z1432,Z1432⟩,⟨(R u52 (R u36 Z2678 36) 52),(R (R (R Z6814 u4 4) u44 44) u68 68),(R u52 (R u36 Z2678 36) 52),(R u52 (R u36 Z2678 36) 52)⟩,Z4059⟩,⟨⟨(R u71 Z745 71),Z5236,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1761 u100 100),(R Z5846 u127 127),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7044,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4740,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1076,(R Z5387 u107 107),Z1076,Z1076⟩,⟨(R Z2131 u107 107),(R Z6304 u80 80),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3500,(R (R Z7772 u34 34) u44 44),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z370 71),Z4884,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1242 57),(R Z5508 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R Z6740 u4 4) u34 34) u68 68),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,Z3805⟩,⟨⟨Z575,(R Z5026 u107 107),Z575,Z575⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5640,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2825,(R (R (R (R Z6843 u4 4) u28 28) u40 40) u68 68),Z2825,Z2825⟩,Z4204⟩,⟨⟨(R u1 Z823 1),(R Z5282 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1902,(R Z5869 u117 117),Z1902,Z1902⟩,⟨(R u121 Z3059 121),(R (R Z7148 u34 34) u44 44),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4783 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1127 u94 94),(R Z5407 u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u35 Z2209 35),Z6446,(R u35 Z2209 35),(R u35 Z2209 35)⟩,Z3613⟩,⟨⟨Z452,Z4931,Z452,Z452⟩,⟨(R Z1340 u94 94),(R (R Z5551 u93 93) u107 107),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u121 Z2535 121),(R (R Z6761 u4 4) u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3861⟩,⟨⟨Z625,Z5054,Z625,Z625⟩,⟨(R Z1600 u93 93),Z5761,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u52 Z2885 52),(R (R (R Z6870 u4 4) u44 44) u68 68),(R u52 Z2885 52),(R u52 Z2885 52)⟩,(R Z4252 u127 127)⟩,⟨⟨(R u84 Z894 84),(R Z5306 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1957,(R (R Z5980 u4 4) u68 68),Z1957,Z1957⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7262,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,(R Z4554 u107 107)⟩⟩,⟨⟨⟨Z290,(R Z4813 u93 93),Z290,Z290⟩,⟨(R u71 Z1165 71),(R Z5426 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z6556 u28 28) u44 44),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3672⟩,⟨⟨Z480,(R Z4952 u93 93),Z480,Z480⟩,⟨Z1388,(R Z5574 u93 93),Z1388,Z1388⟩,⟨(R u52 (R u35 Z2623 35) 52),(R (R (R Z6787 u4 4) u68 68) u80 80),(R u52 (R u35 Z2623 35) 52),(R u52 (R u35 Z2623 35) 52)⟩,Z3976⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5209,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u35 (R u1 Z1672 1) 35),(R (R Z5806 u107 107) u127 127),(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,⟨(R u121 Z2950 121),(R Z6924 u34 34),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4299 u117 117)⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R Z5330 u93 93),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨(R u7 Z1993 7),(R (R Z6018 u4 4) u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3341,(R Z7460 u80 80),Z3341,Z3341⟩,Z4631⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4703,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1023,Z5365,Z1023,Z1023⟩,⟨Z2080,(R Z6236 u80 80),Z2080,Z2080⟩,⟨Z3439,(R (R Z7737 u28 28) u44 44),Z3439,Z3439⟩⟩,⟨⟨(R u71 Z328 71),Z4866,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1219 84),Z5483,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2404,(R (R Z6722 u4 4) u68 68),Z2404,Z2404⟩,Z3756⟩,⟨⟨Z520,Z4986,Z520,Z520⟩,⟨Z1436,(R (R Z5624 u107 107) u127 127),Z1436,Z1436⟩,⟨Z2735,(R (R (R Z6819 u4 4) u28 28) u68 68),Z2735,Z2735⟩,Z4072⟩,⟨⟨(R u71 Z751 71),Z5242,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 (R u35 Z1767 35) 36),Z5855,(R u36 (R u35 Z1767 35) 36),(R u36 (R u35 Z1767 35) 36)⟩,⟨(R u57 Z3019 57),Z7059,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4387 u93 93) u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4746,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u30 Z1081 30),Z5394,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R (R (R Z2160 u34 34) u44 44) u58 58),(R Z6348 u80 80),(R (R (R Z2160 u34 34) u44 44) u58 58),(R (R (R Z2160 u34 34) u44 44) u58 58)⟩,⟨Z3524,(R Z7791 u44 44),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z398 1),Z4891,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1271 121),(R Z5513 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2481,(R (R Z6745 u4 4) u68 68),Z2481,Z2481⟩,Z3823⟩,⟨⟨(R (R Z593 u68 68) u80 80),Z5036,(R (R Z593 u68 68) u80 80),(R (R Z593 u68 68) u80 80)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5646 u127 127),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2836,(R (R (R Z6848 u4 4) u34 34) u68 68),Z2836,Z2836⟩,Z4228⟩,⟨⟨(R u65 Z847 65),(R Z5288 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1922 u117 117),(R (R Z5954 u4 4) u68 68),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3107,Z7185,Z3107,Z3107⟩,Z4450⟩⟩,⟨⟨⟨Z261,Z4789,Z261,Z261⟩,⟨(R u7 Z1135 7),(R Z5411 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2284,(R Z6456 u28 28),Z2284,Z2284⟩,Z3644⟩,⟨⟨Z459,Z4937,Z459,Z459⟩,⟨(R Z1364 u28 28),(R (R (R Z5558 u93 93) u107 107) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2548 121),(R (R Z6767 u4 4) u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3868⟩,⟨⟨(R Z646 u93 93),(R Z5194 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1604 u127 127),Z5780,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2920,(R (R (R Z6878 u4 4) u44 44) u68 68),Z2920,Z2920⟩,Z4263⟩,⟨⟨(R u84 Z902 84),Z5310,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1963,(R (R Z5988 u4 4) u68 68),Z1963,Z1963⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7299 u34 34) u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R Z4590 u107 107)⟩⟩,⟨⟨⟨Z295,(R Z4823 u93 93),Z295,Z295⟩,⟨(R u71 Z1172 71),(R (R Z5430 u93 93) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2344,(R Z6584 u40 40),Z2344,Z2344⟩,Z3707⟩,⟨⟨Z484,Z4961,Z484,Z484⟩,⟨Z1392,(R Z5578 u93 93),Z1392,Z1392⟩,⟨(R Z2661 u116 116),(R (R (R Z6792 u4 4) u68 68) u80 80),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z3994 u93 93)⟩,⟨⟨Z705,Z5220,Z705,Z705⟩,⟨(R u65 Z1703 65),(R Z5814 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2954 121),(R (R Z6936 u28 28) u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4306⟩,⟨⟨(R u84 Z945 84),(R Z5334 u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u71 Z2007 71),Z6040,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3376,(R (R Z7593 u28 28) u44 44),Z3376,Z3376⟩,Z4655⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4675,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z969,(R (R Z5339 u93 93) u127 127),Z969,Z969⟩,⟨(R u71 Z2023 71),Z6058,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3386,(R Z7639 u44 44),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z316 7),Z4832,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1197,Z5437,Z1197,Z1197⟩,⟨(R u126 Z2380 126),Z6664,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3715⟩,⟨⟨Z489,(R Z4966 u93 93),Z489,Z489⟩,⟨(R u84 Z1425 84),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u52 Z2667 52),(R (R (R Z6801 u4 4) u40 40) u68 68),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z4026⟩,⟨⟨(R u7 Z716 7),(R Z5228 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1746,Z5829,Z1746,Z1746⟩,⟨(R u121 Z2959 121),Z6950,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4711 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1046,Z5377,Z1046,Z1046⟩,⟨(R u57 Z2089 57),(R Z6256 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3447,(R (R Z7754 u28 28) u40 40),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4875 u107 107) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1224,Z5497,Z1224,Z1224⟩,⟨(R (R Z2448 u107 107) u127 127),(R (R Z6728 u4 4) u68 68),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3763⟩,⟨⟨(R Z543 u107 107),Z5005,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1443,Z5633,Z1443,Z1443⟩,⟨(R u126 Z2809 126),(R (R Z6828 u4 4) u68 68),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4102⟩,⟨⟨Z777,(R Z5259 u107 107),Z777,Z777⟩,⟨Z1879,(R Z5862 u127 127),Z1879,Z1879⟩,⟨(R u57 Z3030 57),(R Z7073 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4403 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4768,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1108,Z5400,Z1108,Z1108⟩,⟨Z2177,Z6380,Z2177,Z2177⟩,Z3570⟩,⟨⟨(R u65 Z424 65),(R Z4897 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5518 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2504 u80 80) u128 128),(R (R Z6753 u4 4) u68 68),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3835⟩,⟨⟨(R (R Z598 u68 68) u80 80),Z5042,(R (R Z598 u68 68) u80 80),(R (R Z598 u68 68) u80 80)⟩,⟨Z1554,(R Z5651 u127 127),Z1554,Z1554⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R Z6855 u4 4) u68 68),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R Z4239 u117 117)⟩,⟨⟨(R u65 Z856 65),Z5298,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R Z5964 u4 4) u68 68),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7248 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,Z4464⟩⟩,⟨⟨⟨Z269,Z4794,Z269,Z269⟩,⟨(R u7 Z1145 7),(R Z5417 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2292 u100 100) u107 107),(R Z6496 u28 28),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,Z3661⟩,⟨⟨Z470,Z4944,Z470,Z470⟩,⟨Z1372,(R (R Z5565 u93 93) u127 127),Z1372,Z1372⟩,⟨(R Z2608 u116 116),(R (R (R Z6774 u4 4) u40 40) u68 68),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3883⟩,⟨⟨Z652,Z5201,Z652,Z652⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5790 u107 107),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2930 u116 116) u128 128),(R Z6897 u44 44),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩,Z4276⟩,⟨⟨Z908,Z5317,Z908,Z908⟩,⟨Z1971,(R (R (R Z6000 u4 4) u34 34) u68 68),Z1971,Z1971⟩,⟨Z3321,Z7344,Z3321,Z3321⟩,(R Z4603 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4688,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1007 84),Z5345,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z2070,(R Z6176 u80 80),Z2070,Z2070⟩,⟨Z3415,(R Z7661 u34 34),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z320 71),(R Z4837 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1207 u20 20),(R Z5463 u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u126 Z2388 126),(R (R Z6714 u4 4) u68 68),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3722⟩,⟨⟨Z493,(R (R Z4975 u93 93) u117 117),Z493,Z493⟩,⟨(R u84 Z1429 84),(R Z5607 u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u52 (R u36 Z2672 36) 52),(R (R (R Z6810 u4 4) u34 34) u68 68),(R u52 (R u36 Z2672 36) 52),(R u52 (R u36 Z2672 36) 52)⟩,Z4044⟩,⟨⟨(R u7 Z723 7),(R Z5232 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1758,Z5835,Z1758,Z1758⟩,⟨(R u121 Z2963 121),(R Z6988 u44 44),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4356 u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4732 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5383 u107 107),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u121 Z2119 121),Z6284,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3472,(R (R Z7763 u28 28) u44 44),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z342 7),(R Z4879 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1228,(R Z5502 u127 127),Z1228,Z1228⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z6735 u4 4) u68 68),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3793⟩,⟨⟨Z547,Z5018,Z547,Z547⟩,⟨Z1461,(R Z5637 u127 127),Z1461,Z1461⟩,⟨(R u126 Z2816 126),(R (R (R Z6839 u4 4) u28 28) u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4191⟩,⟨⟨Z811,Z5266,Z811,Z811⟩,⟨Z1897,Z5866,Z1897,Z1897⟩,⟨(R u57 Z3034 57),(R (R Z7133 u28 28) u44 44),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4412 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4778,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1123 u94 94),(R Z5404 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2187,Z6416,Z2187,Z2187⟩,Z3578⟩,⟨⟨(R u65 Z431 65),Z4924,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1337 u94 94),(R Z5540 u93 93),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u57 Z2509 57),(R (R Z6758 u4 4) u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3858⟩,⟨⟨Z620,Z5049,Z620,Z620⟩,⟨Z1574,(R Z5753 u107 107),Z1574,Z1574⟩,⟨(R Z2876 u127 127),(R (R (R Z6860 u4 4) u34 34) u68 68),(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4246⟩,⟨⟨(R Z885 u20 20),(R Z5303 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1952,(R (R Z5974 u4 4) u68 68),Z1952,Z1952⟩,⟨(R u126 Z3204 126),(R Z7254 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4542⟩⟩,⟨⟨⟨Z287,(R Z4799 u93 93),Z287,Z287⟩,⟨(R u71 Z1158 71),(R Z5423 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2310,(R Z6536 u28 28),Z2310,Z2310⟩,Z3668⟩,⟨⟨Z477,Z4949,Z477,Z477⟩,⟨Z1377,(R (R Z5571 u93 93) u127 127),Z1377,Z1377⟩,⟨Z2613,(R (R (R (R Z6783 u4 4) u28 28) u68 68) u80 80),Z2613,Z2613⟩,Z3955⟩,⟨⟨Z663,Z5206,Z663,Z663⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5800 u107 107),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u57 Z2947 57),Z6920,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4291⟩,⟨⟨Z917,Z5324,Z917,Z917⟩,⟨Z1977,(R (R (R Z6012 u4 4) u40 40) u68 68),Z1977,Z1977⟩,⟨Z3333,(R (R Z7372 u34 34) u40 40),Z3333,Z3333⟩,(R (R Z4618 u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4699,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),Z5349,(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨(R Z2077 u100 100),Z6200,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3427,Z7702,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z325 71),Z4860,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1213 84),(R Z5475 u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u126 Z2394 126),(R (R Z6718 u4 4) u68 68),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3738⟩,⟨⟨(R Z514 u3 3),(R Z4982 u107 107),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨Z1433,(R Z5619 u107 107),Z1433,Z1433⟩,⟨(R u52 (R u36 Z2680 36) 52),(R (R Z6815 u4 4) u68 68),(R u52 (R u36 Z2680 36) 52),(R u52 (R u36 Z2680 36) 52)⟩,Z4060⟩,⟨⟨(R u71 Z746 71),Z5237,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1762 u100 100),Z5850,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7053 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4372 u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4742 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1077,(R Z5388 u107 107),Z1077,Z1077⟩,⟨Z2136,(R Z6316 u80 80),Z2136,Z2136⟩,⟨Z3501,(R Z7773 u34 34),Z3501,Z3501⟩⟩,⟨⟨Z387,Z4886,Z387,Z387⟩,⟨(R u57 Z1248 57),(R Z5510 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z6742 u4 4) u68 68),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3806⟩,⟨⟨Z576,(R Z5027 u107 107),Z576,Z576⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5642 u127 127),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2826,(R (R (R (R Z6844 u4 4) u28 28) u44 44) u68 68),Z2826,Z2826⟩,Z4211⟩,⟨⟨(R u65 Z840 65),(R (R Z5284 u107 107) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1919,(R (R Z5870 u117 117) u127 127),Z1919,Z1919⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7158 u40 40),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,(R (R Z4420 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4784,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1128 u94 94),(R Z5408 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2212 u44 44),Z6448,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3618⟩,⟨⟨Z453,Z4932,Z453,Z453⟩,⟨Z1341,(R (R Z5552 u93 93) u107 107),Z1341,Z1341⟩,⟨(R u121 Z2541 121),(R (R Z6763 u4 4) u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3863⟩,⟨⟨Z626,(R Z5055 u127 127),Z626,Z626⟩,⟨(R (R Z1601 u93 93) u127 127),Z5776,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R Z6871 u4 4) u68 68),(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩,Z4255⟩,⟨⟨Z897,(R Z5307 u117 117),Z897,Z897⟩,⟨Z1960,(R (R Z5982 u4 4) u68 68),Z1960,Z1960⟩,⟨Z3231,(R Z7295 u80 80),Z3231,Z3231⟩,Z4570⟩⟩,⟨⟨⟨Z291,(R Z4819 u93 93),Z291,Z291⟩,⟨(R u71 Z1167 71),(R (R Z5427 u93 93) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6560 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3674⟩,⟨⟨Z481,Z4953,Z481,Z481⟩,⟨Z1389,(R Z5575 u93 93),Z1389,Z1389⟩,⟨(R u35 Z2632 35),(R (R (R (R Z6788 u4 4) u40 40) u68 68) u80 80),(R u35 Z2632 35),(R u35 Z2632 35)⟩,Z3986⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5216,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u65 Z1692 65),(R (R Z5807 u107 107) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2951 121),Z6926,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4300 u117 117)⟩,⟨⟨(R (R Z942 u3 3) u20 20),(R (R Z5331 u93 93) u107 107),(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨(R u35 (R u7 Z1995 7) 35),(R (R Z6020 u4 4) u68 68),(R u35 (R u7 Z1995 7) 35),(R u35 (R u7 Z1995 7) 35)⟩,⟨Z3372,(R Z7508 u44 44),Z3372,Z3372⟩,Z4644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4704,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1032,Z5371,Z1032,Z1032⟩,⟨(R Z2081 u100 100),Z6240,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3441,(R Z7738 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z329 71),(R Z4868 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1220 84),(R Z5487 u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2407,(R (R (R Z6723 u4 4) u34 34) u68 68),Z2407,Z2407⟩,Z3758⟩,⟨⟨Z522,(R Z4987 u117 117),Z522,Z522⟩,⟨(R u84 Z1437 84),Z5626,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z6820 u4 4) u68 68),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4083⟩,⟨⟨Z762,(R Z5243 u117 117),Z762,Z762⟩,⟨(R u36 (R u35 Z1770 35) 36),(R Z5856 u127 127),(R u36 (R u35 Z1770 35) 36),(R u36 (R u35 Z1770 35) 36)⟩,⟨(R u57 Z3020 57),Z7062,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4391 u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4747 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1082,Z5395,Z1082,Z1082⟩,⟨(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),Z6352,(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58)⟩,⟨Z3545,(R Z7793 u44 44),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z415 65),Z4892,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),(R Z5514 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2482,(R (R Z6747 u4 4) u68 68),Z2482,Z2482⟩,Z3824⟩,⟨⟨(R (R Z594 u68 68) u80 80),Z5037,(R (R Z594 u68 68) u80 80),(R (R Z594 u68 68) u80 80)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5647 u117 117),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2842,(R (R Z6850 u4 4) u68 68),Z2842,Z2842⟩,Z4231⟩,⟨⟨(R u65 Z849 65),(R Z5291 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1923 u117 117),(R (R Z5956 u4 4) u68 68),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7203,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,Z4451⟩⟩,⟨⟨⟨Z262,(R Z4790 u107 107),Z262,Z262⟩,⟨(R u7 Z1137 7),(R Z5412 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2287,Z6460,Z2287,Z2287⟩,Z3645⟩,⟨⟨Z461,(R Z4938 u93 93),Z461,Z461⟩,⟨(R Z1365 u28 28),(R Z5559 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2560,(R (R Z6768 u4 4) u68 68),Z2560,Z2560⟩,Z3875⟩,⟨⟨Z647,Z5195,Z647,Z647⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5782 u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2925 u116 116) u128 128),Z6889,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩,Z4264⟩,⟨⟨(R u84 Z903 84),(R Z5311 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1965,(R (R (R Z5990 u4 4) u28 28) u68 68),Z1965,Z1965⟩,⟨Z3317,(R Z7301 u80 80),Z3317,Z3317⟩,(R Z4592 u107 107)⟩⟩,⟨⟨⟨Z296,(R Z4824 u93 93),Z296,Z296⟩,⟨(R u71 Z1174 71),Z5433,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2345,(R Z6588 u44 44),Z2345,Z2345⟩,Z3708⟩,⟨⟨Z485,(R Z4962 u117 117),Z485,Z485⟩,⟨Z1393,(R Z5579 u93 93),Z1393,Z1393⟩,⟨(R (R Z2662 u99 99) u116 116),(R (R Z6794 u4 4) u68 68),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,Z3998⟩,⟨⟨(R u7 Z707 7),(R Z5221 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1704 65),(R (R Z5816 u107 107) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2955 121),(R Z6937 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4307⟩,⟨⟨(R u84 Z947 84),(R Z5335 u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u71 Z2012 71),(R Z6044 u80 80),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3378,(R Z7596 u28 28),Z3378,Z3378⟩,Z4667⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4683,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z997 84),Z5342,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2058,(R Z6064 u28 28),Z2058,Z2058⟩,⟨Z3388,(R (R Z7648 u28 28) u44 44),Z3388,Z3388⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z4833,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R Z1203 u20 20),Z5438,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u126 Z2382 126),Z6672,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3716⟩,⟨⟨Z490,(R Z4971 u93 93),Z490,Z490⟩,⟨Z1426,(R Z5584 u93 93),Z1426,Z1426⟩,⟨(R u52 Z2668 52),(R (R (R Z6802 u4 4) u44 44) u68 68),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z4030⟩,⟨⟨(R u7 Z719 7),(R Z5229 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1755,Z5830,Z1755,Z1755⟩,⟨(R u121 Z2960 121),(R Z6955 u44 44),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4350⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4716 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1047,Z5379,Z1047,Z1047⟩,⟨(R u57 Z2095 57),Z6260,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3469,(R (R Z7755 u28 28) u44 44),Z3469,Z3469⟩⟩,⟨⟨Z334,Z4876,Z334,Z334⟩,⟨(R u84 Z1225 84),(R Z5498 u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2449 u107 107),(R (R Z6731 u4 4) u68 68),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3778⟩,⟨⟨(R Z544 u107 107),Z5010,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u30 Z1449 30),(R Z5634 u117 117),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u126 Z2812 126),(R (R Z6830 u4 4) u68 68),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4103⟩,⟨⟨Z779,Z5262,Z779,Z779⟩,⟨Z1885,(R Z5863 u117 117),Z1885,Z1885⟩,⟨(R u57 Z3031 57),(R Z7076 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4404 u93 93)⟩⟩,⟨⟨⟨Z194,(R Z4770 u93 93),Z194,Z194⟩,⟨Z1114,Z5401,Z1114,Z1114⟩,⟨Z2180,Z6392,Z2180,Z2180⟩,Z3572⟩,⟨⟨(R u65 Z427 65),Z4901,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1316,(R Z5519 u93 93),Z1316,Z1316⟩,⟨(R (R Z2505 u80 80) u128 128),(R (R (R Z6754 u4 4) u28 28) u68 68),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3837⟩,⟨⟨Z599,Z5044,Z599,Z599⟩,⟨Z1557,(R Z5652 u127 127),Z1557,Z1557⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R (R Z6857 u4 4) u34 34) u68 68),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R Z4240 u117 117)⟩,⟨⟨Z859,(R Z5299 u117 117),Z859,Z859⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R Z5968 u4 4) u68 68),(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7249 u28 28) u34 34),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4468 u127 127)⟩⟩,⟨⟨⟨Z270,Z4796,Z270,Z270⟩,⟨(R u7 Z1146 7),(R Z5418 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2293 u100 100) u107 107),Z6500,(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,Z3663⟩,⟨⟨Z472,Z4945,Z472,Z472⟩,⟨Z1373,(R Z5567 u93 93),Z1373,Z1373⟩,⟨(R Z2610 u116 116),(R (R Z6776 u4 4) u68 68),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3884⟩,⟨⟨Z653,Z5202,Z653,Z653⟩,⟨Z1637,(R Z5791 u107 107),Z1637,Z1637⟩,⟨(R u57 Z2940 57),Z6903,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4279 u107 107)⟩,⟨⟨Z909,(R Z5318 u107 107),Z909,Z909⟩,⟨Z1974,(R (R Z6006 u4 4) u68 68),Z1974,Z1974⟩,⟨Z3322,(R (R Z7357 u28 28) u40 40),Z3322,Z3322⟩,(R Z4610 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R Z4691 u127 127),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R u84 (R Z1017 u68 68) 84),Z5346,(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨Z2071,Z6184,Z2071,Z2071⟩,⟨Z3422,(R Z7682 u44 44),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z321 71),(R Z4850 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1209 84),Z5467,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u126 Z2390 126),(R (R Z6715 u4 4) u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3733⟩,⟨⟨Z496,(R Z4977 u93 93),Z496,Z496⟩,⟨Z1430,Z5611,Z1430,Z1430⟩,⟨(R u52 (R u36 Z2674 36) 52),(R (R Z6812 u4 4) u68 68),(R u52 (R u36 Z2674 36) 52),(R u52 (R u36 Z2674 36) 52)⟩,(R Z4046 u127 127)⟩,⟨⟨(R u7 Z725 7),(R Z5233 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1759 u100 100),(R Z5837 u127 127),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2964 121),Z7003,(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4364⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4735,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5384 u107 107),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 Z2126 121),Z6292,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3489,(R (R Z7765 u28 28) u44 44),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z363 71),Z4880,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1232,(R (R Z5505 u117 117) u127 127),Z1232,Z1232⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R Z6737 u4 4) u68 68),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3801⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z5019,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5638,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u126 Z2818 126),(R (R (R (R Z6840 u4 4) u28 28) u34 34) u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4192⟩,⟨⟨(R u1 Z814 1),Z5270,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1898,(R Z5867 u127 127),Z1898,Z1898⟩,⟨(R u121 Z3046 121),Z7139,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4414 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4779,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1124 u94 94),Z5405,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2188,Z6428,Z2188,Z2188⟩,Z3579⟩,⟨⟨Z436,Z4926,Z436,Z436⟩,⟨Z1338,(R Z5544 u93 93),Z1338,Z1338⟩,⟨(R u57 Z2512 57),(R (R (R Z6759 u4 4) u40 40) u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3859⟩,⟨⟨Z621,(R Z5050 u127 127),Z621,Z621⟩,⟨Z1584,(R Z5754 u107 107),Z1584,Z1584⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R (R Z6862 u4 4) u34 34) u68 68),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4248⟩,⟨⟨(R u84 Z891 84),Z5304,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1953,(R (R Z5976 u4 4) u68 68),Z1953,Z1953⟩,⟨(R u126 Z3205 126),(R Z7256 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4543⟩⟩,⟨⟨⟨Z288,Z4800,Z288,Z288⟩,⟨(R u71 Z1161 71),(R Z5424 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6548 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3670⟩,⟨⟨Z478,Z4950,Z478,Z478⟩,⟨Z1379,(R Z5572 u93 93),Z1379,Z1379⟩,⟨(R u52 (R u35 Z2619 35) 52),(R (R (R Z6784 u4 4) u68 68) u80 80),(R u52 (R u35 Z2619 35) 52),(R u52 (R u35 Z2619 35) 52)⟩,Z3974⟩,⟨⟨Z683,(R Z5207 u127 127),Z683,Z683⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5804 u107 107),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6922 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4292⟩,⟨⟨Z928,(R Z5326 u127 127),Z928,Z928⟩,⟨(R u35 (R u7 Z1990 7) 35),(R (R (R Z6014 u4 4) u44 44) u68 68),(R u35 (R u7 Z1990 7) 35),(R u35 (R u7 Z1990 7) 35)⟩,⟨Z3337,(R Z7392 u44 44),Z3337,Z3337⟩,(R (R Z4620 u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4700,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u116 116),Z5350,(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R u84 (R Z1021 u68 68) 84) u116 116)⟩,⟨(R Z2078 u100 100),Z6212,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3430,(R Z7727 u44 44),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z326 71),Z4863,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1215 84),(R (R Z5480 u107 107) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2401,(R (R Z6719 u4 4) u68 68),Z2401,Z2401⟩,Z3739⟩,⟨⟨(R Z515 u3 3),Z4984,(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R u84 Z1434 84),(R Z5622 u107 107),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u52 (R u36 Z2683 36) 52),(R (R Z6817 u4 4) u68 68),(R u52 (R u36 Z2683 36) 52),(R u52 (R u36 Z2683 36) 52)⟩,(R Z4067 u93 93)⟩,⟨⟨(R u71 Z748 71),Z5240,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1763,(R Z5852 u127 127),Z1763,Z1763⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7056,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4380 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4744,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u30 Z1078 30),(R (R Z5389 u107 107) u127 127),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),(R Z6328 u80 80),(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58)⟩,⟨Z3505,(R Z7783 u44 44),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z389 1),(R Z4888 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1265 121),(R Z5511 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2479 u40 40) u44 44) u64 64),(R (R (R Z6743 u4 4) u40 40) u68 68),(R (R (R Z2479 u40 40) u44 44) u64 64),(R (R (R Z2479 u40 40) u44 44) u64 64)⟩,Z3808⟩,⟨⟨Z582,Z5034,Z582,Z582⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5643 u117 117),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2827,(R (R (R Z6845 u4 4) u28 28) u68 68),Z2827,Z2827⟩,Z4216⟩,⟨⟨(R u65 Z843 65),Z5285,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1920 u117 117),(R (R Z5871 u117 117) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3071,(R Z7159 u44 44),Z3071,Z3071⟩,(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4785 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,Z5409,Z1129,Z1129⟩,⟨Z2280,Z6450,Z2280,Z2280⟩,Z3620⟩,⟨⟨Z454,(R Z4933 u117 117),Z454,Z454⟩,⟨Z1358,(R (R Z5554 u93 93) u107 107),Z1358,Z1358⟩,⟨(R u121 Z2542 121),(R (R (R Z6764 u4 4) u68 68) u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3864⟩,⟨⟨Z629,(R Z5056 u127 127),Z629,Z629⟩,⟨(R (R Z1602 u93 93) u127 127),Z5777,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2907,(R (R (R (R Z6874 u4 4) u40 40) u44 44) u68 68),Z2907,Z2907⟩,(R Z4259 u93 93)⟩,⟨⟨Z899,(R Z5308 u117 117),Z899,Z899⟩,⟨Z1961,(R (R Z5984 u4 4) u68 68),Z1961,Z1961⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7297 u28 28) u80 80),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,Z4571⟩⟩,⟨⟨⟨Z293,(R Z4820 u93 93),Z293,Z293⟩,⟨(R u71 Z1169 71),(R Z5428 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2334,(R Z6568 u28 28),Z2334,Z2334⟩,Z3675⟩,⟨⟨Z482,Z4955,Z482,Z482⟩,⟨Z1390,(R (R Z5576 u93 93) u127 127),Z1390,Z1390⟩,⟨Z2657,(R (R (R (R Z6789 u4 4) u44 44) u68 68) u80 80),Z2657,Z2657⟩,Z3988⟩,⟨⟨(R Z703 u94 94),Z5217,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1694 65),(R Z5808 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2952 121),(R Z6928 u44 44),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4303⟩,⟨⟨(R Z943 u3 3),(R Z5332 u93 93),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u35 (R u7 Z1996 7) 35),(R (R Z6028 u4 4) u68 68),(R u35 (R u7 Z1996 7) 35),(R u35 (R u7 Z1996 7) 35)⟩,⟨Z3373,Z7513,Z3373,Z3373⟩,(R Z4648 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4706 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1038,(R Z5373 u107 107),Z1038,Z1038⟩,⟨(R Z2082 u100 100),Z6244,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3443,(R Z7740 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z330 71),(R Z4869 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1221 84),(R Z5493 u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2413,(R (R Z6725 u4 4) u68 68),Z2413,Z2413⟩,Z3759⟩,⟨⟨Z531,Z4988,Z531,Z531⟩,⟨(R u84 Z1438 84),(R Z5628 u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6823 u4 4) u68 68),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4086 u107 107)⟩,⟨⟨Z770,Z5244,Z770,Z770⟩,⟨(R u36 (R u35 Z1773 35) 36),(R (R Z5859 u117 117) u127 127),(R u36 (R u35 Z1773 35) 36),(R u36 (R u35 Z1773 35) 36)⟩,⟨(R u57 Z3021 57),(R Z7064 u44 44),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4392 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4748,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1088,(R Z5396 u127 127),Z1088,Z1088⟩,⟨Z2164,Z6354,Z2164,Z2164⟩,⟨Z3546,(R (R Z7803 u34 34) u40 40),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z418 65),(R Z4893 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),(R Z5515 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2485,(R (R Z6748 u4 4) u68 68),Z2485,Z2485⟩,Z3826⟩,⟨⟨(R Z595 u80 80),Z5039,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5648 u117 117),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2848,(R (R (R Z6851 u4 4) u40 40) u68 68),Z2848,Z2848⟩,Z4232⟩,⟨⟨(R u65 Z851 65),Z5292,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1924,(R (R Z5958 u4 4) u68 68),Z1924,Z1924⟩,⟨(R (R Z3119 u116 116) u128 128),Z7204,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,Z4452⟩⟩,⟨⟨⟨Z265,Z4791,Z265,Z265⟩,⟨(R u7 Z1139 7),(R Z5413 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6472,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3647⟩,⟨⟨Z462,Z4939,Z462,Z462⟩,⟨(R Z1366 u28 28),(R (R Z5562 u93 93) u117 117),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z6769 u4 4) u28 28) u68 68),(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,Z3880⟩,⟨⟨(R Z649 u93 93),Z5197,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1606,Z5786,Z1606,Z1606⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6891 u28 28),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,Z4271⟩,⟨⟨(R u84 Z904 84),(R Z5312 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1966,(R (R (R Z5992 u4 4) u28 28) u68 68),Z1966,Z1966⟩,⟨Z3318,(R (R Z7303 u44 44) u80 80),Z3318,Z3318⟩,(R Z4594 u107 107)⟩⟩,⟨⟨⟨Z297,(R (R Z4825 u93 93) u127 127),Z297,Z297⟩,⟨(R u71 Z1175 71),(R Z5434 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2346,Z6592,Z2346,Z2346⟩,Z3710⟩,⟨⟨Z486,Z4963,Z486,Z486⟩,⟨Z1421,(R (R Z5580 u93 93) u127 127),Z1421,Z1421⟩,⟨(R (R Z2663 u99 99) u116 116),(R (R Z6795 u4 4) u68 68),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,(R Z4014 u107 107)⟩,⟨⟨(R u7 Z710 7),(R Z5222 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1706 u99 99),Z5818,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u121 Z2956 121),(R (R Z6938 u34 34) u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4308⟩,⟨⟨(R u84 Z948 84),(R (R Z5336 u93 93) u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u71 Z2013 71),Z6046,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3382,(R Z7597 u34 34),Z3382,Z3382⟩,Z4668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4684,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z998 84),(R Z5343 u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2059,(R Z6140 u34 34),Z2059,Z2059⟩,⟨Z3390,Z7654,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z318 71),Z4835,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1205 u20 20),(R Z5439 u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u126 Z2384 126),(R Z6680 u40 40),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3718⟩,⟨⟨Z491,(R Z4972 u93 93),Z491,Z491⟩,⟨Z1427,(R (R Z5586 u93 93) u127 127),Z1427,Z1427⟩,⟨(R u52 (R u36 Z2669 36) 52),(R (R Z6806 u4 4) u68 68),(R u52 (R u36 Z2669 36) 52),(R u52 (R u36 Z2669 36) 52)⟩,Z4031⟩,⟨⟨(R u7 Z720 7),(R Z5230 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1756,(R Z5831 u127 127),Z1756,Z1756⟩,⟨(R u121 Z2961 121),(R Z6978 u44 44),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4351⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4720 u117 117) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1049,Z5380,Z1049,Z1049⟩,⟨(R u121 Z2115 121),Z6272,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3470,(R (R (R Z7759 u28 28) u40 40) u44 44),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z336 7),Z4877,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1226 84),(R Z5499 u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z2450 u107 107) u127 127),(R (R Z6732 u4 4) u68 68),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3780⟩,⟨⟨(R Z545 u107 107),Z5013,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u30 Z1450 30),Z5635,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u126 Z2813 126),(R (R (R Z6831 u4 4) u34 34) u68 68),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4104⟩,⟨⟨Z780,Z5263,Z780,Z780⟩,⟨Z1893,(R Z5864 u117 117),Z1893,Z1893⟩,⟨(R u57 Z3032 57),(R (R Z7078 u44 44) u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4407 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4775 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1118,(R Z5402 u127 127),Z1118,Z1118⟩,⟨Z2183,Z6404,Z2183,Z2183⟩,Z3574⟩,⟨⟨(R u65 Z428 65),Z4921,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1328,(R (R Z5520 u93 93) u127 127),Z1328,Z1328⟩,⟨(R (R Z2506 u80 80) u128 128),(R (R Z6755 u4 4) u68 68),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3840⟩,⟨⟨Z609,Z5045,Z609,Z609⟩,⟨Z1560,(R Z5720 u107 107),Z1560,Z1560⟩,⟨(R Z2874 u117 117),(R (R (R (R Z6858 u4 4) u34 34) u40 40) u68 68),(R Z2874 u117 117),(R Z2874 u117 117)⟩,Z4243⟩,⟨⟨Z864,Z5300,Z864,Z864⟩,⟨(R (R (R (R Z1950 u34 34) u40 40) u46 46) u54 54),(R (R (R Z5970 u4 4) u68 68) u80 80),(R (R (R (R Z1950 u34 34) u40 40) u46 46) u54 54),(R (R (R (R Z1950 u34 34) u40 40) u46 46) u54 54)⟩,⟨(R u126 Z3197 126),(R (R Z7252 u28 28) u40 40),(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4531⟩⟩,⟨⟨⟨Z271,Z4797,Z271,Z271⟩,⟨(R u7 Z1148 7),(R Z5421 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2294 u100 100),Z6512,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3665⟩,⟨⟨Z473,Z4947,Z473,Z473⟩,⟨Z1374,(R (R Z5568 u93 93) u117 117),Z1374,Z1374⟩,⟨Z2611,(R (R (R Z6780 u4 4) u68 68) u80 80),Z2611,Z2611⟩,Z3885⟩,⟨⟨Z654,Z5203,Z654,Z654⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5793 u107 107),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u57 Z2941 57),Z6905,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4283⟩,⟨⟨Z910,Z5321,Z910,Z910⟩,⟨Z1975,(R (R Z6008 u4 4) u68 68),Z1975,Z1975⟩,⟨Z3325,(R (R Z7358 u28 28) u44 44),Z3325,Z3325⟩,(R Z4614 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4695 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5347,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z2072,Z6188,Z2072,Z2072⟩,⟨Z3424,Z7699,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z322 71),Z4854,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1210,Z5470,Z1210,Z1210⟩,⟨(R u126 Z2391 126),(R (R (R Z6716 u4 4) u68 68) u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3735⟩,⟨⟨Z499,(R (R Z4978 u93 93) u127 127),Z499,Z499⟩,⟨(R u84 Z1431 84),(R Z5616 u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u52 Z2677 52),(R (R (R Z6813 u4 4) u40 40) u68 68),(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z4056⟩,⟨⟨(R u71 Z742 71),(R (R Z5234 u93 93) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1760 u100 100),Z5838,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7031 u44 44),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4368 u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4738,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5385 u107 107),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 Z2128 121),(R Z6300 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3498,(R (R Z7771 u34 34) u40 40),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z364 71),Z4883,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1239 57),Z5506,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2454,(R (R (R Z6738 u4 4) u28 28) u68 68),Z2454,Z2454⟩,Z3803⟩,⟨⟨(R (R (R Z570 u4 4) u28 28) u44 44),(R Z5021 u107 107),(R (R (R Z570 u4 4) u28 28) u44 44),(R (R (R Z570 u4 4) u28 28) u44 44)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5639 u117 117),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R Z2821 u117 117),(R (R (R Z6842 u4 4) u28 28) u68 68),(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R Z4200 u93 93)⟩,⟨⟨(R u1 Z817 1),(R Z5277 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1899,(R Z5868 u127 127),Z1899,Z1899⟩,⟨(R u121 Z3048 121),Z7142,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4415 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4782,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1126 u94 94),Z5406,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u35 Z2207 35),(R Z6432 u40 40),(R u35 Z2207 35),(R u35 Z2207 35)⟩,Z3610⟩,⟨⟨Z440,Z4930,Z440,Z440⟩,⟨(R Z1339 u94 94),(R (R Z5550 u93 93) u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u57 Z2518 57),(R (R (R Z6760 u4 4) u44 44) u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3860⟩,⟨⟨Z623,(R Z5052 u117 117),Z623,Z623⟩,⟨Z1585,(R Z5758 u107 107),Z1585,Z1585⟩,⟨Z2878,(R (R (R Z6869 u4 4) u40 40) u68 68),Z2878,Z2878⟩,(R Z4251 u127 127)⟩,⟨⟨(R u84 Z892 84),Z5305,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1954,(R (R Z5978 u4 4) u68 68),Z1954,Z1954⟩,⟨(R u126 Z3207 126),(R Z7261 u44 44),(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4548⟩⟩,⟨⟨⟨Z289,(R Z4812 u127 127),Z289,Z289⟩,⟨(R u71 Z1163 71),(R Z5425 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6552 u28 28) u40 40),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3671⟩,⟨⟨Z479,(R Z4951 u127 127),Z479,Z479⟩,⟨Z1384,(R (R Z5573 u93 93) u117 117),Z1384,Z1384⟩,⟨(R u52 Z2620 52),(R (R (R (R Z6785 u4 4) u34 34) u68 68) u80 80),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3975⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5208 u93 93),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5805 u107 107),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2949 121),Z6923,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4295⟩,⟨⟨(R (R Z938 u3 3) u20 20),(R Z5327 u93 93),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨(R u7 Z1992 7),(R (R (R Z6016 u4 4) u44 44) u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3339,(R (R (R Z7449 u28 28) u44 44) u80 80),Z3339,Z3339⟩,Z4624⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4702,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u116 116),(R Z5351 u127 127),(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R u84 (R Z1022 u68 68) 84) u116 116)⟩,⟨(R Z2079 u100 100),Z6232,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3433,(R (R Z7736 u28 28) u40 40),Z3433,Z3433⟩⟩,⟨⟨(R u71 Z327 71),Z4865,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1217,Z5481,Z1217,Z1217⟩,⟨Z2402,(R (R Z6720 u4 4) u68 68),Z2402,Z2402⟩,Z3754⟩,⟨⟨(R Z519 u3 3),Z4985,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u84 Z1435 84),(R Z5623 u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u52 (R Z2688 u20 20) 52),(R (R Z6818 u4 4) u68 68),(R u52 (R Z2688 u20 20) 52),(R u52 (R Z2688 u20 20) 52)⟩,(R Z4068 u93 93)⟩,⟨⟨(R u71 Z749 71),Z5241,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1764 u100 100),Z5854,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z3018,(R Z7058 u28 28),Z3018,Z3018⟩,(R Z4384 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4745,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1079,Z5390,Z1079,Z1079⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6340 u80 80),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3519,(R (R Z7787 u40 40) u44 44),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z392 1),Z4889,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),(R (R Z5512 u93 93) u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R Z6744 u4 4) u44 44) u68 68),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,Z3820⟩,⟨⟨Z588,(R Z5035 u127 127),Z588,Z588⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5644,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2830,(R (R (R Z6847 u4 4) u28 28) u68 68),Z2830,Z2830⟩,Z4224⟩,⟨⟨(R u65 Z845 65),Z5287,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1921 u117 117),(R Z5872 u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7179,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,Z4448⟩⟩,⟨⟨⟨Z247,Z4786,Z247,Z247⟩,⟨(R u7 Z1132 7),Z5410,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2281,Z6452,Z2281,Z2281⟩,Z3642⟩,⟨⟨Z456,Z4935,Z456,Z456⟩,⟨(R Z1362 u28 28),(R (R Z5557 u93 93) u107 107),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 Z2547 121),(R (R Z6766 u4 4) u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3866⟩,⟨⟨Z632,Z5193,Z632,Z632⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5778 u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2914,(R (R (R Z6875 u4 4) u40 40) u68 68),Z2914,Z2914⟩,(R Z4260 u93 93)⟩,⟨⟨(R u84 Z901 84),(R (R Z5309 u117 117) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1962,(R (R Z5986 u4 4) u68 68),Z1962,Z1962⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7298 u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,Z4584⟩⟩,⟨⟨⟨Z294,(R Z4821 u93 93),Z294,Z294⟩,⟨(R u71 Z1171 71),(R Z5429 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2342,Z6580,Z2342,Z2342⟩,Z3677⟩,⟨⟨Z483,Z4959,Z483,Z483⟩,⟨Z1391,(R (R Z5577 u93 93) u117 117),Z1391,Z1391⟩,⟨(R (R Z2660 u99 99) u116 116),(R (R (R Z6790 u4 4) u68 68) u80 80),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z3990⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5218 u117 117),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u65 Z1695 65),(R (R Z5810 u107 107) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2953 121),(R Z6934 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4304⟩,⟨⟨(R u84 Z944 84),(R Z5333 u93 93),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u7 Z1997 7),Z6036,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3375,(R Z7518 u44 44),Z3375,Z3375⟩,Z4654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4707 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1041,Z5374,Z1041,Z1041⟩,⟨Z2083,Z6248,Z2083,Z2083⟩,⟨Z3445,(R (R (R Z7743 u28 28) u34 34) u40 40),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z331 71),(R Z4871 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1222,Z5494,Z1222,Z1222⟩,⟨Z2427,(R (R (R Z6726 u4 4) u40 40) u68 68),Z2427,Z2427⟩,Z3760⟩,⟨⟨Z540,Z4989,Z540,Z540⟩,⟨Z1439,(R Z5631 u127 127),Z1439,Z1439⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R (R Z6824 u4 4) u40 40) u68 68),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4091⟩,⟨⟨Z771,Z5245,Z771,Z771⟩,⟨(R u35 (R Z1791 u3 3) 35),Z5860,(R u35 (R Z1791 u3 3) 35),(R u35 (R Z1791 u3 3) 35)⟩,⟨(R u57 Z3022 57),(R Z7070 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4396 u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4749,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1103,Z5397,Z1103,Z1103⟩,⟨Z2173,Z6358,Z2173,Z2173⟩,⟨Z3547,(R (R (R Z7808 u34 34) u40 40) u44 44),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z421 65),(R Z4894 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1282 u93 93),(R Z5516 u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2491,(R (R Z6751 u4 4) u68 68),Z2491,Z2491⟩,Z3830⟩,⟨⟨(R Z596 u68 68),Z5040,(R Z596 u68 68),(R Z596 u68 68)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5649 u117 117) u127 127),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2857,(R (R (R Z6852 u4 4) u44 44) u68 68),Z2857,Z2857⟩,Z4235⟩,⟨⟨(R u65 Z853 65),Z5293,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R (R Z1945 u34 34) u40 40) u46 46) u54 54),(R (R Z5960 u4 4) u68 68),(R (R (R (R Z1945 u34 34) u40 40) u46 46) u54 54),(R (R (R (R Z1945 u34 34) u40 40) u46 46) u54 54)⟩,⟨(R Z3120 u128 128),Z7227,(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4455 u117 117)⟩⟩,⟨⟨⟨Z267,Z4792,Z267,Z267⟩,⟨(R u7 Z1141 7),Z5415,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2290 u100 100) u107 107),Z6484,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,Z3649⟩,⟨⟨Z467,Z4941,Z467,Z467⟩,⟨Z1369,(R Z5563 u93 93),Z1369,Z1369⟩,⟨Z2596,(R (R Z6770 u4 4) u68 68),Z2596,Z2596⟩,Z3881⟩,⟨⟨(R Z650 u93 93),(R Z5199 u107 107),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u30 Z1609 30),(R Z5787 u127 127),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R Z2928 u128 128),Z6892,(R Z2928 u128 128),(R Z2928 u128 128)⟩,Z4272⟩,⟨⟨(R u84 Z905 84),(R Z5313 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1968,(R (R Z5996 u4 4) u68 68),Z1968,Z1968⟩,⟨Z3319,Z7311,Z3319,Z3319⟩,(R Z4596 u107 107)⟩⟩,⟨⟨⟨Z298,Z4828,Z298,Z298⟩,⟨Z1177,Z5435,Z1177,Z1177⟩,⟨Z2347,Z6600,Z2347,Z2347⟩,Z3712⟩,⟨⟨Z487,Z4964,Z487,Z487⟩,⟨(R u84 Z1422 84),(R (R Z5581 u93 93) u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2664 u99 99) u116 116),(R (R Z6797 u4 4) u68 68),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,Z4019⟩,⟨⟨(R u7 Z713 7),(R Z5225 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1743,Z5821,Z1743,Z1743⟩,⟨(R u121 Z2957 121),(R Z6940 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4316 u93 93)⟩,⟨⟨(R u84 Z950 84),(R Z5337 u93 93),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u71 Z2018 71),Z6052,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3384,Z7622,Z3384,Z3384⟩,(R Z4672 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22342 ok22342)
