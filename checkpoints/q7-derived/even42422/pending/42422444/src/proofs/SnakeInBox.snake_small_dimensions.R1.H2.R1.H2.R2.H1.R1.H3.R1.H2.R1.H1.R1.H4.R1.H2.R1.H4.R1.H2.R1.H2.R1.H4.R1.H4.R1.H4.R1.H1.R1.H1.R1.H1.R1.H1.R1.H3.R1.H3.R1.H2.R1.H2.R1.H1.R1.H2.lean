import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s39221 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408225) (lf 828750302432985110) (lf 57349)) (node (lf 15235063971) (lf 981879282806915096) (lf 15235063971) (lf 15235063971)) (node (lf 13490495621) (lf 9150539925943575281722) (lf 13490495621) (lf 13490495621)) (node (lf 16711999717) (lf 137999715794980) (lf 16711999717) (lf 16711999717))) (node (node (lf 9740205143286557491204) (lf 100064618266648) (lf 7969741125347505913888) (lf 9740205143286557491204)) (node (lf 103915460059277) (lf 105565330604086) (lf 103915460059277) (lf 103915460059277)) (node (lf 14832722117) (lf 8634058121173113978952) (lf 14832722117) (lf 14832722117)) (node (lf 1728691) (lf 138003205701720) (lf 1728691) (lf 1728691))) (node (node (lf 10134659219) (lf 864791193073483830) (lf 7453367402570055188518) (lf 10134659219)) (node (lf 135802505322647) (lf 7084369473998944649260) (lf 135802505322647) (lf 135802505322647)) (node (lf 65427317907527) (lf 1130484879457419272) (lf 65427317907527) (lf 65427317907527)) (node (lf 3227907) (lf 8191264170624869285896) (lf 3227907) (lf 3227907))) (node (node (lf 85232590957989897410068490) (lf 116557561380948) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140200686117047) (lf 8043618185729653817398) (lf 140200686117047) (lf 140200686117047)) (node (lf 8523603999) (lf 1130525562193559572) (lf 8523603999) (lf 8523603999)) (node (lf 3391797) (lf 7010438369321756573716) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335429) (lf 3457387) (lf 891813891356016662) (lf 1335429)) (node (lf 1026915284114751620) (lf 954868679756480536) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217785703672605851654) (lf 9371981919621785370682) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288176133265261609034) (lf 134701315375142) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1155085) (lf 119852807421963) (lf 8191246169420499304480) (lf 1155085)) (node (lf 12819226795) (lf 128655343566906) (lf 12819226795) (lf 12819226795)) (node (lf 6375989323) (lf 8412697198885266473044) (lf 6375989323) (lf 6375989323)) (node (lf 17114800375) (lf 7453151213295266594824) (lf 17114800375) (lf 17114800375))) (node (node (lf 1677893637) (lf 1053942377691824182) (lf 972881985465417790) (lf 1677893637)) (node (lf 34638576115739) (lf 9150422824656682041388) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526426882073) (lf 137997836992520) (lf 66526426882073) (lf 66526426882073)) (node (lf 3178765) (lf 7305577262904345001996) (lf 3178765) (lf 3178765))) (node (node (lf 156132396138508) (lf 125353386082390) (lf 156132396138508) (lf 156132396138508)) (node (lf 1581121) (lf 8043681236124437119030) (lf 1581121) (lf 1581121)) (node (lf 6376005665) (lf 1103490770423824406) (lf 6376005665) (lf 6376005665)) (node (lf 3277119) (lf 7305631310497920057364) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 8191327228716233981974) (lf 4630585349)) (node (lf 1035927981531652230) (lf 981901273039798296) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933703852101) (lf 9371900858127027437632) (lf 48933703852101) (lf 48933703852101)) (node (lf 69826438324271) (lf 138002266783818) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1187979) (lf 12886007872) (lf 909828290805055524) (lf 1187979)) (node (lf 12550856883) (lf 126457259802696) (lf 12550856883) (lf 12550856883)) (node (lf 5839151171) (lf 1117012562409111638) (lf 5839151171) (lf 5839151171)) (node (lf 1121531563521802424) (lf 720650712538939400) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 84022336846697872777953286) (lf 1053944574500093959) (lf 999917876880851032) (lf 84022336846697872777953286)) (node (lf 102816351084699) (lf 8633977040986658373676) (lf 102816351084699) (lf 102816351084699)) (node (lf 16644776136) (lf 1130511268005314572) (lf 16644776136) (lf 16644776136)) (node (lf 3408153) (lf 693631313797922828) (lf 3408153) (lf 3408153))) (node (node (lf 14966595743) (lf 1144034160575987723) (lf 14966595743) (lf 14966595743)) (node (lf 1597507) (lf 1144014369366655030) (lf 1597507) (lf 1597507)) (node (lf 15772475619) (lf 1130511268944838682) (lf 15772475619) (lf 15772475619)) (node (lf 3227975) (lf 747678907372978196) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221798021) (lf 3441023) (lf 101165405175834) (lf 13221798021)) (node (lf 129205167022243) (lf 1053968763756265496) (lf 129205167022243) (lf 129205167022243)) (node (lf 1663051) (lf 9150620994035402981440) (lf 1663051) (lf 1663051)) (node (lf 811059) (lf 134703328641092) (lf 811059) (lf 811059))) (node (node (lf 1140957193) (lf 16644137080) (lf 972867685371740196) (lf 1140957193)) (node (lf 65425170161703) (lf 17046683734) (lf 65425170161703) (lf 65425170161703)) (node (lf 119311307530437) (lf 9150621008329054142554) (lf 119311307530437) (lf 119311307530437)) (node (lf 1810621) (lf 909828288926007304) (lf 1810621) (lf 1810621))) (node (node (lf 48929945346057) (lf 981890277923356683) (lf 999907975236288582) (lf 48929945346057)) (node (lf 69823350956087) (lf 8486484153190006341676) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610245001371) (lf 1130496974890811412) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162407) (lf 828755799320117260) (lf 3162407) (lf 3162407))) (node (node (lf 10805821584) (lf 12482723864) (lf 10805821584) (lf 10805821584)) (node (lf 8338874188302428700867) (lf 7822284280641524072506) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369543845) (lf 1130512368859136032) (lf 15369543845) (lf 15369543845)) (node (lf 3424597) (lf 8191237155624174780436) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548869) (lf 3539297) (lf 8191075027137100775446) (lf 548869)) (node (lf 12013887651) (lf 900819985864507416) (lf 12013887651) (lf 12013887651)) (node (lf 15369543813) (lf 1116994970223034426) (lf 15369543813) (lf 15369543813)) (node (lf 2040037) (lf 137999716040740) (lf 2040037) (lf 2040037))) (node (node (lf 900799099506311300) (lf 102263909990424) (lf 891813892027105312) (lf 900799099506311300)) (node (lf 846771849111306380) (lf 119858981978166) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14765605060) (lf 8634103157169387765832) (lf 14765605060) (lf 14765605060)) (node (lf 2007253) (lf 5903588682303826657288) (lf 2007253) (lf 2007253))) (node (node (lf 10403111059) (lf 954863182198259723) (lf 8191264187117543702566) (lf 10403111059)) (node (lf 9076653869361651925142) (lf 8043600165833586163756) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151126) (lf 1130491476527284232) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326211) (lf 8191327221019652587528) (lf 3326211) (lf 3326211))) (node (node (lf 120409073868947) (lf 1026937269984591883) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911309471) (lf 9150422830154240180278) (lf 105015911309471) (lf 105015911309471)) (node (lf 69825364418639) (lf 720658412006014998) (lf 69825364418639) (lf 69825364418639)) (node (lf 3522869) (lf 8191029990041315360788) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597575) (lf 3309935) (lf 999900282413105174) (lf 1597575)) (node (lf 1368103) (lf 1035933474257109016) (lf 1368103) (lf 1368103)) (node (lf 927851487757353094) (lf 7822320312737077985344) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 129207851638955) (lf 1130511270018580522) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 9731940485) (lf 126452897726488) (lf 972865486348484640) (lf 9731940485)) (node (lf 1581231) (lf 116561118134336) (lf 1581231) (lf 1581231)) (node (lf 7449862223) (lf 9371927890719907987540) (lf 7449862223) (lf 7449862223)) (node (lf 17114783927) (lf 5903633718300100444168) (lf 17114783927) (lf 17114783927))) (node (node (lf 10000416900) (lf 864793392096739386) (lf 107764488208452) (lf 10000416900)) (node (lf 11585104751532957909018) (lf 864785692227010604) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 66526426865737) (lf 1130485979237498892) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162383) (lf 8191020978444014092300) (lf 3162383) (lf 3162383))) (node (node (lf 2214846487) (lf 128652189450326) (lf 2214846487) (lf 2214846487)) (node (lf 21475368992) (lf 9150485880549023481910) (lf 21475368992) (lf 21475368992)) (node (lf 193520355377184) (lf 137998776270870) (lf 193520355377184) (lf 193520355377184)) (node (lf 3375425) (lf 8191075026037589147668) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 7453205266386399789082) (lf 2483200005)) (node (lf 32438613270563) (lf 1117009263874179096) (lf 32438613270563) (lf 32438613270563)) (node (lf 12101460469257547055112) (lf 1053947873035206720) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 13503516619794991923246) (lf 138003608961118) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695889) (lf 14228185172) (lf 7453340379872779288612) (lf 1695889)) (node (lf 12550824083) (lf 14227783764) (lf 12550824083) (lf 12550824083)) (node (lf 14295916739) (lf 1117018059967332438) (lf 14295916739) (lf 14295916739)) (node (lf 1007707) (lf 828752500516749320) (lf 1007707) (lf 1007707))) (node (node (lf 84023517546408279781031942) (lf 1116994971229945914) (lf 891817185193279550) (lf 84023517546408279781031942)) (node (lf 9224218816401005428890) (lf 8043735273822407524396) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 52232909840411) (lf 134699570298892) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195163) (lf 7305631306099873546252) (lf 3195163) (lf 3195163))) (node (node (lf 12819095703) (lf 1117018059967332363) (lf 12819095703) (lf 12819095703)) (node (lf 5570617411) (lf 9150566945342316298294) (lf 5570617411) (lf 5570617411)) (node (lf 8634112179769926238370) (lf 1130525562596212762) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3457353) (lf 855785094202769428) (lf 3457353) (lf 3457353)))) (node (node (node (lf 188423) (lf 9059893259) (lf 909811792493494298) (lf 188423)) (node (lf 8633913990596238000266) (lf 102266124582956) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12175328513094792527882) (lf 9372062987713613070400) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2007267) (lf 138001997496390) (lf 2007267) (lf 2007267))) (node (node (lf 5435957257) (lf 819749699509993516) (lf 828755801064947750) (lf 5435957257)) (node (lf 11437512784544503578646) (lf 136354072559706) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 119311307415701) (lf 9372063002007264231514) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826438225983) (lf 101164197462024) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 48930482233353) (lf 1116998268757737479) (lf 118754638495824) (lf 48930482233353)) (node (lf 34638576148511) (lf 8486529189186280128556) (lf 34638576148511) (lf 34638576148511)) (node (lf 9224362949183415074970) (lf 1130507970007253012) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3309863) (lf 972878683977744396) (lf 3309863) (lf 3309863))) (node (node (lf 12886220944) (lf 704536) (lf 12886220944) (lf 12886220944)) (node (lf 55531042021381) (lf 8633941019886220738618) (lf 55531042021381) (lf 55531042021381)) (node (lf 56631493189671) (lf 1103500666699710496) (lf 56631493189671) (lf 56631493189671)) (node (lf 3359063) (lf 909808493958610964) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548875) (lf 3457381) (lf 8191093041535610290198) (lf 548875)) (node (lf 6778298403) (lf 1053942375476805656) (lf 6778298403) (lf 6778298403)) (node (lf 47833655337027) (lf 8634058113476532584506) (lf 47833655337027) (lf 47833655337027)) (node (lf 136354878750920) (lf 138001058676774) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 106507) (lf 109955994812427) (lf 999900283084193824) (lf 106507)) (node (lf 7449468971) (lf 136351656640566) (lf 7449468971) (lf 7449468971)) (node (lf 120959836651660) (lf 9150639012831959007304) (lf 120959836651660) (lf 120959836651660)) (node (lf 8121147479) (lf 7969624018563054534664) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161240211) (lf 100064886964278) (lf 909828291207708714) (lf 14161240211)) (node (lf 136902151184567) (lf 9150404810258172526636) (lf 136902151184567) (lf 136902151184567)) (node (lf 48934106603593) (lf 134702523547656) (lf 48934106603593) (lf 48934106603593)) (node (lf 3547567) (lf 5682263784414951669772) (lf 3547567) (lf 3547567))) (node (node (lf 981886983751221386) (lf 1053958870366240852) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 140200551833775) (lf 864791189785149494) (lf 140200551833775) (lf 140200551833775)) (node (lf 139652943790286) (lf 747680009770287126) (lf 139652943790286) (lf 139652943790286)) (node (lf 3359035) (lf 7305604288900155785236) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335443) (lf 3391859) (lf 7453376400973216923670) (lf 1335443)) (node (lf 10847144912192639614982) (lf 954873077803057176) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1035941177349128326) (lf 8633977051981774651456) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1126029114627145898) (lf 1130514568553513002) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 139275) (lf 136347495104523) (lf 828753601907441700) (lf 139275)) (node (lf 1581201) (lf 126456722931776) (lf 1581201) (lf 1581201)) (node (lf 122059683872966) (lf 9371972926716181774420) (lf 122059683872966) (lf 122059683872966)) (node (lf 206716307161176) (lf 8191029983444245594120) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 116558232961156) (lf 954865384912748602) (lf 108863999836230) (lf 116558232961156)) (node (lf 105016045559979) (lf 8633941012189639344172) (lf 105016045559979) (lf 105016045559979)) (node (lf 5973286937) (lf 1130493675819008012) (lf 5973286937) (lf 5973286937)) (node (lf 3293455) (lf 7453160222693544607756) (lf 3293455) (lf 3293455))) (node (node (lf 4228112411) (lf 139646433148939) (lf 4228112411) (lf 4228112411)) (node (lf 12953575609) (lf 8486457137089800208438) (lf 12953575609) (lf 12953575609)) (node (lf 6913040483) (lf 137998776516630) (lf 6913040483) (lf 6913040483)) (node (lf 3522881) (lf 7231862348601457147924) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 7453223280784909303834) (lf 10000343173)) (node (lf 90068884532267570048622602) (lf 128649974693912) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14564270279) (lf 8486484164185122619456) (lf 14564270279) (lf 14564270279)) (node (lf 1007735) (lf 1130514569895690302) (lf 1007735) (lf 1007735))) (node (node (lf 1302663) (lf 14630838362) (lf 7453367401470543560740) (lf 1302663)) (node (lf 20669939732) (lf 128657088397396) (lf 20669939732) (lf 20669939732)) (node (lf 981901281160872082) (lf 1117021358502264918) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2056411) (lf 7969732104954111623176) (lf 2056411) (lf 2056411))) (node (node (lf 100065692762246) (lf 1144016568389681163) (lf 972881979022901310) (lf 100065692762246)) (node (lf 12953559213) (lf 9150539918246993887276) (lf 12953559213) (lf 12953559213)) (node (lf 12765696389844702937114) (lf 137998105427980) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3391773) (lf 6125057699778824273932) (lf 3391773) (lf 3391773))) (node (node (lf 1318945) (lf 1144040757645852683) (lf 1318945) (lf 1318945)) (node (lf 13624713411) (lf 9150611981338590085174) (lf 13624713411) (lf 13624713411)) (node (lf 1603340847750594628) (lf 1130494776672829472) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3293515) (lf 101165002522644) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1237127) (lf 125353386082315) (lf 7305649331493499338784) (lf 1237127)) (node (lf 59926403964965) (lf 11543429164) (lf 59926403964965) (lf 59926403964965)) (node (lf 14698537163) (lf 9150539933640156676168) (lf 14698537163) (lf 14698537163)) (node (lf 2023651) (lf 138001997742150) (lf 2023651) (lf 2023651))) (node (node (lf 1187981) (lf 981879286095626284) (lf 882806693175001126) (lf 1187981)) (node (lf 105015777091735) (lf 136354743648356) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002017000365523092) (lf 9371999957110039068772) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204310257855) (lf 7969849198544423469064) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1269787) (lf 954873081225707592) (lf 1269787) (lf 1269787)) (node (lf 69823216672815) (lf 9371981911925203976236) (lf 69823216672815) (lf 69823216672815)) (node (lf 1810645) (lf 134700107169812) (lf 1810645) (lf 1810645)) (node (lf 3244331) (lf 7969885229540465754124) (lf 3244331) (lf 3244331))) (node (node (lf 3422855203) (lf 15704342552) (lf 3422855203) (lf 3422855203)) (node (lf 11953940565910847266820) (lf 900822185827434554) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 13208400242012121219110) (lf 137999447605280) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359067) (lf 999880487445594132) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457383) (lf 8191102048734865047574) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 981886979388424216) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630687899719) (lf 9150611983537613340730) (lf 56630687899719) (lf 56630687899719)) (node (lf 61030076801099) (lf 1103492970520854566) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1155211) (lf 9060401176) (lf 8191237162221244547104) (lf 1155211)) (node (lf 1433771) (lf 116560715481146) (lf 1433771) (lf 1433771)) (node (lf 5436465223) (lf 1035944469373567060) (lf 5436465223) (lf 5436465223)) (node (lf 8523800631) (lf 828743704423596040) (lf 8523800631) (lf 8523800631))) (node (node (lf 172051) (lf 1026920779659116598) (lf 909820588586516522) (lf 172051)) (node (lf 16644513974) (lf 7822257251347178405932) (lf 16644513974) (lf 16644513974)) (node (lf 8120901719) (lf 1130514566271811592) (lf 8120901719) (lf 8120901719)) (node (lf 3227913) (lf 6272559594774731063308) (lf 3227913) (lf 3227913))) (node (node (lf 1812111373) (lf 1144030862041055243) (lf 1812111373) (lf 1812111373)) (node (lf 9371810785588751548574) (lf 8633941017687197483062) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 139652943691934) (lf 138001058545686) (lf 139652943691934) (lf 139652943691934)) (node (lf 3506491) (lf 6125039689778361270292) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1089541) (lf 3252619) (lf 8191264178321450680342) (lf 1089541)) (node (lf 127005875364007) (lf 1053952271081603096) (lf 127005875364007) (lf 127005875364007)) (node (lf 40136939708425) (lf 8412670166292385923136) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438324327) (lf 138000118693930) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 385035) (lf 12214255627) (lf 7453250307880231714852) (lf 385035)) (node (lf 483379) (lf 116561655005256) (lf 483379) (lf 483379)) (node (lf 1728595) (lf 9371999948313946046548) (lf 1728595) (lf 1728595)) (node (lf 16712130777) (lf 6125039683181291503624) (lf 16712130777) (lf 16712130777))) (node (node (lf 30238650343447) (lf 981886979388424203) (lf 111063023091786) (lf 30238650343447)) (node (lf 103916399583387) (lf 900814489246040108) (lf 103916399583387) (lf 103916399583387)) (node (lf 136354006204616) (lf 134702523580428) (lf 136354006204616) (lf 136354006204616)) (node (lf 3227927) (lf 7010456379322219577356) (lf 3227927) (lf 3227927))) (node (node (lf 6375858207) (lf 1053962166686400523) (lf 6375858207) (lf 6375858207)) (node (lf 106115557171361) (lf 1026920777310191670) (lf 106115557171361) (lf 106115557171361)) (node (lf 15504023779) (lf 1130496975293464602) (lf 15504023779) (lf 15504023779)) (node (lf 3227973) (lf 8191093040436098662420) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074117765) (lf 3539325) (lf 7453250302382673575962) (lf 11074117765)) (node (lf 102815948431523) (lf 1053962166686400536) (lf 102815948431523) (lf 102815948431523)) (node (lf 119310502109321) (lf 8486529200181396406336) (lf 119310502109321) (lf 119310502109321)) (node (lf 1007715) (lf 138001460871230) (lf 1007715) (lf 1007715))) (node (node (lf 1695903) (lf 15436177510) (lf 891802891542118436) (lf 1695903)) (node (lf 34638307680295) (lf 15301640278) (lf 34638307680295) (lf 34638307680295)) (node (lf 1531272257522515988) (lf 8634103167064992415834) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2056413) (lf 7453250292487068925960) (lf 2056413) (lf 2056413))) (node (node (lf 13745439023113) (lf 954868679756480523) (lf 972885277557784644) (lf 13745439023113)) (node (lf 35738356244511) (lf 1053936877918928940) (lf 35738356244511) (lf 35738356244511)) (node (lf 122610379350171) (lf 720657312494387220) (lf 122610379350171) (lf 122610379350171)) (node (lf 3522845) (lf 7453223273088327909388) (lf 3522845) (lf 3522845))) (node (node (lf 532513) (lf 1144050653854679160) (lf 532513) (lf 532513)) (node (lf 14161600707) (lf 9150639002936354357302) (lf 14161600707) (lf 14161600707)) (node (lf 1603340847750348836) (lf 1103486373048336416) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3244369) (lf 7453340371076686266388) (lf 3244369) (lf 3244369)))) (node (node (node (lf 40133852274697) (lf 196619) (lf 828753601639006240) (lf 40133852274697)) (node (lf 12684992683) (lf 128654404042796) (lf 12684992683) (lf 12684992683)) (node (lf 15772377291) (lf 1053952271081717832) (lf 15772377291) (lf 15772377291)) (node (lf 2056403) (lf 134704670638160) (lf 2056403) (lf 2056403))) (node (node (lf 1204243) (lf 1116987274916986924) (lf 972878685722574886) (lf 1204243)) (node (lf 135802102669463) (lf 139653412798566) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106488855) (lf 134704670924888) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204511576254) (lf 891787498379329544) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 6107389979) (lf 1117002667811340360) (lf 6107389979) (lf 6107389979)) (node (lf 96114251527134608588390430) (lf 7084387493895012302902) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6376054863) (lf 972858891627593748) (lf 6376054863) (lf 6376054863)) (node (lf 3440941) (lf 5682272796012252938260) (lf 3440941) (lf 3440941))) (node (node (lf 6644097059) (lf 864785690750451736) (lf 6644097059) (lf 6644097059)) (node (lf 15369543875) (lf 9371846811632964010042) (lf 15369543875) (lf 15369543875)) (node (lf 16577781927) (lf 1130507971080994852) (lf 16577781927) (lf 16577781927)) (node (lf 3539291) (lf 7453178242589612261398) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 90117) (lf 3440993) (lf 7305631311597431685142) (lf 90117)) (node (lf 11476983971) (lf 1116987273641295896) (lf 11476983971) (lf 11476983971)) (node (lf 125908377215173) (lf 9371900854828492554298) (lf 125908377215173) (lf 125908377215173)) (node (lf 2040039) (lf 1103503965503078436) (lf 2040039) (lf 2040039))) (node (node (lf 9740205143287027277830) (lf 100064886702104) (lf 7453250305681208459296) (lf 9740205143287027277830)) (node (lf 12684992677) (lf 109963377180726) (lf 12684992677) (lf 12684992677)) (node (lf 13624713357) (lf 9150566955237920948296) (lf 13624713357) (lf 13624713357)) (node (lf 9224480056518695862450) (lf 138003608354910) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403094675) (lf 864791188308672523) (lf 7969885243834116915238) (lf 10403094675)) (node (lf 135801968320663) (lf 7379517379178834346028) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232641372183) (lf 675614719150833672) (lf 52232641372183) (lf 52232641372183)) (node (lf 3252619) (lf 909801898902110216) (lf 3252619) (lf 3252619))) (node (node (lf 102815008776339) (lf 981901273039798283) (lf 102815008776339) (lf 102815008776339)) (node (lf 140200686117039) (lf 8412553067204515938358) (lf 140200686117039) (lf 140200686117039)) (node (lf 52232909938767) (lf 137998642298900) (lf 52232909938767) (lf 52232909938767)) (node (lf 3424565) (lf 7453160227091591118868) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597573) (lf 3162479) (lf 909828289865531414) (lf 1597573)) (node (lf 125355399856260) (lf 105558888153112) (lf 125355399856260) (lf 125355399856260)) (node (lf 98531217821732469624815622) (lf 9150639005135377612858) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 109412288176133265261609002) (lf 137999850258470) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 3020038157) (lf 119856096296984) (lf 909815091028377632) (lf 3020038157)) (node (lf 12819226791) (lf 136351925076026) (lf 12819226791) (lf 12819226791)) (node (lf 7449731147) (lf 8486484175180238897236) (lf 7449731147) (lf 7449731147)) (node (lf 16712130791) (lf 666607517010395144) (lf 16712130791) (lf 16712130791))) (node (node (lf 5704458261) (lf 1116992772206690358) (lf 999903583229689918) (lf 5704458261)) (node (lf 34638576050203) (lf 9371783753541599313964) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973385289) (lf 1103463281961631756) (lf 5973385289) (lf 5973385289)) (node (lf 3244301) (lf 7453151215494289850380) (lf 3244301) (lf 3244301))) (node (node (lf 156132798791692) (lf 125353654517846) (lf 156132798791692) (lf 156132798791692)) (node (lf 21475369022) (lf 8412616117599299239990) (lf 21475369022) (lf 21475369022)) (node (lf 5973352481) (lf 1130512368188047382) (lf 5973352481) (lf 5973352481)) (node (lf 3309887) (lf 7453205263087864905748) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1409392645) (lf 3473785) (lf 6051252716781923729434) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 1026937269984591896) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 981890277923536960) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438291535) (lf 16443179088) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1187975) (lf 12885426187) (lf 101166076264484) (lf 1187975)) (node (lf 12282388643) (lf 128656283091016) (lf 12282388643) (lf 12282388643)) (node (lf 5839151123) (lf 1144034160575987798) (lf 5839151123) (lf 5839151123)) (node (lf 2056315) (lf 7969714090555602108424) (lf 2056315) (lf 2056315))) (node (node (lf 84023517438318590189256710) (lf 1053944576446644282) (lf 118759604731992) (lf 84023517438318590189256710)) (node (lf 9224227824150620029098) (lf 9150485875051465343020) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136354006204616) (lf 1103490769752735756) (lf 136354006204616) (lf 136354006204616)) (node (lf 3424537) (lf 7969687071156861091852) (lf 3424537) (lf 3424537))) (node (node (lf 10671579287) (lf 1144034161448697946) (lf 10671579287) (lf 10671579287)) (node (lf 4765294659) (lf 8412697182392592056374) (lf 4765294659) (lf 4765294659)) (node (lf 15504007331) (lf 1130512368456482842) (lf 15504007331) (lf 15504007331)) (node (lf 3260743) (lf 7969741118750436147220) (lf 3260743) (lf 3260743)))) (node (node (node (lf 7231862348606289805445) (lf 3473791) (lf 999900282681540634) (lf 7231862348606289805445)) (node (lf 6862972516324592599178) (lf 1144042956669141016) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 58829979639883) (lf 9371981922920320254016) (lf 58829979639883) (lf 58829979639883)) (node (lf 679987) (lf 138001863524420) (lf 679987) (lf 679987))) (node (node (lf 2214731789) (lf 17046757502) (lf 999889283538616356) (lf 2214731789)) (node (lf 65425170161687) (lf 125358956118106) (lf 65425170161687) (lf 65425170161687)) (node (lf 119311307530389) (lf 9371981937213971415130) (lf 119311307530389) (lf 119311307530389)) (node (lf 137455329837244) (lf 101164197216264) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 18143619751945) (lf 1026926277217255488) (lf 8191327255104513048646) (lf 18143619751945)) (node (lf 69823350956079) (lf 8634058105779951190060) (lf 69823350956079) (lf 69823350956079)) (node (lf 9224371956933029675210) (lf 134702523645972) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211559) (lf 7453250294686092181516) (lf 3211559) (lf 3211559))) (node (node (lf 12886220958) (lf 12885426200) (lf 12886220958) (lf 12886220958)) (node (lf 1613893) (lf 864793388808405050) (lf 1613893) (lf 1613893)) (node (lf 1099004218327990436) (lf 1130514567882424352) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3473749) (lf 891794095449096212) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548871) (lf 3375461) (lf 828752501456273430) (lf 548871)) (node (lf 15235113123) (lf 954863182198259736) (lf 15235113123) (lf 15235113123)) (node (lf 125908377182341) (lf 1144016568389910586) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876169) (lf 1130496976098770982) (lf 1876169) (lf 1876169))) (node (node (lf 109960827576454) (lf 105562176487448) (lf 909828290536620064) (lf 109960827576454)) (node (lf 1433647) (lf 125356540198966) (lf 1433647) (lf 1433647)) (node (lf 120959836651660) (lf 9150611991234194735176) (lf 120959836651660) (lf 120959836651660)) (node (lf 2023543) (lf 828739306377019400) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 954863185889493046) (lf 909818391576526886) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 8412535047308448284716) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511405016791359471638) (lf 1130493675550572552) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3350935) (lf 972852293685411848) (lf 3350935) (lf 3350935))) (node (node (lf 837756402512576650) (lf 1035944471588290644) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 140200551866551) (lf 9371783759039157452854) (lf 140200551866551) (lf 140200551866551)) (node (lf 105785658223678075989245982) (lf 1130491477466808342) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3359031) (lf 6051225691885624573972) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1204363) (lf 3342703) (lf 7453340372176197894166) (lf 1204363)) (node (lf 56628540203047) (lf 1053947873035026456) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486430125394151096454) (lf 900825484362317888) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 137454725906634) (lf 1130512369530224682) (lf 137454725906634) (lf 137454725906634))) (node (node (lf 11611021453) (lf 128651921014808) (lf 8191327234213792120864) (lf 11611021453)) (node (lf 12953428113) (lf 12885606464) (lf 12953428113) (lf 12953428113)) (node (lf 13893198023) (lf 8486529211176512684116) (lf 13893198023) (lf 13893198023)) (node (lf 16577781943) (lf 828744803935240200) (lf 16577781943) (lf 16577781943))) (node (node (lf 116558232961156) (lf 864793387331960843) (lf 972885284000301124) (lf 116558232961156)) (node (lf 11585104751532957843482) (lf 8043645201829859950636) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 48933972287513) (lf 1130488178260787212) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211535) (lf 666609718046916620) (lf 3211535) (lf 3211535))) (node (node (lf 4228128799) (lf 136348502523990) (lf 4228128799) (lf 4228128799)) (node (lf 106115691421881) (lf 9371846809433940754486) (lf 106115691421881) (lf 106115691421881)) (node (lf 1585318751787155488) (lf 1130525562327777302) (lf 1585318751787155488) (lf 1585318751787155488)) (node (lf 3408193) (lf 720657311621971988) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 720660608143589402) (lf 4630683653)) (node (lf 58827831877675) (lf 1144030862041055256) (lf 58827831877675) (lf 58827831877675)) (node (lf 119310502125765) (lf 1116998268757917760) (lf 119310502125765) (lf 119310502125765)) (node (lf 13503584176538449985582) (lf 16845832302) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1302667) (lf 14227767307) (lf 855774094523088932) (lf 1302667)) (node (lf 837769598262853778) (lf 119860995244116) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14295916691) (lf 1144039658134208598) (lf 14295916691) (lf 14295916691)) (node (lf 1007675) (lf 7231862342004387381256) (lf 1007675) (lf 1007675))) (node (node (lf 100615985488019) (lf 1116994970222805003) (lf 7969885257028256448574) (lf 100615985488019)) (node (lf 9224227823600260169882) (lf 8412670155297269645356) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 50033349713947) (lf 137998105182220) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244315) (lf 7453205258689818394636) (lf 3244315) (lf 3244315))) (node (node (lf 14966579351) (lf 1144039658738401380) (lf 14966579351) (lf 14966579351)) (node (lf 6644359235) (lf 9371927874227233570870) (lf 6644359235) (lf 6644359235)) (node (lf 1876069) (lf 137999044952090) (lf 1876069) (lf 1876069)) (node (lf 3162443) (lf 882806691967041556) (lf 3162443) (lf 3162443)))) (node (node (node (lf 319495) (lf 100064618266635) (lf 8191264180520473935898) (lf 319495)) (node (lf 8633913991695749628042) (lf 105564659515436) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12175328519692063694858) (lf 954873077937373256) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 2007251) (lf 1103500669249847366) (lf 2007251) (lf 2007251))) (node (node (lf 5436088337) (lf 837764092583575563) (lf 7453250308979743342630) (lf 5436088337)) (node (lf 11437512780695877238806) (lf 139652607492186) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9003002018649834406084) (lf 8634112179761805312100) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 14093884496544902529118) (lf 7305766411889671651336) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10330573015638421454868) (lf 1116998269764829248) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 69823216705591) (lf 9150611975841031946284) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224371956382669815962) (lf 1130511268542185492) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326247) (lf 7453340366678639755276) (lf 3326247) (lf 3326247))) (node (node (lf 1335331) (lf 14630469656) (lf 1335331) (lf 1335331)) (node (lf 11953868501719538221060) (lf 9150449853951027707962) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 65428391780423) (lf 972865488697360416) (lf 65428391780423) (lf 65428391780423)) (node (lf 3424599) (lf 8191264177221939052564) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 286739) (lf 3539301) (lf 828753600967917590) (lf 286739)) (node (lf 6778363941) (lf 900822184887795736) (lf 6778363941) (lf 6778363941)) (node (lf 56629748359235) (lf 9150566947541339553850) (lf 56629748359235) (lf 56629748359235)) (node (lf 1925227) (lf 1130507971215212582) (lf 1925227) (lf 1925227))) (node (node (lf 221195) (lf 116557292929048) (lf 7453340377673756033056) (lf 221195)) (node (lf 4228243495) (lf 139650191573046) (lf 4228243495) (lf 4228243495)) (node (lf 14765555852) (lf 9371999941716876279880) (lf 14765555852) (lf 14765555852)) (node (lf 8121147447) (lf 5534689829625983565832) (lf 8121147447) (lf 8121147447))) (node (node (lf 7748434236364146507923) (lf 981884783385329718) (lf 7453340383171314171946) (lf 7748434236364146507923)) (node (lf 12886417590) (lf 9371765739143089799212) (lf 12886417590) (lf 12886417590)) (node (lf 66526426882133) (lf 138001058430984) (lf 66526426882133) (lf 66526426882133)) (node (lf 3383707) (lf 5903624713299868942348) (lf 3383707) (lf 3383707))) (node (node (lf 8043618172539877081226) (lf 1117009264881107028) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 140200551833759) (lf 8043645207327418089526) (lf 140200551833759) (lf 140200551833759)) (node (lf 122610177917086) (lf 1130494776001740822) (lf 122610177917086) (lf 122610177917086)) (node (lf 3391803) (lf 7453178241490100633620) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597587) (lf 3424627) (lf 7969885235038023893014) (lf 1597587)) (node (lf 10847144912193109417990) (lf 109956934729752) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1646665) (lf 9150485886046581620800) (lf 1646665) (lf 1646665)) (node (lf 7315742821) (lf 138000118448170) (lf 7315742821) (lf 7315742821))) (node (node (lf 253969) (lf 139647037456408) (lf 7453232293481722200100) (lf 253969)) (node (lf 105564794618000) (lf 128655746220096) (lf 105564794618000) (lf 105564794618000)) (node (lf 5436465225) (lf 9150621005030519259220) (lf 5436465225) (lf 5436465225)) (node (lf 25233924214) (lf 5903651732698609958920) (lf 25233924214) (lf 25233924214))) (node (node (lf 14228299908) (lf 102263641784378) (lf 972886383511928902) (lf 14228299908)) (node (lf 105016045559963) (lf 9150449846254446313516) (lf 105016045559963) (lf 105016045559963)) (node (lf 8120901657) (lf 1103473177566429196) (lf 8120901657) (lf 8120901657)) (node (lf 3326223) (lf 6051225687487578062860) (lf 3326223) (lf 3326223))) (node (node (lf 6375596059) (lf 139647305891926) (lf 6375596059) (lf 6375596059)) (node (lf 106115691389089) (lf 8634031089679745056822) (lf 106115691389089) (lf 106115691389089)) (node (lf 7181475939) (lf 1130491477735243802) (lf 7181475939) (lf 7181475939)) (node (lf 3547567) (lf 7305649324896429572116) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 3441021) (lf 828753601236353050) (lf 11074084997)) (node (lf 90068884532266470469812234) (lf 136347495612440) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 119310502125705) (lf 8634058116775067467840) (lf 119310502125705) (lf 119310502125705)) (node (lf 974947) (lf 138001460625470) (lf 974947) (lf 974947))) (node (node (lf 1433735) (lf 15301640203) (lf 882795692287361060) (lf 1433735)) (node (lf 169328146415636) (lf 136353669906516) (lf 169328146415636) (lf 169328146415636)) (node (lf 1744981) (lf 1144042956669141078) (lf 1744981) (lf 1744981)) (node (lf 2056379) (lf 828753600028393480) (lf 2056379) (lf 2056379))) (node (node (lf 100066162565254) (lf 1144016569262653498) (lf 8191327250706466537534) (lf 100066162565254)) (node (lf 105565801365676) (lf 9371900847131911159852) (lf 105565801365676) (lf 105565801365676)) (node (lf 12765696388194831515674) (lf 1130485979774369812) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3440925) (lf 6272631652368769122316) (lf 3440925) (lf 3440925))) (node (node (lf 270367) (lf 1117021358502264843) (lf 270367) (lf 270367)) (node (lf 14161584323) (lf 9371972910223507357750) (lf 14161584323) (lf 14161584323)) (node (lf 1603340847750594596) (lf 1130496975696117792) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3342667) (lf 972878684514615316) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1368199) (lf 126452897726475) (lf 7453223284083444187168) (lf 1368199)) (node (lf 59926403915789) (lf 119858310889516) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772278987) (lf 9371900862525073948744) (lf 15772278987) (lf 15772278987)) (node (lf 2023635) (lf 138002265931850) (lf 2023635) (lf 2023635))) (node (node (lf 10805715081) (lf 1026915279751708679) (lf 891813892429758502) (lf 10805715081)) (node (lf 135802505339063) (lf 139653278580836) (lf 135802505339063) (lf 135802505339063)) (node (lf 9003002018649834291348) (lf 9372063007504822370404) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140204511772894) (lf 7305793433487435923464) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 3959676955) (lf 109960223178824) (lf 3959676955) (lf 3959676955)) (node (lf 69823216672799) (lf 9150638997438796218412) (lf 69823216672799) (lf 69823216672799)) (node (lf 1826911) (lf 81372115501076) (lf 1826911) (lf 1826911)) (node (lf 3260715) (lf 909804095912099852) (lf 3260715) (lf 3260715))) (node (node (lf 6644080675) (lf 16643981336) (lf 6644080675) (lf 6644080675)) (node (lf 13490495683) (lf 8043681238323460374586) (lf 13490495683) (lf 13490495683)) (node (lf 15504007367) (lf 1130496975964553252) (lf 15504007367) (lf 15504007367)) (node (lf 3391835) (lf 81371243085844) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1106053) (lf 3359083) (lf 828755799991205910) (lf 1106053)) (node (lf 125905692565637) (lf 1053944574500093976) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630151012419) (lf 9371972912422530613306) (lf 56630151012419) (lf 56630151012419)) (node (lf 61030076801067) (lf 1130514568285077542) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1269899) (lf 5771558923) (lf 7453376406470775062560) (lf 1269899)) (node (lf 1433767) (lf 12482953274) (lf 1433767) (lf 1433767)) (node (lf 6376005711) (lf 1053958868151484500) (lf 6376005711) (lf 6376005711)) (node (lf 7986798679) (lf 7010429355525432049672) (lf 7986798679) (lf 7986798679))) (node (node (lf 1677893637) (lf 1026920779927552054) (lf 7969903260431649685546) (lf 1677893637)) (node (lf 136352328261814) (lf 837764094462738476) (lf 136352328261814) (lf 136352328261814)) (node (lf 5973401625) (lf 137997836746760) (lf 5973401625) (lf 5973401625)) (node (lf 3260681) (lf 828743704692031500) (lf 3260681) (lf 3260681))) (node (node (lf 2214764557) (lf 119855827861590) (lf 2214764557) (lf 2214764557)) (node (lf 9371810785588751483038) (lf 9150449851752004452406) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1144036915530023070) (lf 1130507970141470742) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3522875) (lf 828750302298767380) (lf 3522875) (lf 3522875)))) (node (node (node (lf 872488965) (lf 3375481) (lf 909809595483504662) (lf 872488965)) (node (lf 819750800901554310) (lf 1117002666804314136) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933703852103) (lf 8486457142587358347328) (lf 48933703852103) (lf 48933703852103)) (node (lf 61030076833871) (lf 134702926594110) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 647179) (lf 12214951990) (lf 7969759141945038684196) (lf 647179)) (node (lf 417827) (lf 13422477384) (lf 417827) (lf 417827)) (node (lf 5839167571) (lf 9372062998708729348180) (lf 5839167571) (lf 5839167571)) (node (lf 16712130745) (lf 828750301493461000) (lf 16712130745) (lf 16712130745))) (node (node (lf 47832447000599) (lf 981886982677020730) (lf 118759604551760) (lf 47832447000599)) (node (lf 105015911276715) (lf 8043681230626878980140) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564360392) (lf 138001058463756) (lf 14564360392) (lf 14564360392)) (node (lf 3277079) (lf 7231817308207136849932) (lf 3277079) (lf 3277079))) (node (node (lf 10805829787) (lf 1053962168901124186) (lf 10805829787) (lf 10805829787)) (node (lf 12953559201) (lf 1035927976699150390) (lf 12953559201) (lf 12953559201)) (node (lf 15772459235) (lf 134702523695130) (lf 15772459235) (lf 15772459235)) (node (lf 3342661) (lf 738671710131486740) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221601413) (lf 3359103) (lf 882806692369694746) (lf 13221601413)) (node (lf 129204227498147) (lf 1144034160575987736) (lf 129204227498147) (lf 129204227498147)) (node (lf 13490495625) (lf 8634103152771341254720) (lf 13490495625) (lf 13490495625)) (node (lf 1007699) (lf 1103490773510832196) (lf 1007699) (lf 1007699))) (node (node (lf 1695919) (lf 15704612970) (lf 7969885242734605287460) (lf 1695919)) (node (lf 34638307680279) (lf 15435874390) (lf 34638307680279) (lf 34638307680279)) (node (lf 12544182333624451366932) (lf 9150612001129799385178) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2056381) (lf 765686710825992200) (lf 2056381) (lf 2056381))) (node (node (lf 48929945346069) (lf 105562176667712) (lf 999906875724660804) (lf 48929945346069)) (node (lf 69823350956091) (lf 1116987273641639980) (lf 69823350956091) (lf 69823350956091)) (node (lf 121510733373595) (lf 1130491477332590612) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195173) (lf 738667312084975628) (lf 3195173) (lf 3195173))) (node (node (lf 4362346521) (lf 1144050653250650123) (lf 4362346521) (lf 4362346521)) (node (lf 15235342531) (lf 9371999931821271629878) (lf 15235342531) (lf 15235342531)) (node (lf 15369789637) (lf 1130507970812559392) (lf 15369789637) (lf 15369789637)) (node (lf 3342673) (lf 7969849205141493235732) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9739988966106397196292) (lf 1138712) (lf 7305658338692754096160) (lf 9739988966106397196292)) (node (lf 11611234445) (lf 136350985551916) (lf 11611234445) (lf 11611234445)) (node (lf 129207314800843) (lf 1117002666804428872) (lf 129207314800843) (lf 129207314800843)) (node (lf 2056371) (lf 138003205521488) (lf 2056371) (lf 2056371))) (node (node (lf 1543675923) (lf 837769595309211702) (lf 999900283486847014) (lf 1543675923)) (node (lf 100617327796375) (lf 136355146301546) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232641470535) (lf 1103458883646619656) (lf 52232641470535) (lf 52232641470535)) (node (lf 3162371) (lf 7969885227341442498568) (lf 3162371) (lf 3162371))) (node (node (lf 32437673615379) (lf 1117002666804314123) (lf 32437673615379) (lf 32437673615379)) (node (lf 96114251522628260181950494) (lf 7379535399074901999670) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 8523604055) (lf 1130522263658627092) (lf 8523604055) (lf 8523604055)) (node (lf 3457325) (lf 5903633724897170210836) (lf 3457325) (lf 3457325))) (node (node (lf 11208532131) (lf 900814488306286616) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182403) (lf 8043735281518988918842) (lf 125908377182403) (lf 125908377182403)) (node (lf 15503777959) (lf 1130511269615927332) (lf 15503777959) (lf 15503777959)) (node (lf 3277151) (lf 6051252714582900473878) (lf 3277151) (lf 3277151)))))) (node (node (node (node (node (lf 155653) (lf 3490145) (lf 7453205264187376533526) (lf 155653)) (node (lf 12013854883) (lf 1144008871808172056) (lf 12013854883) (lf 12013854883)) (node (lf 15369674949) (lf 981886979388653626) (lf 15369674949) (lf 15369674949)) (node (lf 1892553) (lf 1130525563267301412) (lf 1892553) (lf 1892553))) (node (node (lf 79174032212100) (lf 102263641554968) (lf 855785095008075808) (lf 79174032212100)) (node (lf 11611185293) (lf 116560447045686) (lf 11611185293) (lf 11611185293)) (node (lf 14832722061) (lf 9371927884122838220872) (lf 14832722061) (lf 14832722061)) (node (lf 2040053) (lf 5460866824533992112136) (lf 2040053) (lf 2040053))) (node (node (lf 12013707411) (lf 900819990092513334) (lf 8191246172719034187814) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 7822239236948668891180) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65427317907479) (lf 1130485978969063432) (lf 65427317907479) (lf 65427317907479)) (node (lf 3293443) (lf 972852292208951304) (lf 3293443) (lf 3293443))) (node (node (lf 120407194820755) (lf 981901276328181844) (lf 120407194820755) (lf 120407194820755)) (node (lf 140200686117023) (lf 8486340043499488362550) (lf 140200686117023) (lf 140200686117023)) (node (lf 69825364451415) (lf 1130488178931875862) (lf 69825364451415) (lf 69825364451415)) (node (lf 3473717) (lf 675621313334919188) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1204359) (lf 3244399) (lf 101165136740374) (lf 1204359)) (node (lf 1026915284114751620) (lf 981890277923356696) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217821735768226848774) (lf 9371999934020294885434) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 109412288167125515646877738) (lf 138001058709546) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 3020005381) (lf 125353386082328) (lf 8191264183819008819232) (lf 3020005381)) (node (lf 12953444525) (lf 139650460008506) (lf 12953444525) (lf 12953444525)) (node (lf 6375989319) (lf 8634058127770183745620) (lf 6375989319) (lf 6375989319)) (node (lf 16712130743) (lf 7969660047360073564168) (lf 16712130743) (lf 16712130743))) (node (node (lf 172037) (lf 1144014369970962486) (lf 891820490707484740) (lf 172037)) (node (lf 32439015923739) (lf 7379562415175108132908) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120901717) (lf 1130484879725854732) (lf 8120901717) (lf 8120901717)) (node (lf 3293453) (lf 666609716033650700) (lf 3293453) (lf 3293453))) (node (node (lf 1302559) (lf 126452897726550) (lf 1302559) (lf 1302559)) (node (lf 175926223028256) (lf 8486403093894271664182) (lf 175926223028256) (lf 175926223028256)) (node (lf 193520355442768) (lf 1130514567211335702) (lf 193520355442768) (lf 193520355442768)) (node (lf 3326271) (lf 720657309608706068) (lf 3326271) (lf 3326271)))) (node (node (node (lf 2483134469) (lf 3506553) (lf 828750302701420570) (lf 2483134469)) (node (lf 1400875) (lf 1035944469373550616) (lf 1400875) (lf 1400875)) (node (lf 48933166948361) (lf 1026926274868330560) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826438291503) (lf 16845832272) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1302673) (lf 13422878792) (lf 972878685588357156) (lf 1302673)) (node (lf 12282388627) (lf 136352864600136) (lf 12282388627) (lf 12282388627)) (node (lf 6107586627) (lf 1035953265466703958) (lf 6107586627) (lf 6107586627)) (node (lf 1040507) (lf 8191075019440519381000) (lf 1040507) (lf 1040507))) (node (node (lf 84023517546404981246148614) (lf 1053944574500093963) (lf 7453367415764194721854) (lf 84023517546404981246148614)) (node (lf 9224227824150620029082) (lf 9371846803936382615596) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1794139) (lf 1130512367516958732) (lf 1794139) (lf 1794139)) (node (lf 3490073) (lf 6051252709085342334988) (lf 3490073) (lf 3490073))) (node (node (lf 12819095707) (lf 1053967666459263076) (lf 12819095707) (lf 12819095707)) (node (lf 5033730115) (lf 8486484158687564480566) (lf 5033730115) (lf 5033730115)) (node (lf 15772442819) (lf 1130514567479771162) (lf 15772442819) (lf 15772442819)) (node (lf 3293511) (lf 828755799856988180) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1105927) (lf 3506559) (lf 7453340374375221149722) (lf 1105927)) (node (lf 8633859947400709554314) (lf 1144050653250650136) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 58829979607107) (lf 9150639008433912496192) (lf 58829979607107) (lf 58829979607107)) (node (lf 13651140118577370775602) (lf 1130514570432561222) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 5435957261) (lf 17046683659) (lf 972867686848200740) (lf 5435957261)) (node (lf 65424633159703) (lf 126458467762266) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510599237829) (lf 9150639022727563657306) (lf 121510599237829) (lf 121510599237829)) (node (lf 2089087) (lf 972878683709308936) (lf 2089087) (lf 2089087))) (node (node (lf 48930482233365) (lf 1026926274868150283) (lf 972886378545872966) (lf 48930482233365)) (node (lf 69823350956063) (lf 9150566939844758159404) (lf 69823350956063) (lf 69823350956063)) (node (lf 9224371956933029675162) (lf 138001058529300) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227943) (lf 909828289194442764) (lf 3227943) (lf 3227943))) (node (node (lf 105563922088080) (lf 13422362648) (lf 105563922088080) (lf 105563922088080)) (node (lf 55531042021443) (lf 8043645209526441345082) (lf 55531042021443) (lf 55531042021443)) (node (lf 1892455) (lf 134700912476192) (lf 1892455) (lf 1892455)) (node (lf 3490133) (lf 7969885233938512265236) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 155659) (lf 3391845) (lf 7453223278585886048278) (lf 155659)) (node (lf 8338730055520019054755) (lf 100061329932312) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670170696942895236) (lf 8412697184591615311930) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16711983305) (lf 134702523793446) (lf 16711983305) (lf 16711983305))) (node (node (lf 109960827576452) (lf 105557411430411) (lf 101165807829024) (lf 109960827576452)) (node (lf 3154468903) (lf 126456051843126) (lf 3154468903) (lf 3154468903)) (node (lf 13557596300) (lf 9371972920119112007752) (lf 13557596300) (lf 13557596300)) (node (lf 8523817079) (lf 7305541231908302716936) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161207443) (lf 100064618528822) (lf 972868784883367974) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 8486322023603420708908) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 1130494775062216712) (lf 1777753) (lf 1777753)) (node (lf 3449251) (lf 999873891449683976) (lf 3449251) (lf 3449251))) (node (node (lf 981871590588432522) (lf 1053958870097805396) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 140200551866543) (lf 7379562420672666271798) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202699612367) (lf 1130493676490096662) (lf 140202699612367) (lf 140202699612367)) (node (lf 3408183) (lf 6125012668180596998164) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335435) (lf 3482023) (lf 7453367393773962166294) (lf 1335435)) (node (lf 10846928735012479320070) (lf 1116998268757737496) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1035937878814244998) (lf 8043681241621995257920) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 137454725906602) (lf 1103492970789290026) (lf 137454725906602) (lf 137454725906602))) (node (node (lf 11610988677) (lf 128649974185995) (lf 972865487824945184) (lf 11610988677)) (node (lf 1581229) (lf 119859653066816) (lf 1581229) (lf 1581229)) (node (lf 14966972619) (lf 8634103163766457532500) (lf 14966972619) (lf 14966972619)) (node (lf 1144050661371723958) (lf 7453160220494521352200) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 14228299922) (lf 900822189115768890) (lf 999906881764573252) (lf 14228299922)) (node (lf 11585104749883086422042) (lf 8412580083304722071596) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 66526426865689) (lf 1103469879031496716) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244303) (lf 5682272791614206427148) (lf 3244303) (lf 3244303))) (node (node (lf 6375612447) (lf 136347495612427) (lf 6375612447) (lf 6375612447)) (node (lf 12953575613) (lf 8043735279319965663286) (lf 12953575613) (lf 12953575613)) (node (lf 193519952724000) (lf 134700241633302) (lf 193519952724000) (lf 193519952724000)) (node (lf 3440961) (lf 828752501322055700) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630814725) (lf 3375485) (lf 7969714100451206758426) (lf 4630814725)) (node (lf 90067113590792198824411146) (lf 119852807929880) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13490512069) (lf 1144019866924793920) (lf 13490512069) (lf 13490512069)) (node (lf 13503584176538181550126) (lf 1130511271360757822) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1433739) (lf 1106006) (lf 8191210142822503530532) (lf 1433739)) (node (lf 3422855189) (lf 125358553464916) (lf 3422855189) (lf 3422855189)) (node (lf 14698569923) (lf 1117019159478976598) (lf 14698569923) (lf 14698569923)) (node (lf 2089211) (lf 7305649318299359805448) (lf 2089211) (lf 2089211))) (node (node (lf 819742003734659206) (lf 1116994971498381370) (lf 909831583702794302) (lf 819742003734659206)) (node (lf 12953559227) (lf 8486457131592242069548) (lf 12953559227) (lf 12953559227)) (node (lf 12765696389844703002698) (lf 1103503963892465676) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3277083) (lf 720652911562194956) (lf 3277083) (lf 3277083))) (node (node (lf 14966841503) (lf 1144039658134208523) (lf 14966841503) (lf 14966841503)) (node (lf 6644392003) (lf 8486529194683838267446) (lf 6644392003) (lf 6644392003)) (node (lf 59930162520101) (lf 1130493677161185312) (lf 59930162520101) (lf 59930162520101)) (node (lf 3195211) (lf 891813891221798932) (lf 3195211) (lf 3195211)))) (node (node (node (lf 581639) (lf 105562176487435) (lf 828752502127362080) (lf 581639)) (node (lf 1417261) (lf 109962706092076) (lf 1417261) (lf 1417261)) (node (lf 99740291233317385788735498) (lf 8412670170690432434248) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007219) (lf 1130525565549002822) (lf 2007219) (lf 2007219))) (node (node (lf 9731940489) (lf 954857688331354156) (lf 7969759143044550311974) (lf 9731940489)) (node (lf 101717107957927) (lf 126459138850916) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834406036) (lf 9371981942711529554020) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 14093884496544902529086) (lf 7453340364479616499720) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10330573015638421454856) (lf 1144019867529101376) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 69823216705583) (lf 9371972904725949218860) (lf 69823216705583) (lf 69823216705583)) (node (lf 14832853205) (lf 1130512368053829652) (lf 14832853205) (lf 14832853205)) (node (lf 3162411) (lf 7453367388276404027404) (lf 3162411) (lf 3162411))) (node (node (lf 2617548835) (lf 15301640216) (lf 2617548835) (lf 2617548835)) (node (lf 11953940559313576148996) (lf 9371810782835944980538) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 61029808136231) (lf 1103503965234642976) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490135) (lf 909808495971876884) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 548883) (lf 3359079) (lf 7453232285785140805654) (lf 548883)) (node (lf 6778298373) (lf 954865381221548056) (lf 6778298373) (lf 6778298373)) (node (lf 47834058006599) (lf 9371927876426256826426) (lf 47834058006599) (lf 47834058006599)) (node (lf 61030211084363) (lf 1130511269750145062) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 352267) (lf 116553869885451) (lf 882793493264105504) (lf 352267)) (node (lf 7449468967) (lf 105565599039546) (lf 7449468967) (lf 7449468967)) (node (lf 1695823) (lf 9372062992111659581512) (lf 1695823) (lf 1695823)) (node (lf 8523800679) (lf 5682263782215928414216) (lf 8523800679) (lf 8523800679))) (node (node (lf 1220629) (lf 981884780365135883) (lf 7453376411968333201450) (lf 1220629)) (node (lf 136352328261814) (lf 7084387488397454164012) (lf 136352328261814) (lf 136352328261814)) (node (lf 48934106603545) (lf 1130507969201946632) (lf 48934106603545) (lf 48934106603545)) (node (lf 3178761) (lf 6051198665889813790732) (lf 3178761) (lf 3178761))) (node (node (lf 2214813717) (lf 1117009263874179083) (lf 2214813717) (lf 2214813717)) (node (lf 7084410014100092207262) (lf 8412580088802280210486) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 139652943790238) (lf 1130496975025029142) (lf 139652943790238) (lf 139652943790238)) (node (lf 3440955) (lf 693635711844433940) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597603) (lf 3506547) (lf 8191246163922941165590) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 1026930672914726936) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120453701) (lf 9371846814931498893376) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315742765) (lf 1130525563669954602) (lf 7315742765) (lf 7315742765))) (node (node (lf 385041) (lf 11543085067) (lf 8191102056431446442020) (lf 385041)) (node (lf 1466419) (lf 136352327729216) (lf 1466419) (lf 1466419)) (node (lf 5436416017) (lf 9371981933915436531796) (lf 5436416017) (lf 5436416017)) (node (lf 206716307161176) (lf 828747002958528520) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1237015) (lf 102260353220619) (lf 999907981276201030) (lf 1237015)) (node (lf 103916399648939) (lf 9371810775139363586092) (lf 103916399648939) (lf 103916399648939)) (node (lf 66526426767385) (lf 1130494775330652172) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162391) (lf 6125012663782550487052) (lf 3162391) (lf 3162391))) (node (node (lf 4228112407) (lf 1035947770123173978) (lf 4228112407) (lf 4228112407)) (node (lf 12953575585) (lf 9150539923744552026166) (lf 12953575585) (lf 12953575585)) (node (lf 6778806339) (lf 1130493676758532122) (lf 6778806339) (lf 6778806339)) (node (lf 3178821) (lf 738671708118220820) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221568645) (lf 3473789) (lf 7453232287984164061210) (lf 13221568645)) (node (lf 90068884532267569981440010) (lf 139646433148952) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13490512009) (lf 9150566950839874437184) (lf 13490512009) (lf 13490512009)) (node (lf 974931) (lf 1130525565012131902) (lf 974931) (lf 974931))) (node (node (lf 1695879) (lf 15301959780) (lf 7969876235535350530084) (lf 1695879)) (node (lf 20669825044) (lf 139652204838996) (lf 20669825044) (lf 20669825044)) (node (lf 48933972254741) (lf 1144050653250650198) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007725) (lf 7453232278088559411208) (lf 1007725) (lf 1007725))) (node (node (lf 819742003734659206) (lf 900825487650652224) (lf 891820483728162884) (lf 819742003734659206)) (node (lf 1564735) (lf 981879282807259180) (lf 1564735) (lf 1564735)) (node (lf 104576584825607806998102042) (lf 1130488178797658132) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3473693) (lf 828752500785184780) (lf 3473693) (lf 3473693))) (node (node (lf 4362346521) (lf 1144042957273284714) (lf 4362346521) (lf 4362346521)) (node (lf 15235326147) (lf 8634112154473037873206) (lf 15235326147) (lf 15235326147)) (node (lf 1603336999258325028) (lf 134702523744288) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3178833) (lf 999900282278887444) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1630343) (lf 128651921014795) (lf 7969732118148251156512) (lf 1630343)) (node (lf 11068532857727317475340) (lf 125355869110316) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14698504387) (lf 981894675970048072) (lf 14698504387) (lf 14698504387)) (node (lf 2023603) (lf 1130525565817438282) (lf 2023603) (lf 2023603))) (node (node (lf 1187977) (lf 1116987274648551468) (lf 909828290939273254) (lf 1187977)) (node (lf 101717107859607) (lf 128658296356966) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232775721031) (lf 9372063008604333998182) (lf 52232775721031) (lf 52232775721031)) (node (lf 140204511772862) (lf 882780299124572168) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 3959644179) (lf 1053952273028038728) (lf 3959644179) (lf 3959644179)) (node (lf 96111964126363120197550110) (lf 9371999926323713490988) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6376087639) (lf 137998642053140) (lf 6376087639) (lf 6376087639)) (node (lf 3309867) (lf 909804097925365772) (lf 3309867) (lf 3309867))) (node (node (lf 2886000675) (lf 17046683672) (lf 2886000675) (lf 2886000675)) (node (lf 117111478853827) (lf 8412616119798322495546) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504007335) (lf 134702523777060) (lf 15504007335) (lf 15504007335)) (node (lf 3440987) (lf 8191327227616722354196) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1138821) (lf 3391851) (lf 7453250300183650320406) (lf 1138821)) (node (lf 94569074278532) (lf 1144016568389681176) (lf 94569074278532) (lf 94569074278532)) (node (lf 56630687883331) (lf 8634112156672061128762) (lf 56630687883331) (lf 56630687883331)) (node (lf 61030076604459) (lf 137999850012710) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1400971) (lf 9328836632) (lf 891800692518862880) (lf 1400971)) (node (lf 1564847) (lf 119859250413626) (lf 1564847) (lf 1564847)) (node (lf 7449747535) (lf 1117009263874195540) (lf 7449747535) (lf 7449747535)) (node (lf 7986798647) (lf 7231790284410349322248) (lf 7986798647) (lf 7986798647))) (node (node (lf 204821) (lf 1035927978913873974) (lf 8191264189316566958122) (lf 204821)) (node (lf 16644571321) (lf 8043618180232095678508) (lf 16644571321) (lf 16644571321)) (node (lf 66526426882121) (lf 1130522262853320712) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293449) (lf 7010429357724455305228) (lf 3293449) (lf 3293449))) (node (node (lf 156132798840852) (lf 119852807929867) (lf 156132798840852) (lf 156132798840852)) (node (lf 9371810785588483047582) (lf 9371810780636921724982) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6376071249) (lf 1103489670912180246) (lf 6376071249) (lf 6376071249)) (node (lf 3211583) (lf 7010483405318030360596) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1409359877) (lf 3408249) (lf 972859988790345750) (lf 1409359877)) (node (lf 1035923583015338118) (lf 1144024264971190296) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120453641) (lf 8634031095177303195712) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030076833839) (lf 138001461477438) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 385055) (lf 12482723851) (lf 855785095276511268) (lf 385055)) (node (lf 417811) (lf 119860189937736) (lf 417811) (lf 417811)) (node (lf 6107603027) (lf 1026940568519524438) (lf 6107603027) (lf 6107603027)) (node (lf 136905775325369) (lf 7305631303900850290696) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 47832446984211) (lf 1026922976333217803) (lf 122058139484240) (lf 47832446984211)) (node (lf 105015911276699) (lf 8412616112101741101100) (lf 105015911276699) (lf 105015911276699)) (node (lf 16644776148) (lf 1103486371706159116) (lf 16644776148) (lf 16644776148)) (node (lf 3293463) (lf 7305604284502109274124) (lf 3293463) (lf 3293463))) (node (node (lf 10805829783) (lf 1117012562409111563) (lf 10805829783) (lf 10805829783)) (node (lf 12953526433) (lf 1053942375477067830) (lf 12953526433) (lf 12953526433)) (node (lf 15369789635) (lf 138001058578458) (lf 15369789635) (lf 15369789635)) (node (lf 3162439) (lf 828753600833699860) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074183301) (lf 3383707) (lf 891813891624452122) (lf 11074183301)) (node (lf 129205167038635) (lf 1035953265466703896) (lf 129205167038635) (lf 129205167038635)) (node (lf 14564270217) (lf 9150611986836148224064) (lf 14564270217) (lf 14564270217)) (node (lf 1007667) (lf 138001863278660) (lf 1007667) (lf 1007667))) (node (node (lf 7600842271574581133446) (lf 16644104312) (lf 8191246171619522560036) (lf 7600842271574581133446)) (node (lf 30239992635415) (lf 15704342614) (lf 30239992635415) (lf 30239992635415)) (node (lf 1531270608053633044) (lf 9371972930014716657754) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007261) (lf 882806691161735176) (lf 2007261) (lf 2007261))) (node (node (lf 18143619768329) (lf 105558888153099) (lf 8191327254005001420868) (lf 18143619768329)) (node (lf 35738356211759) (lf 1144008871808516140) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610245066955) (lf 738671711003901972) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227941) (lf 828753600296828940) (lf 3227941) (lf 3227941))) (node (node (lf 4362346513) (lf 11543085080) (lf 4362346513) (lf 4362346513)) (node (lf 14161633475) (lf 9372062982216054931510) (lf 14161633475) (lf 14161633475)) (node (lf 15369789605) (lf 1130511269347491872) (lf 15369789605) (lf 15369789605)) (node (lf 3375445) (lf 7305793440084505690132) (lf 3375445) (lf 3375445)))) (node (node (node (lf 79791760533807327459983364) (lf 94560952975371) (lf 7453232291282698944544) (lf 79791760533807327459983364)) (node (lf 103915460059301) (lf 139649520484396) (lf 103915460059301) (lf 103915460059301)) (node (lf 129207314768067) (lf 1144024264971305032) (lf 129207314768067) (lf 129207314768067)) (node (lf 1859795) (lf 138003608223824) (lf 1859795) (lf 1859795))) (node (node (lf 1812111379) (lf 837769590141796363) (lf 101166210727974) (lf 1812111379)) (node (lf 105015642742935) (lf 139653681234026) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232641470487) (lf 1130480481410842632) (lf 52232641470487) (lf 52232641470487)) (node (lf 3187075) (lf 8191246156226359771144) (lf 3187075) (lf 3187075))) (node (node (lf 50029859659795) (lf 1144024265575612488) (lf 50029859659795) (lf 50029859659795)) (node (lf 106115691405495) (lf 7822257256844736544822) (lf 106115691405495) (lf 106115691405495)) (node (lf 6376054815) (lf 1103503964429336596) (lf 6376054815) (lf 6376054815)) (node (lf 3522861) (lf 6272568606372032331796) (lf 3522861) (lf 3522861))) (node (node (lf 11476967587) (lf 954857684640038936) (lf 11476967587) (lf 11476967587)) (node (lf 14295834821) (lf 8412670162993851039802) (lf 14295834821) (lf 14295834821)) (node (lf 1108012517094375590) (lf 1130512369127571492) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3318163) (lf 6125039690877872898070) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286725) (lf 3514795) (lf 7969714098252183502870) (lf 286725)) (node (lf 15235080355) (lf 864791188308672536) (lf 15235080355) (lf 15235080355)) (node (lf 14295801989) (lf 1053944574500323386) (lf 14295801989) (lf 14295801989)) (node (lf 16711999689) (lf 134701181157412) (lf 16711999689) (lf 16711999689))) (node (node (lf 900799099506311300) (lf 102258473893899) (lf 882806692772347936) (lf 900799099506311300)) (node (lf 12684992653) (lf 12214517814) (lf 12684992653) (lf 12684992653)) (node (lf 14832672909) (lf 8486529204579442917448) (lf 14832672909) (lf 14832672909)) (node (lf 2007269) (lf 5682227753418909384712) (lf 2007269) (lf 2007269))) (node (node (lf 14161191059) (lf 954863185621057590) (lf 909818389563260966) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 819749695953223724) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151174) (lf 1130488177992351752) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3318163) (lf 999873890375827464) (lf 3318163) (lf 3318163))) (node (node (lf 120409073901723) (lf 1026937272333533268) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911309487) (lf 8633913996089433210934) (lf 105015911309487) (lf 105015911309487)) (node (lf 69825364451407) (lf 1103469879702585366) (lf 69825364451407) (lf 69825364451407)) (node (lf 3506485) (lf 7969669061156398088212) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335431) (lf 3285391) (lf 972878684648833046) (lf 1335431)) (node (lf 125355869642884) (lf 1026926274868150296) (lf 125355869642884) (lf 125355869642884)) (node (lf 98531217821735768159698950) (lf 9372062984415078187066) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 109412288176132714901618730) (lf 1130507971483648042) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 9887652990688889487364) (lf 125351036649483) (lf 909815093041643552) (lf 9887652990688889487364)) (node (lf 1433773) (lf 109964048269376) (lf 1433773) (lf 1433773)) (node (lf 7449731143) (lf 9150566961834990714964) (lf 7449731143) (lf 7449731143)) (node (lf 17114783975) (lf 8191020976244990836744) (lf 17114783975) (lf 17114783975))) (node (node (lf 696341) (lf 864793387331960839) (lf 909834889216999492) (lf 696341)) (node (lf 11585104751532957909034) (lf 7822284272944942678060) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 5973385241) (lf 1103464381473275916) (lf 5973385241) (lf 5973385241)) (node (lf 3326221) (lf 7969660049559096819724) (lf 3326221) (lf 3326221))) (node (node (lf 2214846491) (lf 128651921014870) (lf 2214846491) (lf 2214846491)) (node (lf 175926223028256) (lf 8633977046484216512566) (lf 175926223028256) (lf 175926223028256)) (node (lf 193520355442720) (lf 134700241387542) (lf 193520355442720) (lf 193520355442720)) (node (lf 3350935) (lf 7969714097152671875092) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3539321) (lf 7305631313796454940698) (lf 4630618117)) (node (lf 32438747504683) (lf 1053958868151468056) (lf 32438747504683) (lf 32438747504683)) (node (lf 48933703852041) (lf 1035933474257289280) (lf 48933703852041) (lf 48933703852041)) (node (lf 13503584176538450182190) (lf 134704671424600) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1433745) (lf 14227767303) (lf 101166076510244) (lf 1433745)) (node (lf 12550824099) (lf 139651399532616) (lf 12550824099) (lf 12550824099)) (node (lf 14698586323) (lf 1053967664244621398) (lf 14698586323) (lf 14698586323)) (node (lf 1007723) (lf 6125057697579801018376) (lf 1007723) (lf 1007723))) (node (node (lf 84023517546408279848181766) (lf 1053944576715079738) (lf 7453376422963449479230) (lf 84023517546408279848181766)) (node (lf 9224227824150619963546) (lf 954857684774584364) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 52232909905947) (lf 1130514566540247052) (lf 52232909905947) (lf 52232909905947)) (node (lf 3522841) (lf 828750301761896460) (lf 3522841) (lf 3522841))) (node (node (lf 14966579355) (lf 1117018060974129252) (lf 14966579355) (lf 14966579355)) (node (lf 5033746499) (lf 8634058111277509328950) (lf 5033746499) (lf 5033746499)) (node (lf 15772442787) (lf 137999044706330) (lf 15772442787) (lf 15772442787)) (node (lf 3342663) (lf 7453250299084138692628) (lf 3342663) (lf 3342663)))) (node (node (node (lf 73735) (lf 3539327) (lf 7453376403172240179226) (lf 73735)) (node (lf 8633913991695816810634) (lf 100067101294636) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 12175256455500754599946) (lf 9371999937318829768768) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2023669) (lf 134703462613062) (lf 2023669) (lf 2023669))) (node (node (lf 2214731785) (lf 819749699241558060) (lf 999889284612472868) (lf 2214731785)) (node (lf 11437512784544503578662) (lf 128657491050586) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 121510599237781) (lf 9371999951612480929882) (lf 121510599237781) (lf 121510599237781)) (node (lf 69826975227967) (lf 999900281473581064) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 48929945329673) (lf 1035933476472012864) (lf 999917870841004112) (lf 48929945329673)) (node (lf 34638576148527) (lf 9371927868729675431980) (lf 34638576148527) (lf 34638576148527)) (node (lf 9224371956933029609626) (lf 1103486372243030036) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260711) (lf 101164465651724) (lf 3260711) (lf 3260711))) (node (node (lf 105563922088080) (lf 14227767320) (lf 105563922088080) (lf 105563922088080)) (node (lf 55531042054213) (lf 8486367067296275890234) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029808365639) (lf 137999447359520) (lf 61029808365639) (lf 61029808365639)) (node (lf 3539285) (lf 8191246162823429537812) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 286731) (lf 3424613) (lf 7969732112650693017622) (lf 286731)) (node (lf 1351717) (lf 1026920777309929496) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 8486484160886587736122) (lf 1630279) (lf 1630279)) (node (lf 2040009) (lf 101166210834470) (lf 2040009) (lf 2040009))) (node (node (lf 1138699) (lf 109960223064088) (lf 972878685319921696) (lf 1138699)) (node (lf 4228243499) (lf 128655075131446) (lf 4228243499) (lf 4228243499)) (node (lf 14765605004) (lf 9150620998433449492552) (lf 14765605004) (lf 14765605004)) (node (lf 8121147495) (lf 7453115184498247565320) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013756563) (lf 100061329932299) (lf 8191327237512327004198) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 8633895976193365557292) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973401685) (lf 1130496974085505032) (lf 5973401685) (lf 5973401685)) (node (lf 3514795) (lf 5534689831825006821388) (lf 3514795) (lf 3514795))) (node (node (lf 981886983952621706) (lf 1053958868151468043) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 140200551866527) (lf 7822284278442500816950) (lf 140200551866527) (lf 140200551866527)) (node (lf 140202699612319) (lf 1103473178237517846) (lf 140202699612319) (lf 140202699612319)) (node (lf 3522871) (lf 828747003763834900) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597579) (lf 3359091) (lf 882787995705966614) (lf 1597579)) (node (lf 10847144907794593103878) (lf 1144019866924613656) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1035941177416278150) (lf 8412616123096857378880) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 137454725709994) (lf 909820591472197674) (lf 137454725709994) (lf 137454725709994))) (node (node (lf 774698310208405636) (lf 136348502523928) (lf 999887085589217312) (lf 774698310208405636)) (node (lf 1417361) (lf 125357211287616) (lf 1417361) (lf 1417361)) (node (lf 14966972615) (lf 9150611997831264501844) (lf 14966972615) (lf 14966972615)) (node (lf 2039929) (lf 7969669054559328321544) (lf 2039929) (lf 2039929))) (node (node (lf 116558232961156) (lf 954865381221548043) (lf 909835988728627270) (lf 116558232961156)) (node (lf 105016045559987) (lf 8486367059599694495788) (lf 105016045559987) (lf 105016045559987)) (node (lf 8120901705) (lf 1130491476795719692) (lf 8120901705) (lf 8120901705)) (node (lf 3260687) (lf 5903633720499123699724) (lf 3260687) (lf 3260687))) (node (node (lf 2080595991) (lf 139647037456470) (lf 2080595991) (lf 2080595991)) (node (lf 106115691421857) (lf 8412670160794827784246) (lf 106115691421857) (lf 106115691421857)) (node (lf 1859683) (lf 82471627374614) (lf 1859683) (lf 1859683)) (node (lf 3506497) (lf 7010501419716539875348) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9463472261) (lf 3391869) (lf 828752501724708890) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 125351037157400) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 110514274869385) (lf 8412697187890150195264) (lf 110514274869385) (lf 110514274869385)) (node (lf 110621361574202983892762670) (lf 1130512370872401982) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1695883) (lf 1138774) (lf 7305793448880598712356) (lf 1695883)) (node (lf 20669939748) (lf 126458065109076) (lf 20669939748) (lf 20669939748)) (node (lf 14698569875) (lf 1144040757645852758) (lf 14698569875) (lf 14698569875)) (node (lf 2056427) (lf 738665111048454152) (lf 2056427) (lf 2056427))) (node (node (lf 86871553228934) (lf 1144016568994218042) (lf 8191264200311683235902) (lf 86871553228934)) (node (lf 12685107373) (lf 8634031084182186917932) (lf 12685107373) (lf 12685107373)) (node (lf 12765696389844703002650) (lf 1130525561656688652) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3375389) (lf 7969714092754625363980) (lf 3375389) (lf 3375389))) (node (node (lf 8191210140627843104918) (lf 1117019160485757030) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13356277955) (lf 8634103147273783115830) (lf 13356277955) (lf 13356277955)) (node (lf 59930162274341) (lf 1103473178908606496) (lf 59930162274341) (lf 59930162274341)) (node (lf 3244363) (lf 909828289731313684) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1122439) (lf 119856096296967) (lf 7010501426313609642016) (lf 1122439)) (node (lf 24741897609229) (lf 116559775957036) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198019) (lf 8634031099575349706824) (lf 13893198019) (lf 13893198019)) (node (lf 2056439) (lf 134703462858822) (lf 2056439) (lf 2056439))) (node (node (lf 10805715085) (lf 94567328825388) (lf 855785095410728998) (lf 10805715085)) (node (lf 105015777091751) (lf 128658162139236) (lf 105015777091751) (lf 105015777091751)) (node (lf 9002984002601856041108) (lf 9150639028225121796196) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 14093884496544902398014) (lf 855758701360300040) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10330573015638421438472) (lf 1144019866924613643) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 69823216705567) (lf 9150620983040286703660) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810651) (lf 1130514567077117972) (lf 1810651) (lf 1810651)) (node (lf 3195179) (lf 7453376395475658784780) (lf 3195179) (lf 3195179))) (node (node (lf 2885984291) (lf 15435874328) (lf 2885984291) (lf 2885984291)) (node (lf 11953940565910645915652) (lf 7822320309438543102010) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13208400242012121219142) (lf 1130525562998865952) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3539287) (lf 972858889278717972) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 548899) (lf 3424615) (lf 7969741119849947774998) (lf 548899)) (node (lf 10773348923200854310916) (lf 102260353220632) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 56630151028807) (lf 8486529196882861523002) (lf 56630151028807) (lf 56630151028807)) (node (lf 61030211084331) (lf 1130512369261789222) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 614411) (lf 116557561364504) (lf 7969876233336327274528) (lf 614411)) (node (lf 7449600047) (lf 109963645616186) (lf 7449600047) (lf 7449600047)) (node (lf 5436465227) (lf 1026937269984608340) (lf 5436465227) (lf 5436465227)) (node (lf 8523800663) (lf 5903624711100845686792) (lf 8523800663) (lf 8523800663))) (node (node (lf 1677893651) (lf 981884783653765174) (lf 7969885246033140170794) (lf 1677893651)) (node (lf 136352328261814) (lf 7379535393577343860780) (lf 136352328261814) (lf 136352328261814)) (node (lf 5973401673) (lf 1130512367248523272) (lf 5973401673) (lf 5973401673)) (node (lf 3211529) (lf 6124985642184786214924) (lf 3211529) (lf 3211529))) (node (node (lf 2214813709) (lf 1144030862645379156) (lf 2214813709) (lf 2214813709)) (node (lf 9371810785588751548590) (lf 8486367065097252634678) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1144036915530023070) (lf 134702523662358) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3473723) (lf 6051252713483388846100) (lf 3473723) (lf 3473723)))) (node (node (node (lf 7158066364012550996100) (lf 3539315) (lf 909809593470238742) (lf 7158066364012550996100)) (node (lf 127005875298467) (lf 1035937872303685656) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933166964805) (lf 8043735284817523802176) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693613) (lf 134701583810602) (lf 7315693613) (lf 7315693613))) (node (node (lf 253963) (lf 12214919222) (lf 828755800930730020) (lf 253963)) (node (lf 450611) (lf 139650862661696) (lf 450611) (lf 450611)) (node (lf 1513254010252492816) (lf 9150639019429028773972) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 25233924184) (lf 7453178234893030866952) (lf 25233924184) (lf 25233924184))) (node (node (lf 47830433718291) (lf 981886982408585274) (lf 108864000081990) (lf 47830433718291)) (node (lf 103916399648923) (lf 7822320301741961707564) (lf 103916399648923) (lf 103916399648923)) (node (lf 136903762026697) (lf 1130496974353940492) (lf 136903762026697) (lf 136903762026697)) (node (lf 3211543) (lf 828747003226963980) (lf 3211543) (lf 3211543))) (node (node (lf 6375596055) (lf 1035947770391609434) (lf 6375596055) (lf 6375596055)) (node (lf 12953559225) (lf 9371900852629469298742) (lf 12953559225) (lf 12953559225)) (node (lf 7181492323) (lf 1130494776270176282) (lf 7181492323) (lf 7181492323)) (node (lf 3195205) (lf 7969732111551181389844) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000375941) (lf 3506557) (lf 828755800259641370) (lf 10000375941)) (node (lf 102816082665643) (lf 1026940568519524376) (lf 102816082665643) (lf 102816082665643)) (node (lf 14564270277) (lf 9371927879724791709760) (lf 14564270277) (lf 14564270277)) (node (lf 974899) (lf 134702925987902) (lf 974899) (lf 974899))) (node (node (lf 1433759) (lf 15435874315) (lf 7453376408669798318116) (lf 1433759)) (node (lf 1499191) (lf 14630469718) (lf 1499191) (lf 1499191)) (node (lf 1531272257522516036) (lf 8486529214475047567450) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 25502367852) (lf 7969741112153366380552) (lf 25502367852) (lf 25502367852))) (node (node (lf 18143619768341) (lf 954868683179196480) (lf 7969885260326791331908) (lf 18143619768341)) (node (lf 35738356244535) (lf 1026915279752052780) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610379350219) (lf 1103469879568367636) (lf 122610379350219) (lf 122610379350219)) (node (lf 3490077) (lf 7305649320498383061004) (lf 3490077) (lf 3490077))) (node (node (lf 270361) (lf 1144042956669141003) (lf 270361) (lf 270361)) (node (lf 13624729795) (lf 9371981917422762115126) (lf 13624729795) (lf 13624729795)) (node (lf 13134568224772871192612) (lf 138001058627616) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3211601) (lf 101165002768404) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1122313) (lf 1105944) (lf 738678307201253408) (lf 1122313)) (node (lf 11611234469) (lf 126455380754476) (lf 11611234469) (lf 11611234469)) (node (lf 15772246211) (lf 1026930672914841672) (lf 15772246211) (lf 15772246211)) (node (lf 2056419) (lf 138002266177610) (lf 2056419) (lf 2056419))) (node (node (lf 1319057) (lf 1116987273641295883) (lf 101166210482214) (lf 1319057)) (node (lf 135802102669479) (lf 136354877866086) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232775720983) (lf 9372063010803357253738) (lf 52232775720983) (lf 52232775720983)) (node (lf 1148555360443547838) (lf 7969876220142187741192) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 6107127827) (lf 1053952271081603083) (lf 6107127827) (lf 6107127827)) (node (lf 96114251527134608856825886) (lf 9372062976718496792620) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 8523604059) (lf 1103500665894404116) (lf 8523604059) (lf 8523604059)) (node (lf 3326251) (lf 972854491232206860) (lf 3326251) (lf 3326251))) (node (node (lf 3422871587) (lf 837764092583575576) (lf 3422871587) (lf 3422871587)) (node (lf 14295802051) (lf 9150485882748046737466) (lf 14295802051) (lf 14295802051)) (node (lf 16577781959) (lf 138001058660388) (lf 16577781959) (lf 16577781959)) (node (lf 3490139) (lf 828747003898052630) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204357) (lf 3441003) (lf 882806692101259286) (lf 1204357)) (node (lf 125355869642914) (lf 900825483422728216) (lf 125355869642914) (lf 125355869642914)) (node (lf 98530627489893313900199942) (lf 9150620990736868098106) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 58830516477995) (lf 1130525563401519142) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1663115) (lf 119855827861528) (lf 7969885240535582031904) (lf 1663115)) (node (lf 11745452199) (lf 125356808634426) (lf 11745452199) (lf 11745452199)) (node (lf 5302214727) (lf 1144030862041071700) (lf 5302214727) (lf 5302214727)) (node (lf 7986667575) (lf 7305577260705321746440) (lf 7986667575) (lf 7986667575))) (node (node (lf 5704458261) (lf 1053942377423388726) (lf 909831590682116158) (lf 5704458261)) (node (lf 1531963) (lf 8633913990591875072044) (lf 1531963) (lf 1531963)) (node (lf 48934106505241) (lf 1130525561388253192) (lf 48934106505241) (lf 48934106505241)) (node (lf 3326217) (lf 7231790286609372577804) (lf 3326217) (lf 3326217))) (node (node (lf 156132798840844) (lf 119856096297046) (lf 156132798840844) (lf 156132798840844)) (node (lf 9371806279240076607646) (lf 900819986804178998) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6376071201) (lf 1130511268676403222) (lf 6376071201) (lf 6376071201)) (node (lf 3244351) (lf 7231844334202947633172) (lf 3244351) (lf 3244351)))) (node (node (node (lf 2483101701) (lf 3424633) (lf 999881586957221910) (lf 2483101701)) (node (lf 1035927981061849222) (lf 116554004594712) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933166964745) (lf 9150539929242110165056) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826438324303) (lf 138001998348358) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 81605370723245044590002182) (lf 12483387450) (lf 891813892295540772) (lf 81605370723245044590002182)) (node (lf 3959873587) (lf 125357748158536) (lf 3959873587) (lf 3959873587)) (node (lf 6107619411) (lf 1053962166686400598) (lf 6107619411) (lf 6107619411)) (node (lf 16711884985) (lf 7453205256490795139080) (lf 16711884985) (lf 16711884985))) (node (node (lf 47832447049751) (lf 1035930177937129530) (lf 12348932176) (lf 47832447049751)) (node (lf 105015911211163) (lf 8486403088396713525292) (lf 105015911211163) (lf 105015911211163)) (node (lf 136354006204616) (lf 1130507969470382092) (lf 136354006204616) (lf 136354006204616)) (node (lf 3326231) (lf 7453178237092054122508) (lf 3326231) (lf 3326231))) (node (node (lf 12819112095) (lf 1144034161180262490) (lf 12819112095) (lf 12819112095)) (node (lf 869299194305118368) (lf 1116992771199778870) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15369789603) (lf 1130507970409906202) (lf 15369789603) (lf 15369789603)) (node (lf 3211591) (lf 7453232284685629177876) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221666949) (lf 3408255) (lf 909828290133966874) (lf 13221666949)) (node (lf 129205167055019) (lf 1144039658134208536) (lf 129205167055019) (lf 129205167055019)) (node (lf 972888033719779464) (lf 9371972915721065496640) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 811091) (lf 1130525565414785092) (lf 811091) (lf 811091))) (node (node (lf 1187857) (lf 16643981323) (lf 7969903257133114802212) (lf 1187857)) (node (lf 34638307581975) (lf 16643981398) (lf 34638307581975) (lf 34638307581975)) (node (lf 1531272257522401300) (lf 8634112174264247173210) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2007229) (lf 891813890416492552) (lf 2007229) (lf 2007229))) (node (node (lf 48930482233367) (lf 981890280943468608) (lf 972886377069412422) (lf 48930482233367)) (node (lf 35738356211743) (lf 8412697176895033917484) (lf 35738356211743) (lf 35738356211743)) (node (lf 122610245066907) (lf 1103473178103300116) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309861) (lf 7453232280287582666764) (lf 3309861) (lf 3309861))) (node (node (lf 105563922088080) (lf 12214255640) (lf 105563922088080) (lf 105563922088080)) (node (lf 15235375299) (lf 7379562422871689527354) (lf 15235375299) (lf 15235375299)) (node (lf 125909316706469) (lf 891800695404544032) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391829) (lf 882786896194338836) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9740205138888510980100) (lf 94567328481304) (lf 747685504442744864) (lf 9740205138888510980100)) (node (lf 95119232770189) (lf 102266795671606) (lf 95119232770189) (lf 95119232770189)) (node (lf 8634058124478159274122) (lf 8412697192288196706376) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1859763) (lf 16845226064) (lf 1859763) (lf 1859763))) (node (node (lf 1812127763) (lf 837769595577647158) (lf 7453340380972290916390) (lf 1812127763)) (node (lf 135802505322663) (lf 139654620758136) (lf 135802505322663) (lf 135802505322663)) (node (lf 47834326425623) (lf 1103463281693196296) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195139) (lf 909801896888844296) (lf 3195139) (lf 3195139))) (node (node (lf 50031738740763) (lf 116557292945492) (lf 50031738740763) (lf 50031738740763)) (node (lf 140200686117051) (lf 837769592020877366) (lf 140200686117051) (lf 140200686117051)) (node (lf 8523604047) (lf 999880489391865876) (lf 8523604047) (lf 8523604047)) (node (lf 3375413) (lf 828744804740546580) (lf 3375413) (lf 3375413))) (node (node (lf 12013838499) (lf 94563771711512) (lf 12013838499) (lf 12013838499)) (node (lf 15369576645) (lf 8634031091878768312378) (lf 15369576645) (lf 15369576645)) (node (lf 1892581) (lf 1130514568150859812) (lf 1892581) (lf 1892581)) (node (lf 3375457) (lf 6272613643467817746454) (lf 3375457) (lf 3375457)))))))
set_option maxRecDepth 524288 in
private def p39221 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x399297ac6d10d9e36dc6e285ed23a6370a8c3c6650dae461c41747138e261bba979c71324614bc673492e91cf94b6604a806b03ea4b6412792ef8ec64bb6425876ea57b4af43b252eb80d64b62974c4af25a94b9e39488490e414ade04c804f015d1bf601d870700fe08bc38a80170dfa1ef421047618946129c732470b8f8e02fc38587328e0f1d843b486fd0e0e1c543e292b68e071c0c972c72d017d4b8e05f87290e5a1bf438187150f824ade95b807ea5c320e43e052df8ec24b6296ec06b00da385a96dc1eb04d54b660fa822ea5af0f1c2818426a5ab1b44366859aa5a717b421052d1806209aa967c61d078e1524236525f8136497a966d1d31cd94b2e39c8140a51303e407f92891b714b2607f92baa58f01ec0028140a58b014404252c3a57e02fa95dd2bb017d4b0641c8738a57f1ce495ec8390e594aee39792b9a382050295bc00908414ad604980951b714ace04c9258a563212439a52af80e60212956c069007e039c0ae92ab80f64aa605f925da4ba1c52953c50302914a7e413874ca523084c5774dfb9bf6342c21c8dfc844f089c9368e4aa4eb1794213526d8da61b341d882ef072d089e11392a71c12388c0f6806b24ea026494f92910da61b3414e827b1c72025414692a924da0e7c1cd82d7076208b43b2883924a61cb406e8495017d49b6948927504f638e4146809500d61b4c36681cd1d06495c05f872d0e061d9493082d724d94aa693a92931be24a7c0738d21009e4682936d26d072d4a9e93a8285252149ee93d8760a54b06bc0a052a190921d8293acd51252637c493a81c525414a8e4258748a543065c6e5529fa5221b4c36680c5018e0aac1cd529d8da21b3c36691d3090639c47318e7f078610d494b8e83253712b42cd529990921ef294bc49900da06cc05f872d0e061f042ba841ea52b212c3955293837e1b4c366829d076a0e6a948d2911c95496e92d819701323542929c67b0cde01c4039830b24a54a4636986cd053a0ec41cd928f818a0aca946c6d30d9a06fc1d9839aa51703b40425289838a490a943c059015d4a16080814ca5071cec940c8270ecd49fe0a0807b24fb1cd493dc8490e2949e636986cf24c7027493151b1813e46c293bc7070ed149d636986cd24da49ce14e839aa4e3013c042526f90be2076428881ca4db0ec4725526b85e20532934c769017e1c1c398525f8da61b4492f52638542099a113d2631be249a46e581af1b6249ac725421f843e0084113526b8da61b3417883b3072d49a60d292678da61b44932c09b031d498e0d286d30da2069c0d48dcb1b62026c92f526183ea08b292fc109032549764248728a4b706540cb8d831aa2496602b80aea4af1b4436784a50942495673891d31ced494e36986cd01a2034c1cf525183f608ea927c4e9025d49368c086b0a49701d41e7842ca493008c01a821ca48f1a54376871390b61c4c426c84d0dad49160798084a4871b4c36892418136064a91fc4af0b350e6634686b2872f0e6406b8396a47b03641cd478f8d120ff42b884ea8e231c443c7523b840a081c341523989b21f9435a870f8e1e211291bc1d70b4d48d634786b0a46705e40ce52318d1a485a917c2d1245b20f43c0c8510f011c3641f870d0f5a0e8a915c6fd0faa12da914c69b0832141a913c1cd0736489606d8598a4471a9434283110d81488634c86eea43f076c1d2521d8f521e2e42e878aa4371f7c4288800a43307641d252178d8a1bba3c1c783074a1c343d6521585a246e636b91b90f05484e2b786e2a2cb145c20c9164a42304ec174483390661992907c7530fc321043f047f18fe221743a7520d8d9a1a8437a47458e1e1d12905c7f7100e1e62904c7dd240f21743f852058fe2217441d520381ee0aca900c54f0cca1fd44208832a3ff141c3ee87e990ba1fa28fed1f50d0547ee3a991f990821e0a8fbc2b1055203728fac031006617228f9c69f0a3604ec28451f18542098a8f7c29f04c947b62b88405091147ae2b78479091147a62d291e7907e210440151e58a22478e25d84d6a3c307fc0fe91cea3bf0d148e7809d03fa0a84132427d83fa09f413151dd895e469a8edc37f0689476603791d781ea02128eac1050251474e04f84ab07ae11fa8e8c10102510d26369834f0691473e3698348a39b03140648592a3971b348e4c3510dc5471e06480d903c1471603a8428810f01bc0798086a3871f0c8e0c8270e7546fe21591bd8be617dc34145d98bb246ee36b880f2373210442951b783fe080434151b580ea12ac21451b3813e1b3c68f91b1895a11fa8d7c6bf0a8546b607991ab837a077a8d4c10709a13f9e7fa8f8909f23f9a8d3c1c10b25469607981bd03c1468e07991a180de021222cc0f300de116404341e9818603440f241e383d203140f1519f8d0a1a84360519d81ae07928cdc6cd0d9e1b4c612519980de03d4044519780de465622d8088a32734642a48d1e8b2b07040f045918b2a03642c851918dae0e8c42788510f55463e349918d8a661ad28c5c54d23131b5c3f8918790ba21328c2c20304c5460e35985d3107a2036428880ca30320ec8bfc85d10b545f634885210d6945ee088818ca2f31a4c35a51778992132c01b51758d960afc1ab8326a2e7080c14f8242a2e31b242ba84bf0a9945be28c852f185545b628c852f173d45ae62585171865) (ReplayFast.packedGroup 6 0x11fc6fe83c107a2140c6fd841ea4eb036406b80d101961b443678e5123a611fc72780350782140c93a8242a7270b5c06b80d101961b4436993930475494606b80d124a14e0621c8420a657497c0e38dab278a07146cd82291b264e646ca828f0376362c07381a500ce025405f87310ffa20a40b886ef01b2035c06880cb0da21b3c6d8861d1b4a11fc01a92db264f179411e52db8dd21932963c47f00660642114c229279149fe06b80cb0d9e1b4c930822d25b6374a6adc067258e1ff43b4822d0026001c93f4229a64e06ec0e381a501ae032c03386cf0da64e041498d5b045237bc0ae92c70ffa1da4930822d25b638d2963c0670e3a1cf49634d5ba7020a4c99381bb034a035c03380e701c234bc99593a91ab6374c0ac80fb24c24a0c0a053d98952495a114d32724be071433d866f04520c3c36693d90aee2a4a95ed2bd04654f66993925f038a19ec3378229061e1b445445381a64e07140dd81a50196019c36886d32652376c073815d00f61c54424873527014f5e36886cd0da62f2c1ad8b80a7ab378c8e98de0a7a71cbc9e8c8270f414f3e07380e91bcd4f360d280cb00ce1b44369815d27034e040a05327a64e4f229e5c3a104da0aca9e4d25f038e36ac9e281c51b360a4c0dd8d8b01ce069403380d7279202fc39488490e2a4cac6a9803d02c601ea9e4c095012236549e3d3a91a514f1636886cf094212946d291d31b454c9e0dd81c501ae032c03386d10d9e1b4c16f93291bb6039c0ae807b0e2a21243948735264e0a3471393c3a72609aa993c1c50376376c0ae80e7038e39540d280670da21b3c9938d6901f6050c2818e4f23a6394404b84a1017d4c9e0659326a7830a340fa80950e5e1d9c05f82350c76495c74153bf8d9a1b4c14e93308e974b043a55295803202fc94a86fea77b1ff43ba53bb85e24d229dcc10127654ede02e91d0a7634ec46e5426983fa09a29dac07102a14ece03881cb029d4ec61918e38a75701c408093aa8f7320e43dc53af820249aa9d6c071275706f40a747c78f4e1f1a9d4c0990d9e1b4c13d8266a74f474418753a5a5ce02fa9d1c05904fe4e860fe821ca73f212c9cec72b017d4e6e073932d1ba14e6604e9364a72f4d9c1d4539581e20aca134c6cf0da6027413b8268a6fb05649be5393806206429c8c6af06314e3e0cb8d28a71b03fc0a0538b897e15d42a753878d9a1b4c9c3538980e64d329c3c1c524e54e1604a824c831f026c36886d305360acc062818ea6ab026c36886d326a94e0e1ad83a2a6cb1b3c3699364a70303e40c8479390a21e4a9bfc8270ee54df60b18d8aa6f74cac6ad537980de0144922537787324dd615c922ea6e701bc02891d68e4f1f6c3d38726a6e30f3c214536f80ba04a29b6c7750ffa1c929b5c0f1050a0aca9b4c09901e20a149435367907e1eb29b2c203053e09aa9b1c11d024e291a9b0c7fd0e094d7e6d586e91b614d7614d823aa6b71acc9acc6d7107a2144427525d817e497403e5357810a4d5600f8190a6a71afc18c5351818a0344962534f80e204040a8470f8e1e1f929a6c29b24a14d2e8f385a6a6931b3436983b1072d4d1e2fd8240a683217c3f9c8510fe51e4696087708ddf1b4c36786ef15421e4455986cd15fa0d6c0e883a526821eaa3c8c6ef0f224d1c6df83b31b794d1e37786d10d9e236c36993468f231e4409a86ef0d9e1b4c55086cd15fa19ec337835506d62a3c1de8308a68f06ec0c7483f908220fa9a2c731017d46366df925f1b351e4636786d315420ae43c8934705a11e469a286cf0d9a2bf43698aa105721b0c3bf885d0f220ca41ad8ab3264a2a3c3c487b3108e0c4457d89f10d1a4632377c6cf0da62a843668afd0db61bbc1aa835b06d62acc54783bf06222bec4f8868d05724d2416887890f66211c8c653498d9e4d1e08e89f0a68b3664990d25f1b791bbe36786d315421b4457386cd15fa1b0c56e86970b0a1bbc42f88510f264c823efc8510fbd4d06428879326814d0e15c82d0a6831b3c3698aa10d864c8299fc47f1ca14cee1358e26a6730e8436786d326764ce48cd533d80d61b3c3699261045a4b6c6dc533b8d9a1b3c99d835706d6319a99dc6cd0d9e2f6c1ad8b98a6730d845c353378d2e15ec377533585720b3a999ce5109463962997c09b0d9e1b4c9975331838a0e7a997c26904ce00c406b9242a65b06ec933525f8386497a995c09b264f1b443699326a653026c36886d3007a35a4993c10303214c9615f836b06514c8e07792b2a6430ae4194485b90ba216c918531f85720ca43c8885d10761aca953cdb90c3a37128c9d1931a0d4a260348e351c564a240db92a6a60b12942509304a61f1b3436981c905e20e7a95bc0ed256d496606280cb24b135569878d551a4a06546954d558336065c6aa526b80e2072493552f9a5f236140d38d8aa5734ae4035872f0ece02fc3218234a63b093c98dc0bf252a1dba3b6c8490ed94c6636886cf1c62474c715531790721d9298acd951ac2343c989c15902814c460df83b301e6077a987cd2f1ab606646d9530d83924c2e17893088e3320e438c530980e2054a983c6d10d9e34648e98d16a60b386c8e98e16a60701a405f92bf02914c0642e8790a5ff1b4436792fda3a639a297dd22d0d654be60d481af1b654a3636986cd0cf619bc0df928d06160e7a97bce1b0bda)) (q (ReplayFast.packedGroup 6 0x1f3423544638e6a08a46c2809301b2032c03386d10d9e474c23f8da30066008c1e083d10bda367c020843908421ef43df884910961ed437f83eb0032134c07e812b1aa5108e1cb81cb1b2607346cd81c11b1619ec337830f08464ce499d8db10e6a08a46c280930526039c0d280670b121da43fe8731017e118c24e84a725fe36922c4c2930d9a1b4c116835706c22a92211c3970396364c39a82291b0a024c0e68d9b052607046c580e7034a019c36886cf0b1208bc6d885ed1b46474c6d284a3017e1cac425876f08463654191861d04a91cd606b80cb0d9e1b4c0f581f504d636522c4c1cb072e07046c580e7045236140498d93039a366c14981a500ce1da43fe8731017e1d9441c879f0ee2108c6ca81f506460ddc12a863f1b61108e11481cb1b0a07046c580d727524e3a1cbc1a501ae019c33d866f026a108c39a9281072e0d5414982df061e4cf42c480e11b66070493f8d2f0eca4ea441c8dd30f3e4dea6d9c2df026a4f0407f82df0526035c06580670d9e1b4c6d983231bee08b40f581ed04d64df26fbc1a50ed21d943fe88390e7a1e7c0a4857b06f1162616f933d01fe024c1498355026a08a40d2806727a6073c9e08df703da08b43b487650ffa20e4398873d0f3e02fc0a4858906f14f4e0d282df05264cf40498067038249fc3b487fd0e6202fc6f886d10d9e128c25393d4a7830d5411486d3039e39241de8d3b02f22de29a4d3d3017d4cf61498229034a035c06593c1267a1d9441c879f06f21ba46e54df79b660c8c6fb83bd02f234ea6fbce2504d237da6d9c6d10da64d245c04397872e108c6ed8735026a035c9f293e1250238f41de8e59045236fc0499305034a035c03386d10d9e0a542548db3045e1da43fe87310f8a02fc9eb80e11ca234fc2a493a918a618747134db38da21b3c2f68e4f23a639442a48aac872f035c09a842327ca4f84114928d1b660e5c1d88dd6a503108c09a822901ae4f7c9f292811b7e4a346d953e5838207346ed528181ae04d421193df27c20e8439a80d901961b6436886cf0da60e5c94093050126069406c80d100ce1b443678e5301d2126c05f87290e561cb4424884b10721c543e68765045e179472c85ed1c9e474c728854908ce0f0400493e3885610cc03f53d781b2032c36886cf23a611fc72783c10a061294213483190a220c43325281851a389c13593a9006a11fc247439781fe1cd4211813501ae019c36c86cd0da64a341cb82d725024f5c1468dd32752123a9ebc06701fe4a046f184a1012606949eb5281834a036406b80cb0da21b3c36991d308fe378401a850304d605246e9873b051a4a0493053e19caa4a346f753df8e6a04d433d866f06aa0b7c1878a938d9a1b4c549835b14fd4f76136824ca7af379c07480bf0e5a20e43b2927ea78337240e08db2a6931b343698b8b0b0a2dfa39ac423026a08a406c80d701961b4433d866f0d9a1b3c3698db71ba24a340e0830f1c26387c39a933b0a92386c8e9847f1c2e00d4281826b1c160c8c5bf836118154cee36886cd0da64f5c1ab836118291cd62118dd10382387c06b8135251a384c33d866f061e08a46db80d901961b4436786d30e6a382c1358267006a11fc70d8549055a34ee36886cd0da62e4c62b836b17c91cd62118dd10382387c06b8135251a384c1148db70da21b3436983230e6a2fb45f2858517c51cd62118dd1077a3842211d33b0846073470f85a11c39108e21182d7039a4d2472485a11c89108e11487351b7a0ec42114735834a05740738067271a1cd40cb884908461c5492883b11a75494603392509a7734ec9b48df6a6fb34dc9b48df2a6f70c8c1ba533b8452074409a81cf26571b443668590a60b035c06586cf0da607ac0fa933aa58f394c21980d901a210f42218e4f26e23932928c03f00f5108e211815d01ce08a40d28d5b052a372a211c06702ba06949c6873510921c5407384231ab601ec14a803f0c7538560cb8d368c7738e41348e088847019c0ae81a5271a1cec41387730ece1cbc04980e7018a035c0fa828d017e08d4159826d049e09349e0863b0646073472c422981ae032c36886cf0da6071c11484231c2a387a211c1bb2732494496393d908454b1e04a8dd30b4238ca211d399037607140d28067260a389c6e980e7258e108c05f52c7a7324f22211d32b03764e646e98423258d4c1699581bb24be4c149be815d26f54c169828423265607140d280cb00ce1b44369819101f2050439d88270e5e02fc9e6c28f27870a4472c530583764f3a928d39908464cac0dd81c7038a06940338e551bde38d40738095051e494405f92c78e5a20e439c93cca4a3071c06c80cb0da21b3c369939b258e39d2211d32b045206ec0e381c5034a036406b80d10196019c36886cf05ae4c1470f8e551bde4e64073815d1c6a025414792511c0a00fc0f792ad00f61c5442487bd0df64e6c73a91d308fe39b401a83c107a2090c00c8e5f0bca04f421c8422a737128c74153938c3a39d2982c22901ae032c36886cf0da64e4c70ace152786382a70ac229260a0714709939b02e21bbc0d28067012a0a3c05f872d10721f0470a93db9c3618747114e1584524c1499580d90196019c36886cf23a611fc70b83c107a2140c20f84391c294c1636886cf26094f2614b8e389bf70364065806700ee1b443678dff23a6) (q (ReplayFast.packedGroup 6 0x35446fb8d289bbb4e6499f9369269a4e046a882d71aa71ba41bd4d418d9a1b4c05081992702360c6fb8d5285c7034406b80c5034a05441149399256a4cf499f8067017e35ac69b81bd03824f149c7872d10721f04395884b0ede0d5406c80cb0db21b443678ddd05c64f746fd826d24b235049e4848e9bf708a40a89399256a093412881ef1c12381430e8dfa85c71b6c06880d702a20d541149399256a4cf40d28067267e02fc6b58d37037a37740508289018a07049e2938f05c610cc21f843d1cf63974274853a85c708a40a89399256a4cf40d28067267e02fc6b58d370e5e209c3d0872d10721f0406280d701a2078c9e083a10bca0ddc212858505c54f1636686d31c7236546fb8e349bbb19ec33781fb269a08f418483bd0c060c726b5d33d02a208a406c80d701a2032c36886cf26fa11fc99383d11b8134de114815127324ad499e81a500ce4cfc05f872b10961dbc3a480c501ae03440658ddd1a6e35546b08323271e060400980fd049a35ac136805b015d35866e981951ac134de6ee822902a24e6495a933d034a019c99f80bf0e56212c3b78749018a032c69b8323278e06049e9801500264f2c126826d015e4f1421e8d4a9a6f08a40a89399256a4cf40d28067267e02fc39488490e2a38cc6e9843d032e34dc9b48df3007e075c03e42db8c2e186c16d4ddd8da21b342c88ddca7bb36546948d8d24b24f5e0f793dca7ab019c0ae8142a7a7065c6e98dcd03de09bc1264ddd845205e41aa81cf1bba06540cb93d31aea16846c053d3820204a49e5c15127324cfc99e8229256a069406280d701a2017c02b8d37271e35026eec15127324cfc1aa933d04524ad40d280d9018a035c06880cb0da21b3c6f88dd31bde4e3c2318ddd27930f4423f53c782a208a406b80d103f64da411e8d5500ba17fc11153c5845205449cc92b5267a0694033933f017e1cbc41387a10e5a20e43e080c501ae034421085e52783090415982d707420dd29c7c067017e1cbc41387a10e5a20e43e0872b10961dbc21c83c30842179411e824103d60b5c12693cb06e94e066c081991a9d4df60a8939904524d4e37792a71b9511b630e846c9c2b05449cc8dd3045238546dc533f851e4f22993c72d10721f041e0803500ce10e49938420a67b129c24c8e7e85c7019c36886cd08420f1c2c882e28f7b48ac3de5339a7ca39540df8deea5c749b472452d38e321f62966c61d08d111961478323002a005c0c0846504a94b2e01a823a9bef140c3748c0a8a0b019c97142e381b2032c03386d10d9e39d48e9847f1cda0f041e88df685b70b8c16d918689fb1ba407f85490c3218540c0858b0642141427e9186a51b474c73a5275802e11a21cbc1a5072e02fc39688390f821b443678e5124ea474c16b8e4f0a064c0a940c1512732389c11492b501b2032c03386d10d9e00fc0f78019049e0f0430e933ea4ff20e4965525782ba4e323b0c7611ce2127c73b4e819caa072c6cd4e5f8e5202fa39ac5ff043d0e5e36886cf0942129472891d31c9d05461cb81c902a2108e2118295052e384a211ce23052639620a8c735072e06f40e484230452069406b80cb00ce1b3c36981511c46372c6f88e591d06495c04980bf0e521cb442488390e2a1d9472f8e3904d607ac0fe8e0924a208b40b482d71c964d4c7404e5f8452372c04981a500ce495c05f872b10961dbc062832303ea3616126826d24b5054639a83970392108c11486d10d9e054470f8e551b92361471a83231cbe128c2539269a59a39d272fcd851c6a07d41148dc90126069406c80cb00ce1b4436780bf0e561cb442588390ede1f0412a861d1cea474c23f8e6d07820f442f68df7a702397a6c2c2291b92024c0d280d901ae034406580670da21b3c369826b006a07ac0fe847f1c0a39d401f84a30b1202fc2f285ed0e5239b44248d3082a312a439a8229034a036406580670da21b3c0a886ef1b6e361495a8db9254e02fc30e91d308fe1cb497a8dc307820f4441c8dc10f824e026c2c229034a036406b80d10196019c36786d304d64ea401a81eb1a56024401d80bf0b121ca42f285ed1092370c698c71527c505462548735072e06f40d280d701a2032c03386cf0da6024c05f872d10721d946c28d311ba2374c135803124fe0b5c0a84d3189521cd40d28067012602fc6c2872910921c5439a85a11c66035c9d4826903ae065c9288d309b671b443668e271c621ba42a48ce29b0b1cd46c24d9f8bda4e026c2c0cb01b21b443678397039206f425481a500ce024c05f872b10961f3439788270f42361423f83c123a61cb441c87c11b3e37446f38de1087a4b4a6cfc397039212a40d28067012602fc39788270f42362c374832303b20dda6c5c5a11ca5361604984a9034a0b8472885491a5f187423542e18da21b0c36686cf0da61ba41918c1506f630942a485470c36185c70d82d985c20b648c344638da21b3c36984631bb51ed630e8c108e6b0e5c0de93ce88c7378c191861d0a9230421cbc423072e08a40d280d70196019c36786d31b0a364c6d580930e6a4f142318d9504d600d46d882950f6a162407093c68f6b036406885e50bda10c46d14589a4d208ba231c3971b620e5c6c9828d084636ac9e282291b0a024c0d280d700ce1b4436686cf08c636942a4861d19ce1ba46cd928d1b16039c05f872b1096) (ReplayFast.packedGroup 6 0x7f414982291c0905de0bb80be9cbb47dc1d892529bef126c69bc067087a15d421244638db2123a171c09301d210f494b4229817e00fc0bbc72d0e3201fa0a8c22902ee03a46e3817701d21b4436786d305c606fc0e0846325fe37dc0a88d371caa39d474183230f6934de0a88df702ee03a423192ff05c606fc36886cd0d9e1b4c72e8c11182a496c3748d36a4b705dc0748e7e9cbb0b8c0df817701d205441918e5282a305440bb80e91bf74e647194df788c605dc07492ff1ce60b8c2a4817701d2070473e4df39d06140c6d84d6b8da21b347138d951c6a38e428186e91985118e17181c1037a06fc0bb80e902a24e647198da91ca60c8c73f8e7d0d9a1b4c6fb42e3a79e05de11486d10d9e0b8c0bb8dc323a64df20bbc2e3045205449cc92b5034a019c0bb8463037a06fc0e08e151ad602fc395872f1096209c3a4876f0f9a1fec36786d11bf6474c72e8d411be603fc0c08323250135066d88d411cb1397636886c30d9a1b3c71393191b2a38d471c86e909fa339a6fdcda31c56393c6a0c0ff06460602231d25b039a05dc17186d10d9a1b3c36984631a8239748e9933306463054608863f1bf539767388761093a4bfa6a0c46302a20b8c92d81cd1c2a072c0bb822927324ad40d280c500ce1b4436780bf0e521cac424884b0e2a1d243b787cd1cba35048e98df301fe06041918ddb1ca24b1c0ae846d001201f26f9cd9b1b4a11942364d419c9e0c8c6a0446382a20b8c92d81cd1c2a072c9cc8df308c5496e0a8939924b63854113829124da389292dc15105c635ac0bb822927324ad40d28067017e496c93681c9044e4cf49938dd70d9e1b448e9822902a24e6495a81a500ce02fc395884b0f9a1ca4424871502ee36640ae934d08da39029a6c0d901a2019c1e08009085210cc03e533d85c638fa993c151259f4e64712525b8e56212c3e6876f0e924ad492d52cd88ce4c6292dc1a5018a1b4436787331cba496c72792cba3a64a066978e50a4b71b4436686cf0da60c8c6a08c151822474c8cdc6e9272539766f88e5924b60c8c136818100260932399c6d10d9a389c6e98e351c721ba40eb8a5a85b71ccc05f417785c608a40a89399256a069406c80d701a2032c03386d10d9e05dc0de81bf03821cec70a83971ad602fc395872f1096209c3a4876f0f9a1e8472e91d31cf6495419186c31a8e39d42a386e923360b6c1bd52559b5615246d24e7b9d0615246944e5da7320e5c19186d10d9e39c473685490dd239941bd847f05ae4b2a70ad3cd27324cfc7134dfd886610a26fdcd29092e39fa6f9d319094638e26eed33f1cf505de99581769a8f11949664d419bc206540cb8d6d1a8a4da492c93d71bf9118e114815127324ad40d28dd31b2a38549b492ad1be505de114815127324ad41718d6b034a019c1cb8463039e089c14880bf0e56212c3b786d10d9e05e40bb8d411cd905de0bc822902a24e6495a82e31ad60694033839708c6073c1138291017e1cb441c87390f821cac425876f0da21b3c2a4817723a6378c6d28195032e35bc6a3936924b209b46fd417782ee06946f08da30aea4f52231c2e308c635ae36886cf27b239b49cd928c88c705449cc82e3072e072439d828f064608a495a81a500ce1b4436780bf0e561cbc42588270ede1e842318e6d1d0635066f791d3032a065c73a8d811a9e187492c826d04a1118e39d828f06461b4436785491a521ba41bb8d411bc2474c2314d418d9a1b4c0ea8a1c9a531b4436792548e771b443678e4f1caa474c2a48e50872f4c642a48e3485c708a40a89399256a0694033933d05c6372c6dc8d6b052202fa171c2e302a24e6436886cf0da60e5c39d8c111a5207347138e591bba34de30e8e509a531b4494083970d9e1b4c39d8c110d9a305472e8229039e089c31c8c0f1a82181407f8bf3087a36a239dd2811cba4cf40bb8d29039a1cec69b52819cba0b8c0a893990da21b3c0e881bf2672389c72c8ddd1b36140c728861d0a9232fa73dd3c31c4d1cee0a893990452069406c80cb00ce1b4436781cf044e0a446e98d951c6a140c2a493d51c621cec23f882707820f443e1841f087238a272ec2e3267a08a40a89399256a0694033813503923a047138e59052202fc395884b0f9a37749678e509bbb08a40a89399256a4cf40d2806705c639647138291017e036406b80d101961b443678d8d88fe4c9c1e88e4c872f0b8c114815127324ad403386d10d9e05e40ba8d4103a206f40df93391b36389c72c8503052232fc30e83969a8334a40e68d29044e07240a893990da21b343678d370522365471a8503197e19046614d379a5207240a8926d267a08a49cc92b5034a019c05f872d10721ce46eb8d9927aa140c7244d2985c64cf4114815127324ad40d280671c4e39646ed8291032a065c05f8d691a7e1cac9b49259109637e413686ff0ede4a02171d33d045205449cc92b5034a019c99f80bf0e561cbc42588270e921fec6b58d37037a0704171858ba56a1b4436686d30b1630540c080ff26bd162e9d883231b2a38d437485030b150b8e114815127324ad499e81a500ce4cfc05f8d6b1a6e07040de872f104e1e8439688390f821cac425876f01a205e49e282e31a8237746948e5d04da09346fd81ef1b19397606c80c501961b6436886cf015e008c02d847f091134a636686d32702)))) (q (q (ReplayFast.packedGroup 6 0x39cc73f861d2511352e6a58df71c65351e3a4876f0f9a351a944c40f0cee19bc36786d325123872171c1b101260b8a30bc4af1ce10f263b78093002e0f2412a86172315351e0d880931a8d0b6699582d8a5ff054496a52e380ce4bfa72cc297012606c403380bf0e5a20e43e081510da21b347188e0b1cb248fc7154e598bda4a047194d31a47e39c231dc72d10721d9471c809d26ca388c1aa842302a2019c36786d30c760a640f6826b045a009c01882d705be05346d8473b85be356a171c0ff05be4c0a16cc6d10d9e0b6417191d31cda34c49718d4f1caa1cec7418e590522129c049806703ea4bfe2f685889a9f4b8c04981b10d9e1b448e992ff1d0639b4253829100ce02fc39488490faa12dc73e4d3185b23a0c36786d105c6474c73684a7013e024c71a93651c3e0a542f68d311a9e39540d8930e9a630b6471a82991a614c3e97f86cf0da2474c2828e6ca5ff1b3c36891d31cda10f473e42e385b20b8c971c0e91cf94a7670f8e830cee19bc36786d31cda4a262fe925b8bda30726fbc29927510b8e16c8e7505c637dc72a4e59a5c6387a6fbc2d91b3f054436686d3053a496c1cd4d4f8126054403386cd0d9e1b4c04e93650542387c135839f052a07ac16b822d0ed21ff439880bf0e77069c9498dee85c70b6474184a30126019c0d88297017e1cac42587490ede1f3417193991a8e38d2171c2d91d06128c04981b100ce0a5c05f872b10961dbc70f82e31c6a187419181f504a90b8e16c8e830946024c0d88067052e02fc04e872910921c8416c80930d9e1b4c14c93a904ce353c1368d5085b30b64171873b1b3e4a249ec809303660b8c16c873b1b3e1c0c1488067017e1ca442487d51cb21b3c36891d31bee4a7272cce531c9b49b47224e09817e1ca442487d51bef10f425b4d9f8366024c191829b1b3e03a47048e7e9b3f0a3c9ec8067017e1cc43fe88290e5e209c3d080731bee1ba41bd82d71b3e19326fbd3d900ce02fc39788270f4201cc36786d123a639c473f857706f60b5c6a28d9f8bca09026a2c06712a702fc39688390f8237da39dc2e305b235144a9873b01d20a74729473b85b20b8c6a28953013e1b4436780db08fe0f441e0828b27b206cc0498067017e1cb441c87c1053a1c0c033873b1c26367c7264953813e1b4436780db08fe0f441e0828b0cde474c33b85fd27b206cc04980670d9a1b4c1918953017e03a497f8e7f0dd230842f68e1c92a71b3436989530dd22a924a9c72d10721f049ec80671ce2398c4a984390b0a107a6a2cd451cb24a2607380e91ca64a4c6f34e59a7b2024c0d982e31a8a1c0c1488067017e1cb441c87650cde1b3c36882d923a619dc2fe86cd0da639642bb817918424a2494ece4f252616846f052898bda168470992931ba13966734829102a2019c36686d31c3a394c0fa85ed073e0b5c11a4d4585c60c8c6a24e4187a203c42494e098dd2254a6a2c57712a71b343698aa485c71b3c9ec81b30126054436686d312a61c0c1719399072e389c151839f1a620b5c17e8d9501fe140c9818179180e190460542e385c60a6417189530e060b640a886cd0da634c46a28423052a0e6c1d88e109a8b1b44367809f0da6099c13691d327b206cc0498067017e1ca442487211a891c0e1138e5885c7254c36786d105b2474c9ec81b30126019c71c8e0b1c4e0a541718d310e063822171ce391c160a541cb82d9013e1b4436780db08fe0f041714e098e72054436686d3073e0b5c9448d95261e38924a9c95305320b6404f86d10d9e254c06d847f07820a2c1cb82e385c638ca4a9cd3112a64e641cb8dffa73238cc21e93d9012606cc033933f245534c607080e91c664ea46a5495386aa108c36786d105b2474c04f93d90366024c03386d3017e1ca4424872112a634c4133826d1a8b4ea46a28d518076029a6a2cd4b1a6a351421e85ed0a0934c637493d9012606cc1aa842300ce02fc39887fd10520e5c70585ed0c99254e04f809302a21b3c3698e3904ce09ac13681fd1c124a7401f80a71aa1151e05f87310ffa20a432642e19cee19dc33786cd0da6151a16cc54927b206cc04980671ce603a416c828b017e1cbc41387a1053238c4170829d1ca10b8614d854905c239da2a3c5fd25ee308216cc5491ce603a473b854727b206cc049815100ce1b343698e411a6238c414880bf0e561cb4397884b1072209c3b787390eca1e8416c807312a639441cf82d705fa4a4c92a92571bc5254e73b86cd0da60c8c374895301ba03dc30dce730b42378a16cc29102a21b343698e1b05b239441cf82d726790b6670d81f5052206cc04986c306461ba4126825506f618d430d82d89a63019c36786d3013a4d941358e1b004e00d40f581fd052a37fc05f803f0e52162442485e51a624bda720c5491ce603a473b93d90366024c0a880670d9a1b4c06a84b1081e4c9c7188291017e1cb43978839104e1d943d093330e760e7c16b933d1c360bbc720533d80ce4982999c5491cee0a440d983230dd20dec16b934705c306cc14882e0a64f035406785491cee4f640d9809302a2019c36686cf0da64d941358e1b006207ac14a80bf0e5a20e43b2822d05ae05341cf925505be3942963c7190ee14a0624b8067078e4a0294bc067250310f4210525b87623922915c0bf24561ca2114c0670d9e1b4c9b2826b1c3e) (q (ReplayFast.packedGroup 6 0x2fc395884b0f9a109427ece271c9e4b2c381442582a64e646ee809300ce02fc12680c905b2054436886cd0d9e1b4c27e842519860c8c6088c150c3a18e460785fb1cda12b47324cc39c6a12bc7154425a7321b4436686d30dd2305419185a103c2374a126c15302a209340d881af1986366a126c1532732377416c809300ce02fc212872b10961f341268e55095a39441e38466849b054c9cc8ddd0126019c05f872f104e1e8439688390f821cac425876f0e921094064829b00e60b645f98323030200540099297049a179413693c097e74e649958e34884b10f40a982d90126054403380bf0e5a20e43e08bf30e061094661cd291c79109636886cd0d9e366c2818cbf084a18e46614bf38126019c05f872b10961d2421e80c902a60a6c03982d90da21b343698d61064630549c78bf303021ba473180f901fa360c02f83fd025535866ff81529a5301cc17a935d00620552398c1b1036639520a9c15102a634a4398822727b2129c9784731892a126496a87309a5334a40a986d3053a05443668e449a5334a40a986d3053a0544366839b076235849748e3e9ac335042d08d9e9a830544366829d0da60e6c1d892931bad34a60a981510d9a0a74369839b07624a4c69481a71bad34a60a982270da60a740a886cd07360ec470881510d9a054c14e86d3073e0b5c0498067052a17b44dbd2bd017d1196146926082a7054c2328e528e531c0c70986d10cee19bc36786d3081e17b42fe89b5136e337c60780dd0532389c153824b16c1119616c81510da21b3423284950b36125436886cf27b23a0c25384a3251a4f0a232c46502a64bfc16c86d10cee19bc36686cf0da6033c06d84af095a39fc9938e1d1ce617f42f68cdf181e338c30e835b1cb2314431dc2ad04cd11960a98e1d02a61ca421182d90da21b3436786d31a82103c8e984650c760c8c608919b182918ee73e807505b2054436886cd0dd2270c31d80dd053238ca31dc0f71a96065c6f344658362024c03380bf0e56212c3e6876f0e920b6431d84651a5135060a982d902a21b4433b866f0d9a1b4c2fe93c31cfe17b44da8c0f19c60c8c3748d2f1c691ca60d8815305b2024c03386d10d9a1b3c36980cf01b6108c05f872910921c5473e8e7f0dd230541918e3304d209ac70080210062494408e81291ae9119623284668fab212c3e644298932127424b8d288453027414c80dc82a74cac16c809300ce1b44367822902a61cc42148e551c9e06cc03a91d31ca2108c05f87290e56212442587150f9a119c1e08dfd1ac11cc636886cf0936125c934442982a608a416c815108464f0c36786d123a6024c0d88067017e1cac42587cd05b21b3436992cd08521cc41918c150faa06c404982d90e56212c3a48323030203e403a8151029e3502398c72b10961f3416c80930e6110a62198075078210a2966c6cf0da2474c395884b0f9a0b6404986cd0da64f249668323182a4f143eac46d0fa94f160a892e3278a392a966c0750e56212c3e682d90126054469792cca7931ca442487151ac14f1607b93c6a7871b4436686d31cda39c43748c15137e0c8c7158d2f853234ba69fc067017e1ca4424871500fe001c2c44d2f8d9e1b4c04e82670ff70abc06e472181ee07820a9c22905b2024c03386d10d9e033c06d849502a6395472781b323a639442118703017e1ca4395884910961c843e6846700121fec6978e268ff71b3c3698df704ce4f0c69f4153892a08a416c809300ce1b4436686cf0da606c421180bf0e56212c3e693c523a613f40a98731064611b460a87d58dd239d2398c6d908ce4e6c98c41538452019c16c8495012606c421180bf09fa4f140a8872b10961d2439788270ff61b3c36891d302a61f5421987310ffa20a439688390eca03541e08015002e060421685e5046a0dac32644fd8e56212c3b787490362024c694863b08ca4f220a9c1b1092a024c36886c30d9a1b3c70f8e1b1c461ba467385a109fa37440a98d928fab1ca442487d5092a12da9e4c72b10961f3424a82d90126119c69453c7877a077a9e2c2d90da21b347368e710dd22baa9e1c26d014d3586033800900fd08a616c809300ce1b4433b866f0d9a103c24c843d0452108c2fe93c31caa384c38181b30bda02fc671872d10721f042bd8d60a787108c24c809300ce06c47044d359c1637dc69a53a98dd2338a971ce831be716846f84d61881e107c21283c1078e4d3497b8e76845310f424c840f05b2024c03386d10cee19bc36682291caa384c0d98703084617f42f680bf19c61cb441c87c10af610922c5cd3f1bee389a114c43d0932024c0a880670362108c05f872b10961d249d4822902a6035416c81511ac108a604981b100ce02fc39788270ff61cac425874901b6033c16c81710d9e1b4c2c58df3045209ac28181eb25c6364a9d4c72d10721f04395884b0e921ca442487150362032421e849905b2024c0a88067083e1094004801500fa0604191863b03ae17b40f08dd082a7032406a867b0cde054c0f383bd060d4e6e6fb848ea72703546b0c14f0362036c06780930d9e1b4c01880f9020209ac0c083231ac14e0605f92bf02854df60b886cd0da6069c97c8ddb26cb0bf41cf535fa526394a9a6c6d10d9e4d1e04f847e9c8b0e6c1d88e44a67b0b7c999c61d170d4c9e2578e68a61f01cc14d80dca513) (ReplayFast.packedGroup 6 0xb5c6a08e7d1b5238cc281809526051ce60a98dc68dfb054c30b89530e16036c06781510da21b3c36984230dfa371c92f8193006203e4081826b25fa350439c495381b6033c0a986ef02a21b4436786d31cfe12b46e38e7303261874018826b1c651bf63378677081e17f430b81530d9a39fc6e38e1d1cfa17b492f86e91b52140c6674617892a036c06a80cf02a6054403386d10d9e1b4c07486fd0c2e1c2c66f9399267e254c92f8193006203e4081823d19c611848e993191b4635b404a8159017e4d7439682d724fd338e2fd84b099bf054c37e86170e16108c66f461781b6033c0a986ef02a2185c97484ad19c618747324cdf81d2125406d80cf02a2019c36886cf0da6254c92f8193006203e4081826b0e7211848e993191c2e368c6b6809505be056495d4739892a054c377806719be025405f872d10721ce469b861d1c3636946f38d6e9a6f019c6d88d831bce388a66fc49501b6033c033807719be382c6ca809705be02fc95f931492a703a424a80db019e054c37780670da21b3c3698dc31b96474c9538dc504d237dc13380971b6a34ac13680bf007e4b9c05346fd81b6035406781530dde054436886cf0da61bf492f81930062040c135933f12a608f42f28d37095a37f421e80e9092a036c0678067044e337c6d28d6f012a00f40ac925c9a6f1bf492f895301aa1b4436980cf02a2064c01880db047a4d7416b85e50d9e09ac99f843d01d212540a980670e1635ac0a9870b0da6036c36780cf0da2054437e8193006209ac99f810301f2497c074849500ce351404a80bf0e5a20e43e087391a6e36ac9898d809a8b1b4c06d86cf019e1b440a886fd032600c4135933f01d212540a9870b24be1b3471c8e351b2a1ba428189b11a89254e36980db0d9e033c3688151032600c4135810301f2497c0a986ef0cf619bc1878953095a36346fec1b51b6236946fdc61d1b29363699f80e9092a054c37780671b1a352c04a80bf0e5a20e439c93db00ce17b46d88d831bcf0b7c9894d8d881e19bc33b85fd01d2125406d80cf00ce1b341138e771c36337c6d28d6f03ea02546c64953a4be19ec337830f0da6036c36780cf0da205440c9803104d64cfc08180f9087a03a424a815300ce1c2c6f389531ad735ac04a922a9bcf054c385840f0cde19dc2fe933f00ce1b347418e351c3e36ac6c080950bda07d46c6c2df02b24ae45eb4953a67e03a403389531a9602547044d4b9c7217b47054953881e19bc33b85fd267e03a40338d4b012a254a6a5c6cd1c72382c6ca86e905be2f5a37ec43d01d212540a986ef00ce372c14b86fd27324ad495384ad1a951bf60a98dcb052e10f420780e9092a1bbc36886770cde1b342fe8db70bda1bf495384ad1b9236349d446fd82a6019c6fb86fd1a5536360a98dcb1b6e17b4207866f0cee17f414b80e9092a019c366870b1b921ba44e889529aeb0a4c7054d4b8e1648aa6a0c15302a203a49338dc69a774a6438a493b82a6054436886cf0da636fc713809b1275338e0a981510da21b3c3698dc3127638aa66fc15302a21b4436786d31b8a38c449dd2d103251c2e0da81b91b56497c6e4422780ce025c385928082a7089c0a980e71a810b6670987030da219dc33786cf0bfa393c2f68cde844f054c07480e105b21b443698e53044e352a2cbd33b1a7513f636886cf24d110a673491d31ce5093637485ed19c5089e1918a9c82a705440a9849508524f6436886cd0b2e39f20a9c15305360544126822703624d7c9be4227849a054c14d93990126054403386cd0da613f4949839f05ae0bf41138e33052202fc39688390e72019c6f392571b5113f627e824d02a64e6416c8d4f1ca624ec7198bf31cfd353e9938e331cfe394c3da8bf38da21b3436983230dd2305227ec24d02a6393412681532732024c0338bf31bba02fc72984fd1bf92fce12681532732024c0338d751bba02fc729872b10961f34126815327320b640498bf31a9e12b473f846d1ce535d61268e5309fb093416c86d10d9a1b4c27e8323182a1ba473f44fd849a37ec0a9424d82a60a6c0a886d10d9a093427e81b126fa4a4c2cd873089fb13f40a9824d1aea49b497f8e489aeb13f46ba815302a21b3414d86d30736093416c86d10d9e109472e82ad1376092c47844fd849a054c0a88d8d09fa24ec72a92e91c9d24ee9cc82d902a21b44366859b0f6b1b4436786d31cda38d474191d306461ed473a44fd8126019c0a98d8d1c2a02fc395884b0f9a4e6416c86d10d9e24ec27e4d8d849a054c9cc809302a2019c36886cd1b1a377405f8dfd0b2e39526fec72b10961f340a9939902a21b44366859b1a9f0b640498e831c6a353c2368e749b1b09340a9829b273201cc16c809300ce1b443678ddd017e1cac42587cd1276389c381846d1ca2027c6c6493b849a054c14d939900e60b640b881510da21b343698dfd01ee037449d89c30dd24ec26fec57302a64e6416c86d10d9a1b4c97186e9182a0c8c6ebc5a11ba5367e04c809f091d09360a9829b2732054436686d3049a0d54949839f24da4df416b82fd044e024c0338e25052202fc39688390e7236649c6815d1bad11b61e3846c9aeb054c93692ce9ac3339c694c57b197d109636886cd0da630542bd8c04849b093421281b10e6212bc7274425849a054c9cc8ddd05b2024c03386d10d9e))) (q (ReplayFast.packedGroup 6 0x4b5c0719338849b19bc70987031c9e17b433b85fd0d9e1b4c6b441938e0604d40de8e811bb6152416c861d032e162a0a9c66f029a19dc2fe80d7019619ec36686cf0da6054c70d8e7725ee064c1878da505be2e145eb832306b638c431d8b96832739cc0de81cb1bc6168473a4153829a108c33786770bfa1d8496e8093034a19ec126830f02a6070423180a11bee10a40c9861b0c3234d230dc2df0c360c8c6ca41938d9e1b4c0c9832326650e5e0a88d0f06460e5a214c66f0cee17f43b0809302a21b643698d211c4636c473f8e711be24ec416f80ff01d62e14981841916f6116c2444153849a1b640a9939b0e5109360a680d701961b3c36981bd0396093439684290e531ccc71a46e781ea009c010861788aa0222214c42904d50c860a88d21094634340358320885303d4214424d8cde19dc2fe81510da21b346868d211a2e464c1268d1e829b05342cbcdf708c510a6013802101090c860a88d0d1a36342c67e8293008a03940bfd3a5014d053633b866f0d9e1b4c0a6935303621cc47288e131c4e1c0c974861d0bfa393c16c85ed02fe30720a6d2b502a21b44366814d26a60c8430b84291a2a38f42cb86e70b3611fa373c4af1a5d165e07a93c6885319ec337830f0da21b3436983230852386c6d28e7705be2e2c374923f1ce910a6191840f0cf619bc18786d10d9e1b4c37385970e523044214861d05be388a394c40f0dce1b44366859b0e51165e33d866f061e103c2578d2f0e521ed42cb8bf3077a392a394c54924aa0b7c70f46e786461b4436686cf0da62e045c385490c3a34c4741461786424d4c33786770d9e1b4c2fe86171ad6394230bc66f0cee17f419093530cf6053418786d30646185c70d8da51cee4bdc16f8b848c2f0c849a9867b0cde053418781530c2e4b5230dc6cf0da60b7c6d18db10852496a30bc3230c2e0e5a30cce1d1a6e374230bc0c901aa13f636c83c9891e12240279194872f054436786d31a1a341499e8d2082a70c8c33d866f061e1cb40a9854919be3a0a190d3530cf619bc0a6830f0da21b347138e311c16365471c82df0326103c91f86d10d9a38d41cb86e91795064e71c86d10cee19bc36186cd0d9e1b4c71585fd1a962e145e28bd717aa0c842a586e70c3218548c341538da21b4c2cb8b81180a0ef450c813b1b3105360a9935313a2330c0a99353032605349748617079211fe72a8d8b1bb50f26974840f26a64ad41e4847f0c3613f223fc32325d2103c36886cf0da6128c30e8941182215246a38def10961cac05f80eb25e10f26974840f1cf60b861e48e82829b274417091ad00e219ec337814c85c319bc33b85fd13a203d436786d305c239447098e4f0e061ca42f6861d1a9d0b8636886cd06461f0473b82e10dd211fa3e0c6d10d9a166c396c3230d9a1b3c369872d0c3a3094374929c8e5b3a0c2a483c999c639fa0c9c15313a2330c0a989d1092a03240388617256a1b4433b866f0d861b4c697857325d24b742fe8d451ca2386c73289531cee0c8c2f680bf181e1cac396884b10720f243e08193084135163378677256a054c69792e90bfa15cc30b86cf0da635146b5ce131c9e1c0c2f6861d1ad30b646a7c179183935161918d4525124bc26a2c3230cde19dc2fe92dd092a1b3c3698d450c3a351c60e884b0e5602fc0758dd10bda37826a2c4950192388c6f881f501d602fc395884b0ede3612697c4b1081e34bc6a0c61b1ce934be24a86171a5e395470f8e831bde39f40358d3781d64e7c6a34d2f8a92353c67185a11bb5338e5f98df299bf187494e49d182a21b4433b866f0d9e1b4c6868d151a323484191861d1822464c97485fd24b6345a0a6c3bd060e27440a64cc380e2053c4e8c01f2489254e73980eb1bc51d260a88d0901d6346a0a9c15302a2469468747339c7219dc3378e2b0bfa352c6d941539c6236e495a81530da21b342cd8e350a921cca0a9cdd31c6238e42518e0b00d6185c0a980bf01d638ca0a9ce390946382c03581511a1e03d439688390f82054c66183c71a9638cc2108433086a38a4046c0550119054e395884b0e92054c713493b81ba00ac0a74739809e4a2a30bc617051e0a3470946179aea389a0c9c4330115054e2a4939282a3054493381930c2e054436686d305460e7c17781531b791bf69c393bf07620c2a30bc19302a6054433d866f0d9a1b4c14e839b073e0ec4990830a88ff166c73a44299bf636c20c9c1530dde054403386d10d9e1b4c2148dbf231a1c0c04d8193265200cc0818d6902b2185c04a82910c3a39448e9847f1c9e12542568d411ca6395421e81b724b9185e214893b0532389a214c1510db21b4436784290dfa4e649338617013e11fc720930e8dfb10a40a981510da21b3c36986fd0e72027c8e9847f1b8600cc0c947398dfa10a40a8926702a605446e1861700ea34ba37ec42902a21b44366859b0cde19dc20785fd084610a40a9815100ce1b4436686cf0e161bf4230809f08fe00cc1e083d1248637046e58dc925ea10e425386e9084227443e088390e5a350405f46fd82a21bf493387388dfb054c385842302a2499c074840f0ec2054c6e58db71b8a17b4113461782a64d4a214c1530dde1b44367861712a61c2c37e9399267e337c73f8e330c3a10a266fc0d527321ce492f86d10da6033c0a88193006203e44a9849526ba) (q (ReplayFast.packedGroup 6 0x1ff4414475f8ffa1d7a37fc84b0dfd1ede42587b68eb7212c3ad46d790b21b5a429c8570dad213e42786d6906f215436b483590a61b5a332c8370cc920be41a86648e1320bc33240198e120062382c70500311c0638080188dff1bfc00c46fb8df6006268bc32303620a3c1ba446580d6119268ac0ff00d24a92689c07326b9343e364938a9a1b1b1499b4d0b813a47ba684c09d23e1341e02e91d484fb027413e423b80e608ea316c6cf0c59090e0398242847f01cc11f423d80e608f2120c073048109ae04e826a84c702741314265813a0992133c09d04cd341604e91848df31b3437c46f58d9a1bd21a2c6d306891bce36686f28def1b3437b44ed8d1213b22b2c6d10ac9159e36885668ad31b442b445638da2158a215c075085505560388154811701bc04540af813202ba0a7c071029d178e34385e289e71a2427944ef8d1213ba275c68909d513c634484f08c5f1b3c31746318d9e18c2315c6cf0c55022603780888d831a14360434b8da60d2a1a3c6d3068d0d0e36983429a03026c8bd418d813606320c5c09b0315064604d81908ad71b442b5442d80ea10b2217c075085d0536230814c8e1706c43854cfd82a24c1a671c3d72369337e029919888b3015422c4cc380e645ca60ec1511a412fce0a88d1e97ab054468e4bc582a2346a5c3c1511a312a4e0a88d1693a30544687495382a234324a0c1511a15209e0a88d088fa7054468247cd82a234023e0c15119f91ed60a88d068f47054468a472b80e21caa3d0c06b00f600e4094477b9d7e1dd60cb8e8e8e5b1cb483e476f9d42066474747699ebe06647df4765837a01c49424739837a1ce23b0c5c5006d1d36416877a8e7303bc0f04733837a4c22398c1010e5f1cbc0cb81951e451cbe7a581991f451cb60cb8f5e8e57013c9224729832e401237ed1a300a64142377c1b100d60b7c9c6443180d61bbc21887150bca212496f46ef80f6020c020843326e24512212c093084919ee04a809904aa09440f7826d250e42ca2c1c583260605242c3873d07920dea2c1c5850b064d241bd463b80ae04a230dc0750861165e2738132884b0604212825489fb07042cc4425a6fe1d321e4c7fd0f450de6149806b03624dec930876510721e7a170d0f505b30b7c811414d810a19ec337814d24be1bf20c7c57b16a905360c78085029a0b6494980f524a60f2216cc08524a61ce2134c7a70fa5063e23f814d8b2e1b4c042829d0d9a0ec41cd80c501a213f40a680850da60a7436683b107360734062929327764be416c809702a2343468f8d0f09420a340fa82b304da093c170876e829b165c3698085053a1b341d8839b018a053415980d124e21b6c1268288829b05440c740bf80324d843b44085829a4cb4134814d010a054468a935500e6475a042c14d04d201cc05f935d0062490c0b886ef06f20084062808486f309a49cc81511a32063e687861d1a4102fe1348073029a02fc07a8424817f09a40a681511a3234840a893991a1e1874251828f24be34140348d090356025c3a480bf0e56212c3b787cd06f2063c1369275049d0de639788270f420a3c0a88d0903560b5c1d083790dd2347c0e3926684d30534996826888ff05446894269829a09a40a8847f1a29152e081803684d30534134847f81ea01bc212c09b0da21b4c9ab42d980d201ac6c9426982e21bbc0a88d0d1a3234240358293012e06ac69084a30c3a343c99782691bee09b46858cfd01c601140bf414d829a4e649a98425029a0b640a88d1501e611fa212c2d9029a4e646ee854b084a03dc14d80730c36008411e8605011510961919399256a054468c8d21084a07049748d17078e0544690861d094603dc14d863b056609b412887750ffa1f44234463f837a037231dc151077a344a2a5c14d05b24e640a886d91a1e152c0a893991a1e186e07b92ae8c33125c2518e7e8b170314064859a8a97013c02a849088ff01cc27e42d9a6560b62170c84b0e561d2405f42d988fe35040a682e10e624e6495a824d05b2162c6f780eb092e152a16cce7d05b238ca2a5d33f0d9e1b4c2a5858b1d0638d4191861d03de250430bd31b04a9162e16c8dd68a9738142d08dcc88c701bc02980888853152c8c3442582a2343c8c98bf31a3d0f269628d54872f013c302808886431cbc05f4193809e468a0a9c04f00de4a2a0a6c6cf0da6053406580d7034a054c6df8dc51b6e025c035829326a6372c1348df704ce128c6da8d2b04da01140bf80e51b8d054e0a6819302a605441e48d14849b014c8ec4193829a035c065867b0cde108c1908e1b03260c3c6d282df049a386c0358e770126069436686cf0da60c8c0fa8b8b170e1ba431f86391cea08d40e087690ffa254c9a243218da6053406b86cf01960e5c135826704da37dc1348153012606941904397829a19ec3378193061e054c1cb83c9818a0344231804f0c2d0c86373832085c3054469091931a3e34245f98d0f1bee065c67e42d98a922fcc170424d8d9e1b4c7188267055a2a4c5404193829a1b3c06b80c501a2032c36981bd032637dc1358021010a054467e81971a11064e0a681cb0db2031406883c902a2464c68f8d0f064610920a9c093029a069496e87610846054c7288e130e06393c98283c70bda064c6cd80ff049a1874713858b04d237e402280190dfe212c39587bf017e) (ReplayFast.packedGroup 6 0x3856935801f2341384e70a8e129c33065c8454e138142384a70ad31126f2366a37ec6fd1c29385e0e4829d07620bc41ca4e1582a6384e69b872e9c17069c0d790048dfb1bf43958f652346007c9354d93851a07d404a806b25ca4d1498b93bd1b251bf60df829d2622408c14681f500d606bc37e8f649c0b0acc9768d3184da093a37ec06f012a026495b80dd04da125498e425384a603d407880f70ef63ada129c25104a6419475b86fd2092054c79f8d311ff2066c4158f929a630b7c0a98f3f1c0a0a340fa826f1a61381612690508dfb064c79f86fd1ff246b46fec3bd20bd1bf616f81b50dfa4de47c946fd851a07d407d81410e6e4bb4127826f0df9094e12882531b4a028414681f5032e1cbc75f9093064609543b892c10dde20ac8024da581420a340fa81991b4a3bb43b7832304aa1dc43b992c127a21bbc17091ab1d5936966d293791fb1369614681f5064609543b8877325824f443778da5235a0ef41708fce9b4b4de47c1425384a20a340fa809500d6094c6d28e091bfa3bb47478323013209543b892ed25824e7437784951d5a01c406e81cb1e02126c77f4dfd851a07d40a98e051ed536961298251051a07d404a806b1b4a3bb474783230362026412a877125da4b049ce86ef092a3ab431fc0710c7d3696128828d03ea0254035806f03263dac19181b104aa1dc497692c1273a1bbc24a8f31037a46b406e888907760d1a33dc1b1035e40aa129c2511bfa094c7768e8f06463694143867a84a70a340fa806b1c16094c7b94e0b854e4ada704c1b1034e424a702c72f064620ac12a8f310ee237fe96086ee9b4b4adc0578ebf00ae36926fed19d054a0ef47b292b71dc1094e04a8f6b1eea0c8c0d8849d0c2d094682a82531ebe09440cb907d01ee37ea128d05521fe43ac191828f0e5a3b541298f5f01c2065c0cc907d1f7e03dc6fe8e05056609b46ff82509c0b41547af819720fa0ef487a4dfd81ee43fc03380d71bfa0b840ef4dfda1fe06c4147809327a237f41904e018a8a06026ffd3bd0e4a2142170c3a1077a345c16b876505c137f6885849d220d19ee1a3862f1435094e3968ed520aa43ac33d825320f90f960e6839484a7039c0788067012606549b48fbf2166015c0f7803f015e01ec13687150e2e1db43ad8253042e05e40ba86fb050e386c70c86e30ae215bc2438acb07ca440233dc0f120aa43ac396867b21fe37ee1da8d448cf73b549b490b3007e03c414783230cf61dc438c807b1bf303a48834769850e1b8a396d05502a61da43964df7873a0b048e74769a6f21da26f9c3c3083d37c61e9840c9bdf12bc30d4de7895e10ba6f1c5bb0c6137861e78ddb895e47126ebc1951f9d374e15c83269ba34ebc7914dcd8ae213b26e4c0350445371e16787810f560e8a6e0d283046936fe0df930a9b7b4c044264db5879e47126d9c6850dc536c628181489b570b240944da9893a3c0a6d2c1951d41368e7b28d9b83323f3a6ccc07b00763d926cac1f525421db46c9c22d04aa0b5c18f83949b1b179430d4d8b8ae21b8a6c2d0a3093a429a6c1c71900fd36061e7842a9aeb1c243bf4d6f8f8e10826b6c3b30625080610086309ad711949418d148fdb1fb44174d6983924c226aac3cf081935460f7803f049e4b1c03d4d4f85e20c4a6a5c6d70f620e921e9c3d507a61a0a6a3c07b24fa34526a2c1bf03bd3506352805d1a0e4e9a69bc051234134d642988050b491e760809351029d1d9e0cb90928e3b04040a7470588a210ba20ac06b045a1d9c93b91c10e3a4d140a4849500fe1c14219841507821e72698c24f0ee24c5c2324d2f82ba3452695c4330a811e768e29114861b0954976879c860b0c1433a830c8b0706e42c14d2189524b6a0bfc09102fd16260358588936f01ac4db47138d8a1c4a68fc693263d347603a91be844f127c113470780da1c1a68dc1a9255911b604b846c85c70a4c1714d198d8a4bca42ec6d323bd21668b7916a872f01bc1cb485783524f5242ac499252d21460488d50909f0a3496c484b8d964c92424c1512325210602e821c90731b1491048338da6476a416c6d1236501fe033807e80f7019c03d408180ce020203ec06700f9020e03380828c4f1b1c31346258d8e1892311c6c70c45188636386208aab1b242aa45518d9215422a6c6c90a9908b6035822c814f02440534253812a094a127c095049d06060498180884301b42104469812e11a220fc06d083d109e0368426846301ac118423580d608d2117c06b045d08ce0358232829301a40a4414380d2050a0a2c0690289051e0348146828301a40a04467812e119a235c09708d5095604a82548dd71b1437543278d960c9a2a9c6c90aa5153e364854e865b1b2c196432b8d960caa194c6cb06511bb636286ec84a30254128482b80e24b12414c8411065205e42088168fd721043f5474390821d0a407c841101d208e428884e8ea321443a8470190721c023aec8390eb9201e4248e5e8df7212437d47cb9092208a3d9c8490f951ec63d987b08f371ecc3cd47898f661e223bec7b30ef91d663d987588e8f1ecc3a34805900e20123fbc8070fed1fb640387ec8fcb201c3f24757900e1d5a410c82d1041206641688188f9320b43e44811905a2042384c85d0e11206e42e881a902b217440a47a78f4e20aa3edc7a70fb51eee3d387ba8ffb))))) (q (q (q (ReplayFast.packedGroup 6 0x5cc17c80e920d205cc17c825101d2039c3d090a284a305cc17c80e901ce428c0b982f901d202d406f85b504a11bbe1dd86e28b6b07d48a6832304aa1dc496086ef206e080489c42f982e60be475b81531e7e039483442f982e6037c17c85b50eb64dcc74780e31d7e386c770475b82a63b8406f83b11a8a1d6a2dac5b50ede1e443d0884e940f281c07180eb1ee5281e7a580e52145213e7b280e321151e860df83b501be077a3c8d3110e5d16d606f81531bf605ea17cc17305f216d43c893731d1e038c75f47918b6a05cc0a9875b9d7e03ac77f472b88ca1bf616b93b48b6b0be412881730b6a4de477045b5816a037c9b982010df90be61288173016a037c17c872f02a605ea17ccda50b6a0be47b2872b1dc10be60fa82f90df916d60fa82010dfa064c7b585b51e611bf60fa8eed1d5a16d619186ef0f22095217ccf65256e09b41278771223e37fc811417b9d42065475f417384a205cc17c86fd02f6444216ec29d01ee0ed4159417ba0b205ec16e8f630762065c84182e581ee351216ecfc7275e407407f81af07620a740498e2f00d603c49b58057217207b401f92511a8e1c5438b82e505ba4ac437d875b02861304057826d042e0b442da8d7482f741640bd905901e20ec40ca8d4521051bf60b9911102e6094417c9059222606c4149873b203a1bf47b1819721061dee07b82008dfb444c149905903621cec37e901c8edb07b4928927b04591bf60788201210606547e3841780ae47421acc45301110be60b98ed904a741649b98fc702a605ee0cc8f6282e70944129817302f60be479f803b00f61c5482f81f5051a1db4127826d053a0ec49478d9485f305ec82f829d051a0ec49b5905124a20be438a81a51b290be614e828d012a01ac9288715100e365471281cd20d505ee17c81b3034e0a340fa809500d6105c1ac8f4b214a00ec03d871525421db497582550bca05ec37d83c1214e17b46f7909a86b3105c37e82f9034a0a7414683b506b1105e37e82f9082e069c0d2829d051a494438a8d95076a422a37ec2f9035e069c0d2829d051a0ec46ca871524a201ec01d803d0dfa374479846fd87620a749b5900d1b7e41ca192c44d08550be617c86fd064a38647b246fd85f20c9414e828d076a06fc1accd950e2a3662192c1f5051a0c94127826d04aa0c7c14e83b11c2e0acc0628d95072a1c5416b807b1ad600ec79842f985f20a341ac871503ea1db4127826d0dfa422c6eb872981e24aca37ec3590e2a0a340fa876d049e09b4078829d07620aca1acd25101060d6420bd36921810d6621980f1053a0a340fa809500d60ec49b582b304da093c42792ed0bca4e7424a8417085e435a17cc1bf076a03c404c829d1b26125443b80dc82e7094c128828d03ea05cc83286fd0e5206ac0da90491ff21dec38a876d04aa0d641b4836f20be0ef45038a2f05f21bd23bdcf3f007601ea394c25302e6094437e87288ecf00c40944729a0ca3cfc01d828d03ea0c9439d807b04aa093c7fc871504de4a84828846506ae417c394904903364edc7c94729877a278a37ed0650e521d9c38a92510df91d9e14681f525421db4232836904a91ca6078828d012a01ac9b490511aa249441368715015e4a84403802325d6179439490688ecb0edc3714729892a126430d90668dfb4da4828443185ae4c220b9c25304a205cc07880f71c2a382414681f506460c9412a441b863a350418943798e5e0de49db8f59032e41ca1bcc7291e6108060de93c682e7094c128828d03ea08040d883791ed600ec0b943798362382414681f50dfa4c8c7ec803d02e701ec38a876d02e60952100c25104a6384c14681f504020c9412a83231ed600ec03d87152542119416b81991fb21d943b34325851a0254035877125da1c6498b939d00f6020c9758495008200ec21984170bca3db46c08f6e840309441298e131b360a3437e841b21260de409a81951fb2278c19290c9108208044f84325851a07d4928871525421db423292eb04aa1a7419282e9243a0e8a20dc071051a07d404a806b26463f6407e803d00f61c5495088070df64bac24a83c1083610c48a3437986f21dec3d08e158ece3daa3d0c28d03ea0c8c39882550e5e1dc438c87a08ef70a346cd9093032a1dec7ec4d9b851a07d404a806b064609543b892ed26d21c6498b939d24a201ec04192eb092a010421984170bca43446c090d686f30e841de8e15223e0de416b8f650eca366a70ac3bd26d2447c14681f50646095486087710e324942709c28d03ea384c815832304aa1dc438c925100f6403401d8e149c270a3433d8d5b05be447c16b831307420a340fa8e1320560c8c1bc825505b21dc41de8719200a49440cb900d1c2b4da47984e13851a356c16f911f077a424c0ca8fd9032e3dac3bdd2b30dfb09b41428d512191094e12882530dfa3adc07a877b1ff2385482f477b9c3a03d4037829d051a07d404a806b0ef60acc136824f25da4e7424a8e131c4a41ac0e693731c45389624d90689c473e4c82480dd0132387e0cd8f3e9c2703d4037829d037e384a70ec1a920924c4482f4e1381ba00748d1477b8762417a37ec6fd01ea03c407b877a8dfb1bf47098ead261a3b82709ce131dc1386e1d88d449c270ec40d7829d051a07d404a806b1c263816702939c9a6334c41594e139b523bfa37ece130df9) (q (ReplayFast.packedGroup 6 0x1ad2705c57b0a32169a312c83710421892704c5af1c0b10142f147958f2a37fe8fc93429bfb198c1684dfb84ba0d226fcc5132471375e3ac81a09ba316ec3154dbf86aa0d126d4c56f08f2158a6d2c5770aa1368e04980971b3719ec6ccc4bd1b2b1fd46c9c7e109b13616331832c9b031a3435a4d6b85420e6a6a8c4c70ac51fee15387fa9a9f0d3c3714d45a6ce0e926a0c127034134ee19986e29a63144c3b04d17904220da503c3550749213e19687efa6021d3a3d0c25d0c591e4636b86510d691dee3658093012a213415c930106591dd612e83428ee70dfc37a476f85720cb23b0d3590d691d6e41e87510e63024c048872f83b2067a396cd0f0dfa1fd2395c83d0fbe049c26c46fd907e1ad233dc4bd0aa5185e150833f266116d604c80ef01b9165e00f821c8b0f1b8424445838ade15a2212c3cf089647121bdc32306f510562108d3b00fd0de62e0862a861b010421c842105f334ec03e42e1838604240c542d98abe3402152c0f504a701548cb4201836a0b7c0a0417b81ca011c053417383164994088856281fb05cc07e90eb04a63b640bd908302c605747e382012039094638a807e8403446408093b30b4244720bdd11104a63b6417c80f702f6080480e417b84a63b6482c817b054a3d8c01d83bd01ee024c0d780ff02c2446c16c82511a8a444a128c29304a10b667188e2d03d607b485c805d1082165c14186e2854b0ef407b8093264635141428201222642e480e867b052607b401f80ff04a30b7c20a417b84a63b647e381590ef6407207ec0fd02f6039c07490a306f244e20bdc0fd02f607440758a0702a63bfa0bdc0fd02f603f41bc8ee102a644e40728f6482f73afc0a98a0681fb09440b9817b05b203f4824906920be058c7c9815d1ff24ebc83281ab02024ecc835828d00d6025417040fd85b205ec12880fd02e5073e0e4814e8327171c3b040fd851a07d4035809503260a7407e80c5034a07240e682a502ba408c30b81ce854b0a7404a85b52116073e9a283b10e5d03f60c980fd039e1c7414e8e0b061a0574811861705490c3614e85b521160a961d88d92839f03f49dc8193053a0a340fa806b012a382c0e79345277a1ff412a831f054a057481183b107361b94325903a854b07d4146809500d64d149de8255063e1ff414e908b07620e6c372864b214d073e6c2815d0e59064e07e828d00d6025470482a5032604040e581cf229a453c170c49b268a49dc39541cf8dfa0c320c9c0fd054a0364704828d03ea01ac17081cf0646064c2b982550ee21c6498b842502ba40dc24c903125d6160c2f280410c360f3c8164583851a4bac03f85e5086610ba212c1f5051a0c8c12a877327a21dc496090a3200a126407f816105be10940a48d1706f61a5c25f850707521ec43f742a58e3a0a92186c28d03ea01ac191819304aa1dcc9e88d1703aa16d2152ce09051a07d4035809505c20c8c0c982a50c2e03fc0ae82df084a160c85242a583ea0b84704806b03260a940ea81f5051a0c8c12a877327a2125480280ff05be10941bd85450dca166a170d09302ba40aa152c28d03ea01ac191819304aa12543b993d106ee1b942cc40fd80d607d414680fd054a0b846a78e09061a161c0c945b5a146126c85245878b0e058c6c245879fd212747f640fd854a0ec407e42a59f9e058c84540fd87420b84704830d0646064c152825503961dcc9e883770b6a03f40b184250b0e42922dac75b1fd10c367ec816321250a961d080710646064c12a84950ee64f4468b82d702aa00ac00f873101e2037415280ae85c30b8480281631f050b860ac815d1f450b6612882d91bfa1ce407b80d7037e06f40e090651ff241ac712828d03ea01ac04a81b51c090b660b9825102f60b6407b8dfb05c203dc14681f500d6025439c80d7034a06f40e0830d229a16d48a7472fa77a34c2186c28d03ea01ac191819304aa1dc498b830d0c2d1cb681b849d20750b8614681f5077a0b8488f42d981ee37ec3978da30e5e447c07b82d90e591ce607b81de85b307d4146832304aa1dcc9e881b107420dd439c82d88e5f03dc1de8d450e5d1d6e24d8fea8e5f0ef407b872d1fb20564100902a8e5b0a340fa806b064606c40c982550ee24c5c18681df037a070430bd037093640e2186c2df08c905ee1288173061a185c75b8ebf02f63adc7708eff0e5a3bb439780f10ee91cbe0d383b1053a0a340fa806b012a36a4702472d834e07d4035819309363c0439693b91d591cb60fa828d064609543b993d105be075468b4617a6e6185c8248f9302a6387a30bc1530e5d106e35486f2861b03dc128828d03ea01ac30b93791d6e3bfc20d81df076a3bb4170c323061a0b8230bc3791dc20de482f837902a6368a2dac49b1c09106e0d281bf03823bb42da8f0086f30ef40f1425182e641543968ed500ce094483e80e702c6057487a8fbf202a04049d793b321fe44241bc849b220d0f6e1ed83d90d050de683e81a7032607bc859936906f109463968ed51bf243d4883872d1daa05cc82a806704a23efc1de80f71a8a0ef407b90ff0c2e106c8594617836207bc0c9849b03be070488445b58936064a128c0f702b243d410090148327025414783230c2d05ce0b9825103263b6417cc0e92231064e12881730326420c07181531ec5064e128817303263d8c072911884a3) (ReplayFast.packedGroup 6 0x164c04786a1073e028c831912302f2345a051c5750af6270a047c0cf0196225c2c985a910f63fe4060802f01361b040958537238a078448888a302763fdc0d9809f0132023c04e817902ea23c4437857903ae3ffc79790052006091c12480a3014a0f1c94a48a38aea228a488c09b20c6242c0bc88a2921704ec81448d582f2418a095c87b112e2354095809f013200bc00e8609081a1232474c0cd005a08ea46ac0cf0196164c04d88f102f215d4831489790f623fc245c8e90d8215bc245412b80560074016860d044204ac44b88d51f59122e04f80991216115c245490b813e0264017801d0c12103424842cb85961a0a474c0cf0196027c04d86730d4216642b545a98d9623a448d85a9122e23fc48588530fca2444444c1271c7921fe73885a6905f183c29d45a982f223a448d86cb122246246874369905e1f9426b436790fe1b2c44483671236242c42688ff240e245c0bc8d0f12210d9e444887f0d9621ec7fc83670c6e208c41e836922f214644c043699ff221ec43f88890d960d9c31b8823107a1b5c3cd82bf11fe0da4194817922f214644cf436991fe0d541b481790b510da61aa88ff06d216a668b80cf019612821b4c36b06aa23fc7fc887b10fe22241b486cb06ce18dc4269207019e032c04f809d1a1e26cc2c986f70ce218c21b4c6cb06ce18dc4269207057e1a4c1b488ff0b5226ec7f58d0f135116a631b82bf019e032c1258f6d1b7a0d540bc8d170943164c37c43698d9618dc426809f0136264412585b31b7a1c240bc84b90b0626121b3c6930d96027c04c808f013a026c4e288531046201441e918f0d6a14641b389a91bc6268a1b3c2bf04963db482b901b1ec244441b483670146065c79f8497094216a24e2c09f0132027431a89c51bc626442b88405092127167ec89c4911321fc43d852511121f9426986cb013200ac00e81270262136432a86b51e3609cc41e505586aa1bd2444c6cb108a214c8bc891a90ff3fe4474887f111141267cd8f8f032e3c6a43fc8e910f63fe447f88f1013621fc0bc8ff7027623ba476c1e103ae4112444c87f057e00ac00e809d013623b4097812305a21dfc3c5888911dd40ee16890378f12211c35a50318132007404e802d04460a2280ac5d31f8720443c24f8d856e04741684f81856e0b4279ccf97032e3c5279ac21323053cb67968f3505be3ce26ebcdd70dad3df68dc93349ef31a1c3714931907a1e0499a48d584262352467c5b30ba522ee2938883897a136243dc883023a21ea444c2bf1f85220e44188ff0056007409480cd005a08ec7fc88bb119e40dc44448ff813e026c2b69014919f22fc45d802b003a04a47fc8099013a026c7bc813b119d220e44b893111fe220c48582b905a21e1c3f2902d12213de67be8f7907663e0244bc11d024e225a498cf8d005600740948ff9013a026c44b8931057e0b443bf878b13023f0e34f813b1efa0ba27c6cf8d117d3a6e74d816105be3f0a7c6c02b003a04a4066802d04763fe48188f8c9fb7075c7d34f799ef23c3c0cb8f7a9f1b3e3481b4e9b9d3605847ed4f8d857e027404d82d10efe40ec7be813b05be267c0bc8f8c9efb3df41918f78a0770afc3c59301065205e44cf90398d3e484281bc2bf0136228c16881790efe3de47c6930105be0ca2818c09f013615bc2b484b9057e0b443c387e51c7a1364293889ca05b12ec28a84d8a0571364811c2d1203b1e243f35015898e15a2806c099013a0a227fcc0cb005605526dec6cb1b7a0cb27f6c8371022174268bc9c306d6245a311cd170c453fae0bc89ba9fd31b2c4114fd9813e02743174f6d8d963db2490c69305d21ad438888469237027c04e86350c6e246c4904fcf857248527e3c5770a9d246e6f1891a9f7f066c0ca8f409b27364c41a4f559eaa065c8274fa383323d3a7c1c29f040608f27bad27d02813dce14d8f4a8cbf194c32f850684e71e04411827305a93dbe36286350c72491a7b6c6350496213498083268413082410586829ed745c428c8f658aea3d8e3f98f5f9002169a7a5c1fb04791bee03581ed0df50c961e783249e7f03fc72f4f319e6216742d190989e6345742d090969e07071419f818a9e0303dc0df80dc9dff03dc776c1c101b93b66895844322753b5614c862b04c93afe14c82771d6f07f4131485b90b620ea756c5b30bad3a8673480dd0136473a747d35922f10be617c841e9d073c9c0b08f0e9d034d042a74e7f86261b02077c0ef1e4939f602e812e9cf70a741ca4e77853a0aca73ad2d3096d39ce3d887f89ce320144294e6d8c3a192a734c09d05420372732c0fb01fe3c42731c6ff0e2d397e03493809cbb018472cc5e1044539560f7826f2709394e06d80c9047a00840444e51838604240aa4e278956389a727c1a92586051a726c1c5067e0a841ca4e4ba3f21eb2724c37d05820d0a722c36b22f2460490b4e41a2fe1baa71fc5b10ba538f625d850f09b138d625d8e349c73169c40288649c6b143c68684d90fc22182099c103031504b6099801f025938ce3fc87591a8138c63a888009c5f0ff42794e2d898e1e3a715c2a1073938a626384ea9c4f0f5c2154e25856e1e241674e238fca214a70fc5770b4d38762b684c709d9386e3ef880d0ba2197c26b45558b0a155270cc4c709e10cae1ad832a9c2f1b3c3714e15898e10142784e138a5e))) (q (ReplayFast.packedGroup 6 0x3d7c221844710e610cc2d580d501a201d4038854121fe40cc7f2859302b23874457889911261adc38791e4a14f034406181e1022a3d7c2238873086616ac2a090a7115e226434886b7107a20ec3c087e905a2198c2835101890e1da2875c68d0dd5430623c862aa0fb0a1c1594f5f8b563d7c81fc52f0a2e26aa7afc07510e601bc8108efa9e170ecc0f34873886a10f421d843300de21cc7af8ef691830f1c2334873886616ac83e85390052006c219907d081a17fc21e843b096612d42d590ff118201bc0398ed700e23abc372903f10e6273c78586b703524d2a83ec43b01aa034481090ff0b2641a470e4f0b80e601bc76b80651e1640fc14a8546a0d3009400d8128a0cb20f4759c781059d3a569ba86b69d131a2437180d1018601bc012801b11da0ee41a880af03163a1e7438e971d0a065c74a4e879d0e3a240cc8eb29d0f066c0ca8e86a04310cc7afc5ab0a8122de06880c303ce41622d5c0d1018601bc2d588b720421afc7af843320ca079c83e843d086a3b74274905920d141f635f906710ed4196219807500de00a400d906520fa3b7a832c43300de00a400d843d086a4192845c9671dbd3d7e307888f116e1ae435f902101a2030c0398071004a006c0f39059022a43ac182830b025e0d541608537125a255484584158f064d0a00bc7df1ebd001e00b80070829420e020807d07da1edc38b507d887a110c304840d224940868108876a0cb41f476e4e9d80ea3a7421e84431fb93a7603a806f1d3e10d474e505980e201bc8605021a0ca01c445b86bf00e64084182835520b214342d580d501a214dc2cc908312e625f468688652137201491b5083a13601bc21e8ee6a04322dc35f85ab20ca420c875843d088601d40389021224a05642748fcca1d722dc83285370d7e24144b9813b01a2030c03881e103ae4002841c8b720ca14dc8758905210625ca875c8b70d7e01d403788cd2106180c48e84191dbd420e09d88b70d7e01c40378eaaa0cb20bc45b4967887a110c89248c58246137a45bc8c500de44042d5807121fe43ac4b39223116e419475748b7a44601d40398071087a441c81991030766452c16f88b692cf034406181e7220e10cc03a806f1df6259c834c60320d1259e06880c303ce01bc76180751df6420c20c81db0c06259a883d0a710ed43fe03a806f1e1210f48b150a780ea01c421e903302ba427a462c60f1189371e15b8dc6a0fb1824206430d87860c32831cfc3059d40fe03a806f1e1617b477d45ab8b5621da460c0d501a216622d5d07d21fe0c4c06880c303ce40fc86b906300de4404782807300e2230485385ab200e200440481590f021ec416883a5056a41d61aa830ea01f403c768815d20e944063079100a0fb41f488388cca203440428d853112e5440644785171131435e06a80d121ad41f687f906300e241f481e503fa0c6459c0389101207d441e28d8876a20301d446684f922c13ac603a807100de3c2475884f91df943fe83190eb00e201d48a09135205213e446650eb81aa034436090d78d421662868cee502be3aaa860d0b921823a64038806f2193055c75550c180e242e40378ebaa17342e40ae81631efd42e67cd81592001052611a9283029142ce012801b025d428e36892129d8b05748484ea780e201bc7588ea71d89418e83180d501a216648514ea782ae3a9a853c1db1181429606880c303c1428e35f913c9c8339043ff509b80ea44d284cc36110720e8c849c7b110cd422e44781db12a9420e0ed895aa0c71afc831507d86224192839d3351109245e08e8916a0d701cc038838b05820c3a831c60f0c06418a833c07500e201bc8108edf02ba4222831c0d1018601d4898906703ce418c834c8a9111e106444c506780e2409482c906590ee233409d88b6a0c701c403790251dc6057484647ed8d361fb4914505f8fd21ffa82cc07300e20e04182505788ba022a815d1a1004208ea004c71b0f8610f420f800900f91c1e383822ea03709ac13282c1200b0d3c1a24fff8386053a7fcc3c3086e107a7fbc1ed1fd70a541174d839b061f624d4c04f135113be0118029005e00d48bb84ee9ec317ec7a54f3f81b203240f34e6985464d92724c6a90de9157e2af92409c3748ec11d47d188d219243fe87d09b7b15240c04d5383720a5c6a94d1780d206dc9a249c5804204a24e1c28d046926ce0da8148935303b404449a3849e1ddc3d38648933f351435b49918fc21eb24c2c837104218824c0c14f061d251e1a6834492770d34724491b823a049c5214917824e224a488c071127523c6039823d005a0372477c6c9057e05e490047f18a9e067e3f8819e91db1b4c1a686e291d31a9c37948e180a2466246ac5370f1d22fe1f388a38b66174244ec6550cae40aa44bc6a907021bda43dc1bf1cd121be1f38e1a8b5311e4248448b8aee15321b3d0e921ea187487e4249807605fa123c2ad011d05d62978760811f023c45f412b813e027431c862f128d03f608f902c811f0d9c04788e0814b0d54051c6a70de9023e051808f10f6029447f80fc814b028c047887b014a03f606780cb0136267c2c988d4814b21ec24540a3813e026c2b980a30ade159a051c08f10f6028c4cf88e9013e026c04e80fd0a92032c060809b11da2272051c99f11de027404d824b02f2415a047c87b019e0334065809b112e) (q (ReplayFast.packedGroup 6 0x47460ec819ca15f049c9294249824e07641b08f9c804f09246be8d87004d38c671886c723a2325c28b8c6c9c6331bc28b8c9a9bdb07648574de5824e07642d68e3103393766101829f04d5373e09381d91f4d361e010801f04d6035c0c54d7d818e031413580310315359e3438d5f84f21b8a6a6c6a10ded352608181309a87148c292850f18f534f6291850f1465009e238827b0ade09243688279004d34ce8f88a491a5b146451f4d27837607924c3c1fd0445009e04f86e304da0a6493382e104d6009c018820301ba04c40d281bb131a261c021819b1bca37b46ec8d871b9e039424d806919f70a4c0bf424984f615bc23886d1013e09b41a78189067e1b8c33386f7049227561579268931b35f46b885a11aad261e6a48d4d0b4234b2124c01b026201d4039807100de0194343868519f626343638249024e264c4c3899712fe269e34686330ec109266be8d711ace357c67f849b01ca06e41498248931b26344ea89a7024e15ec6be4cfb9a7a33ec6918d431a9235346938d330372056407484a501f6140c1498e5ea4d3095c0c380dca2cb18e48b2526785423c0c0e2802501b9498636391d18c664742929cfa71fde16847fa4d7f9bfa13626b9c83f0ea535660938dd71afe35cc2d08d58a3a316cc312484f97d2049c15c884f0341375e0938dd6a347319c632915b8d8a425634687609fff4d6435b4ff18a1a3fc42ce85a31e6213547d44ff19fe2456c2cf90949fe313547f8859f1f4939c60ec8e709e03212437147d189461f42722c6991c89347e3658d1e801303a40044ead81e6022a1bdc28f06f5089e07482269b7b06cc6de48bf8c6622fa2d4c56f0b5139a614e8f008aab12fc2aa446d893e11b2110c0610441372e24b91d09b8b071c88c4dc381e2468a6dcc6331d5936de0e48e6890a304247ff439781da0e5a419c0e110a120b61a6883282a305444164bf381261b3c36880971b8a474c6e180951b724e646db8dcb0cee19bc92941918da21b4c0c880330d9e499406c9347038a0212424c0d100de01d454986d101aa1b34424859b17e5157e0e3855ea35b17d48d6427d854209f216cc1c705b1341614f8d04a4bb0f44278525b8bda001a92bc5650d02473a92ac093012a1dba929c5ed0bfa235a927c4af0849493633a8342a48f084c13a52458e1e45f2921c1fb047548fe1608306a4430e04724521d8062007c111507d81e241f2826c29b04813e8e0ae91088e0f1a041854007800e1c1a4e1c1f513853d0e7a18fa32099484685c8ee4a4031a6c348869719e947c685c8eab2172057c75d485da39e09dc42e51ef824e31b28efc1271c69157e088855ea3b707b4149822c844309dc2f081fd0441476626385648267071c09951d781ca12740bf516b8d1a45aa8e8c3c508cd342e1018d0aa37f03cc82b51b58736106c1ca51b38b8a11dc31542fb813e01c418182fb24761a0c1ef8036a35f143c28c8c3ea35b19c433486770cfa48ec4d9c29b04791d2e07f857b0aee26cc3a58180a34709ec8cdc05b015d011e220804709320f0c28d8ff90f7e1edc29383eaa32f024c07f81af252946568e481dea32703d482b4feb804647124bfc5250a3225fa3aec5ed1fd51c8e391875d042d463e2b884f0a31b12f426b516ba49a1baa8a3c70d0d6d39c673885aca23315840c6427d866209f2859c21d0bc53a2632683b11d11429626886829e87066c0ca8f42a05f16ac4574ff38ce61a041874fdd836e140c0a14fc191da062a7c2d3670d6d1da63b4811d10ed3a762b7848e9d131b941ce48738cfa13c23b4c8730ed241a40378e9d1d4521262b980d501a201c40378029004a1b443e9934d2486140c424899a9a5704a47d048739a56110c439807520d23f8a695c8730ed201d48348fdc90e710f421c88730ed201c48a3902e8ed334ac012801b249e3a2403787cd10e64294252916b08664464695807121663e140db8fc11e4a121c06980c30eca1da41594fc180de1f342199119007603848c6876500e63f0406980c300ca0acc1368ff3052a05fa8c6c4e5235d42ce0378ea29d1345ac69584331d1210148d74e899a5600a400d8433081a13948b590a500de10f43e6887301a2030c2d08e971d12079a852c87300ea42cc7f185a1214a3e828c2c1ed045942ce8598d2aa2f71c3c35b51738f120b528b5cd2b22d642cc7e8516ba2d601bc695843d21663a628b5cd2b00ea42cc7e6514fa29e3b7c2229124a29f10fc21b8edca29b1a4435a4e9fa45e1aca695d06900ea34ac74f8fe5088e3f8a74fc43f087a3fba695c07500de34ac74f51478a0623328a2c43d227544a622391309cb7110c72d512383ea162288fc28d25d5447642d8398a2374c5c11751198052006c3448687081905360a68b86a0d71aa4835465f8cbe17ba81bd03726854456846843d211142ce27490b2a227195c1685111907a1e047c04f919f223e840cb8f2083f3065c79441f783f207dc38450a78d621c2441d4d2b9d4a10ec751487380de21cc2d590a720d234ac75250ff8f864b848e092e5001a050a81fc5b30c66174a810c6e3076e0c72439d02110e640fc21f90fea21716c42e8510985261cea81fc5ab207e21cc03a915ea20f1e0416a50ff8b5623748f486b6a14f16ac81f501fa03e05748434f5f887244a27a4cf5f208e06647a44f5f8336065479e4873a14e) (ReplayFast.packedGroup 6 0x264625e848b0d1a481226bc2450de61be4338868b0d520d542f184d71322498497f8b990976049c0ec8df91fe22f425cccbb9024e4bca4c8ccfb25f9135e95a84d707461eb441f86b31321135e6328c4909762e620fcc0d90192079412c825723a6091423086030c1e18242e48f831a5233ac0fc926109ae31b46508cb1195646bc96d44d7848a498471a850d0d721afc6f2923f191a3e7c67684bd0aee122c6f687f50fe61a5c3f087eb1002135c28384350b4938d6646852319da37b42bd916322ce10d48ae4ded997a33142bb8dec99db33746658ced0aea38d2646cc77190e32342bd8ded8c7237b20fcd2fd0da633ec0fc82c10d4a46a43414ceb95a214ec6754de58da60cec1ce8683061604342684ceba572379456183e719b233c46638ceb0aee406a8d7c5771c6b076420c90a09bcb457484b85a122b134a635086f28dfb11bc06c80c901aa0d3c369926b04f6124c369834f1b660ab4122846103ca49ec9388f7907c634a493086fd25fd366e6f28ca08dfb0b246cd900506aa38d48ef868d0a4a1bf41d14d9b82e247c42878525199134a697e82c91a5240146cd91af0a4a312a694c3551a51366e0b88d9aa4e309ec24983e30da60d3c6d98ad115660b24938900506aa0e8c3d58e310fbe4a9c09392e2a4e305c493891f0a4f709ec24982ad04b2091404f8461006e0634204805f0da60d3c6d986e30cda40141aa8f8f24c2246c4c6526ba5ce1bca8d1cc711966459464e4fc9a28e33a467a8c951f92335280dc41922c53f866268c5718c630d47e4c4190aea458a7d5c2c9200a3524084830f062a42ba7c7d2b50e971d2c7184e3599ba332c25e92d29a5334a497e4e3199ce12f495e4d29824e498462f8e3518891d2e953911d0aee34a2124c5772239013601382ad0da6091404f8461268e00a4019802307ba0f7c1e881311f5609ec15782770ff6178c98286dd049201341aa833b071e0e2443d8683062a1a2c3a58fc924c249ac93d474b9f1e2b4495283a30f5a1ea441f917f242e1acc7f0404d834a4d1c019802302620f4412c825723a60914230826d200a406c33a823b062a1bdc3a581e31f924984026927a8e97096412b901b047606949a383d1063e474c1368f8f1c6206f43a58f7e9c6301345684249a68e0f441ef82770bc600a404f87fb055e09ec019802302620f74369824508c2468c124833b071221ec341860f0d722ecc718926125fa2ebc48d92f383b23fc2718cbb325f207e25d9d36325ee38c2124d3470066008c09883d104b2095c8e9824508c2401480d82b50c1e09245d9926125fa49ee6508cb1260e2eba5d9c25904ae08ec0d2824508c209b40f18bb29fe33e047d0ce4b07513e7e66e8bc3197a3e662bd909899f749846278b95188a049c7c092f522e12ece0fc804d824e07647ce8f971f3e3c4c7d48fa51f423e6402680e5093601b467d41f99fe249846278c5f1b36049c2bb81f91f510926979824919722ecc9838ca4849309240e883a90f5a47e493d53078aee4262124cafd04922a3a8d1c6a123454c169a383d104f6124a8d1c6d30d060cec37b4fe18aee33927e4d2fd1fe2049c9308b95222231727c7cc3d18ca319c62d8c530a4a049c2bb91a31f72173c7f04f7f99722ecc1b092b48e972acc95281271faa3dfc7c78fc906c21d2a935c12724d53eae013934700660f441ef82ad0da6474c230826d02e20d0419f818d034a070c0dd827b04ee178c4858d338bc609147d58d3325fa498497fcca1195e37960ec8f6b192d34ce7d58033004604c41228de51a653eae019802302623eac568525387524d9c3594fab956637960938ff103b237948f88f131f423ea47d58f9d1f2e0394026806d094a0a5c0bf490ba68e00cc011813107a20f7c1ee824508c21a146a686830d4a183c35c86bb242238c493092db194232c45d7890b148538c69b18e3124a54bf661e92611871484690892f99fe2373a908d2f31a673fc46cd4a419a6648445248a3f25e22902963c4bb258d3b6676c8ee4a5ef3fc49294d9b824e49846cd8c4ea15f150442c9211215e288297ad1f90fe94bce62d8c67187a314c61881270aee0f9c7f052f183b23daa975c02304454ba662f8c3925d2313a485c5851215481690286b2a5d338cc6d252e78cce1b8a971c52509bd4b7e8f386b690b7216c35a52dba4c2325a96cc4190bdd189e2db86390c4d4b5e2bd85a6a5ab1fac28352d3a58e33ca968c1fd0bc54b3e6a18dcea3cb0f9c8f24027804e4b362b792cba596159295ec12725794b2e335856f0da2357a963c1271bf14b1620c8fe4a5870ffc2f152bf8ade159433586d11a9d4af66698cf71bf31a446fc52b98a46143c63c44018802124a95acc3d196e326c90c86910a321bf637e87ac9733149409384d90fce1ec43c492191f022e624c8cc6519a2076409383a5132238f28efd1df199144468889178a55f1f9c956c7891f014a9e8ef8cd0a54b33dc5ed8525245f0adc093922f22f14a766a29178a52f1024946c21b0bc53f5e7e48fd70dd23f52945c83f07314a268fc82d0a50f06ec06e5285a3f23e0293fc823107a0e6293dc12705a149d604f84711afa499c2b786d10dee199c6af4e4f80d2393a938c5250a1e3342312c6c70c4949b60eb8a26a4d73f447cd85a11fa949a626f901d05a925c63b48970a3e3049c8e8920f09bd)))) (q (q (ReplayFast.packedGroup 6 0xe74179853912c929061aa838b062a14e48578dc713ae4b3c5da49d7a2da451a4e6c46106860d1c16082c91fae35240c686090c16070c18a853919be25968578a410e571cac85743a792ca088e0138871055a0d3c1d3848505120a9c90e89cd0446275c06c81c5268e478497549d7831a37da111c343068e0b1c7c78222939b0d3c4c7838f031a1bcc33a91ce931f493437b498d8c66208a4c4c1bb037e0d1a485cc5722e231323a5c2c107120d0a1d3c3a7069e009c3a581c512151d2e1a7874b06850e9e1a78027074e242e8e7874b8cda353a1d3c6d3069e36cc0138871055a11840b88f8f031a3f5c6a482c9068649ac1aa83a7256a1b1c485874b232218cc6cd474b994e32ec6578c9d0aee1d2a485cc371872310461f85770c6634623a5c69712150e9e230802700621d2c4c48223051202841d3498984460a2405092e90c663562485c6330e250e9e0ec872f12160e9a4c2c343038a06324b2c6871a9d242e3a887aa90e3009c2b7834f24ae0ab4438801b1a9207a47808917131921c604f802708e215bc1a79257109f061c3fd47ef8d8e16cc31986fda376174a05bc2b720c9010e36385b30c662612013c027016e010a013c0270ade1b446b346b9a4aa1fbc39842598fde4952013c027016e15bc23882ad0d724b2c2308245013e35f46c38d491a4e499c427825924c227344b286fd1279213e049809113ae263c42789450dfb0764093835b1f391ae696680b724e902ee04980911372263c719867a816f02ec4388f8f1a92275419f8341016e11841568fd70dfa120435c80d9031a042413b85ff0c12182c2f180891f0619c418783150a723eac520872b8a724be235cc6fd090221c405b934707be09dc2f140b7816e02ee43891d3004e1bf40588011000602ec0498091090a120479e8f411e7610d425b87d90f720fac09681271e2102de4388f8f1a920ab47eb833f0682009c12284610dfa1b7424080b702221be439586d301261184301860f23ea1a0c35c9211176609669308988816f1bf415688711fae3e3c19f8341005209643698027016e024c04f826d031a00dc06c81c304ee242c1ef8481090a474c2308d328dfb21c437e930493ab03147e74871869e1b4c2b78f7910e121d69078e3c90e34afc2388027048a027c23089d510e2498443a51b5907a1fcc8b851afa6860b4415b8b82a35333b435a51a38ae21a246a7c6d31a9d462691686b6a2bb027c01b812924b9444e29790ad8a6628d284bc0d90739406e32a92169fe3145c6684fe18b4e479c358427f84fe124a2a5c09f09d613b41e8854a9faf06ec0f28fcf831a032401993469f9315ec65e4f9f99963dac66e4c1983aa30627c7c01f00463e160c680d9268d3dfe01183d11bfd3d3e1a88db29bff13c46afc1030251314e2b883fd182e040c2784c1b8da215c43448d4e92f31da44bc49558ed2255260cc361253925d63b48974982f15c45fec3fd025213c240fc11505a11c2e15b82d2805300a43854817a72e1ad23e6c519192d1a6634c83610dd91e8e0198023025d1c2e06a9346809b0f7c9a34027804e013402145558d963f3a021c24508c2010c385855524c21e8c3e68bfd196205e43b787990fee36923e6c0430e161554230824524c21e8c230824524c2049c3e684bd0e16118460d8817191a306240bc24508c2180c3078c1717ea16dc34a8639102e189a3d1cca1181a337409387a326ee336a3d1cc0d048a11843018cd70c4e37fc40f45558e16091423087a318a62ffc65c81790ede1e643fb855498a71c2c3d1824508c22a843e6c1790cf6482c3b747a3848a30446528ce7024e0ae4168877f2602374c1ad82ad18a51c2e37c82a104d600d49a380d9055a46d2211c6a70bf9010e14c860b1abe1a1c6ec91d304da09ac0108031006a082c0fe8131268e178c06480d90902120c0448279055a1b8c1cd87cd178a307496e84230f461f04385804323ad357e6af826b05421be26afc6cd0d0e082c0fe85e30902357a2aac555193539ce94588609aeb144c2948c7886c70adc6ba8f8082ff0d8c0bf4e35861237e60e18109031935fe35a883d0f021f7c6bf4deda2e2482471e4de5a0ca1ada6ccc7831f0134f6362927e995333dc67286c5103932365cc84bd0a4a3652636c823106a20f48fc8c51a2261aca624c1d90345311e2918d991731264671184dc903b46245cc4817903e1f8440b84dd09b210dc2f746418d7e3aea26bd1f905a907e62938d3c809b009c8e9824508c20ab402680c901b2125423786fd0dba121424081e504ee07e426b872b0bc6182c2ff867f0ce246b429c8991103a311c3208d43234614642978c6a8c8307648569081212e427c7a790a92156190403580e5086a16049154c47988e32ec65492f1193d311e6a18fc906aa40140c681031b9d207642c8fe11892360441e87f3103a189c6289171188d31266198c6122ca312a4c8c9911f1e0d54802818d02060424187831d26c63dfc7eb8e308e5732343959261189232bc6368cb0989349846f281d91892336c25e83a91ce6122a6f2ccf303b2149467dcf8507511cae67d92611872317462785250e560e6267dd26118bd32364c88c8d15a133b6883883c991b38c464684bd09161fe4675c7b103b20ea2646cce518db0764624d39707311cae25e872a9323319461e8c671322314a5ccc4bd0915) (q (ReplayFast.packedGroup 6 0x49bc1e04bc78c6e208a5ccc67506952d9601391de96c3084c53540bb82ea02ec0138b0d16b3366c4ead34707a200d4014809f0df21bcc1c6838f0cea099406e89d5239e03c45a2c6e109252c361bf86f8938f46d435848bfa376228a40ec23b0bf91c2e09184d887d316fc96843c18c721a5437542bb856e429a05dc17508c2207405d86090c1638c40938d6719ca311c64840bb804e20740ba80bb08c2049c15d90af07821b141f4870b0c6e084c41a884d23f2481c16982b717322f1a385c46116b10fa666c84611bda331a1e0cce719e22dd438586c91ab10aee093846105760f044e38b730c6e32a21e0c8bf19dd0aee0938ce719e22dd467b86c9097a18dc5a240bb903a11840ba80bb004e049c5868d9b268e00d40198023044a04c46cd934707a20f04362812723a611845778b610c6e084c41a8fb51f663ec47dc91f90fc2126c03683e905a6198c15e82bb09b21bfc27a87bf1ff12d860938b5996c637b45ac49c78d8a271c6468b62961b339c6788b750d92271e10986371c6522fe6468cd8903b049c363817508c2009c4e38d87103a17fc304860b117e2c3431a884d103618846708c47191d2c365b28c47168522fe3638ce916ee325425e86350a46364a40ecb0d1f56118445f8b0d0c6a1b1c426881b106a47e4093881d215e2f42586c12708c2479c2309261048a24ec3638633109a206c41a880f23f22c3245fc8bf15e52d162928d92938f009c0ba91df1b0e009c0ba8b45024e1b1c2308c870c66010c41a884d0c7247e4407881b1bee11844e3860f0c062cfc6238b60990f1b1c230881d23ce18d4426881b0c42183c3018cd7188e321a8f3cb5f1bda2d5a40ec6c716d6336c31a881c968b361c013812702ea479c45fc6c70c6620d440787ef117e084c5a2860f16ed479e2308cdd1bda332a596c6351659477e1ef91b99b364d1a8b9d02309bd42be160893b06fa1a941888d0b060d41962bd86ea82eb15bc4d38174987b061c1c785650ce61bda5dacbb5160a2ebc5d886350b66084c347918286c716c434e8362934f1b4c37c86f30ce6199c69d856484df16dc31c92d882eb269c304856f134e1a1c476826f004e182c8328c3f188230f45938c290d1a1b1431a8174a0cb269c137802720ca2b4c013860b215e1a348b98c6f03b214bc35a8845100a169c2bd8c9aa28f0d541d150af96a22cdc34681d90a5e1ad442288050b4e15ec5a3506599722d4c36386351afb0764699c6d719571ec41d449a784de009c23090651956269a65bcb4b1a662d32655cad10d8a32dc31a8837102220843108cab042640fa655c603195532de5a580430c72180c5a649a7804e09bc83289a7215e35f465b50af934e451c85791738d8a18d493f514796a242ce28c8b46934f1b144d390b3195a32dc31b9094a167269c31a915b215f3eac65749a78d8a2d2c5a789a716a1419665c8fd796a632c47d5c6c70c66084c41b8811207d3e3e30586090a7d388e1608cd18d560c2a137c0270ade09bc34388ed1b0e049c6688e2308c23e3c3048faa9f9f4abc71e4fab8d8a319431a8837104218842ff8c609f1f009c2b7868711da18245994e2398ce2cd4363863510a61f946fece3d18993346013856f1b0e09bc3058e23024e009c2b7860b1f1e18246a181d91bfa005c6684f8f83b2049c3048b430a46005c5ad4e239c463e3c291850f18f93e3e0ec81271bfa182467b4dfd8d8e18d436b88530eb21f940ce8dfd09b1388e3048b769abb03dc8ce82b2816f084c05b917884df009c137812715de29e41098637043e0b543c486d7025a35726acc63723712dbe81180fc84df1b1c013812708c2361c1378b6f0c6620d441b91f9101e20846fb8b0d824e271c7c08633162618843018b0c96df09bc36381270ade11845b78635106a20dc8fc882117a33e045e88bd30c42180c5e64b6f96da2c2c711862583b23562137c6c7024e1184312863324c220d412291f9127609bc6fb8a6a84df1b1c3198837104220d43f0880f23f20b04093826f138e183c168866314da0f9c26e49c78c662dbc30288bf168518962b784710da6027c3128aaf069a36646d98187138e47da312c2c108c229d4137c6c70c6a1b5c3ac883523f2049c16a82d10cc21894122826f1a8246440b8835506953d0634288ec9e7b1a749ad4f3b84263c0615b82ce9c6745cc36b4b6f96ee18845b74e25906e20843104e238da62cb45b5834d1b6537f625c81710ac937de10982d487bf00d401183de9b37036c06482b28c4316dc31c862097b7389436b470b96ea2f6c109870a9b330d34160837d06890f7e1ef83d12165361e2928d7f824e22726bec5191935359e292889d913a35fa6acc3611b3135263d881d9069e281c1a14d338c72010a68cc3df0b912ece093889d235129060ec881693af133c0c48564939b19d441649898f0e1e243f286d70cb613724b2c127255921c61c5874b8d521bda395cdfd09b9005e2bd80171c7911be71184de874f12ec6c942238af621fa013c34f004e21c41568223074e12142408289041e086c4e6835508de03643a5898903924d1c01981310c12182c18a8cdf215e1cac6e389d7176911be013834f10e20ab411183a709021214144821b139a086410782a7055e1a1c01486d3013e11843fd81e508de00dc304860b0bba0b2466f83491a02352408486831482) (ReplayFast.packedGroup 6 0x474443f811d0af62942427cc6716ea33c41098975109e47424bac11d14c5213e3a9875923f21b5c32e82d28c771d4c3ac91f90dae197416845c3804e15b44d385c28c433f0c71f45c38086009c61d84c70ada1594593897508e2275c04f863b0c42213c1f189a10b8627547f88c9093ab14642978c788bb318dc5ed45c38d8a170c6778b730c6e084c2ec45c38b861a3452049a198ce33dc64981d90a5e33ea31dc4c70ada1014278863b0925170e62d8b310c6e456a021c027008600a219bc4bf0a9908362bb8fc8805300a43448571066e4d1c01a803300460f748ae40438086009c34484c70ada159410686a118350cde4768d4f1b350836013856d0086131c2b28f7f13ae1a24369809f11aa30ec3718d4f066e182410686330c6a2cb44d08b6d03b22cf435186830b8600dc20389d4967b2cf47138b6916ae15ec20c89cb83c64282310c027098e15b44ea8564841b010c3018027008615b43638837104220d4407882310be131c2b28609030e275c31086710d4a08342d98c5307c61742451c1d7145d083634486d30dc60ce419b8d4f1efe027c4d089d5080e00dc10f904d0419188634486d30dc60cdc1998c3b08c21a0c68c8207004237fc1f188a313022bcc3108c59198a2f341b08d0c934316ac4e5857b1341314e2b684c713ab27546ff4bdb84262f6a479c6ab0b861a0a021c02711e6010c62991a31876317426491b898bb18cc3638835101e31741f18db918bf084c53d4c5d8ae213c4394849298a7009c8d18027187623cc02186c708c2477c66d8b6b0c6a21349039171199108de33e8673046d23ce01388f318771a242b888ec96b3084c53948f58d1e1a446674237846e17f2479c0270ae223d4021868911e6353c5ac48f391e630e6363890b8c6649fa479c6c70c66214c3fb8461121618cc47948f5808623d25b8c1d924a523d601386890ae2353c47a4b5f8cfe0d0a47ac02723a6118447a91df16be15c43638835107e2dc41fe8493256e117c28686b696e31b1c36b87b10df21bcc1aa868b243245bc3b048f588c2477c47a8d3d16bf18d45968b5f03b23dac5ab48f598be07647cf4043804e1a242b688ed008505fe08a8f808087009c263856d0aca2c9c238817f0086027c47a8979109d23d623088f50ada17fc5998c610c6a269c3638e2518d123d62b68405098e13c408a84eb0a1a11d42b2817113ae1b1c34486d3013e47440ec87530eb247e440486d71f02169c31a8b1111ea0b042498057006e16fc5ad86830af61aa45bb417f8086009c0bf86c710a61d5c20284c70ada13c408a856502e22dc2430c761106a195c944417f8086009c20285ff098e15b4278811509d614342b281710c6a05fc4308b2f246a20f43a88b71834202842494861804e131c2b68565164e11c40c3809f12aa1fea0bfc027098e15b42b28043080a17fc278811509d614340b8868910c22dc40bf8c1b8da634ec37b4b718ce21a2c70286b5041e33b20bfc63502fe1a3435a883d0ea247420bfcb7123a235cc91a4043804e21840bf8c1b00863eac599404388c215b4263856502e20c7c31986c7106a214c0219261101e1d5c148872f23a2045409284ed09e214341f18e711b7203941098e5526da029a60dc02710c205fc5b5863518ba131c2b6856502e21b1c42981d90eae474408a84ed1992143443f857b134e33ca0bfc861004e131c2b68565164e05fc5968c390ada131c3638835101e269c60d850d1f56456c59a4c398d8e30bc41a883f0a5e48d462c88e9212a317a596c633165905fe0bf88f2983713ac1f188a2976b214c3ab91d091e71b1c6be417f898e15b42b281710c6618d44798b3d134e2db429781d90d1a1ad441e8845108e1d4440287b123a21cbc2d385ad2432049424d858101ca05fa593c3fd18a6275627880570925206e286881a90c3306c013481b822a38723e6c56d098e018405dc05d09e1009e01380bb15a10fa62bb87f510c236940bad23102e236fa013c3e90c12009c1f480bb02ea2c3430187cc82eb009c1f480bb02ea180c6cd89d50f9b3f5c2308cb70c6a2b3c3638e2487d302ec0ba91d308c21f341a68b0d164e1a1c47682ad090217fc1ef934701b6182c1f4893b1036083c2f1867f06860d5429c8bb5159e3dbc56a4bb596a62cdc5a69165168d206e3638a6f0c6a20d440d91f91e010fa61f48264964f1f3436380bb02ea11845938ca7195e18cc64c4b2782ea0ab405d82a90d8e2ed459386930d6620f45378bd18c6a208a5dac93b1b32099401880351f092d9625f8b46964f2ebc7d58b0490372edc5d88bad0aee2f423e6c0bb02ea1f3440d8c3f16ca02ec4388b8f11d230ec2db8693187218cc0138f35164d206e0ba8b650f9a02ec013887111d22ed437986f90d160d5440d8dc7195e084c5a8481b8df20d54386c70d0d651f360ba80bb0f9a11842ff881b194e32ec6598577004e2f4431a8b509037321c36380bb02ea11840138ca90c6a456c426881b0c42311a654cb4d169215dc1e0885f0fe645c45a34c878d8e02ec0138b530c6a17fc65a868f26b51f3605d8175190e1f3264fd1e91b01321e31986c708c2321c6538c9990a61fdc8b88c9c991b0b041a54c879596118431986c7106a20fc1cc88530fee45c464f4c478a3232623e6c0bb0d8e32c465787cd0c6a009c5a547cd8d1a1f343b04bd18c42))) (q (ReplayFast.packedGroup 6 0x260ae8009087a470442b8015000a0be27d0cfa126854be636a89d584e62752712c0fd0572389297bc05101114bd60939342a5e748cc978d1fb268535166a286b2a5d31b3437152e3823a40ea96ec4710ac50e161c2838301b9316e1a68c5a9c97392c90452db83b2169a96cc57710714b563168d050bf94b4e04c809f09214b4631c9142a59f026c04f856899cf389c2444cd399a615d467352cd8ce619d40895293a5260212965c67f0ce20c22666c68d19994b261ab8782a57f08f4182519d818e467295ec1bb2481483e9078c68a4030a242f182a70b7e16ec1354ccfa402333a864c289054e09aa69ac57b1a6935660df8d58a17342e475d90c91d314ae620c8cd4a56b101424952af8d961b1c61252ad8d921b2c60a43fb87f6132427846578cae485a953c6cf1ef14a9604d809d239d499e04f9266a51f07341a2528b86b60ca2944c0c1019a0aca93fc29904cd49ee2cc8566a4eb0a6431652718062329a937c29904c5015602a9198a4d7035c9475183a30639da2cbc0310b2d499e1e880369d4b3abc7d38ea502ba3e1a92ec64b0f4e1e9292bc0fb02853abe9298eaf02c6401a929c15702b23b0a926c2a104d548fe30e824e839f0c2c0e78306998315dc2bd8cc08f071e0c16743e18d0219fc1f04ccda4023332916c2a304794846257842aa30346045bb520f984e0d5c5ee520986b60e92902c475091147c619189e0a3d315dc5c95115a22a3aea859c6ab1aea1a0a5cdd0b31735479e1ad8b7aa3bf15ec60451d1987e0d6c60051bb861646e60868682a36b2b548c68aeaa307031c062839aa30333dc1258c269aeb0b0c8c04b679aea14525aecb670aea2d728c0c2c5006d45ee2928533146137fe3468dfe97372fac1b58b9aa2cb07241cd4c1f984618e460f515d937e15d44d7515b932e143c4d750e5897e16149144c73a1ca14946394b7f86b60d845bf4c29985230cc2918c3e9853149461450e5992a148c65d4c6b83f231aa86fca5b0aea295285dc57b0aee2b5a5f0c05f025d2e3e5f0836b171d42ce1b0835b171142be35290a6820b04140838682a14f0b141835075837e0e6a831c9310731329e18e8ca691eb1acc1cc88f4999f1a3c6674e739ce643aa28ad07520c614ac28a8c7aa12b425459c853513fd425628e852113f514b685985130a5a27fa6bacd750a52144c59c4d75968e147459b4c9b9aea31bc28e8c9aa0eb3274524851f18e1418e51d851114a5280e5a88b5b0a2a280a816cc2b171a04ec50f481b8426206a666c6951999408e06380c507393fc685d90df0c3a43921f0c3e1058d3f5e25d8ad69f931b143638cb89f8f084c5374dbf9b7e21327e1c38d0de92d9625e8b649f7314647dc4dc79b8e45f27dcc533149d3ed615b8e8f0a1a13b408a92148087010c2e94fb387fa122209ac13520e92cb61f18b2c87ef0fdc2784fb18cc6153a7cfc6371f3d05d641e883b0fe645fc0ba854e9b8f20f441d88450fbe1fa44028dc69f5703ac915485b8d1a216a7cfc2130bae20d2407c57310fd175e40791f905aa0b3c08a86610bae13c27c2c1db02764002396c5190e592dce31b863316e5336e1098cda85771a4c15d4f7f8c6e18cc5a74f6f8fd220ea7b5c1db1d86056480344dda03a13727b1cdbf0efd3a0634b84bf0b0a3a0490b4f35842629f271cce39242d3ace28d8f6322e1175e1f185d69c8339042d3418f8aee063a26bc5770af6293213ac21309ae09d245fc6c7117d233e83188ce9ce3487c725ce4b05a139563c087409c6312b42c94a0783b6281a715c573140e3532712c123204536e602b812e98d736e4635851b146137fe35a91810dd91cb6348872c9bef036c2504ded821a4ed26e3d02d0a12055c2d34dbfa40e153a6dcc5170a6228fa6b9c57306aa353245dc123204622ea6b3c2ef0685324e64985689ab3473c71583449a8700c401a84d096df048c5b74d3b81921662698c82310be1baa62ec37f18b9346636286c719ed33ee3488d3099e715cc37b4cf18cea1bd2676c1db075133968f486b499c3048c51d4a418d8e290266dc7910f120b3c32e86570ec1336625e8fc699af1a4c3478bb098e714bc6394cc98a66292a26dd17b09b5331e15b869305cd30a62978c28996f11c42444cb5858e0d0a657cd431466292428d8c9c99531a34349868f17ad329e0a78304993312b46944c93895a1662643d2d51005319e1a28347013a0b1a630c09b013a0d1a519c5330a3214bc51942c7858e0b2401b4c5d868a19d43b949cd939a2f6a62dc37f077d31661aa86f68f23211c3c84c538532099260dc0db0b252f6e1bf86f696eb1a3481d4b6d80d24b225b4c50d09e5207e25c8663103d2d5e348851d0ec12cf615a82ce966305c41a2498186fa0b044c04b2d897213aa593c58521d5298e08a903a903f207c2784779a36e087226bc4d70ef1290636286c919cd275e160838b068927563d583a88c77076431d81a2802f143c00b49a78af648da4d0c50712eb1fac3fa486190c2194432e903a909f0bf41a5481b8732170e8c1883d0cc23aca021c65720c500a667686b6804f009c02180288667075c0ce40438b86009c0218609187615b426385650da636cc1998d4d0d12353c0b8881b15de18dc53c481b909e1b1442987571342474440d89749343268408e8a2a934306740eb8a2a92eb1b14429875703b2) (q (ReplayFast.packedGroup 6 0x187c45b80d301a223744d586a10d4a0e7498289af06c21da498886bd0d76448235ec6a10afa03440618025003614dc35e812f03ce416498f4943915e079c18b8f8491bb250c30f88dc92db01d403891330a06409a4a1c57d0c3e22dc352857b0d42249406880c300e2079c98f81db0276400435e9006916f25ac2d586a112da15ec4ad461f8afa250c4ad857d1286222c30f86af0d1615ec4b686a912020c5c15b8a63116d250e0ec868b102d077642387b103ba0ea2424c95b06c2243230fc57d1092187c37280c301a2079c35780d500e201bc2cc8943062e25fe8148ec51dcd250e30f80d10afa1abc039802510b6247e1aa8ca6915718b4122876e909315f4345888b0d6a2114375c80525b5187e2be868b0c3e1aa44b688b303b6205a30fc68b0afa1ad44228805018603440f3861f25b6222a30fc6af062e009400d812920b115f634586eb0afa187c424891f115626bc4df88b3097e45f4396883d107621140b887810fd220148f985090b4e24940ab8d992686253a455c91f109215f4375868b115622644a186b4915722ac4b8d17d1287426c42248ab8cea227c4a186ab11521a2c33886b522d620f431c87f3115645c44a3c4610c55250e440885b0e5a0d541b58171128e221248fc5ad0dd5212637588490a1a1464297897f1c520ff44b948e780e601c488782df2081212633988490ada1bac3578025003604a42768c170a8123461fe854091131e4c4da484981aa034430f85990afa1bac42488890d561abc03a807300e201bc012801b025e14f488790411e12458c7fa815921ae22a2444c6af0d5a2224302897091131abc35688890ed218144b948898d161ad441e87df1111212634589af132e12ec6e388b28c3f15f4375866701aa03442d6861f0b261bc44248675105a1a2c35486b5108a201441e87810cce19cc061801b0b0615bc23c91cb015e169c4a1882311a2247c31a88e691a323447c049438d961b1c4a148498ab23f0230fc6eb0b5a15f4424861f0ce60344012818b119315bc2b2461f8d161aa435a883d0fe6030c00d861f06a202bc464890d122623ec49fc1791a1d232634586b5108a20142d380d1004a490415b903b11920d54468c07300e206540cd8f2c91931a2c35386b510762114402883d11a21694075893e8c3f1a2c35386a90d6a2114402883b107a23241aa85a50b4e03ac468893f0d921fcc3c9868b0ce2243447d84bf22e20ae46e9883108c2187c1228631123d24fe3b486c90fd21e2c3f987930f02019415b82e705d23c344d2893f097e45c46879343266a374c28381f7078e127c024828d232d3c366c8815d03521fcc3c080830e2a4ac47c081951a1e495a6c8c07500de3bf42f68f0c91931a2c35486b5108a201435785a703a20c641df45ad8a3216b2424c0d1004a27340c6856f1b2115f6375857d109223226d7c1271f01364633388ec8b5b1da44b986730b59212642489378a3214cc44c48498d521a2c33986b5107a1e043ef89371b2236bc4408849131536be00d802502761da44478f81182e245a6c8c90d113235be15b898a926f1aa4345867501a200940c6882d126e0ae46b7898b113135be2ba89131a0715d409d889e926f24cc2ba8936936b0ae419448c9919223324c5c53325c523262bd86eb0a32453441e87811316253c464934293171bac28c914d107a1f7c2bd899b0cce232471e89970ada23b22f4c519229a21143a2883d0fbe03f44cb856d0bd2045448cc3fd09e117a60eb816a80331e0415c9335268620c401f81170bd20f2c6b780188afb15f4985931e9193047498f45ad8a1a1e3c4bf457d919a1aa435386e50ae61bac34585190afa15d42bc85ad123a26d415b914d124220f441d87810f160bac46484bb22ba262a464c3a111920a4c3f487690a1607dc38483cb08421f1493b822e91930a4c36582cf06ee07b488d879e8b5b15d42be86eb0a321b941d0868b00e201bc46486b5107621143c587e9100a142c20c8919056e0bac49085e904560aec3658d0320760ddc01e879f0e32020403f816301d216b248cc68b0a321aa435a883b0fd2142c20c883d0fbe244c482884912321a2c03885ed0bd236bc384491980e601c46c887090b62182c48c48498d52199c42482b911f60d34371856d1112241a464c5750ae612ec46888c922bb199c3399318a1af17b48b549cf80e20b7c81446eba636435c37586a9124626ac8ed899300e2009400d88af025e14f409d81231f0d1bae98d90d713b24c1c06a80d10b32264c4d591db00ea01cc038915d221e41048b186eb10be1f7c07e88ae8dd71a2c90b86eb05be17b449186ab139d457698d853d21af16ac35090d71336199c339856f2629266e8ae857b0aee266a98fc8b30af6226298dc8dd0b561a8486b93130cce19cc4d7857713364c662b693159f821592989c57b11c54c464b9857b12f94c36457930b81a2030c0388025003604a40f081d7023a3dea983c9d90af626aa7e0c0d1004a3f02982c90d0af6249297fc6cb05721c2237dced30bda3b7a128c03f0df60942731ce6300fd1dd61a7877490e721cc2f152fd8f4209745af51db92fe143c4c940bf83da02fc8ed437b83620dea7d9c5711f654aee3668f78a55b1b1495652af8d8a4aba714c56d1c51348614b8d20a1ff01a495d4e9b82b23a6a42bc06921fd0be6221804100f9) (ReplayFast.packedGroup 6 0x3448be8921107a20ec1aa87810fd21bdc2b9859323e615b41fe881e80331da426180d501a2030c039807100de00642b985930b5602c40f3801b0a1a14f408b812110d60c5c480892320b2419c0ed917d0d22045427490011d7641e40ee91a9210e04dc1284121822e034406a80190b2615cc2d584c30162030c0f3801b0a7a131c2b6854120d604844b585e7125104860688073004a04844a482b907fa13c408a891f1ce104868be88470f62247c90f411781a2035400c85930ae616ac26180b10186079c00d853d0ada220483585e91109006e00d888120d6034a00dc07100de009400d851b1d5e3a9409784c7022e41ac2be851b0ed222a43c7892c822f0c5c48081db211d02c600c85730b56034406a85930ed2130c0588117120a2204491917d107a1f7c07e8e2d120d045e2d5906b01a607a4039807107020c3c15a811712921a444c54117a0d6034c712811712f238b44c941178a360344061807100de22a40f08eae81a722bc37588848163034406a80190b2615cc2d5853d098e15b42a0802500362ff200cc769098607a427f85750c3e212400c8bdb112e241448988fb016214dc712890681631da4482853d124615b42f340198c3e075c26184ff0c3e212406180d103ce02c44aa890120d624a406980190a6e38944ab40d380ea01c40378ea90a063af200cc6cb12aa21b42ba895f018603440f388b30a3615e43b4807500e2019429e896b0ada45f434888a90b5a20f40ac84030f02400c4b1933509f6084400c40b189fe030c06881e70c3e01d40378025003602c42818ebd02b234aa058c4ff018603440f3807500e2400c27d850100de3aa46c4861f1166146c3b4806511ba487c3d687a90e8607dc0b58121022e02c403f8715254208b411880b9083a398a058c0711b1207dc0378ea900ea400c0698065016a02c4070822d1e5e1d8c9b586ff1ff60f2c166870891bb130c0f48c58916701d403980711ffa140c83d4849909207a44598bdb112e23ea459c51b01a2030c038806f004a006c0f381291d49229603a80711165212628d896d03d20344061807500e201bc42488a503ce3abc454896b03b622ce8038503213d22a63489036914b01c403788970dee248c1d986911d5e40da424c7691a9a0d5442488a52446183c48248a58c1e2552424c2b901a2030c038806f074239c40f38f6a8c3f13fc2ba876909862204447889f20d6221430f86eb0c1e22ba375c2b90d961464348914d206e20f408a87810fbe387499a8893041e12ec67d91e31062173c1f185af0bc6229230fc4c3110241ac44284ff0aea227c30f86eb0a7a15b42f446eba0d6221444b888b0ed2223c6a6853706aa0e943d58781122e4d0a30fc881112e076444545e98ed2223c457853d0bcf1a441fe85ad8a1a1abc81b853d022a386227fc4c30b5613fc45788810a32453444b88450dd6222a27fc5ab098613fc491889720d625ac4a1894903b604547d044ff8a3625c2128c3c304a1130e26181e911ba187c42485ad0a1a45344228805107645fc357807500e601c418c88e30af634341aa830f0cfe17f491b88a88987179c0f488dd0c3e21242d686910d5e0354068859900e6009418e83191302130c459894f0572262a261c50d229a20ec3f4917f107a1e04348807500e601c4362857b1a1a45ac1aa82970c860c3c15a84ff0bda364481a8507036a130c8b080e90bd2056416845e990d243fa2f3c1e911ba187c42485e90b5913fe03a807300e2441480c85e709fe1c222f4c61f05ae4e422d6c50d229a20ec8bf87690d5e0354068859900e2239c2d6897d0a7a22cc09d90291336131c2f448e78a1a1a4406a80d10b3201cc03888e7124a0c2c15a898b1165239e8a6883b22fe1da403a807300e215ec686913521f60d5486b8305123a181448245ad80e615ec2d68d0c9093187c46e850d03d2239c08a8849135e1a340688073004a360481b883d12661e044c08f81121922662e087a0909326bc286807300e2256c44c8b751b02212415a8847061e1ec450348e791ba187c06a80d10b32239c06880c3132e2262473c76912e61abc4cd853d098e15b448c461f8c3e2332424c90d056e256c4248e708c3f41a447380d501a21664061861f260e265e0f080711d4e265c7d4815d1f11265e0ac81632011250e06880c300e2079c4b58ea703b63ea40ac9008926f0b5c18c48e7915e4c7c2d548dda0d20354068859900ea01cc03888dd0d8a250c34689371b0220ec8bf89970af634347589163221e41047f388e7052613fc86b80fb036a05640a081f71b81265e49b906901a2030c038806f113207847524937926e250e46e8943132e15ec28d902e9287237483480d501a216644a1899793561da43078972928701d4038857b0b563ac48208fe702b222ba46ed069135e01c403788b30a363a940e888dd13b2453441e88450fbe201407e89971c3a266c2d348dd935e187e98985aa8b3f13dc27a859f200516b64e790fa8afb1e3c4bc41e98b5a1a8406980d10afa1a941ce85ab1336187c2cf850d03d241a470e931f22b6245c28d88491f3916b630f85ad0c3e1af44d548b7a126482235ec51b115d187e2be861f116e1af42d588dd134a1aa449180d1018601c44a149a58afa187c35e80d501a216642d588b7018622bc0f381db063a424246ec61f0d7a16ac4d546bd8afa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b1c4914c218a5e45ea387c70f20912f5e56a835b15311e363c68c2106ae2f5a695c78d06c20d6c5c24d09a11e3aec0b0900097372e6c9074d03a2f22f4a0b3c16102ce05a47bd4cf3869e33ca61fc127187d26fe0938a4a925b047409389fc92471b243658c1091cf407c76e48e381d2360c0fb4147835213e40a3481d852a475a05ec685055a0c7405e47cb812a26fa05ec7cb017a1a241568db91a12238c72386850d1214f23e5c6850d120abc156831d0f9604b468447cb9a72066c0cc8dd51a4e36ea118c3c503ee18743eb87d508d1080624b8e74817b02f4344812c817b009401580310cce19b4342866b055e0a9c156831d1a12080411881131b2e02f406e81c5061238ec11d892d05be383205ec66d0cd608c4089820111ce0ab4342831d0d0e48746fa8d031c8603a407c8033003e00c434482a71a56103405e42318d0a0ab418e8d0902121f2c0de82308f9736ec0ca8dd484630ab415781de8403239c1568685063a3424157815902c6365c8d58dd4817b125434386850c22248c05e871524a102f634286870c22179424a86dd25621f2c1008231017a12ac24440bd8bca19a4333881d05ae050405e81b7036a193442d8d45087a396a6a2c685158908c62f28e611c420c342fd8e6e84034a84958820104623fdc88f82d71cae393471b49238bca36b46ce892305f217ec38a8d8f25423fda695c8e7007e12542198d119cea01f2684c685063a358a681c2ad03c6340a471cd0911c5340e6848d0291cf007c15782ad11cd342634286890a1e14645694d0391c635c42d18d5691cf468447347278e4e12da67dcf831ee60a22473c685063a344202dc05b11cd107e1488e6c802b005420f4cf3869207141a14ce1838e15649324ca783ae329a663c4bd1b2a1532653c1d913c5318e087818a98b30d848f34c51976e300c1ab8c40989b302c5e0835718992ff65b08aae97cf12fc2834b9781ea022a531c1d9246528fe0938c50941712ec28984d8940f049c90a4a03823a21824ecc571080a4b4a4e7c0cf0196027c04d927a939b1b8424749bf851e43fa4d7c34d254926ae0bc9046811f0d441a6808e934b0ae4725499b9e723e2a4cbcf45208606647cb499383aa04747cb49818d9635f24bec09d01360b041a449799e923e42066c0cd0196023c1ca4973813e0274318497189d210324b6d2e1084125ae04e809b069a0d1a4b1c5371c5d257e2a08e2890e715c420288728b0700cc26685018b0614042b1495b869e09ec14e91cf038a03724abc0370312319a4aac09d013e378a4a7c40b251925262df82191c09250e15e811905a124de7c191ad0c5924ce2b98da8925b1a24494c12714152496239862a9247369c6d08d9d01d20c32490c561234d051607d8144846307b4118491f893212da48ec69325f63c0248bc0611b921032489c661059d099e31b8266921b097449d48e3823a238a483c1b524ad241607482f89203338463848bf8c6622fa47dc6931a89239e34386891aa9238e34488dd824e28fa466c4d721bd22ce15c824b065922be0dd8720915307040dd89cc914b0dfc90648a387ba15749a34893822a224a44fc307061607248dd814e91274d0c2869188911f160c099856284cf084c133488b9d9e10fc86c488981e60782442c571080a13aa440c4ad06f121de0e3928e90371a3431b881a90db1a24368856d0dc521ae2bb90ea90d3017c2754863a3c612ec8ff484986d60afc19347a984ba0d1c1a1867f021e371431847258b8218b2387c7a90e1e1c923d6c103020e15923d4c19b0e491e366318be706d62e5a3b4c4a724b51d7e0d580eb05b51d0e2b884f28e4b3d1c0ca8f368e1f066482246eb8ebe1c9235ec03f00f9187e868816902ba409a2f4c241047a0bdc91d414381fe050a2f3c1050251170e10482628b5b15140c645ab841234222d2c3ad0dc5167e0c887b48afb00ec03e4579857e0ca2280c1c7031513fe0e59308853f080c14f823a89f7007c04444c389560f5c30d441d83b2228a1e6c4a9093a16921e5c4a90c9d0bae034806b05d50b3623c858284cf099c021c6530085099e2e186b284a315d42d3420b8e1e45320fbc497096d07ce030822483d314b450141dd8ae2124a0bbc81910c504fe905854e827b019c0bb412f8bf60c92090c49909f23fe2069c49f078e107a068c26704c6082c31540c3875e1b8a039c1b71b6101c62dd862c80cb22243d5401b8ada476200cc8cd098607a403a80710032006c03285ab233e15cc37b80730b3e01cc2d588a50b42030c09d8876818701c481e407381a2030c7854065825e04840328019027604bc00d82d701a2030c0f38317111607648474065803204bc090813b115e006c261807300ca034c1bf8937026f43e416f9120825f146435e41218036006416b80710632409a00dc0190986006c090813b03d216ac2b986f706aa1a7c15b82e90f1a1e047c641218ed2223c29b812081ab03549a141219126245c7e740d5a03a38f200dc01b10ed019600c813d027e130c8a68845100a20ec3f4878b107a1fcc3c98781056e21a434f81e901aa034403285931a06227c37b8bdb0d9212fc8b88355110a41cc2d285a71062141c24f83cd198e374c45481f301d60a340249294822f0d54679401b8032006c09d930c816315cc2d3401b80320adc261853d0276150428681e901aa) (ReplayFast.packedGroup 6 0x338a090cf250026126c79481c10173168c78940139e4a06fc78980131e3a073417140139e4a07240a382051d0a06fc78980131a423c3a009c1211e2e01ac79281c90172069414992e5262e002479082df046a004c72190ff0293057c79340b99e4a07240048f2102423c5c06c8097012602e47918f1107ae070c0e281c71e1e3c74794814909ee47142298f26840b06fc7898f2503921c1417141bf9e4a07240a381211e2e069412681bb037e3a147888f1d01260a4c69f41c981d203ac10241478bca002479081471d0a11540048f2101b210ba0a3c5e500123c8479281211e2e01ac0d281470c9a389c79180972455051e0908f17052608ac78e81c91a36051a326c5e500123c8406c86e70c9a0c9478f464d80821932373c0091e4206942258f1f008204f404b86e680133c940048f0f037a3c4c690c1cb05c7168479440099e4a12640908f17034a348479382e31e2603ac00485031e5207340e38f1d1e22399414982df012643fc0ae8d2f1d09002679282e31e26126407580091d0a34847938d2f818a415a171cf250932048478b824d037607040df8e851e223ca478e80e90a060b8a690cf250932048478b84f91a423c4c12681bb037e3a147888f1d01d20b8a690c5a31e49346e93e8082839306fc0e48f1302ba3c3a39dc4251e3d193632681211e2e01ac0d292ab01263c440e181c50e753456104826a8e0b048478b81a5039607340e08f0f0e0a3c7239dc73b1e39215e1359347063e3802382cfa31e251b9e2618f22840b3c4c1268e84828f06fc0e481c51e2634bc78741218242035c6e98f1a8243081478780c5049a3c4c42b8d9505ae3cac78780c501ae1b9c79081470bca08f4010803502420222373c0d70dce0dee2fd823c840b3cac7878e8506f6346c78981bf1e3a070479481bb1e22035c102823d0476179416b8f2b1a2a1cf43fe8d20840b3c4c0df8f1d03763c4410282030e0a3c6268dcf2b1d0a05746b88d1b007e38dc78a4d1b82ba346c07381a51c8e01ec0068f749c8f0dec03381a501ce346c6a392ab1e220a5c0e28f1c9c87036406284531b833fac0444d95818a035c815485782be022c22e8f26828f03141298f1f05ae09347898f25094e0f0c075843510ae108478e87c3038a07348e08e6500e63ca2090c24d1e2611741298dc11e4e3c7c7908f25028e470c0904705869647c21bdc37b0c9b3c9c7418169037a3c4a1bdc64d06f63c4a326c0d702ba3c3c78d864d1ba63c5a326c0d91ae205747878f1b0d7e1c1479080e7034a019c0e48f1d052e070c788809325ca4b8432685410866115c6ca84208e0b11442a0464d8bca17b43828f2086f735c403381bd037607040df8f0f1e223ca478e837b1e2e390c14b86e90126069406c82db05c61e9c281864d1e4217943824dd385ea374a1bdc15d1e2601a41bd8e4381d23c921bdc1bf1e3a0a5c0e08f290dd212a40dd8f110126069406b832105b64f443d3864d0bca09047c182d706f63c6268dc2d7053e3c64148809501ae08ec0fd8f150042090406291a11d0a346c25385fb1e41215e0d28297094e215c2818f29038e3c44732809321fd215e42b8e4f012a38ee0088f19084e17947c14e379d0a039c06b81fb1ec23d2c79085e51e56129c1868e5d1e3d34be6978f109c5f0a7c04a8f189c430b5c11d48a38c5a228a181c29f1e310bf68d68499053603a421e82fd1c4200e401f80411e2a3c7c0fd8e5885fb01b46928d230e2a1c6494c84210bca3e0c11e82411e32081417e83030d063c7414781b903623ca416c8f109c4310f44d14dd3847600c49da463f81ee18fa126cdd31e4209347954dd388aa3ab20a4c1b500d20b7c00792e526064c5c0098234801f003400781489b93042c8dc4db99e4a372407a8e851e4a03dc7898db91e2e031c7108f211ba608f2710c0f71e2603d4742815d035202540338f2501be10f435e8715100e37561488f2a9ba700d4064861a9b93125c24c8dc79e46130c7904db9812a0a346dc8d1a8f8b05743e24dc188aa17ec729842a9b7701bc07a80dc851f025414792e49b7312747954db1a326168c7934dad90a23c426d0c0f301de3a1442e803f134536461d88f1a8f8b055478742e5a38a0324044424d9b423c3c1528f1f094e36448df8f271ff21f1493b80f3049a022c8d08f1500420b9414d8da78c0a08f2172cf17052a17b40f682351e360b7c1de82e51e3936860de8d9d8e72365e1de8f1a9b2b0f0c78f4d919b2246947874d9181e6140c2ca8f28810f007c04349a381d201fa42ec43d087610d47428f2708b23c7a412c2f51e350f7614889a2816b0f747958f2909520a64159827710ba02d478a8f1703da184c14a8649104a4c5c11a82d706263c6a1eec299056609e442e80b51e2e19f433983dd01b212ac2568f2b1e4217f479486f30bda0e6c78e86e915f10f761ee8d251a46484c9a3485d84ba009c3ecc4ad114502d67c18f250bf602d2323c2ef1e3502d614c8f831e5612746ec86130bca0acc13c8d251a463c8437184811e3e0f0c21a84210f8a4b843fe87d90c9202d425b444f889e023213ec33b0dca09f442e86130c8e3caa6c7c0952245362678c8e4d1e21360e21e87689ae312747924d578c26192239dcf0f1d061cea6aac4991e4935160d293088f2b1e544da4d399a723bdc21e91589a7310d421c8f049247)) (q (ReplayFast.packedGroup 6 0x3c5c0038f0f00060b7c78e82fd029217940c0829d05ae002478d83b1072a3c940e4839d00d2363c78c8e4d1e22024c2c4934503da1ff413e8f1485cb095400141e788aa00cc00f82e4829300cc30d80071e1e0bf407c8033092a12bc2558f291e463c940db80970392079c72f842d02923c3a0f3cf250392001c7878069092a12bc79481b705fa12ac7918097100e1c540018033027613dc2168f270896114c78f82f91d09000e0038f0f00d20bf40198003092a12bc2558f291e463c940db809703920b6c3ed81e7085a10cc0fb41e7800612bc79480071e1e12540db8f2503920bf42558f23012e01a49a292770bca17ec1198f1680070604001414982923a142288e828293093422981491e25000e0038f0f00d20bf4019800305360a7414c8f171e3a3c640da809503ce10c49724141a506270a001c0071e1e0bf407c8033004a00ac0048d251a4603746dd80df01ee3a14789815d0352050487f91c10126000c38d8f1100fa043c08884331a39095614d80311c41079e98b8d8d138506066b88f2a800f001c795410d83ce3c4a003c00705320a6c78c8f17021a1d8c0c085e5223d06060868763000e0a6c78b82991e3207d40c0875d1e41060600380db0066186a086c1091e22001c14e8f1d05323c64191829b1e2e07d408680db05fa03e401992ed254609540c086130c3a15149a38f228363020c21991c4821b001c06d81091e22009401581a703623c4c7348f1c800f00ac21080070c7e3c4a003cf2b1ae2042478881a7021a001c7918f2b00560094004842101ba037c1eb8f1700d6024c17e80f9006600c41909345253e1ff41cf8d8f0c9e3c643098856821b0434790800707963c8a1cfc1091e22069c0868f21000e3c8c372839f07971794261439f87ae3c5c03581091e22024c17e802b004a002421080dd01be4d143fe8321253e001c7918f2b07963c7407c8033136e0b5c1cf831f030215146ab9346821b3cac01580250012108406e80df07963c741eb8f1702123c4417e85ed094e0432003cf2b00560094004842101ba037c1e58f1d07ae3c5c0848f1105fa128c0038f210bda04360868f13034e1932086c0df049a03bc42e87691d09001e0038421021a042c0198d251a46186c35385f30d05001e0038f211e56128c01580250012108406e80df07963c741eb8f1702123c4417e80f90066186c2f2846b0b323ca2003cf2b07ae3c5c2f6802b004a002421080dd01be0f2c78e83d71e2e042478882fd093e19340d38f13049a03bc42e80071d09193604989b705ae35a2235c06b012606cc4db832105ae4a7c1cf831f1b7910861eb8f170862193478c81091e2204342108f21095e12ac794856b1e463cac0d985490c3a11ac57344219e4a0f5c78b84310c9a3c6479581f5092a042478882fd003e1d742f6876b1b1e1f1c0d984211e520f1c373c4ad1e4519361e58f1d0c9a3c6c1788d448c9b12541eb8f1700d60424788809305fa4d143fe8f2b0dce12ac2568f210bda355c018802704d5108624a80c90842215432646e782123c4404982fd092a0f5c78b806b06424a7c79592e525c2032407c801f00623c8c235826b063e36f479484af1e423c942f683c725021084326ce8508660222235cf231e56125404982fd00d60b6c13493450ffa184c23585491e5212bc79085ed0c9111ae24a846a8a0b23249a343cb879610c60e48f2487973cac32681091e22024c17e81b107ae3c5c03586e705b609a49a287fd24ee00cc3828f29079617b479084c3085a3c8c2268f250a92372c78f43cb8dd20d541eb8f170216042417e803100120f2c30985051e3210c44e147058dce00cc6f78f2109fe0f5c78b85ed02123c4404982fd03620b5c4db46e7894e128c6e3464d8012193435593088c9b179479581091e2206c41aa83d71e2e043408582fd0062349469186830b82141478c8d711b1d1416135900504c90f5e41283d685fb0bf47954497806208f217ec2fd051600c411d82971e3a191c17e43d7806208ea186d0051a160d2a17ecf1705f70a5479542938de619c43154235837235141788f1c845700d430d842d001b12bc79484510b3a3c9a002c1b500d207240ae8005046a1c5438c92b10282003411542358392349469182f91e3e0f4c03e8433087a3c842fd842c800b06d403481c9000600140a092c104573cac102c49d052e4b920e1c06b1e32025438a8807037f3c740da8f0f036236b2037c009029d018e78f8f2107861264036809f0866072400484ad1e56051c789806300de03d46dd930f04520a7478b8f191e3a17b40d5896d051d018e04f84ad1e56051c7898f211e3e10cc0048d251a463a140df85e50bda3c5c7b9829b261e46b478a80631f06413411e8f19006236e445182fb1e1d06fe1e1849900da0724186842102ba1f1c78d8f0f05fa13fc4288f1705e23c4414a8f1d01261d7a0a3c0091b390486073816900f901fe03f81b9035a3c747898d9100121ce203fc43d0392129c0368291012a201c38a8121028e17b478b8f731e2a00fc03f4147812a0a4425381c9087a1412090c1c9087a179428240139f0608f478c81eb052248fa004c1211d0a004c21980091e4203640628dc08243004c79280091e42036422384430e763c9a009cf250392004c24d8f2902421c1474241219e4a004c24b8f2300123c840908f2708a6) (q (ReplayFast.packedGroup 6 0x1e012800f1e1e3c740da80b31d0a019c00280df00de201c38a80071e3e031c001800925561f14789924300e63c52003c0b31d0a010400280df01663a140018009000e01ec077812080df00940078f0f1e3a01bc78b82df117101be7178025804a01bc78b4073800a03246d0807280df01bc7924073825e3c82037c00501663a1407b806e804b003c7878f1d036a001406f80b31d0a44240078f0f000a02cc742801382ba03dc789400d888e05a404140078082110c4d14005800a3c940038f17053617ec03940079e4a07240028075001a002478d80130452001c24a84af09563c547948f231e5607b404b8ff7052a49dc03f858880273c6c79281c9000a01d400680b31d0a019c0048f19012a0a3488f931724ee009400980dd092a12bc9a28f2900ff08d468b8f0e80273c6404f88d900263c8a012cf19012a07240598e8500ce0a747958f1d037e0812009c5f30c623cac30e88da800f3c94002807501663a140048229044212ac78f8f230082004a002cf21001a02cc7428f25039210f424c800502823c8a002c0050012027c9878f171e4a3c8409c8f2a800b3c8400680b31d0a34946918495004a1b84002810d1e563c9409c8f17235a33ec05c85f902923c8c2568f2900fe3c6405a80070d0505260598e85087a07240a0c7bd250104e614a80b31d0a07246c1410d855a001205cc29f27120a22037c06f1e2500160068f2b01663a14792843d0392366c24a8067000600240868f1701723c5478d83bd07623c4c78e800503560a7c3e28f190d7a1c64147410d81663a1414a8f1b077a0ec47898f1d0356089c79184ad05c502e639a8f72804b3c846928d23017200946cd40b984da003424a80b31d0a34946918f2b1e4a1b8c13c82831e323c540f7807f07ba3ca430e86e6804b1d9478d40138886238a006cf25001a3cac0098f170bda3c842f280251c4e3c8c251809700ea0a540598e8500ce000c00481c901720a6411482b3095e09dc7948f1503da00fc08692e525564c5c116873905ae04863e28f12821b06b479f8f128173072479580131e2e17b479085e5004a389c79180b31d0a3c6405c924b1e3d02e625184430461009600684511e4e3c9400485a3021900360098f170bca02cc742800905520ab47958f25052a17b47908075024211442268f271e3e01040068229004a0ed405c4121839200246b883a101663a1403381391c4e12bc7918f29012e364478e86e903720c8416d93d10f4e0ddc325841f063e184c93f8f18804b02cc742843308a23c9479381c9093a070c0908024827301d406e802f0855004e79285e51f063c640048f2b0522025414d88f102723c840598e851ee63c5401f823d03d612548d680670006072421e807f1e5212b43188f23078e18740a08d9b04da33ec009834f0ee21ddc976818b0e0209a49ce8f1102fa11b20a0cf731e2a0ab45618a790c164a4209cc29b00e63c92088d23b047902ce792824d1b623c4a039c22b06f501be78d800585ae0bd417782f705da3c3c0028f1c80c716ec2f140259b2e3c4a007c00300dd001e1768f1a8007000c7908d550862001c787800f1e52018c7888025005601cc0d481b51e263c740598eff076a3cfa059c0c701b613f41c18d2680e702cc78e829d00e60444795407380e63c5c0598f1d00063c8409c80731e2e018c78882fd1b1e162478c81ed067e3afc78a41398bda3caa059c0071e1e01cc78b82df1e5602cc0398f1700063c8417e85ed136e04460018f2100e63c5c2f6800f1e52018c7888033004a00ac0048095012e235c78c8f23095a15849a380dd0b1618a421140b380e63c5c0078f2900c63c440018f210066002406d80b3012a025c78c8f230ac24d1c795859b0c5217b421188d6816701cc78b80071e1e01a417e92e5262e3cac0018f2105fa17b411940738536018c78881110066007c012802b00623494691823b047a17d48594011895a2482007c031001e3c5c05982a31c42003c78b80b30546001c78781b700063c8428180631e22044408782fd01f200c46928d2300e61cfc3e384312606025404b80111e323c8c213833f0bca3764121862905fe1a0a059cf1d00063c8407c80071e1e02cc039873f0f8e4b040078f17036e140c03482fd08624c0c1478e3a8167003c12a8f16801f001c787800f05be02cc78e400f80063c8479585ed000e3c3c0db850305fa03e4218800f260502ce0018f211e5617b4059857300120b5c78d83b1073a34a418d40b380063c840038f0f01f20a6414e8f191e3a0b7c0a0807280c73cac05980631e2e001c787829d1e3a0b7c2188138816710c40038f0f00c63c5c09c8f1b05be3c740018f21094e06bc17e809300d24d143fe80b30bda0024744413980063c8425380071e1e06bc17e809300c63c5c2f689b68167000c79084a700c63c5c2f680071e1e06bc04982fd05ae10c44db40638536125c01880630546191c11d4063886217942fa825500063c8479584a7000e05c49668f0f035e024c03482fd01f200cc00f8025005600c46928d2305b64c0c3e3850309f23ca47938d1323263c9416290b306123a148bb86bf250214fc791845700c5000e0f38e850292179400182d7000e3c3c17e803305ca3c5c16f8f1d1e3609f405981b7035206bc09c8f291e263c4425783b31c9a3c640fa822f25421c540d8427d85ca) (ReplayFast.packedGroup 6 0x202e860867d1b51170e28991e280f7202c40993010efa1e2403d43418d060d042e1499189fe35a46a6498993120b4432e86631321266e4d4848c932f265c4cd4d8d9b1a06640cb8fa49b1b000c0ca8f4c9b13026c9434997932e066c0ca8f3296db024c5b64d8382f23a02102c0eb0409236e34888da824345dc27840ef824203ba6b8c6d10d0635b626784cd006d1f2e0da87ca9ab739f45f085e29aaf148474a4d558d8a1b2c613424f83ea0a341274d518b8e096c316476982c24202070c0e10ed131f62bb857518f9351e3448d8a9a8b0dfc1a683429a7f4ecc1874d3984263df2697cb3913f6125c5814d2d8a4e32ea1f9c3f31029349e519851b147534962928a849a4709740384cef9466294c2988c7a96e7123c8cd848896d72dcc5b5863519dd220644085929a43221433e8e048fdb145c25f85750fd9346e3c08cce94c704745314d13a03a220a531d2f114c5342e3498e9e97f331645fc4d098dee20142b992da99f714944414ce986b632da667c8010f56076c667921e924315dc4904ccf822e169a032c0650749333618e908e85b715dc16d4cc782be3a4a65bc3a526ce0e624dfc11d137d321662382d498eb052474f4c5d82f23d8c9a1413f827e15e216dc17905b5151e0938cc6854702e41518546988f049c6014c3d83de07b487643258be60c92524c11d024e292232bc11d1429038e1ad86572515029e07180a697830d5c2bc4a478cfe10c2522cc6323fa062a521c35b154128ae0ec887e942b07544d24a0b83c604b450a86331416373c5134a15825a1c6c9b18fa6941704b448d8fda938b290c3198a4693871b844dbc9a900aa124a30dc61b1b0125c6093811d1429244e093891292db4a143a949638b9e00a2498d01d05a524861ad885a922707644d248f3897e161428348f186d63432471c691097e15d43588f6f0a0d236e349868d178123666608ce883030b140c048cf8d2e41922c1c4750b051ea61a787a88707035c1c148c1893e2302117c669045d0fde2b883f6916715c44b1457d81c215f242ec6e51999201e357880690af15b46a848558c66233a41bc0771d35209631b924684eb18dc13a4383870637da0adc15b24a520562b79204900f1a3466747fd869a31723e2c56f196d1ef62c78c3c8eef0b0c4794401815210023b8c3cf07b213c23b5cc750af632123b1cce3091d04362b0810c8ebb04a4096805f1c51050e0d781428e0f15848d845478ce61c1a0dcc1b90dd2151a05ac0b51a7210fc21d84371de902d605a875d088a110477c475da2aa111c77940b5816a455a39dd08b226108be338867f0cee08ba39ac2a304811c6e0eb81d914551c1629992df246d1b9e34786370ec11af69a5914c8ccb1634379465f8a6e38b232cd093242d193e0bc8dbe8c9b0d543a5464786ae15e40ca929c8c3f047c9228a0a8c374d9c90440b5816a457a2fdc12709bd166e0938c408527163c149458b81ba163414945898ae213aa2bfc3b903c5157e274828289ef025498e44a780be25c2251c5971cf9125e09d823088db13a4096446b89ce04b2218c30906160a8c0884423a0f2404c0ae8ed284870a8c121442183c642e220fc1790af11076349935a87af1b2c15f8830873b20dc36b88110f120e721cfc637042620343c0839d9226174a1cac0250cfa0b321bdc9311b010d662978d80864714648a6430386b6343217ecc950a3231f217dd0b1217a0b7c80542f9828e17248fa89c485ef16c434d866485eb131c23c888f09e10b9629784b30afe327a171c69b0fd2205432f42dba4620aa642f828f8f261fcc7d883288507017c3d1840c84fb0f6c8e2425580be37c2126c127023a2912125c4930ade4d1c246423b86ae0dac61a4235906a19642e8423386a221b2118c11d02d639547c0422f87b610b2116c41d03c6423a115cb7f1721089e2bb8e40844318c42418288843b1a9c350861083f711e431741e7867e157a0e4c6cb0ec1070e2c881bf839a028a0d8c25d069e0a220d6c5711b6506066cc893b06fa04247c1830e82fb101c8c741498d222b5a0a3c033004604a2090c533024105062928c468273027c2568eec825f15d475941218a36149c64e40ef81de29242878a52821b071c71840ef8a4a34b205cc6730d020c2205acd3908863bea059c34d0315020e3528851061101fe30f8d0880f70ae431982131166092c923819905a501d615b92e280e70ff43a1406f839a166201fc25d0c6100e601b85c704c2009623c8630802719fc3388306801f04b485c400d82060632004c05106b1001e6578fd2800b11cc1bc400380060b5c0048f17000e37541814003800e000c6ea8f188007003478e80091e2e003c78780b31d0a051c789815d000a037c00182031e063c446a38039007e3c5413b821c801b001c14b8f2a80130bec003c181001a3c5c003800f1e1e02cc742800902ba3c6c78982ef1ad900260038009000602540498024801b00140078f0f01663a14009800c804b3c447818f18801b001c0078f0f000a037c0598e8501ee3c4c0d48d5b1e360b5c1d88009012a024c6c44009801e3c3c00280f71e2606a479280df019202cc7428067100e4aac38a80410106003478f843d1e4e10947904007801e3c3c00280df01663a1478e81b501ee3c4c0ae800722123c5a003c02501663a14003803f1e2a07ec00280c70475)))) (q (q (ReplayFast.packedGroup 6 0x2fdc3de8b430c6e060409f8c910b6601ea09fcbf724420a4c5d48c8302f231ec2ba84bf06be0d5409f435f8146323c2d8869f097e336c4774341862e0d041a686bc86830d7c2e987bd07aa0d0430845d3862e00e42ec8381112e028c2b988531046201441e8cef246e48d451b407b80f6174a2ecc84d06be0c5c0908039167e2c0c2ec8b3b0ada2202581c03917422c0c263856d1f3d2cfe0908039046610745d0488180722cec2638fb4909b0c5c9108a9706be00e43de817911022134980857906aa028c79e80390bb22cfa440c0391a722c0a1a0c6a70b820d041bc47bd8d9a048418b875d86a2351a1afcbf518ee1a4415c8a3506be4b8a35ecb390241070e47481c31101143e28c850e86c70d4c371431793ca078c1b186bd1866075418b46bd86c6078c090875d03ae14cc35e475d83aa0d8c0f1831799de150484783170d871aa436146bd8a8230ac35e850f0ae630b4438856d0f7a1d7259cc6cd1a8d0d8e59c8c3317ee10541aa8e4906c52ce659c8bdf023a14cc74a4b3983aa078c677854119992c9668d934292d704746ab419f833e154a24bc1d70a36125a454c3e3022a2da23aeca1f185640b49848d0a86c72fdc6198357175103361c080cd07090d7e8568c8a86bb208c667418184262d0a090c12106ba0dfc906835d02420dfc051835f1152060462d435f86ba04841bf80a312d6060462d91c708dd06061bf83190d520b0449d889703023e0c69f416d90fe35cc8c8412195722a9c635835f0d0a0d7435086cd164a0d8c2b78d4f024205b41ea4363874e0d8c3198c791902049c0ec875d1c790d8e0938362874f1a8408686f51a520e3c1d34b2598ee47bc0ec8a3f9c7a32ac3f343a79b36164a090c3a71575006600c8120947300646c449fb803235c24bbc0191ad904e600c813892b700644ad4957803242ca480c01919690e1600c838487c300641f0487b8032499a416c0191ae90b1e00c82c6902f0064633454b8032152a3fdc01910f508a600c82288f23006477f465b80323a822dac0190ff5162e00c85b488df00648fb40dd8032037201bc019006d102e00c917686c7076401c8835176a47e40b88f8108dd0d7e1ae840b06be361c63d435f995e12ec1af89011c7a0d8c3ef85731b790d7e2c586370c660d7c32d810d8f42097433f86710c5e0d2408686f28ebb486c128474783b20942388c38b24191b0e1c586f486c700e44748871191e0d8c5d4465ba58e2ce22c5c039104620d441e91f9147d11be01c88530eae068c05087e510fe11bc6c988830ae60f8c25c8871091a2e8423c847108ea1412287c5750d790e9e01c850f074d0a4e00c8fd908f2162c15082930ff50a8623c81fb2182034433882a08bfb338c2fe458b8032036c06480d90b1510560ea811d08290e9e09383a686bb2ae41ae8a9685ef1e2417b450b88c20de2284c26b05430a8437a440b9b0e322a1eac6370c662d021afcd7f19210d7655d8e2513c90d0667192d4804b1a1c1a0867300490d0600c84790b7618c413082cd066a47ac19c840907f2255a01cc6c500722b1a19ac2cd08f20cfc317411b84ba2d7c01f403980721b1c08d8c6f0cba31e45b78a388237370408d86a10d0a349c361816c804b00644aa85bb242600948f5411b80721b1c08d8c9119361b1c08d803918de049c6e44025804a102413083351ae1046e01c8caf007214e46e08cf91a4e1b0c08d867102db371c37a411ba182349a01ccd270ada131c3ae84f1080e006469384c70ada1d7427888ff0d12370436386c300720d041fd82c702363244350813d8bb61a0a08dc6c7147220b461889771a4e1d7470e850d0cba196c32886d50f221ad43a387111076102c3f486a9174e31e409d903906be07540b585090a1605b41ae811b094a205c09e43418d8e28e4693875d1c3a143464486a1023a36ea01cc6c31b82349c34484c711fe15b43ae84f11c3a353c01c83d107aa15a42a086a11f860d043174189964a27ec0ea8d2e807300641668189007137562b68e149ba7486496d835519b715cc37c440b8ada23fc263840a99131b1c6448c911a4e15b43ae8e1d0a1a1a246e086d51a9e336c5a0440b803220f4406883f09e20f8c3448dc10d8e1b0c36a823519120fec20585db058e1a0a3aecd271ba61a8408a875d0a1a13a46ea80570b5236ea6eacd271ba61d742868dc10d420454263812903120b346ddc82d0d8e19746188dbb14711d76693856d098e37044168dd508f215a40c4875c9bab078c3638a3918f21c6c28d8dea9ba7349c2a08dd319de20b436381e31bd611e438d4dd39a4e15b42638dc10ad206242a0875c832700640c94dc98d8e1b544308c90833b047c0ce4dc78ade11e431783310dc5162e23d858a9a4f1b2455e482d8d9237243638c811b8e370469386750ce220b46e7c10d0c55349e3b98dc099df349c6774dc98032371c2c7858d1b820dfc4b591f69b8f2c346e0c6cb152d2fc628c8bf09b5315bc23c8da90ace133c0c54dbf8ce243026dec80125b536ee68d82d09b731b248c54db19b92053a070c29501c10f0e1e183ea9b5b194432d92389b4344cc87c8d9d8bda450a03ac69300e9365e2b68e189b2b075494e4d0b8a36401a2e1c5190d79144e15b8d0a8417144c10585c2902f039c40b4137826e409a6c8c4e917c11a8e35186c09b1f42fc85885ed218d) (q (ReplayFast.packedGroup 6 0x102a0b0d0f902c2404a5c8d14f17212fc6011842c97df1c94038861097bf44cc8a28ee497a343cc21e90f6979f338c6e841938c5a18bc04f8192977b3b44870843d21b52eee85f843d21850a3614682951db517de51b876084fb17dc13e4967818e035c0f0476b9d9a3b3c21a8eca807731f43b54003807a00ec001473b8e76259c7af8ee2975714c428b8a5297432e84771843b1dbd2e8621f9128973f379c6944b91972244aa4b3c967086a3b725c8cee5087244ca320c6411d850fee43989d9080a15c41fd849300b200644a480af01924d1c8f648d19c3a23446cb4b3b824e2d3a11ac6b3107a20fc4068234965b1a4c359883d0f023e0408a8bab12392a062609294941b130c22f47098d8e16cc2e88b2d0e1128263638bd08a6b1b1c4c645218ac2071c94d4403803e0552052ca81014a100c50885211779100e0528b3b1502146452840a58a6a100c0528a81141a14743058a08961f0f8c45f4535880602945078a0d0d2218cc363935a814b2a0420180a50a6a14843058b9e814b2a0429084031722075458786330d8e4d6c6a58a37014a236a4e2c60b195d100e59d869315021acc41e8781080630846d786c7083a182c4e244038ae2100a59dc6931add100e34986b3107a1e04363850d1f0204542798a331676100c7dc4b698432178a540ca81151e2a0403a89f0902b0fe440a4a8196d22a044ef4b7b8c6a3ffa540cb7b15021abc18d81e303aa2e848474b7b96d22dec3198a8a96f71b1c7ff4a8195022da65b48b7a976b46c40134b698d261ac441e878116d23e346d789e69757083c4394ba9824e04745104b698f023c045b48f80974f1abc5d1c5411a412e86305854096f72dec34986b1107a1e047c689ec971b3e345134b7b8c661b1c747458ba33a162a5b4c20f022a21ca451c419114523ce21683d909d5060e015818283130e240c440b78d5e02da066c37f0199238e34b88f2914714644714583895a228a08dc34f023513262b7858287ef13241fb464f8d96193a311c6c70c45020e1888082817f01ac05f495b8132256a17ac56f05e916ae93c85aa96bf1b2c7be490198c224025a1c71b0c662d060ec926c967718cc59d4b3f823a283a32dc38f071a196a59dcfff26b61a44349853314192c9670f819519b12c5e08a8d96961f2ee42908a0e902f1a443498bb887eb04a401b83f50031187e349868f179914962928cc884af2b54570861f13e9060e1a78033003e240440b825703060372585c0270acd1e36695878c946f1a3c51b4b038a4a2ec2531c525176d06e625481b8948b29145858633161d291631a8637179d28f67bf8b4b0c6a32b251bc6910d262eea51ac12722e5287e15b8a068f7b1ef470e4a13a2222f4a498c0d7183524466f786f291df1aa469f8896919f2a540bc8aac87230e4472448c9a2fe233a1d5c3ab0dc5223e7c1862c90ff21fc55d48819dca3f4c0b1908e90ff15ec96d47c58f8a1662434c29b0bd1214e423884d8f624e0a41cc6bd16e5179e05c811085f30be42f340d181a218ba3dec4c70ada223a388c57b15b11af60628d3a84731aac18383090472052c488469f8d121b4426386828c37014427845fd8d12102c4ab45d98a4a146456445d3872203722bcc387071203722a5c3170a950f762cc81c70ad10f56812815d1dc50e9e05e926a862f21a427642e98a522b32173c68d0aee339216dc2c106fa38d46cc42bf90a20c3a154c525159908ee25d8127126213620e4c34f25f905fe1b592d90aee05e415440b784762a0c17481c9016e14345f8817f157a07d61b582da82ff0d7c70e877f02fd02de6c0883d10761e4c0fa836b0af20d7c0bc80b7062d07d66c0883d00722fd45e382ad162d072665782e915061a4c11d8d81107a20ec3c9917f0f160e9c1b582bf1c8a37fc173884b109205c42e983d503ea12a42b98693007207245e3863307ba16c41eb84b911910f566c0883b107a45fc1ea43a795060ba46c0883d0f0236bc5f742fd99b2387c0ca888285d301ec563423b80f608ec17483a705fa17648b781d9196d17666c085fd107a20ec423879306be1ec42bc8179270630b217ec07b05fa17621d3c07b17562dec5c6916d0c36075450442e9995e0e9c03d8693047617646c0883b108e1e2c3d885fd057e0ba49c1902c8bfb2f7c60c8a128bb330d46ca8a3c874f01ec5d58b7b171a076430d40b7816e0e9a2e9c8f118ed0f561b5803925b22f1c1d3c2ad16750d7e1b5917f260220e42b9857902e2006a18bc17918fd08ee18b8b8d062e08ec5ef431797f20d5c62c8baa830317f41bc407b80f648840c0430d8dea1a2436685710b490606541812193ca125c55d407b80f60604388812083130b040e581c7061a0c3a0b6cdf9061d048603d86a102420d7c34481810ada353c73f85d90a1a062418b86370072279455d851b02d90d7e2e9818100f61a8473f850d074e17641ea835e8bb32e8c51a849718ed174e0c091a302410c5e18b8b8c86bf00e455e8abb194e0d062ba887e82db07640b641818d9a048403d86a10d1206043018341098e0d7c1498a45003615cc01c8ca713ca2aec561851b0c6621fa1afc58f1a9a071400d4341952e2a9c55e8a6313c90c5e6158497143d060603d86a1185e2fd463b8a35023a146c592413f8dea1be433a86711b9e0d1203dc317024230ec1a08c8b062e) (ReplayFast.packedGroup 6 0x166c10781b10e5602b416340b783ea32a4359883d0f022dc405282bb0aee072488e40a1807e07d446d86b3107a1e4c3ef80a10a4a0e541af8d7f0a26191c60140a183ea236c35988470f62028490c8d87171d02861cc883d0f0207d415d8d87171e092201fc1f50d5e010c05285cb0ade00fc23c837919521acc41e880d0ea21e4c10584c70f8a0bd442b87bd059a140405b83e30ae614340b881c701f21ab42cc86eb092a16bc247862f0baa0284122821504221dbc0d5872f17d906ae65486b310761fa441e8751223a39cc3c6822b052e327c3978fe1245212d4495892703562a02105c1f50d5e029423c837919521acc41e87df0f26010c01f91eb07c6082c20f90c1223a19f4499441f814a0d7c1ca85131606311a1afcc410b3637f219ac22b083e302a15dcc371b5e2e4a021c1f5014a0d7c14982bb0386099c245833500861aca245cfb303ba11cc078926b09410cd62e5807b0a5e211c3d88845100a07d405282931ba62c045958b2f16520adc2d887ec85770aec30283350d6e2804359433583ea02941af829304ce2114402852d0e8d0aee0fa80a506be0a4c35785cb00f6099c5b38bad123a0aec35b883d10de3ffc3648b4885771abc5b386d50b9a0aec6bf8b6516910a4e14990c10cfa19c419a86f486bf0d7c245826719c919762bb92da89170d7c359883d0f02206c66d441d8ae6202a1afc68d0d260d7a1ebc6af0c2107d61eb857103ea18cc363865c80871a443498043160d0f5e15681f50c661b1c133841d1b0e2c1211ac5710cba08d462d92ac83eb0ab40fa439594c635fc5db426386fe1ea20fac39503ea099c53c41f598761abc2e581f505260c3433986710d4e18b41c18263004200c460b861083eb07d41af8f351239010e109863700850e561ca83d703ea20cc3734395872a0f5e1338d87169d0e560fa85cb072a1a4c4258267091632442968d7f0d622c641eb883c909707d414986e784ce122e6c38b52872b07d41af829310961b246928c911afe2eb43738bb086bf099c58941f5855a0e541cc883d0f020d7c4a385cb0916206c69e8633148a07d45b1435f872a0e6441e878106be251e61d8d3d0b9629146d78f7e86bf0e6441e878110761b1424588230b9629146d7835f1efd122e1cc883d0d8a206c4c68b1e8237251c245403f88f200fc08d867d06691f1623c84c707fa215c16681c70f892c965928cfa975b35fc5824395855a0e52425cd8717592126851866921810e561cc883d0d8a208c1cc883d0f261e0431b8a67123a3e041ca8127187629ba1caca691092212c122817102f20e545ac4cad87ce32b2636c033031930be3648aea8c9b15cc32648a98a32374a102c701040919767ff823511521972395d1470ee9194e09382d50b9e1caa328c5c112ad08d611a86530ca23fb25b6cd3d137e197663686510cba3a7a012c9550049162620285888f6b1a243da45838cfa160a2e2c5c5185d282e2698a0a84730b1411c40258d9e00923f6c6c90fd906e614b81b891df0e0447741af835e2db24adc0f112b533965898d6f1409263e4968637123521a6434830e8f5309743d4898e99233244682872499bb21dc2cc41c986aa072266dc9dd1f1a299a23dc47b004d336604d809f0acd0afe16082bf0689333636586c717fd332625f92fe998b04b436393631af1330606d923c948f19f433b8a46996f24ec6cc8f83196d1bae263856d0dd61a7a65bcdf9060932d685393b30609137609384dd1b5d20ce1a6837f027d1bae6318c2a84430d3c12e8220842f085c375883282db05b48024cb39f06359a5ebcbd7155132b6294918c934f146c4d34c9ba4de01c2506c56f25d10fee1fd8aac8ba728342c344658726174a127c46525de093a64ace270c5d324e11f89f30a362b7a648c6a70c0a06062e0818094d711cc06e474794e229ac3a38a72991f33cc0c64b4ba0aa3db21ebcb4b16922d345b283d69917322c7ff45098d9a08242844c8b94024d6a467c24508c2378a299c4bd1fad0fee467872d15550a7e6ea83fa847f14cc28c89e8840f08fc14f82070c590d060ec8340894339dc2504c8988f237425cdc25d1735320695c8c9498e33274659841918e131be63786f498ff1aa418493b30ded090e12186f498f7498c37a4c798a8632bc7524c77a4ca07140e386f698df0f94379404d8926015c0578489019201321e9c3d3214931ae07880ae98c3027c0608b7288b7116c2754c4d8d221a3c6624bc1941a1222581cbc1189a45d2500c68f0d262c0a1ebc5b107ad27f6500888313f9316e1f182f4989b09140b883949737473c5cd800c83bb0ff40ee4b9b868607148e7420b971e08ac1058b9a8f6b15c470b436b8f6a3a420c2ce2706d6316a089c1850225307e75d8c61210d2f8e06d909696ff307c613436b8b8a18aa115cc4d04560dac5bf8be298a31b146984b8f98a22e3c1ad836116f928b60ec8a2c98cf4544778843d2295318621c908898b710ac71380db01a128a60ec8a2898b31b243658c0c986b13242b789cf006d30c62ba8cdc985f11dc3184c2d895a18ba615cc930ac929966968a6491b3330446c857519a92f7e21c90d88f6b2f7c7bb41a9834e06a43da925f0fa5308614d8e1a9837389c6e84c19806610325fcc5bf0bc52f7e223843d1ee12e865d08bde97eb15ec5634bd197a23b4a2c4c58913b2))) (q (ReplayFast.packedGroup 6 0x9b42f183f9054a167c4a0895300d609ec3e0814d008a05445e28c1d03662072042c6770db61b34369826d0c460a242f18483054a4a4c042814d13a22e1c4a0874903520d546db81ef0c321c0c3e9861d052201a427b46238db217849b48492835306a4413455ba5ea1dfc90393010cf6233c3b74525863a166a254c11d1f1a075c397447b824649a21f4c91b007e29221e5c69d0d2a2f7215dcc670576218a1bec6bf20650b6e0108766857f0afc16d8ec108763b0a16dc43d087e42a215fd09d1d7a111c84f42bb888e10fc8a4419da27e3ba421e9136830f15142c840078a86001a009cd9902e224ec12f8261058226bc486837d069a020c36783a1244204e4009846105b60f2c158846f1472061c15f8d47057614941cc883d107e1d441f48b5903390aee096821f0d9e11ec15d8faf137e263c69e447b9c0e41dc7dd86e3033612147ad42bf85b624ec6cc834d06fa004c16089af08de061c91083cb121a04e410f826101060e8454082bf0576236487342bfa17a0ef415f42bb863e184c16b83bf05750f2e4d7834d10ee11ba1dfc2970952354c374925c85770a5c18f86cf0c260b5c70186e30ab637e480881b506ea1e943d382bb093a438a15dc297058219241e582ba85b711cc00942bfa0de43342d090ca85770a5c32586490dd2179486e86230bda42d2009c34d1276098416083790c460df43158671057e004a09cc5bb027218aa0f9c061091904e66cc82b1058226bc15d81c70d9e0d347bc81390c16120404585ff00c6306c107834d0d9e351c09684811b32156c6fc8083077a32bc2a18c79016a07cc5d98a30857716ec15d4139869a16ec49d825f04c20b044d7890d1b320df41df82b1037611bc76a813908f60b6a540cc5f15e1149679a85251afe32c2535ce05041e418a110c5bb0442018a385c7810fbe1c2a45bc8b70605194e3ef87810ca6208a15fc34d057d299608e81d725e51c2e16886630e150afe1608cb3057d298e1ad870c94030d5425049c78ade36ca445cbbd1116111c21d8ecc81e703cc129497986261a9418e4003800601f2434c6710cfe21a496545258a4a29920a5c2c70695044e0a5811292b72ad4551835b15fd253e305894799be0a942f14943a09a17e461049338fb61292455cee11dce152475a419d9942295c0eb819c841b22ac1068cca924f14644e3491f99c6492c244411b907a1fcc08d48fb8a362792478c60900f5129621a891e802b4ac494c8503094a00547ee48db808201f448280e720fd23266a191b6915708346184167a76a4c2400f80c52341056e75281671156056c0b28ea89157059c6638e96913f0f6c48848639dd610ec77748579ab24012427c01f18311bae3758aae90970a7490647358e6a4832328ce870ca210f44bc465b8cb610b2424cde70de520c6216913290530b04428884e90170b148fe47f58d520e0465a889688b7117422d459b8ce6166a30dc08904a6186a112cc5104491ef629b92228ca336348258d8d1f7e3e52311cf83245a0d0a2d5c5bf16d1157633e894f08150a8e368856f1e9d02e615180b882ef15ec0bb43d99bce130c21683d90ac50d063648340878318e431a8c50844b33dc8c0822519e909be34386a90dea01c43798dd107260e2c2d584ad0aba164a112c5b70c4505de34b83c102ee09ba0f9ca49025a194205dc22503e602ea3d4c23d1a8604423c6c3f9081220b23b8c25d0eea35241aa88671a191d1e15c86970d8a05e425f893f0fea1fe4414879b0b5e22aa397d1fb03450b6e65b86ab05b51cb60938b508e571b143658b228dd72aa41f38aa68dcf084c53c45e78d4a1a142f3830484471b14111466f8426277232dc1470ee1194644b88d91fe9020e160837d01063662323c14707ed14061f385008b8b1b2c3638a1a8b3719f4340889e891718dc24545118a220da2287c6c51a69140620c869b10c615cc37944a185821dd2245c2130df90da625d869b06d1107e2918695083215ec43143fb91921f721cac57b24510dce86790d3087a1daa115c56d04550d7e1a78b9a830715e40c143358a2e28aa17ac571091102a60548492857718b412f8a6b0c5508d66408cf48457131c615420b832a343a068c47301a108163678650805f26a4249401d803a00bc20692d281730e6c05c41f58b1a4b720e4c66f25cd070e8d9862d04c200da0d8c03525d506ae1338b1882ff11e43de412586a2212205bc34f04ba06c405680ab0b8a026416389010cb611cc3174043869e09740d885c5013202b4163890117c6256a01fc1f5014a010c01f8fd9016e0d3c12e87a90c5e0e3c23985b4816f00fc05b81f5014a0a4c0e18a3716e102de0fa80a505260fea050cceb108d00fe02180a1007e07d405286890ae20d3c70b403f83ea00fc05080a5255a02dc11a812503b205fc349891d056e23ec35985cd06ae20f44188c150f2612fc19a417f83b22f2c5c5850f02f208ac032412598ae2e745f681790e5a08ac68f40b78d1a2dc41cc8845100a20ec3c5917f107a1e0434692ad03ea029411a8943016e144c48e82b705d6045409282110b9a20c425c8dcd0a1a06ac43592d902fe131470f82e706e624ac10241ab97ca23c462140b7873220f43f991e917262de488e893f0455028601f81f5008602942e580a1069e097444c90310b8a32a435988470f6202dc1ca8513123a) (q (ReplayFast.packedGroup 6 0x3ec036809700a2383c87e83670c7a17ac30a863908c642c402486ff03e20394214905281cb01b400190f5012e00247de80fb078e012437f81eb002241e40e0849f0faa11a430988c10a8a10cc02880e521de06d40f283a106ee0c7c27d92bc81cb0cfc926404f800643d4879901300d2034c21983c7093e012c0048fbd01f601b40089079012e011c0289257028a3f740a18907034a0b5c87d905321de118c8588049009e11a43e7870103de43a43fd8617067e1634932404f80063834309804e80d300247de80fb000643d41e3849f008e38343df87c30faa470423481451fba050c483861305ae43ec82990ef009f0d9c0f38617067e1bc4284404b9da62f440048fbd007a000c87a90f3093e011c87b80e91a2100462cf864921f60044027804b05222f444d48f5c809743ec87b801121e6011c0048fbd00963b4c01e80e700fa1c7c3ed800321ea127c25b404b8096013c028808c8097000c87a801121e6127c1e3804f21e2012c3eb90f701d607da025c7b70faa00247de804b000643d4034846681031edc3ea8dcb00d30fb42a285cb00f61642027c45721e20044879804721ee03ac22e8ed30c462412008c00321ea011c92790f121ee03ac008843308a63b4c1008904802b0f742c84011895e471400483f70a75000e0048fbd002241e41f5800321e60f940274003802241e487b800321e202048298093034e039400a8069013e014414580dd039a43bc14b90fc81cb10d424c806d1f5502060348051013e112c00ad0f70022005483c4069a1ee004483c84ad002b168487d4011809e43dc00883e521e50046023800321e2004476989050e3e1f6c0748003094a43c2008c41700123ef4081804f0212404c00890fb036e00247de80fb00d2024400190f10096011c02890f701ca005424d90f30956338c51c843308a60a2c9548080802b10d424c8fdd0a061cfc3e38df28007013c0048fbd008e120c7ae840f21e643dc072819b033241e482984591da62f4400187150212404c00a8450821304249d6404f809e109487d404f84fa3d74027848508d6414c0048fbd00a23834708819520f207048ca404f801209f47ae84830e8643c402890f7015e00247de90f909aa012c2208047009e016476990b1120a1c5c3db8fc707e111ae13e8f5d013e014421290fb095a112e2b081c701ba3714932801f0066043c0578707053a1dd213ec0091f7a112c13e4451802243ea227c051089d112e87c80091f7a43dc0cc90530022167487d4425a1f2167487b440f8896338a148c00905210fae0cd8f5c87cb114467140819da6011c0404009825a0fac87983e5079e43dc00490f9081e16746ed90fa87cb43dc00490f907d643cc71483e487d7002487c90f70876103c1f58aba881f00241fe8e2921f243dc20783e521e5103e1fe800921f243dc207845f0b46167483c90fb03822222211c4c31f650fae27a84f921f64ee480943e58b46167483c91dd21f5002687b84d300a213a487883e5001234dc76940098012011c02089050e2e1edc1e1845121e50f9687b84e921e20024269804700a24bdc7698041120a1c5c3db83c307d643cc1e28ce321e900260288435088643cc0048ed283a3236401f820c808f011c87b4161825a04a408384ea808f011c0a981d120f201440f081bd2026078c0238ed302b23ef41569322808f108c1f29013008e43c4769816102b211b47de4423808e43c4028825287cb074483c93ab1f7a3d74428810282f704046c8404780a2011c219844301163b4a023cf5d008e0f94072842304da1c9c0bd442383a241e46ae83bb1c1a3b4c7088721115e06f4829816103323ef423586e2808f3d74028808b08ba115487c804721e50f9624e90fc83a301440e88ed307ca404c0ab8d371f790f9642883e520a606547de441782a63d721f2c1d11da6014441541d180ee074421183e51eba214426843e580ee07440b18fbd082e108a028c0510c3109f60cd90788207066482940c182164eb2028c1031eba030483c805120a606547de805723aa09f2028c3e521e2109406080510c963b4c46d87150f6609f487b80c5021e06346e284f682070f948788425018201443258ed311b61c543d9907904fa43dc06281970206414c87a810f031a15146e54051818241e413e80c501da3d740cb819b20a63ef463180511b550f962be80c120f243dc1f285a321f1040e0cd810287cb030483c8077249e43cc07883e48c97030413e867f0cea03147068e111b62108a060c0c10192031c3c844f78a8a372c87a427d8182032430c80c709ee09f4324d0f90b4643da13ec0f504f9040e0818fbc84fb03c413e90f30c32032406380c107ca13de3c8907887cb3d7476983e50f9e47342a280c50336230427b462392661c7a13ec61901923834708827c8c3b07dc87a427d88a209f46f346198c3243ea1f2c07703a2109406283e48c3303dc83c859f8b4243da1f2c71907c9109687b80c90866109487c8441087643c46da90f289ef3ef408190f4884b13dc064859f084a43c22cfd0f7088615f607a8ed289ef03d45e84103832e414c081911887cb15f4211816307c913460cb905287cb1c747de429183363ef213fc6a11a520f9437a41b3a492165c26841a9824e0474518414d823a279a042c1d7145101ae36c808500d6178413f406b8da61b3c0428dd90cee) (ReplayFast.packedGroup 6 0x27cc092c60b13da00fc29b850d0d6e20f43c081250ae20ff47d986470286171440f814511a2045474a8a1b0c663ffa0a2c4612362051420d88cc828b1adc41e87f31ffe15343198a588287003c5da41258a1a1adc4228805024a050c28686890ae207747d98479028a1b0c974828706a5051651788cd25b5050e092850d0d6e2114402883d0fe61b143728fb30f8a1184466885b06aa050c250814522e24b6c5124145978e27fa0a1c143142e288c4908a4c828720ec8bf883d0fe645c450c83031449049628686b7107a0424910812502121b3c28686b7107a351c1a8866f073e0dec4fb41258fe6287452a86cb127e2f1c52d8125140905062d484c71b2e021c1664109802600fa081c84d0dad03ee4388b0d014903ce0d4824d08322372074cd7f1461039e160816c81bf0f7c8d840bd8b7a178a03ec1790ab501de247828116e5017e06c80c501ae070451c8504809f2c845bb835b1665009e34a83c0804b2bdc56f84191589003e05e800f0ade087c2f0849300b231aa007c05f004a15bc05e800f009e009c084404f8ac20512007c56f00be1a1c476800f014a182c2ff8b0b0c120c54027807700fa16f490885db0e762b1203ec5ff0ade1a1c47680a50c122bdc3058e050bc60f8c5488afb158a2b4c36385b7056e144456f404f80be17fc007856f0d0e23b40528b0b0c122bdc18a860b00fa2054908904d01be178c079804e81bf176c017804e80fb15bc02f868711da003c18a807d01ce017c06f894e81cf3aec75a81971d15037e2b785db092501f602f85ff0ade1a1c47680a515ee02f402f92b71d7615bc34388ed0c1617fc1ec807d1dbd003e2b780bd0212017c0818409080a20542b78d9f01f60b0416b86d11ef21a1c476860b0bfe02f423880271c4e1c1c24185730fb21b0c30485db054a1a0c0a0835506620bcc18085790006037c16e800f028603a43b680e7052a06720a1cedf1d563ad4771828d093206ba0a0c14b18a649ac938410380be20542b78d9f0da23de42c385e3092611c401387070ce20624078857901ba0a6464640fb80be1b442ff80bd02823e0c34383df004e1c1c3ec8c8d070e03ea02fc6d1020607ec0a08475004e1c1c3ec814300be06e41608c8d05fe0e1c07d85f50d0506e60a180270fb2250a0daca6704262a2a02fc56f0da2040c0fd8141004e11d438381430dc623b405e805f036a029454081b90c06130c0cd860f00f6078c4e18313222906e608181fb0282009c0dc84710b3106d62b7810303f6050401384750e0e06e43ec8c8d071630aa0accf3515e5017e08181fb028211c423a80270e0e06e402f8c8d07161662074cf5520d9017e2b781bd0926040c0fd81410da2009c23a8707028623b40dc86e30fb211c405e81b5054a017c07480f701fe1bc41978683064a05640f08457094e265a0f0d0c520da168c8614159862a183c35f888b00f503fe678834a81d3037473b8b991f85017e2b7810303f6050401384750e0e050c47680bd00be408c73b405f8ade06f424981b9020607ec0a0802708ea1c1c0a188ed017a06d41a5814b0592017c2b78493054a055418982fb209e430c85e90b7218e402c7648fad01fe03a424e81590f9506f60dc80bd03c206f40788403015d07860a0810303f6009c23a870708e202f40da8c8d01e215e20dec0bd020607ec95b8141037215bc01384750e0e050c47680f11cee1ca41a582b503be0c4c17d90b91422215450741b98ade040c0fd8141004e11d4383814311da02f493541b58ade31820d3c66f13d9066e0ec8bfc828b15bc084c109091d050e36f866d239d040e081834d0dbe050423c80270fb202f423886d102860514629926b041208742cc41458ade077439489188287040c1a680bd24d6040c1a686df028211e40a180270fb202f423a8471053202743688265004200c4104813101ba15bc3c880f10926103430785990d520c543874103828211e42b781430da202f46d98d470dc607240a287fd13ae0c540818df4828b1b442b7814108f21b8c01384710cda33720a1c561004d050674e80bd0ade04260788b7282072a045fe85d9018103ee17f811081d7076463440e7958a447456340bd869e15bc36880bd0dc503960778fd281a71a44493846123d903060ec899f0d6e0d546848844810f015c6af4081850e1ca203ec07d083228ec0ea8c3280fb294c0ea8c4a80d3366c935822880a319f42ef84f0809f1bec774404b8ed23ae2024ce5109fe37b42b24047889a492a01ec2410d4e386a008c68f0795002657b824d02823f4a001c04700963b4c008843300123ef401e90f701d201f438f87db00061872008d0f7000643d400890f1078a00247de804b1da600f402380e90886241484187150e2e172c3d9808100f6372c63e90fa802301241e791c52496004483c8e0d1c22013c06087330b3646f2027d0f721fa012425790fb00963b4c07485e500ce004483c800321ea025c02781b921dd013e06c83b511d249cc7118be280970124227804908aa000c4cd4049802241e402481bd00a20782024d0f3002241e402890130092140c2ca90fa8093012c809800321ea43cc03480d3009e1cdc3ea88c10a8a012487d854920a6004483c81bb0866021c0c64049a1e6000c87a83c7093e404c0348427009e1cdc3ea84690b6e230439e83c901a610cc02580091f7a))))) (q (q (q (ReplayFast.packedGroup 6 0xc443fa8d051f890dde342856d11da488447e4373868e024c048809524aa1e5c3cc874d0eae20940908609114d0da604884a910f10d9e6a088ca868f1b4404983470ada3d3c7a0887d11d6096612c8120868f024c048836703420d1c3a94367823a049c44a43478fc247e401e850d1f020b4433184d92442242219fc1db1c3d0cbe20887d084632404636834684130dcc3b5844317bd07fe641807714ca2fda0fec5a510d106d65248f9a82ff075c516416f807e3ee209dcd631aca1b8a07ec1ff03fa323c8f0403d807a01dc28d80fd02760d440b78d470cf22f5446a88e082df01dc08e8fdb077a0cba09dc0fd00ee00f4911817f036a04ec08e816f0c0218345468039067e4b1209dd223007a03f40bf81b500ee04ec08e8f86836b37b46e6417f80ee00f424b922301fa0b6c4208d21022a299c54581b50c6e0b543c2881102fe181c71f8a8c82ff0cbc911811500ee03f49a782db108234840da82d50f0a204454588e1201e0ee481f87b5151d03f601e832f00ee146c08f812d2446125c54280fd1c4a2dbc0eb87e714fe0ad47d38759069a0ecc598812082df087c7c38fb7027606d201ec32f00ee05fc564812324462a1c7c087870fca1d5c09682b70d0a149c0eb88bb024205bc26c8d7b1f4e2b5c0b884b912ce471c2b78565007a13f20b7c1231f021e1c3a2852703ae3e9c118816f076620da0bfc60915b2488c543860315b61a7403b811d1f021e14408877f056e15c461d820915362b740bf8a6515ad0d2e86d90d5086a438219fc42d249613ba19ac05511c213ca197c60f066a0cbc01c80770a623f4c4708ed8866b1a8c30782a50072492c5d04331a2be45a42f6910c865f1b0408a86731b9a0536093814c864b0474494430d8a5e01ea181c60b1465063e1818d81031e20f2181ca4116ba2dec669418f8af615dc0c78a09197d012e0258ffc8603075c0ec89f885ff076451042f387ce11ea16ec12313110b3628b850e83773cfc0dd42a18b62122a105c20b04a10a66323840502860bd20b0c16109e5047e08f814c822f01fc03bc07713e60a844f6826713ba045c4f086d3069e351c14c411780ee27cc08b89e3054227b401f8ca719d227d4354823f01810a4631b839c80ef01dc08b89e313ea0a444f4426394020e9203bc117054227b4653826313c21b2c15c82dd0c6627c4307860300ee00e44f782cd13cd0b7608b89e31a96281c90a835513ce04546a688b30ae600e419a89e884c7045c653826305ba1b2417942dd822e34cc4f14263854227b431b863313ba04344f84117854227b417f89f305ba27d436686a1060227741a892210546351c4ef89eb13ce0c0c08b863313c2098c4f843038d92287a180c2ff13e60b744fa8301114a2782180c2a113da084c31b8b5e85bb1b1417f89f3054227b415689dd034e18dc36b878905ba3cec4ef42dd81060b7217fc2a113da0bfc4fa86c5073234f440d883d0c66277432989f106a21ed44f342ff854227b4910803e85bb2d7c4f042cd8d420a844f685230a0227a2150c609192627cc15082cd041e27cc15086b7107a1e0416e42cd859a3482179c00f13d50b7616a8115080a1d0c166c1250a810a864f982999b0e279a03bc60f0c0601dc140d1b3085901de4f4860f0072180c4f784190c1227b403b89f50d420c3469486a10dea27a41498ca703c6473414c8e7680ef183c01c89e90c1227b4140860313de10643da85710dca15ec89a85910d7a11e403b862e850315c430786030cb627a4140803913de106436786890b960b343c2877f10220b7431b89dd1e9e0a8216ec5b10b961a6c2b886891c7e442c0d383e31a9e05044f08cc913d50b3616a9343034e353c4f042a193c6078c653829913ea15ec8508591001e22dc4f042999bbe1a8414c863313e20a4c08689eb18ee26ac4f042998c1e00e428b880f1a510a062b8860f007226dc32d860905020e840f18ca705310a0608e89e313de27b4188841905022a4c7a789dd034e18dc3108f3a8533183c01c85170ae2196c08e89ef08320a5635f909e852315ec30780390a2e0e8465385a7051b32ac404428b8b2e4dba140c11d13bd09f60ec8127147d09066898f80837706ec2c54113899e044a114c691124d08063388200843b003c15041f58ade07d2104c6330e1108063348a4683f70bb46594117824e12f40bc8c5d022e1e52090c11d066500e61008abb17ea07ec5538039024223ec515412181a604843048abe8243048454181fb154e07641008ac7157622dc54b82c10c6e18cc5368771158507ee1008ac701a6279455d811d134e07ec4008a830f02020c9a18a96840323c406941fb892e2792069c201158a08242b8821d0bfe1014560868f0d6620f441d8781103e07ec54b800f157a034c55d421d843a146455d421d80f62b1c1cc8845100a21fc5534209958a361c55c4201958a0804563807b0bfe2b043478d870d662ae441e883b187615c4202878104110806562868d073220f441d878104022afc6c38ab9187615c42028209952e207c0fd4201958a099c1568a6c83f74cd497f820f1c1107de0ec88b683e316dc1b441ef8af212820f5ce49072616d20f3d1470de907865dd8ec8837b01c495d8dd109023afc03141b98d0e472a0d7cfd10d7e3fba0d4cb1109ba2d420cec7d90de505b615c8b888297488412341458a6e) (q (ReplayFast.packedGroup 6 0x4e8475b87cd070504c6202809681c3025c202809700e216ec2f193a10f9a0f2c2b8825f01520aca04bc5bb012e06ec2f14097812e18246e885ff00e209bc2618f8f198616ec3058315090632bc4a780031dca3da48a191331742038204bc833193600840188131012d06ee25180979f1e01c42dd8097106606ec2f18eb719120e0a0ddc6091f1e374404b860b195e01c42ff826f1986130c366868707c608742408765228644cc00185ed03750f663058538812f09bc304831500e217fc66180031ba2130c1ec8af70c1632bc04b43d98c12271403885ff04de330c6e884c30d5e0c540019133228617b400443cf968e2d3459b88a316910f2e03881bd1d6e0e0c1a943c9812a20f44118d3d185d020e041875e817f020c05f43c781064a521e2c0831a2d0c8604183208783020c97243b981064d121d9c08326050e8685c89f2860305fc180826716810e1e203840a86ef1a1c6c5422797ba089c5e442d3824e344c169423b99aa08ec65d436792ea24fa195c32b0c062d64572832b14e618dc2d883671c7e2a244098789266a1b0c54e43678c6e084c80a8f00837f06fc474432b855a1a841b3832b0dea0734694437383ae076451243678b96026404f8fd9206226ec3708b0f09210cae372807b0b6a032479f8d29095e3264366832b091a094c4e686e500f610cc36685cb1a8e213c5f0818d0ca10cae21986851352440405a86bf0e750a8e68a8d4304d5034e35f8efa80f72bac06982a300f6183c57442a38c161824641412585722d2a069c1250d5e034a092c2a30c1601ec09282ad04ce29ca092c6cd1b0e32846a383fd03ba30ec3028351256e32f460685d312d60492151c2a304c601ec195860506ce313c6068cbd189a0ae41918e9f108e04543d88ced00e50d9e01f83910d9a351c83e81dc86572a7415c8acb024e31d2151c2630d8609d601f8ae284c7182c01c42599b0e32920a4c6b3107a1e0499a814917f508c66c38aca8293049c16a814925f5070e091870a81cb14f407240b3831a02cc0e14209824e035471e8b8912ca1f9a0e9c58d0b1e11ba0e1c667141906ee5678a8d0a6613720dad265031a007c11841ad863a068609681e302fe06d2039c14500e5025e6ce91328127074c2c085a68123171c0e1408381060244049875b0d6d024e11f8082812302440418093012e0244041803911721a4c70940978106182c04b803f11a5025e048808301270e644729221118502464618097107a0d343698751012602446a3836683230f7c0a14097917a20f43c99254812b08fc35b4083812a020c4614095812a064445a409591be182404a821311a5025646f81a10c06064410f88df012e024404a88d7035a3d4c7ac8f831ea23d6c2f68f570c1e389a0d6c191043e020c0498097041206b482880870376264c43c41ad83224adc0d642098c1e237a0d6c091012a120c713820911222afc08e82748343182446f419f8aea45c425f869b0832145c4d04191832209640418091033e2584398874f2602495449c86c3122a12a4450419f8106024c048819f12ba15d425f87f103ae22320cfc19111be024c04b873103b21d3c3ab92070f5e38ac2a84191810609640498097012206444e0896f03b2067c25f89b08323096446f8093012e02540d687310eaa1d3c41092071b4a06441b989b8832309640498097010606b4398874f240e36943ab87af0342076419581911306049c3128263122906b619582590106024c04b809112c236943fc87591a8225640c8c8df032206b212cc2a30106024c048825906ee24ac1a7886d12b23504093896c86ef1cc40ec83698eae1ebc1d4425984b20da41518951069e020c4b7873110da1d4c4cc87e1024e38f44d8436991be1a84151868501060da42b68d4f126a24ac398875100ee146c66743698546020c1b4892b125e1cc409387530fc238f449a436991be1a14041834f1a9e0d1c48189090e62049c3a987e11c7a243a1a3c9d70ab221c2151c6b90106024c151425984b20cae1a7834701260254398874f0eb24c04404832b126a269c44343478106024c49582a3a4aa1e643ab81211119096646f8191138d06860498095260206844b089c1065624e20d0d301240e024c04b80951b4a154c6c28950832306445f940838342020c45881d70342020c4de8097025e26b2041c0930106096415188951136343c3fc879b24aa30ec44342a3812e024c15185510ae645c46d280911362225c1b442a381261fe43ac812084b300f428681271b45020e4ce88a10126020c12c8938810722840418497122906861a381a1054615bc7a043698952243a151c369054615bc23c8b73018a20e46d443738c4e180c46b4369812e02541b4894524c2182449e43698ef6024c15192550f321d5c090887d0c6a22b20d0c34713b61b14049809106d223dc1bb86d71bae1d643be899503420dcc58b437791ee276c31a863713a6272423c860b23d626b41bc897b07c6101446b841f13290da61b4823313290da604980911a821d3c9809255001e252a1a3c09301220d1c1b4894b24aa1e5c3cc874d0eae35040d08995022a365c1b986890ada472c47b437381220254412840513910da61a689ad012602444368995024e21d46a043478d42024c04b834704da0da41b98377025a0e1c0418bdb1e820c942ac85571f250e1e04a88fd12e2) (ReplayFast.packedGroup 6 0x116022813d272101162f186710b7216fc09686af2596090c09b832501c900468e586cd07020ebc1d580cd1ad2045c0768492801315b40dc80de800f2a440038aff00122b4c13e8ade8013000c0dd400784624262001c00304ee001c00185dd0c59001e003806b000617842ee86870012004404a883d0f02083c59e86a90d060a140ce848c802318241568003000e00442f082190436182c022856f0992257c4e78c35005e20b44bb8059063a04b407240598ade04540898c2b05c204540f18c7900ed011600485ff100e1824001820f012a20f43c08011107645fc3f9860b008a08741e482cf05aa052433193630aee21ac30a854c808b08644ec803b8aba07c2008c0070012025441e878100d6000c107860b0c120ab41a7800f0d860b04157823f08c600ec00883770a7100462c8801105aa045418e88811199004618e91408013001c035860b0c120ab4004834f001e1b0c1608377195e14e4157859111b200ec0bf90aa80130ab430480030bfe2bdc00385e10bba086410d820f0c161a1c008894d17ee308c5f585b703b2016461386a915be002420c8045056a27ec60982510aea067c1a087ff0c2a0b8a022cbf70fda0114609405982ee3022008c5ff0c122bdc00382ad000617842ee82190436083c30582b9266a1dfc90380111866319402c8177189501663438adf10b224fc62a80458ade13244af92d3105a08ec35489fa80231824001820f266a1e043d58787100a0ae400385e10bba086410d860b0d0e0764904878306aa00442b784c925a620b44fd895f00121aa411d40118012169c2b9874b11b100262868589195d001e30482ad0006083c0038009014a05fc54882b7156a4b245514009800e00242ff814b0005002630580030436001c0048609041e1a3c359883d1466178448e80110ae215040b040118f024cd46bf8b7c8013000c2f091eb000e1824107860b15d2004400482b702d9004615685ff0c12000c18a817f0bc247ac00385dd0c1615c40f1894703fe339c60f40098a2a0b4c5694007869e1824156806b0d0e348c0528d8b0359000e004834f044201ac30586090bfe0ab434380070b56178c4d9867f0ce2000c36180e1113e351c18a80a5195e368457b4003801208843058609055a011405280030a1a348428a4003855a17fc30480450012088405280070b5626cc18a800302fe2bdc00882af0bc619fc01d85bd0cfa003c035860b00b240146fc9001210a0b7c5ec8bdd0c72089a02cc0a515ee1a1c5f18d1d0a823682022c2ad00120abc00385e30cfe00ec11085bd028619c42ff85ab13661824007860b01ce0d548f6848d1352011418e81ad0a8632bc116888109ae4472022c0070bc6002411085bd028647b40964007880a01140968006808b101400483e30c120ab4110860b0bfe1b0c0528caf00b9001e004834f201a10241fc82c7054a101430482ad055e182c01d831d138a150c003908f1102049c17f403b869e467479f8a3903ca215c1c483448013182c01d85ff0c1207b4657854100b22fe411782ad0b7e00c46ad831d045a039400492d126c500ee0de803b168a480201dc609037a07b43058caf0a8217fc4d982ad00b2172c13683e30bb60fe4204924b045e4324370894f04f2367c247803b08e225dc2da805f00720dac44582bf008a30f439180a6807732bc9a391b101b23cfc660926500763d0c4ad8bd70a66136a117c60b0c1208bc953827917dd08be2408dd083db182c3048ba2837b182c2ff81bd0bc608bc0f641f18a8222120f6c1bd0c1626a430481f0837b182c4d486090bfe0ab42a0924b037900ee8a982bb0075016602c826f055e182c13685cb0c120ab402c831501c2348465785ff209a3da40f6824b0dc2085e129849283db431400181ed008a085c772426f8c120384690860b195e0ab418a85ff015626a413780d9085e2e8401c426f862a3b940f2908f025a03940b1807680b3182c30485410c16016437089b70d52182c2ff88490c120ab40dec039063a2e8202cc60b1a421aa42ff8849072201ac3439213037a092c151828922020162125c2a513524802118c57b15bd087604a883d0f024cd464241f18a8201620e0c23115d1056e04a883d0f022bac607837b26ee4bd4107811510e6328a060c6a90181052e1078adb02962e1499a8789108e0c8c0ad414b95b6083c0a5815b8c122bda0a5cf010f12211c191413d855a00aa074c6c91069032e1098290812f18cc7f4405d95ee2b7c5488ad315f60adc36381f080571824137802a80b302d401c402b80ba0e442ff805900561aa403886c318f6023406483910d5201c4366868708de4e543798593102a3a741258583027900ae016802b047a23bc94440598d5203a42f086870d02025c02c924900ba1b0c065808d019201c412540e98d8619fc17a80cb82964a22046c39101ba48846cd405d8d52182c2ff8849037632bc1c886cd0d0e032c06283930e96163c0e081cb0f520c3c7f9867f011a0f2c2f0805d016a08740ad80e8879719fc17ac78d0bc50236231808d0bc509be0dd83d884bf2a640928ad0843b02d456241bb81be01c436684051a8e0bd40c8835281bf101406f4131887e00e206fc0df1c52038630586090a81017602e809681bf1b3406f86f9075a351a06fc07101be0bd204bc6cd0ef101c62dd8071012e038441981310bc6))) (q (ReplayFast.packedGroup 6 0x1abc2a0416d9b02340a0adc51d177101d65e9807514bd052e7c08bae829301bc0e28564827b1cec01c41138a6200e207dc3e7007101ee02d8d4e808b01dc02280fb06e601ec09e8aeb023a26940a4814b00722a7429886c5019629cc1a7816d022633ac45f87e715ce137c0ad416d8fde0bcc573815b8f6a2b2a0a5c60f008905263048ae2827b0114304832b15c501ee07d8aac808b03ec5568ae900f6011409e814901f603cc5758275012a211c3d88845100a076490c83550942382c65e826716a9052604a88470f62211440281d9180a146445492d715d504f6022804915d6182c01c852f06b2211440281d925ae2b5a022c07b008a04f400181910532096404a883d1b0e28248f68b48827b025441e8c111412000c58e4045812a20f403d8045124630444c68c0c808b03ec0798a41012a20f44118aeb027a18cc0ec823f1ac2011209ec095108a20140ec8e0b197904ee2978dd280f70ae409d820f266a1e1c3c088050f5604f40ec93830f062bac03d835506ae2f243a585731756169a09ed3350f12211c04a413b95d204ec08b85ff00be23d44298aea827709d404a8853027614bc03d413b812a211c3d88845100a214c96d92190c9a2baa08bcd21112621ca07dc2ad022e2ba400480fb047e063c382807681f703ec009813b14e6045c5748095108a201441e879300122bac40d8c0d197a0f2415c937720c6146496b819504e20cb209dc0fb0026045c2dd860b038200e42028571022e2ba429785ff012a20ec3f4883d0f0200245758a6b02b6207c1ca8c04822f045c09bc82f0079045e07d8311007a1ef4301922100ee1644575811d217600e47ea84e709d2238432d912d1dce10e489a40fb81f609d408b40fb81f6045e08b8ae881f7002457582ad026e0e6407d883c826f002457581170b76070461d8a6b165a2e0208bcad7022e2bac19581370c12295a09bcaeb0656125c3048bc2822f045c08fc11d00ed045e03b803d0a1a15ec34b86c503ae125c4d38e3910020d543a887810666068c168934302e209cc15a8b81200a2c22089c5cf1af903ee5398a0915cd03ce36180ed007e2a2a076c2d701da00fc5c682d701da00fc6228789108e45f451340ed81da017c16b80a501e617943578513022a184407bc05b0ae24ba40ee89190cfa49d483e40f385ae00fc34986b3107a1e040798f8d14b903ce34986b3108e1ec407686a703cd03b616b8693007e1acc41e878101da3e3452f40ed86c21a4c38640e7888200e202dc0fb01ce03b467186dd00b61d8a076c0e700721a1434480f31cce111c07640f381ce00e43428689087a10fc29f8e7881db14fc735405b80b61222073c0e70dba367a073c6670cda03cc07b80ed077a0ed4073830706120a6c0a780311b4d03de07b83a703bd03ce07980fb8d1204b436e8077023e33fc07a8153042d03ce03b8689025a1a1429e80ef1bd2058c6bb40ed81b2035c333866d077a0ed431f830901cf1b7434386df0d0a1a2409683e90275005e093801681c349dc1dc403b93b2252401d40df8d1a298a059c1b70a060eca053cd871599017e0048d871552025442387b10022079a014c00901490046354868b002200a400480a5007e029c35a883d108a1e043f9880500be2ebc64b8f811b7e082c65040a79b0e00a202fc0290d52002402480a4809b19c43d04049800601c2014c0290d422b4c56f8a491f9d00a635086a91521004635080ee80130ab4053823f001202cc491801100be013402492c30bc60f8c01585ff146e1ac47ff883d0fbe17ec01483ce809300440248009014e017c02680b30b72182c6c3825f079d0136702857110e61014026405f814e00442cb805f26de0a7a02fc0b300220124343800901be177402f40df827a0042059c0490ee5029e0388010811f1b24411407f8d261a3c66b8ba50a5235fa035d3590129017e2cb86cd119206cc1654049802201c400483830cea01241a687fd1a8a099401880b310ee03ea024c68b047e1ac441e87f3002206ec35486a70012248c645860b1b0e0f3c5648635194a24fc5ff4045a5be169a008d2210012012402286e5002210cc03d803f0c3e017c7d9846104522b6202fc03f0d5e05bc1f486b1107a1e048d740498c0a0042022c37f01460ab41bf834d001220cc3fe8045036a0634018838304c9011600482ad106608fc3fe834d0dca0044219807b0d921b340e388971a8e01142fb40118012488401f83d701460dfc62c82470d4e1b3402e82ad000a0eb48898d4700d50026024800911fe074a004c0490b1a003c004856f052608fc008805f244201ae01f8817008a1d8202fc3512062072402ec6f500b30ac41c24049809215bc8e58cd90cd6199c0fa86f705560e12024c6f90de60ac433981f501990116522922f147900a631a8ad080231b1c66693631b59002600486af0a7a0024008820f0d0e1abc2b791cb01de32246628029125a2dec9b140118d9a1a1c90980110ce61a0426783b7075a31fc37b808f03a5004600885db00121abc1ff8543081204b42b780ef0d9a1a1c90981f51b6a011435386a900920edc1dd919900fe03940799132808b1a1c366868300121abc00883ff0a8615bc96784090d0e23b4264882d00921b3490983190776466408b40118d0e15bc00486af01de1b3490985e30cfa19c40fa853d00221bdc022813d09fd) (q (ReplayFast.packedGroup 6 0x365c1fb817d07c620b40a885d0811f025441e8781011e4cd45b080a10129023e06f808f06a62ce404a8267011e2c540ec8845100a2c8c7058b1a81bf099c047805f0e56037c04a86531079023e2e580f3001e05d40c58045012a20f40478019212a00e404a8633032228140c189fe832318cc04a818f1556060c59a418f812a211c3d88cec830720ec3f4917f107a1fcc593858503060a5c9184175801e025441e863702e9062e04a883d001e0e7c0228095108e1ec441e87df0a5a24b444189fd19da2aa20c1c4bf11c648a4197833682ef107402240df9552017c5a980df035505b61a9808282b7056c4ea863a82c33d9449f415ba5f20da462441518b5e1a7a0a5c5f50bf201020a4d12d224e152482d414586960514869843721b1051621d8441219d02d605a845f0071050623984b080b7016c506413b80b64082097c05b0b3504a602d880a8223016c088410780b60f4a082c05b1b6103e602d843081ef016c12a40c380b617a205cc05b018502ce02d8df08157016c08240a580b64722043c05b07b5020602d86ee80e7016c371404180b61a0a00cc60f0c160064052803f01020104004808701da2cfa020c019014a00fc40b80411f7201141fe857103a21ad4039883c814b27cc02080451f66118456f81d7025d021e01f80ed102e2e0c5dc8519206d020e02d92e88103010402b85910032020446c8c3b063605fc0f190908103016c2b880570082006401f88ed0c1603b41068bb9172a07642e140738fe61224230854d066e198c4c58a4e80af191c05283fd0ae2015c27886730ee603da02bc04100ae02dc683835e80af1ca40ee40418c0a01041fe81408083077400c83fd1b2e182c02d80570ae2010404092e88083016c36886ad05f1006602d83fd0ae2010496981dd0c8e05240a980731782051429b850d015a12240018083081600641fa8115010e0404156831d03c611fc21888e70d5202ac238800f045604ec06b92be815716444bf88d9041a258c5014083808207740a983fd0ae201cc5e081450a6e02b4244803105b6305c6cb86790eba0b6c018864702a60c740f190b9029e03646a8934680e701cc02081dd015a0ff42b8848925a6191c0a480830d9e17046a885fc8107058429b815323a64d1c06d80d9092a471c04180b909c6021c05980ab1b320c7205cc4f1046e0062059c05b08c20b5c27182db025209ac07c80ab063a40841d881510e9233f46ee80b30fa502ae02d847f19a217d44ab407380b601040ee80ab015a15c41fe92d309121b446cb84c70cbe0fcc2388777006e060c3ae831d0472119409d404187fa182c0208d9703ba47ac368808700e64964115407380b6015c354860505f10106020864703ba3ecc9a380c92566016c2b8804103ba3ecc32393470192036404c808d07fa020c0a4860f09e219cc33c80a500e61694810830880e70c7405c4041808215c41fe807302da13c2039c05b03ba01040a580730ae21b3c02b81930c5a1c94083810103f9052e0b688d480e7016c02083fd0ae207740a986cf0296056c2788073063a166c414842082b701040ad816d8cfa18b20adc05b03ba015c1fe857125a6122423b8205032618b4080831d0401052e2b886cf015f016c1b14041808202bc02d857107fa13c445986cf00263414810859a815f15c41fe84f111664b4c0578019080201a2057c05b0d9e080c292404180b60ff42b884890c524b4c0ee847702921b3c02b814b0f1e23541028683084615c41fe92590106015c05781452646054c269843327464b0c15889790602239c0209088829707741fe857102a6138c3028bc082931a044168057231d010675d804107861eec38f89a3211904ee26392270292006c3d6818a814b050c7d940838e3a053c26584f080eb25f412e8c2d03dd014e01080230b9100be03a8039005e014c001805f0a5e35fc7e48ad116f629ba03fc56f0089014e03a800300ea17fc0418063005e083c01c852f00fe1ac441e878100a6361c0524053827601d42ff808300c6306c357802f23d6011401c852f00fe1ac44228805107a1fcc1738e1f086a110c5f78dd127424e8c23080531d1a065c6d2413b80ea17fc041802f23d6011401c852f00fe1ac441e87f30fbe46346e8846122e22b22052c05f0275020e01c8075005e14bc2ff807f0d622114402883b22fe20f43f987df107e0f8c0528045010603a209dcf01176d020e022918d00be46d44638a8501064442052cc8900e900be03a80a50bfe16ec7028c1b0bc21abc2b8802f00720c642a08b90814b01d409d80a50ae20a7c95992b4814b0ac4052413b800601d601f8075027603b45ca413b8072052c29788170d6a211c3d88845100a04ea0a5c07501da01d4052803917a6052c5dc851d229a20f441d87f30fd2003c02290e50b0a0cdc2858bcc82972e0c429815b1b0101d601c8075007e0ba4004816d107a1e0448d889d029505d6047804482df016c4764075807e05bc8898175167e00fc0b78045222605d415b8693001200fc0b6883b0f160bac422880522fe20f43f9883f01d201d4041c57725b221ac1738e1f06e20f340418269032a36942a78615098a11a20bac009007e05b441e878114264d0c8888045007e2e0c5ba8577069a198c15a817482df00fc004911302da20f43c0816f268644440078b8282df131c2b6811509da) (ReplayFast.packedGroup 6 0xa22078c0770c1e00e400e8003055a212429881e30d8e329c06680f108322aac56c863306b903c62988aed0d8e18cc1ae8ab081bb0ab400e802b0c1e00e442481e30e360374015853115ea033420c8adc81bb00ac5308a510832145c066c295211102e60ce81c4814718cc0288981012501060c68d01021e0102038c19d0fdd0176001834f2061016602c805d00e21a84051405980e203344c882470172016490640d1843e00e42af82a52172069c0f040b9807a1afc00e860f173e00e430486cd0192483482b82ad0e76087c272855f03c2069c05c90b8819b04dc0384041a3ea010202ec56f1b3e01c435086651096017413f40a398de24c43794083803a081a038c071007606e40364071803a01c41568019000e1842038c01d010601c4051801100321842051cfd90de61bd40e6829d1cf6034402e4083803a068c01585b7014606ec000819d0322405404140a38022024c092805e800f001c0284083a66a024a00ec0830c0a06fc47486cd0c06028c156801d1a8e06b200ec6e10bfe0074256848e803b16d42c988ff0039028e302860301460a7406683ad0bfe067410f86e101060acc07a80390d9a1d8c09d81e0819b181430180a3053a23a43668d4701ba0ac41bf80cd01a2498c25685ff005614e4657821f033a3fc206ec05b01460a7447491cd056502660ce86fc810702641cb86030c0a028c0df88e90d9a0a7407880dd095e03f46a380830a72121c05a40fd853a0a1c1d6939480eb468c03a40b7869e000c818800f243a06c407e8143006e02b40f94075855a06b2021c2af016e01d402141c596be024a0e0c2cd0071056e0ec815a837b217c90b400180022bc20d6c0010359001e00080068373000410441b78002477a0dac0010741068600081a082ff00040bf41b3800208920d4c0010351013e000804e83570004396402580020092075c00101d5068e0008af6833b000454041978002256a0cac0010469064e0008c70832300045b5418f80022dfa0c5c0011aa906260008a488307000461f417d800247420bbc0011a3105d600089688273000464e411f80022efa08dc0011811045e0008bea8213000457f40f380022d42076c001166503960008b7681bf000447c40c1800231a205ec001184d029e0008cd4814b000465d40a180022c8204bc001180102560008b1081270004551408f80022d6a036c00115bd017e0008a7a80a3000455a403f80022a4201dc00115a500be354838b0e96062405182c10d9a0d3c802800300f60b641a38129031900ae0008afa80530fe405e400b898e0112004c01900750006004800b005e00a4005802f00022bf453e8a09107a0252014c02b005100be0048049007e000401c852f001216ec3098051063e00bc02f82d7012a04e47028843108a211c55b820f0bfe2b8440c88050f62379490c8af9100e4b6c3308419077e17ba01fc60b0011002e001800880030024131800907322114402883b22fe210c3e4883d0fe61f7c028831f007e14bc1728093011e003c16b80450aee0b9c124886b25b612d414b83750f3e4f443dc832105fa019c000800b00da0fbc224400980a200fc04b8af3001203ca04bc0a11b0200fc04b8aaf108a201402880a1007e003c022833f13d9028601f8fb8812f014401f8c3b05522114402883d0fe61f7c028803f001e30ec0228b251599014601f8051014e00fc0288a9f0572025c579868d131627b204bc051007e002455780ed1516006418680c080a30c0c3058097005e025441e878101420144552800901822a52028c097012a20f43c080a5041e0b5408a82cf0cc615c4202829f00a2365c08d8044814b025c3058ba681434cd41078116812f0c0c04b805f0d1a053481b405f80be095a04bcd871531023e305802e80d7365c022403f811e025441e88450fbe2014084803901ca00fc035805f001e14bc0228cad055a2aa404b86330cba32e204bc86f1f92208a035c03f2346023a01fc06b007e039404a883d0f02301c9a1811d14a101ae04a8535107900fe04a883d0fbe042401c91e500d615bc36880e5108e023c01f8097121602845ff884d014a2aa2050c0e5007e025c485806b012a20f43c0808f023e4d0c03b8233031e2fa201fc03f012a20f43ef81090072479428e806b01ca203436a92af199a218435481150141025e08480390a3a01ac072803f012a20f404b88230c66037c61280c117d1025e04a883d012e00fc08480390a3a01ac07280df156603040728afc81bf15bc36880a5011d01ae07281090072025441e878110760114491806b266a05d406f85cd16ad05d60358095107a1e049a1811d01ca025c528406b81ca248c550863300d505661a782c1001e09744c28dfa81cb056407286af02b20c7408485710c8e26dc0a080390a822e820a0c42d19c60de203ac97d113209740f78075192a05020acc2ad011d042600c808f02b20ab4072c05f007e023c0728ba9137e04241aa835b094225c2072c12d0d5e0c740724159811e0ab400c86af00be0c745b681e3025a172c3198b4326c63e6a084c095107645fc918824902ed023e1338159011e025441e878102121b9c99a9107163e30ec59d4109811e025441e8781021229a408f934282b3023c04a883d101a00242e5903f18720562097c679025d05462b180448037006c02240df8d223322050c4c711fe)))) (q (q (ReplayFast.packedGroup 6 0x14442687f90dae18cc0158379000a11840bc8da480ff001c08440518076014203ec03b000e01d40cb406d800e00ec03a80bd0006046c34b8117003201b42c28073a42e219440280fe80db001c05e800302361a5c01d81170316000402f806d00a601c60158633232101b600380bd02361a5c00085730a421c4c319809e80bf000c0058571003601742b980590e2618cc015403b800e00ea002c00500bd00ee01d8003055a01b42ff8c3b000218dc05c406d855a00ec07285ff00060ab4047803b18760284036819106f21d1c02c406d855a06745af405f8ae2002c02c801500a7016401b403b855a014c145803a80a700a4001860b174500ee0018029007621ca026c08d17cd00ee00180290bc2182c2a08742806f002c08740298c220064001401d81ae4892001c03b00da12ec00381090d8a000c07781891b25005e15e80be802705e400e40038026001c014800300020ae401b80a518e6005a01bc0130572000c00086330056013401b81a30e4a0de4122846100b20c9c2bb87990f361fdc433901b0a990136009802905720134156831f000600040be835b01f630a40c19172806f1a5402682ad0026000c0008633005600dc029921710be219c3c087b126860e8c0c1405382e215cc0bc8070806f004c15c804d055a0c7c00383290f36219c686807e802f03ec51a4013800e00a400180010c6600ac31b801701e6039405080fb011e12ec01b80130351005e00382ad002d00a60038028806f000431b8036805300a4026c00300bd00a603a80290125005e03a811b017a045c04b81d9002d00a6156807500fe0ab403e800300021b540148605034500a615c84bb05ee4bd2001c04d00a600a40158635000601ca03fc11b0272029c4898aaa80fb02940fb8aa880e703cc0ad808e80a70134014802b0c6a0ab4050808f01e606ac06a404d800e00a40158635009a0ab40b780f3011e07a4072807f0af606ac2a38e3d0c2a0fea026c007005200ac31a807501e6023c0728037801a005a014c60b0a7232bc003804d00fa00a40a08037033217fc65781a30326023402981270026090408f40378b760164318826100fe255436780730672051420480368333041c0c3916280fb00ec0cc811b00fa01646e8419983120354049415b8daa049c06a80a102b6045a029c6d5011e2aac093815a809b255403a80930076013403e807e809b16ec94b92f500fa1dfc02c93010c62091412d876f02e200de029805d009a00da0c7c1710ae6006a068c0d110a21c3a0a4c1250292033c455418da32600f20bfc131213905b63208ec101c63af20abc1251156037489a905d0a9244ba0a8c1511dba0374892415181fa033c76f405f800218dc02f414580fe0164244414380b20de209fcf6720c206647e8413b815a3b7a00ec577003a0a3c32a81bc813f0de40154057813e0172014d2490051014e029805700b904960929138826f40940ab908c824b44f42a49060821f01240a8410d8016012427641078aee15d405340ff8af6020c96d407180fe01640384039882600e207ec435007103de25a803881e312cc01c40e3887600e206ec43d0071033e221803880f301e401c40bb888a00e205bc52b007102ce21b8038815b111c01c40a38a3e00e2046c4190071020e28b8038808b159402240718ace011202ec5690089016e2b5804480b311e4022405788fa0112029c4cd008901362678044809315b402240418da2011201fc97d03dd00be22d861a803b153c3fc87f70f362194071400f800e02f42ff81b7031e21740d9400d83b203b2003c04d00b2003c017801d000e182400680450d9229dc0658aec802300e410f81e300aa07840cd9114801b001c35086f30ae61824026800d06aa00bc02d801117fa066c1d287af100a169c2868e7e8023001c350860f003a212400386a10de6183c0178609043e007402687351b1e1afc01c91cd007d001e026805b000e00340268059071a016c017819d062a087c0bf920320d9003637c800d00b6013400886a10d7e39fa01fc14504a6222a008c05b009a0c52006c00d008a013402c802f003a010402486f5010604fc07f920d0ce619c400886e104c2068c31580bb08c212b42c981cb007e015c01c403f800216c401f82fb033e047a020c02f0dea004435081bb00a600aa01fc001007e084c15b87ed011d003602d802f003a1b340e3807100ba0034020860903760682006c07100ba013402c81c7031a0b24018800d05b237e402d802f00221a8449891cd04ca07941a181b50dc20a9427840718dea19c46e7405d809a016c906831480b7013402c837f069a1b346a380110de90136026802f1c9248841c5816c80a701c4000404d8dc200bc3548e490de60e4c02d8593239a033c046402f805e014c366805d00e601343798fd903d609e4616405d805e014c91086c3009a1bcc37a81cd0006007436686e119c20a4c8d98d470b261ce44888473124a18bc33f827b091a0a9402e860f03590176366803901ee1942029c02f021a0162026c6a9009a0162017c02f0d521a8403a8058805f00bc02c805d00f60d3c001801d0d9a003c6a386f50de60e3c03a80410c1e02dc1c786cd1092164c64c80a3069209ec246884f0166014c08340a3869e0cec07e8289015a0f82017c0f101ba000c000802f055a028a078c0f101b903f63708487122e) (q (ReplayFast.packedGroup 6 0x38c7844075815a03748b14013801e004a02fc2ed0295004e006805f0156004c47080a90169004e02f804f001a01d405588e1178a004c0218d470afe024c760817f215102ae031804e80270a0c2ed80128153010c3d1842c804f013c03190e0800303340004011804e0042053c16d000102160138084814b034c00040a1804e330204fc37d0001026e01386ea8133179c0004097804e41d204ac0271415024e0138ca6811f009c5fe4083804e366a040c027230501fe0138d6a80fb009c91340758d760002039c6a5000101c629b800080db009c557406b804e2aa2034c027073501960138ab280c71afc000405f8002183c00081af00be018c7f18131054a3a8a031c05f001e492a02fc001035e3f7c05d80b31d463f8c4d486031c4e123202ec027062501660138aaa808b011402e84ad00dd015e0008027058a00c4352823d06164594857405395b2084c5384051800e00f2027c077004e013c0f1908c809f00340278ee302d2058c1ea913b1fa205ec080813d2766338c428871d024a036400d87a32389013e026908d009e44ec0af8165204a1e747e8404f8002013c026853700a204dc0968fd080a3054c3ce8851027d013e02688e12332022c7e8801f018a053c09b404d804e078a002cde1000900f6000860915e601dc0138001007a2b540918ab7025a07540f185271f361afc7d3403d8032009c55b81db15c2028c2b8811d007a1e1c16a93431e6a01ec55240438ae2492c479403d8eae201409092db04a2063a01bc05511c201aa015cac9005600dc0138aa91f322a1201bc00700562edc5648497149500ae00080271552001c56a86c50c122b34564814d00ee075450a8a99058200ac28d82230ee200da015cacd00563f1c719403b8002182456640378c662b42014c02702b248740214027800200f435f8027029a009c096800f001a00dc74c8fd10052011c7e580cf1fa100de02a808b23323f2c7e880c9004603f42158fcc805729bc31b8acc80533a6406e8fcc804f000401e86bf000200f401384e50a6e003c9258029135200ac8cd8483018a3d0400386bd02e6055c01b402b800200f401384e506a200ac6d94029855a00a2015c001004e00f429b805508fd00a60008027007a14dc02a86032496182423f84e509d20204068402780020634000802700d6180c01e86bf0a6e001c0c3813d19c610bc21680d9006616b40a44027800200f429b8603028e10b435f813c802702ac5f0400f8c060002006c60f000100268b0916702623c1a001c60900030034000800900050036000803b001a000c00c80ed1556001c2ff800f0182068c2c28187011a009c009802a804b026c02b400d801a003e0008003080a0514024804100760a64057400d801a000400180190ae200ec00385ff030e041c075891f032a272a006c0010006003400c86e5001e18d401585ff030e041c01280138002000c01d8019179e0c7489a400f8006023c34b8585000200642ff81a301fe020c40187eb0099003600680010006101436480070532041c031820f1c66045441187431002143496d400d801a003c00380a7020e12fc327400f800e02f2006c001001a046c25f85851b7211846e8800e801b1b24081400599c600da000c029000e000401d80030032001400680131556030442c80ed0c6e0142009c00d0006001c00286c9003200a40008013009e039404180ff20be238a027c0050d9201a2009c0cb011d00360038075001a004c02780a706b6046a027c03b000e01d40098003000a041c00c8029097e013c05e80eb01060582027c6970106321c07f40138006001c0028107003200a401d8aab0182216408b84bf0d2e0d9c283400d8076001c03a8005001a2aac0608d83022d00360038075000600140838019009e0034009811a809f00ec05e80eb02f20192006c69700e500160068003000e00148d185710322016441c8052801b00ec0018007000a468c00580190ae2000400680a701ca013c07580831f3e175c0bb88030162014a006c003000a468c00580190ae20004362800d00be3e7c047405f8106088a006c001000615c4005803b000a468c3628f9f001900160038005007602f4060800100be00ac319898080bf000c00c805906f21842002c03b0006006400281170236076414680fe800b00ec003818b0006002c00c8571000200141ad836f06da05d4555805f00560164029805d026601ac2478dc30c5d017e34b82b90b6618cc0e08b5f0aaa461c07b80f10422085408c84c1078d001601d800703160004001805f0d2e2174555800500e1017e001805f02e226d43cd88670dae485c319857300a600aa034c0cb0001014607487eb11c5013e00380e504260002014c029009e01a40c8802b000e014400085b3013101a60038051000600640348025000218dc003837908c201640838bc71b72217c32a84bf242e029a034c0030032023c0728069011a1a5c3ff81a322fe0de490b810700b101a60018019007603b404780ff01c9013e003804f00a3000c00c86c50d9205dc0a18194809f00ec01480030032001c00080cb01da013c04780e506c2023404a81a300a206440ce839c80a31aac16086d301be000c00c857100761c9413081810b8246cc0a585fd070e02a4034402980ea000c00c807d0052046c046806d034500a6003807f00ea062c00080030052) (ReplayFast.packedGroup 5 0xc3c8a5871d06b63f940918dcd00d500a602a805b00ee00346a8826d004600c402486390c8619142f286e500520234051828100ae019c03c80470cfe00fc06d80d9047a440c127911704ba01fc187871d023a3f9201fc5e50c8a190c024805500ee00a4006808d0062016c140805700ce01e4051826d0c7224dc1579103007e093c095801b222d011e00682810146016c01889730c5a223c88189250037000c00d80470b6a436c0d280e12309016e0068b9680530154006800300522a6a02bc08d01463bea02ac00d00aa18e4362800300ae2bba02ac0770c7200c402f806500aa016a02fc6390062019402a8a4280bb3b1c2f68ecc80b710545504057854229e202ac00315de01dc03d857115a203ec05b809505b9013e046805880930b5c010404780c2261a008c05f0021011605280108083027c008403783f6004201ac0c3002100ce17780108063018c008402f85e20042011c07300430174008401f80ee007c006802b016e07541d481c30f55007e03b814d00d609b400680b70006023c04d92688037004403180b48023001c007800d006e007c023853b00e600bc008801b006200d4161842d039e04f427081108023007c02085cb01b610bc09e82a70021006e023853b005e013c01b801f00e608f400d830b01320b040508021085e054200dc037047a008c09780470a7600bc00f80410b9601cc428801b0066042c0948057085a37ec008813c803721440a793b301b2006c217813d10f6055a011c0470a76007c011842d080e04f2010c0470082172c2af8037003e01cc04b8088803f00dc039808b2332031c0628021003e08f40a781cf00d20c12017c6790db211fc07a802e8083000c0068077007a01b4023853b006e01cc02a8187003a01040058049022232d403e8045067a214407c405595da1c4402a81db212101568e3842f226a023456c4037801a00dc0078055006e011c0b3804f1ca213fc6f6815102f61ccc02d84830e1d016e0ab805a80ab10b4217803301b2055201bc04700aa01c40268093135223840459199006e031400f85ad0e1d024e007804700aa01c4049814709d210b409e4093809a022685c807680ab04b4026814d01263e6a023c00d001e029c027804701ea015407180e701122fc489240a7801e029a023c00d009e011c07a8055011244ac01180fd1061029e023804e80d30b0403440478152029c023813b226502a605480e7015a3b72054d12b019e3b92053c0e301ba3b9204bc30b060a0b0404b4091814e024405680e31dd5029e777914902624542048cef101ba452a016c031005a00840484001814e02b406e80008013002403ac0751dfa))) (q (ReplayFast.packedGroup 4 0x1d4037801d002a4ee41e8882d061e004401a401b804201dc2f280550036003401380230006087c0518053005205a4098804d20e100a600d8055004e003400180a300a61794011821f00b624dc02e4027801a006c02a80310bca00a4001805b034e087c768802721b6008e0c282c10045009e06e80268053015402d801b0062179401f82c1004600a402b8045008e17b41aa802d1dad008e3678023010e020c215402980f200fc00d800300b600c402486430c8a1a540278029006600bc02085ed202e0574026804a8083087c86d91030082023c8c2815d24ee0e941e28658809f019c02a801b0006087c01880490c8619142f286e506aa1ba402790db22c6023c1b283c1262e46148818f830c5e1484646404f86aa00c42f2808d01ba0cc4016c02d1f0600dc447862f191a1b8433e854b003e29c201fc03f0036000c10f8055006217945348185153e084c86d808d153500fe00d8003043e015401885e50dca0c7c0c2803f06b6023c02790da808f011477885ed00663b5a01fc5e5030a016c04080298062024200dc05500ee00a432286430c72012400d865700b1006e02d8077001a354401180310bca0234051828100ae019c03c89372206006c492867d0cfe00fa00dc05b04da00c41279117013a006a01fc31f0dca036c06c80a1047a) (q (ReplayFast.packedGroup 3 0xdc0e187410f5605ac09a83a48027000c036801b0d32217c3c08dae802300040028003003e29d2003c0010076001600380048017003405b400780ee001c01e8049001a048c00d86950b6203ec05b88c50fc61f74408881922fe17542f785f1042a00e48b980170dd900260368a15153d00160158001800e00640188001022601da000c02100e6013400880d90ae20cd401e80770012002c08684eb022a001400981d7000100265ea81870aee002478490ab008617cc0ae8105208100462b8833517aa00440c3803d0aee002478491671b6a033c79840118ae20cd4039800b004a04342758317022a001400980010b42) (ReplayFast.packedGroup 1 0xd001e00c4000800300560934096804d010a07e47d34003802200142f2800700a2000c0368013151601cc03b800b024600240ea834f0582)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39221 : (runProg 6 (evenMask 217) (s39221,get4 s39221 0) p39221).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 46] [60] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h14 h20 h26 h28 h30 h48 h64 h76 h78 h84 h90 h102 h104 h107 h119 h120 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u38 := (R u102 Z1924 102)
  have u112 := (R u48 Z2454 48)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u46 := (R u62 (R u48 (R u14 Z2364 14) 48) 62)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u116 := (R (R u120 (R (R (R Z2925 u104 104) u118 118) u119 119) 120) u128 128)
  have u88 := (R (R u120 (R (R (R Z2928 u104 104) u118 118) u119 119) 120) u128 128)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u24 := (R u88 Z1182 88)
  have u52 := (R u116 Z2666 116)
  have good : Claims4 f s39221 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3759,(R Z7192 u28 28),(R u1 Z3 1)⟩,⟨(R u65 Z847 65),(R Z4776 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1751 102),Z5549,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u116 Z2694 116),(R Z6384 u104 104),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R Z165 u20 20),(R Z3990 u76 76),Z7419,(R Z165 u20 20)⟩,⟨Z1110,(R (R Z5089 u20 20) u84 84),Z1110,Z1110⟩,⟨(R u102 Z1955 102),Z5683,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u121 Z2963 121),(R Z6700 u119 119),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4318,Z7606,(R u65 Z415 65)⟩,⟨Z1386,Z5209,Z1386,Z1386⟩,⟨Z2206,Z5960,Z2206,Z2206⟩,⟨Z3321,Z6871,Z3321,Z3321⟩⟩,⟨⟨Z625,(R Z4556 u107 107),Z625,Z625⟩,⟨Z1586,Z5423,Z1586,Z1586⟩,⟨(R u48 Z2411 48),Z6160,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3564,Z7044,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3806,(R Z7250 u28 28),(R u65 Z22 65)⟩,⟨(R Z913 u84 84),(R Z4828 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1788,Z5580,Z1788,Z1788⟩,⟨Z2740,(R Z6446 u119 119),Z2740,Z2740⟩⟩,⟨⟨Z247,(R Z4019 u76 76),Z7471,Z247⟩,⟨(R u71 Z1169 71),(R (R Z5111 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1992 7),Z5762,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3045 121),Z6742,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u26 Z454 26),Z4356,(R Z7737 u28 28),(R u26 Z454 26)⟩,⟨Z1459,Z5233,Z1459,Z1459⟩,⟨Z2252,(R Z6028 u119 119),Z2252,Z2252⟩,⟨Z3372,Z6894,Z3372,Z3372⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R Z4598 u107 107),(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨Z1606,Z5446,Z1606,Z1606⟩,⟨(R u48 Z2463 48),Z6206,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3610,Z7075,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,Z7287,(R u1 Z39 1)⟩,⟨(R Z968 u84 84),(R Z4860 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1829,Z5616,Z1829,Z1829⟩,⟨Z2840,(R Z6548 u28 28),Z2840,Z2840⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4138 u20 20) u84 84),(R Z7525 u28 28),(R u71 Z318 71)⟩,⟨(R u121 Z1274 121),(R (R Z5133 u20 20) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2097 57),(R Z5794 u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z3120 u128 128),(R Z6788 u104 104),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z514,Z4405,(R Z7763 u28 28),Z514⟩,⟨Z1490,Z5254,Z1490,Z1490⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z6072,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3433,(R Z6927 u104 104),Z3433,Z3433⟩⟩,⟨⟨(R u71 Z740 71),Z4647,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1659,(R Z5480 u107 107),Z1659,Z1659⟩,⟨(R u121 Z2544 121),Z6264,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3645,(R Z7102 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3883,(R (R Z7357 u28 28) u104 104),(R u65 Z71 65)⟩,⟨Z1067,(R Z4894 u76 76),Z1067,Z1067⟩,⟨Z1871,Z5645,Z1871,Z1871⟩,⟨(R u57 Z2946 57),(R Z6626 u119 119),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4184 u20 20) u84 84),(R Z7557 u104 104),(R u7 Z335 7)⟩,⟨Z1359,(R (R (R Z5164 u20 20) u84 84) u107 107),Z1359,Z1359⟩,⟨Z2164,Z5830,Z2164,Z2164⟩,⟨(R u126 Z3209 126),(R Z6842 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z555,Z4439,(R Z7824 u104 104),Z555⟩,⟨Z1560,Z5287,Z1560,Z1560⟩,⟨Z2336,Z6124,Z2336,Z2336⟩,⟨Z3498,(R Z6972 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u112 112),(R (R (R Z4754 u20 20) u76 76) u84 84),(R (R (R Z806 u76 76) u78 78) u112 112),(R (R (R Z806 u76 76) u78 78) u112 112)⟩,⟨Z1706,Z5511,Z1706,Z1706⟩,⟨(R u116 Z2602 116),Z6324,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3710,Z7149,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3764,Z7199,(R u1 Z7 1)⟩,⟨(R u65 Z854 65),(R Z4801 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1757 102),(R Z5557 u107 107),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6400 u119 119),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R Z190 u84 84),(R Z3996 u76 76),(R Z7446 u28 28),(R Z190 u84 84)⟩,⟨(R Z1127 u118 118),(R (R Z5094 u20 20) u84 84),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z5694,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6716,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4331,Z7620,(R u65 Z424 65)⟩,⟨Z1390,Z5214,Z1390,Z1390⟩,⟨Z2212,Z5972,Z2212,Z2212⟩,⟨Z3327,Z6878,Z3327,Z3327⟩⟩,⟨⟨Z644,Z4567,Z644,Z644⟩,⟨Z1591,Z5429,Z1591,Z1591⟩,⟨Z2418,Z6175,Z2418,Z2418⟩,⟨Z3570,Z7050,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3824,(R Z7254 u28 28),(R u65 Z27 65)⟩,⟨Z917,(R Z4833 u76 76),Z917,Z917⟩,⟨(R Z1813 u107 107),Z5588,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2764,Z6464,Z2764,Z2764⟩⟩,⟨⟨(R u102 Z286 102),(R Z4030 u76 76),(R Z7479 u104 104),(R u102 Z286 102)⟩,⟨(R u120 (R u88 Z1217 88) 120),(R (R Z5117 u20 20) u84 84),(R u120 (R u88 Z1217 88) 120),(R u120 (R u88 Z1217 88) 120)⟩,⟨(R u7 Z1997 7),Z5767,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3057 121),Z6749,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),Z4370,(R (R Z7743 u28 28) u104 104),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R Z1470 u30 30),(R Z5238 u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2256,Z6036,Z2256,Z2256⟩,⟨Z3382,Z6898,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z710 7),(R Z4608 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z5452,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),(R Z6216 u104 104),(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,⟨Z3614,Z7079,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,Z7301,(R u1 Z43 1)⟩,⟨Z1028,(R Z4866 u76 76),Z1028,Z1028⟩,⟨(R Z1842 u52 52),(R Z5621 u107 107),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R Z2848 u56 56),(R Z6560 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4150 u20 20) u84 84),Z7533,(R u71 Z322 71)⟩,⟨(R u121 Z1280 121),(R (R (R Z5148 u20 20) u84 84) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2117 121),(R Z5805 u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6796 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z519,Z4414,(R Z7777 u104 104),Z519⟩,⟨Z1498,Z5269,Z1498,Z1498⟩,⟨Z2310,(R Z6082 u104 104),Z2310,Z2310⟩,⟨Z3443,Z6939,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z748 71),Z4687,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1674 1),Z5486,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2556,Z6284,Z2556,Z2556⟩,⟨Z3656,(R Z7128 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3895 u76 76),(R Z7383 u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1074,(R (R Z5059 u20 20) u84 84),Z1074,Z1074⟩,⟨(R Z1894 u38 38),Z5652,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z2951 121),(R Z6636 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4196,(R Z7568 u28 28),(R u7 Z341 7)⟩,⟨(R Z1364 u28 28),(R (R Z5170 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2177,Z5837,Z2177,Z2177⟩,⟨Z3231,(R (R Z6847 u28 28) u119 119),Z3231,Z3231⟩⟩,⟨⟨Z564,Z4461,(R (R Z7845 u104 104) u119 119),Z564⟩,⟨Z1565,Z5298,Z1565,Z1565⟩,⟨Z2346,Z6136,Z2346,Z2346⟩,⟨Z3505,(R Z6997 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u112 112),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),(R (R (R Z810 u76 76) u78 78) u112 112),(R (R (R Z810 u76 76) u78 78) u112 112)⟩,⟨Z1732,Z5517,Z1732,Z1732⟩,⟨Z2629,Z6334,Z2629,Z2629⟩,⟨Z3716,(R Z7158 u104 104),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3780,Z7212,(R u1 Z14 1)⟩,⟨(R u26 Z873 26),(R Z4809 u76 76),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1767,Z5562,Z1767,Z1767⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6412 u28 28),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4003 u76 76),(R Z7450 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5100 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R u102 Z1975 102) u118 118),Z5703,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u57 Z3021 57),Z6727,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4336 u107 107),(R Z7646 u28 28),(R u65 Z431 65)⟩,⟨Z1427,Z5220,Z1427,Z1427⟩,⟨Z2244,(R Z5990 u28 28),Z2244,Z2244⟩,⟨Z3339,Z6885,Z3339,Z3339⟩⟩,⟨⟨(R Z650 u78 78),Z4576,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1597,(R Z5434 u107 107),Z1597,Z1597⟩,⟨(R (R Z2448 u107 107) u112 112),Z6183,(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,⟨Z3589,Z7061,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3835,Z7272,(R u65 Z31 65)⟩,⟨(R Z941 u20 20),(R Z4839 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1817 u107 107),Z5594,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2771 u119 119),Z6472,(R Z2771 u119 119),(R Z2771 u119 119)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4043 u76 76),(R Z7491 u28 28),(R u7 Z302 7)⟩,⟨(R u120 (R u88 Z1228 88) 120),(R (R Z5122 u20 20) u84 84),(R u120 (R u88 Z1228 88) 120),(R u120 (R u88 Z1228 88) 120)⟩,⟨(R (R Z2024 u104 104) u119 119),Z5778,(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6761,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4384,(R (R Z7749 u28 28) u104 104),(R (R Z491 u78 78) u90 90)⟩,⟨Z1475,Z5243,Z1475,Z1475⟩,⟨(R u48 Z2260 48),Z6048,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3388,Z6911,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z719 7),(R Z4619 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u88 Z1637 88),Z5468,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u57 Z2509 57),(R Z6232 u119 119),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3619,Z7087,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,Z7314,(R u65 Z63 65)⟩,⟨Z1047,(R (R Z4872 u76 76) u107 107),Z1047,Z1047⟩,⟨(R u116 Z1852 116),Z5627,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u57 Z2938 57),Z6580,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4158 u20 20) u84 84),Z7540,(R u71 Z327 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5153 u20 20) u84 84),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2131 u107 107),(R Z5812 u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6802,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4419,(R Z7787 u104 104),(R (R Z543 u76 76) u107 107)⟩,⟨(R u126 Z1541 126),Z5275,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2319 u46 46),(R Z6100 u119 119),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3452,Z6946,Z3452,Z3452⟩⟩,⟨⟨Z758,Z4707,Z758,Z758⟩,⟨(R u65 Z1692 65),Z5497,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2581 u52 52) u58 58),Z6300,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3668,(R (R Z7132 u28 28) u104 104),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3951,Z7404,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1083,(R (R (R Z5064 u20 20) u84 84) u107 107),Z1083,Z1083⟩,⟨(R u102 Z1899 102),Z5670,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u121 Z2955 121),(R Z6652 u119 119),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),Z4224,(R Z7589 u28 28),(R u88 (R u71 Z363 71) 88)⟩,⟨Z1373,(R (R Z5181 u20 20) u84 84),Z1373,Z1373⟩,⟨Z2187,Z5859,Z2187,Z2187⟩,⟨Z3256,Z6852,Z3256,Z3256⟩⟩,⟨⟨Z599,Z4474,Z599,Z599⟩,⟨Z1571,Z5306,Z1571,Z1571⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z6150 u104 104),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3521,Z7018,Z3521,Z3521⟩⟩,⟨⟨(R u1 Z819 1),(R (R (R Z4764 u20 20) u76 76) u84 84),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1738 u38 38),(R Z5523 u107 107),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R Z2635 u52 52),(R Z6348 u119 119),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3733,(R Z7164 u104 104),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3789,Z7224,(R u1 Z18 1)⟩,⟨Z897,(R Z4818 u76 76),Z897,Z897⟩,⟨Z1773,Z5575,Z1773,Z1773⟩,⟨Z2731,Z6426,Z2731,Z2731⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4014 u76 76) u107 107),Z7465,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u88 (R u71 Z1158 71) 88),(R (R Z5105 u20 20) u84 84),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨(R u7 Z1984 7),(R Z5756 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3031 57),(R Z6738 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),Z4346,(R Z7673 u104 104),(R u26 (R u14 Z446 14) 26)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5225,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u48 Z2248 48),Z6008,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3353,Z6889,Z3353,Z3353⟩⟩,⟨⟨(R u14 Z657 14),Z4587,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1602,Z5439,Z1602,Z1602⟩,⟨(R (R Z2452 u107 107) u112 112),(R Z6196 u28 28),(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,⟨Z3595,Z7069,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z35,Z3854,Z7280,Z35⟩,⟨Z961,(R Z4845 u76 76),Z961,Z961⟩,⟨Z1822,Z5611,Z1822,Z1822⟩,⟨Z2836,(R Z6492 u119 119),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4131 u20 20) u84 84),Z7506,(R u7 Z309 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5128 u20 20) u84 84),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2083,Z5785,Z2083,Z2083⟩,⟨(R u116 Z3105 116),Z6780,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z499,Z4391,(R (R Z7754 u28 28) u104 104),Z499⟩,⟨Z1481,(R Z5249 u107 107),Z1481,Z1481⟩,⟨(R (R Z2289 u107 107) u112 112),(R Z6062 u28 28),(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3425,Z6923,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z725 7),Z4635,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1644,(R Z5475 u107 107),Z1644,Z1644⟩,⟨(R u121 Z2535 121),Z6248,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3635,Z7092,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3879,Z7337,(R u65 Z67 65)⟩,⟨Z1054,(R Z4879 u76 76),Z1054,Z1054⟩,⟨Z1859,Z5638,Z1859,Z1859⟩,⟨(R u57 Z2942 57),(R Z6600 u119 119),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4172 u20 20) u84 84),(R Z7547 u104 104),(R u71 Z331 71)⟩,⟨Z1352,(R (R (R Z5159 u20 20) u84 84) u107 107),Z1352,Z1352⟩,⟨(R (R Z2159 u46 46) u58 58),Z5824,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3198 126),Z6823,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z548,Z4431,(R Z7808 u104 104),Z548⟩,⟨Z1556,(R Z5281 u107 107),Z1556,Z1556⟩,⟨Z2325,Z6111,Z2325,Z2325⟩,⟨Z3458,Z6953,Z3458,Z3458⟩⟩,⟨⟨(R u48 (R u14 Z774 14) 48),Z4730,(R u48 (R u14 Z774 14) 48),(R u48 (R u14 Z774 14) 48)⟩,⟨(R u65 Z1700 65),Z5504,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2586 u52 52) u58 58),Z6314,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3691,Z7139,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z159,(R (R (R Z3979 u20 20) u76 76) u84 84),(R Z7413 u28 28),Z159⟩,⟨(R u88 Z1104 88),(R (R Z5069 u20 20) u84 84),(R u88 Z1104 88),(R u88 Z1104 88)⟩,⟨(R u102 Z1905 102),(R Z5676 u107 107),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u121 Z2959 121),(R Z6674 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z387,Z4248,(R Z7593 u28 28),Z387⟩,⟨Z1377,(R (R Z5186 u20 20) u84 84),Z1377,Z1377⟩,⟨Z2198,Z5939,Z2198,Z2198⟩,⟨(R (R Z3261 u119 119) u128 128),(R Z6864 u104 104),(R (R Z3261 u119 119) u128 128),(R (R Z3261 u119 119) u128 128)⟩⟩,⟨⟨(R u14 Z609 14),Z4506,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1578,Z5418,Z1578,Z1578⟩,⟨(R u48 Z2406 48),Z6155,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3530,Z7037,Z3530,Z3530⟩⟩,⟨⟨(R u1 Z827 1),(R Z4771 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u102 Z1744 102),Z5531,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u116 Z2648 116),Z6368,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3741,Z7182,Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3760,Z7195,(R u1 Z4 1)⟩,⟨(R u65 Z849 65),(R Z4782 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1752,Z5550,Z1752,Z1752⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6390,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R Z166 u20 20),(R Z3992 u76 76),Z7428,(R Z166 u20 20)⟩,⟨(R u88 Z1113 88),(R (R Z5090 u20 20) u84 84),(R u88 Z1113 88),(R u88 Z1113 88)⟩,⟨(R u102 Z1957 102),Z5685,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2964 121),(R Z6708 u119 119),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4319,Z7614,(R u65 Z418 65)⟩,⟨Z1387,Z5210,Z1387,Z1387⟩,⟨Z2207,Z5963,Z2207,Z2207⟩,⟨Z3322,(R Z6873 u119 119),Z3322,Z3322⟩⟩,⟨⟨Z637,Z4559,Z637,Z637⟩,⟨Z1588,Z5425,Z1588,Z1588⟩,⟨Z2412,(R Z6168 u119 119),Z2412,Z2412⟩,⟨Z3566,Z7047,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3818,(R Z7251 u28 28),(R u65 Z23 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4829 u76 76) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1789,Z5582,Z1789,Z1789⟩,⟨Z2741,(R Z6448 u119 119),Z2741,Z2741⟩⟩,⟨⟨(R u14 Z261 14),(R Z4020 u76 76),(R Z7474 u104 104),(R u14 Z261 14)⟩,⟨(R u71 Z1172 71),(R (R Z5113 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1993 7),Z5763,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3046 121),(R Z6743 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u26 Z456 26),Z4362,(R Z7738 u28 28),(R u26 Z456 26)⟩,⟨Z1461,Z5234,Z1461,Z1461⟩,⟨(R u48 Z2253 48),Z6030,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3375,Z6895,Z3375,Z3375⟩⟩,⟨⟨(R (R (R u14 Z678 14) u30 30) u46 46),(R Z4600 u107 107),(R (R (R u14 Z678 14) u30 30) u46 46),(R (R (R u14 Z678 14) u30 30) u46 46)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z5448,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u48 Z2472 48),Z6208,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3611,Z7076,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3862,Z7293,(R u1 Z40 1)⟩,⟨Z969,(R Z4862 u76 76),Z969,Z969⟩,⟨Z1831,(R Z5617 u107 107),Z1831,Z1831⟩,⟨Z2842,(R (R Z6550 u28 28) u104 104),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4139 u20 20) u84 84),(R (R Z7526 u28 28) u104 104),(R u71 Z319 71)⟩,⟨(R u121 Z1276 121),(R (R Z5134 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2099 57),(R Z5795 u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3124,Z6789,Z3124,Z3124⟩⟩,⟨⟨Z515,Z4406,(R (R Z7765 u28 28) u119 119),Z515⟩,⟨Z1495,Z5256,Z1495,Z1495⟩,⟨(R (R Z2294 u76 76) u112 112),Z6074,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3434,Z6928,Z3434,Z3434⟩⟩,⟨⟨(R u71 Z742 71),Z4648,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1663 1),Z5482,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2548 121),Z6268,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3647,Z7103,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z87,Z3884,(R Z7359 u28 28),Z87⟩,⟨Z1070,(R Z4900 u76 76),Z1070,Z1070⟩,⟨Z1885,Z5646,Z1885,Z1885⟩,⟨(R u57 Z2947 57),(R Z6628 u119 119),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4186 u20 20) u84 84),(R Z7558 u104 104),(R u7 Z336 7)⟩,⟨Z1360,(R (R Z5166 u20 20) u84 84),Z1360,Z1360⟩,⟨Z2166,Z5831,Z2166,Z2166⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R Z6843 u28 28) u104 104),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨Z557,Z4446,Z7827,Z557⟩,⟨Z1562,Z5288,Z1562,Z1562⟩,⟨Z2342,(R Z6130 u28 28),Z2342,Z2342⟩,⟨Z3500,Z6976,Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u112 112),(R (R (R Z4755 u20 20) u76 76) u84 84),(R (R (R Z807 u76 76) u78 78) u112 112),(R (R (R Z807 u76 76) u78 78) u112 112)⟩,⟨Z1712,(R Z5512 u107 107),Z1712,Z1712⟩,⟨(R Z2611 u118 118),Z6328,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3712,(R Z7153 u104 104),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3775,(R Z7205 u28 28),(R u1 Z11 1)⟩,⟨(R u65 Z856 65),(R Z4803 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1758,(R Z5558 u107 107),Z1758,Z1758⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6404,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z3998 u76 76),(R Z7447 u28 28),(R (R Z192 u76 76) u84 84)⟩,⟨Z1129,(R (R Z5096 u20 20) u84 84),Z1129,Z1129⟩,⟨(R (R u102 Z1972 102) u104 104),Z5696,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z3018,(R Z6721 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z427 65),Z4332,(R Z7622 u119 119),(R u65 Z427 65)⟩,⟨Z1391,Z5216,Z1391,Z1391⟩,⟨Z2213,Z5976,Z2213,Z2213⟩,⟨Z3328,(R Z6880 u119 119),Z3328,Z3328⟩⟩,⟨⟨(R Z646 u78 78),Z4570,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1592,Z5430,Z1592,Z1592⟩,⟨Z2427,Z6176,Z2427,Z2427⟩,⟨Z3572,Z7054,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3825,Z7259,(R u65 Z28 65)⟩,⟨Z935,(R Z4834 u76 76),Z935,Z935⟩,⟨Z1814,(R Z5589 u107 107),Z1814,Z1814⟩,⟨(R (R Z2766 u118 118) u119 119),Z6468,(R (R Z2766 u118 118) u119 119),(R (R Z2766 u118 118) u119 119)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4034 u76 76),Z7483,(R u102 Z289 102)⟩,⟨(R u88 Z1222 88),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R u71 Z2016 71),Z5774,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3059 121),(R Z6754 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z4371,(R Z7744 u28 28),(R (R Z488 u76 76) u78 78)⟩,⟨(R Z1471 u30 30),Z5239,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2257,Z6040,Z2257,Z2257⟩,⟨Z3384,(R Z6900 u119 119),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z713 7),(R Z4614 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1633,Z5453,Z1633,Z1633⟩,⟨(R (R u48 Z2479 48) u64 64),Z6224,(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,⟨Z3615,(R Z7081 u119 119),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R Z7302 u104 104),(R u1 Z44 1)⟩,⟨Z1032,(R Z4867 u76 76),Z1032,Z1032⟩,⟨Z1846,(R Z5623 u107 107),Z1846,Z1846⟩,⟨(R Z2849 u56 56),(R (R Z6568 u28 28) u119 119),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4151 u20 20) u84 84),(R Z7534 u104 104),(R u71 Z324 71)⟩,⟨(R Z1282 u90 90),(R (R Z5149 u20 20) u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 Z2119 121),(R Z5806 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6798,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z531,Z4415,Z7778,Z531⟩,⟨Z1499,Z5271,Z1499,Z1499⟩,⟨Z2313,(R Z6084 u104 104),Z2313,Z2313⟩,⟨Z3445,Z6940,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z749 71),Z4690,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1675 1),Z5487,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2560,(R Z6292 u119 119),Z2560,Z2560⟩,⟨Z3661,(R Z7129 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3915,Z7385,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1075,(R (R Z5060 u20 20) u84 84),Z1075,Z1075⟩,⟨(R Z1895 u38 38),(R Z5663 u107 107),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u121 Z2952 121),Z6638,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4199,Z7572,(R u7 Z343 7)⟩,⟨(R Z1365 u28 28),(R (R Z5171 u20 20) u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2183,Z5853,Z2183,Z2183⟩,⟨(R Z3232 u64 64),Z6849,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z569 u28 28),Z4462,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1566,Z5301,Z1566,Z1566⟩,⟨Z2347,Z6140,Z2347,Z2347⟩,⟨Z3506,Z7003,Z3506,Z3506⟩⟩,⟨⟨Z811,(R (R (R Z4760 u20 20) u76 76) u84 84),Z811,Z811⟩,⟨(R Z1734 u38 38),Z5519,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2630,Z6335,Z2630,Z2630⟩,⟨Z3719,Z7160,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3783,(R Z7217 u28 28),(R u1 Z15 1)⟩,⟨(R u26 Z882 26),(R Z4814 u76 76),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1768,Z5564,Z1768,Z1768⟩,⟨Z2719,Z6416,Z2719,Z2719⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4010 u76 76),Z7455,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5101 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z5704,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u57 Z3022 57),Z6731,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z436,Z4338,Z7654,Z436⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5221,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2245,(R Z5992 u28 28),Z2245,Z2245⟩,⟨Z3341,Z6886,Z3341,Z3341⟩⟩,⟨⟨Z651,Z4582,Z651,Z651⟩,⟨Z1598,Z5435,Z1598,Z1598⟩,⟨(R (R Z2449 u107 107) u112 112),Z6184,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3591,Z7062,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3837,Z7274,(R u65 Z32 65)⟩,⟨(R Z942 u20 20),(R (R Z4840 u76 76) u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1818,Z5596,Z1818,Z1818⟩,⟨(R u62 Z2777 62),(R Z6476 u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4046 u76 76),Z7495,(R u7 Z304 7)⟩,⟨(R u88 (R Z1229 u84 84) 88),(R (R Z5123 u20 20) u84 84),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨(R u48 Z2035 48),Z5781,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6764,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z4386 u107 107),(R Z7750 u28 28),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1476,Z5245,Z1476,Z1476⟩,⟨(R u48 Z2261 48),Z6050,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3390,Z6918,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z720 7),(R Z4620 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1638,Z5469,Z1638,Z1638⟩,⟨(R u57 Z2512 57),Z6236,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3620,Z7088,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3876,(R Z7322 u28 28),(R u65 Z64 65)⟩,⟨Z1048,(R (R Z4874 u76 76) u107 107),Z1048,Z1048⟩,⟨Z1853,Z5628,Z1853,Z1853⟩,⟨(R u57 Z2939 57),(R Z6584 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4167 u20 20) u84 84),(R Z7541 u104 104),(R u71 Z328 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5155 u20 20) u84 84),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2136,(R Z5813 u107 107),Z2136,Z2136⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6808 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4420,Z7791,(R (R Z544 u76 76) u107 107)⟩,⟨(R (R Z1547 u78 78) u90 90),Z5276,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R Z2320 u46 46),Z6104,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3454,Z6947,Z3454,Z3454⟩⟩,⟨⟨(R u48 (R u14 Z762 14) 48),Z4715,(R u48 (R u14 Z762 14) 48),(R u48 (R u14 Z762 14) 48)⟩,⟨(R u65 Z1694 65),Z5498,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2582 u52 52) u58 58),Z6304,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3670,(R Z7133 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3955,Z7405,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1095,(R (R Z5065 u20 20) u84 84),Z1095,Z1095⟩,⟨(R u102 Z1900 102),Z5671,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u121 Z2956 121),(R Z6656 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4229,(R Z7590 u28 28),(R u71 Z365 71)⟩,⟨Z1374,(R (R Z5182 u20 20) u84 84),Z1374,Z1374⟩,⟨Z2188,Z5862,Z2188,Z2188⟩,⟨(R (R Z3258 u119 119) u128 128),Z6856,(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩,⟨⟨(R u14 Z602 14),(R Z4478 u107 107),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1572,Z5308,Z1572,Z1572⟩,⟨Z2401,(R Z6151 u104 104),Z2401,Z2401⟩,⟨Z3522,(R Z7022 u104 104),Z3522,Z3522⟩⟩,⟨⟨(R u1 Z821 1),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u102 Z1739 102),Z5524,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u116 Z2642 116),Z6356,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3735,(R (R Z7166 u104 104) u119 119),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3801,(R Z7228 u28 28),(R u65 Z19 65)⟩,⟨Z909,(R Z4822 u76 76),Z909,Z909⟩,⟨Z1777,Z5576,Z1777,Z1777⟩,⟨Z2732,Z6428,Z2732,Z2732⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4015 u76 76) u107 107),Z7468,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u88 (R u71 Z1161 71) 88),(R (R (R Z5106 u20 20) u84 84) u107 107),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨(R u7 Z1986 7),(R Z5757 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3032 57),Z6739,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u14 Z451 14),Z4348,Z7674,(R u14 Z451 14)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5226 u107 107),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u48 Z2249 48),(R Z6012 u104 104),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3355,(R Z6891 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u14 Z663 14),(R Z4590 u107 107),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1603,Z5441,Z1603,Z1603⟩,⟨(R Z2453 u107 107),Z6200,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3596,(R Z7072 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3858,(R Z7282 u119 119),(R u1 Z36 1)⟩,⟨(R Z964 u84 84),(R Z4847 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1823,Z5612,Z1823,Z1823⟩,⟨Z2837,(R Z6534 u28 28),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4132 u20 20) u84 84),Z7508,(R u7 Z310 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R (R Z5129 u20 20) u84 84) u107 107),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u57 Z2086 57),Z5788,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u116 Z3106 116),(R Z6783 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z503,Z4392,(R (R Z7759 u28 28) u104 104),Z503⟩,⟨Z1484,Z5250,Z1484,Z1484⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),(R Z6064 u28 28),(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3427,Z6924,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z733 71),Z4636,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u88 Z1646 88),(R Z5476 u107 107),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u121 Z2538 121),(R Z6254 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3641,(R Z7094 u119 119),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,(R Z7354 u28 28),(R u65 Z68 65)⟩,⟨Z1056,(R Z4882 u76 76),Z1056,Z1056⟩,⟨(R u116 Z1860 116),Z5639,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z2943 57),Z6602,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4176 u20 20) u84 84),Z7548,(R u71 Z332 71)⟩,⟨Z1353,(R (R (R Z5160 u20 20) u84 84) u107 107),Z1353,Z1353⟩,⟨(R Z2160 u58 58),Z5826,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3199 126),(R Z6828 u119 119),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z550,(R Z4434 u107 107),(R Z7809 u104 104),Z550⟩,⟨Z1557,(R Z5283 u107 107),Z1557,Z1557⟩,⟨Z2330,Z6112,Z2330,Z2330⟩,⟨Z3489,(R Z6958 u119 119),Z3489,Z3489⟩⟩,⟨⟨(R u48 Z777 48),Z4731,(R u48 Z777 48),(R u48 Z777 48)⟩,⟨(R u65 Z1701 65),Z5505,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2589 116),Z6316,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3696,Z7141,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z3980 u20 20) u76 76) u84 84),Z7416,(R Z162 u20 20)⟩,⟨(R u88 Z1105 88),(R (R Z5071 u20 20) u84 84),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z1911,(R Z5678 u107 107),Z1911,Z1911⟩,⟨(R u121 Z2960 121),(R Z6676 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4314,(R Z7594 u28 28),(R u1 Z389 1)⟩,⟨Z1381,(R (R Z5188 u20 20) u84 84),Z1381,Z1381⟩,⟨Z2200,Z5954,Z2200,Z2200⟩,⟨Z3317,Z6865,Z3317,Z3317⟩⟩,⟨⟨Z611,Z4507,Z611,Z611⟩,⟨Z1579,Z5419,Z1579,Z1579⟩,⟨(R u48 Z2407 48),Z6156,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3531,Z7038,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z840 65),(R Z4772 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1746,Z5543,Z1746,Z1746⟩,⟨(R u116 Z2649 116),Z6372,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3754,Z7188,Z3754,Z3754⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3762,Z7196,(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R Z4783 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1755 102),(R Z5551 u107 107),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6392,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z3994 u76 76),(R Z7444 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 Z1114 88),(R (R Z5092 u20 20) u84 84),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R u102 Z1959 102),Z5686,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6713,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4322,Z7615,(R u65 Z421 65)⟩,⟨Z1388,Z5212,Z1388,Z1388⟩,⟨Z2208,Z5964,Z2208,Z2208⟩,⟨Z3325,(R Z6874 u104 104),Z3325,Z3325⟩⟩,⟨⟨Z638,Z4560,Z638,Z638⟩,⟨Z1589,Z5426,Z1589,Z1589⟩,⟨Z2413,Z6172,Z2413,Z2413⟩,⟨Z3568,(R Z7048 u104 104),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3821,(R (R Z7252 u28 28) u104 104),(R u65 Z25 65)⟩,⟨(R Z915 u90 90),(R Z4830 u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1790,Z5583,Z1790,Z1790⟩,⟨Z2744,(R Z6456 u28 28),Z2744,Z2744⟩⟩,⟨⟨(R u14 Z264 14),(R Z4026 u76 76),Z7476,(R u14 Z264 14)⟩,⟨(R u88 Z1210 88),(R (R Z5114 u20 20) u84 84),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R u7 Z1995 7),Z5764,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3048 121),Z6744,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u26 (R u14 Z457 14) 26),Z4366,(R Z7741 u28 28),(R u26 (R u14 Z457 14) 26)⟩,⟨Z1464,Z5235,Z1464,Z1464⟩,⟨(R u48 Z2254 48),Z6032,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3378,(R Z6896 u104 104),Z3378,Z3378⟩⟩,⟨⟨Z705,(R Z4602 u107 107),Z705,Z705⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5449,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),Z6212,(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,⟨Z3612,(R Z7077 u104 104),Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3863,(R Z7297 u28 28),(R u1 Z41 1)⟩,⟨Z1023,(R Z4863 u76 76),Z1023,Z1023⟩,⟨Z1833,(R Z5619 u107 107),Z1833,Z1833⟩,⟨Z2843,(R (R Z6552 u28 28) u104 104),Z2843,Z2843⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4142 u20 20) u84 84),(R Z7527 u28 28),(R u71 Z320 71)⟩,⟨(R u121 Z1277 121),(R (R Z5136 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2100 57),(R Z5802 u107 107),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6790,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z517,Z4407,Z7770,Z517⟩,⟨Z1496,Z5257,Z1496,Z1496⟩,⟨Z2295,Z6076,Z2295,Z2295⟩,⟨Z3437,Z6932,Z3437,Z3437⟩⟩,⟨⟨(R u71 Z745 71),Z4680,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),Z5483,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2550 121),Z6272,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3649,(R Z7108 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z88,Z3885,Z7364,Z88⟩,⟨Z1072,(R Z4903 u76 76),Z1072,Z1072⟩,⟨Z1888,Z5648,Z1888,Z1888⟩,⟨(R (R u57 Z2948 57) u58 58),Z6632,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4187 u20 20) u84 84),(R Z7563 u119 119),(R u7 Z338 7)⟩,⟨Z1361,(R (R Z5167 u20 20) u84 84),Z1361,Z1361⟩,⟨Z2173,Z5833,Z2173,Z2173⟩,⟨Z3211,(R Z6844 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z559,Z4447,(R Z7829 u119 119),Z559⟩,⟨Z1563,Z5290,Z1563,Z1563⟩,⟨Z2344,(R Z6132 u28 28),Z2344,Z2344⟩,⟨Z3501,(R Z6995 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R (R Z808 u78 78) u112 112),(R (R (R Z4756 u20 20) u76 76) u84 84),(R (R Z808 u78 78) u112 112),(R (R Z808 u78 78) u112 112)⟩,⟨Z1720,Z5513,Z1720,Z1720⟩,⟨Z2613,(R Z6330 u104 104),Z2613,Z2613⟩,⟨Z3713,Z7154,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3776,Z7209,(R u1 Z12 1)⟩,⟨Z859,(R (R Z4804 u76 76) u107 107),Z859,Z859⟩,⟨Z1762,Z5560,Z1762,Z1762⟩,⟨(R u116 Z2706 116),(R Z6410 u28 28),(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z3999 u76 76),(R (R Z7448 u28 28) u104 104),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1141 7),(R (R Z5097 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z5697,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u57 Z3019 57),Z6724,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4334 u107 107),(R Z7623 u104 104),(R u65 Z428 65)⟩,⟨Z1392,Z5217,Z1392,Z1392⟩,⟨Z2242,Z5980,Z2242,Z2242⟩,⟨Z3333,(R Z6882 u119 119),Z3333,Z3333⟩⟩,⟨⟨(R Z647 u78 78),Z4574,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1594,Z5431,Z1594,Z1594⟩,⟨Z2441,Z6180,Z2441,Z2441⟩,⟨Z3574,Z7055,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,Z7266,(R u65 Z29 65)⟩,⟨(R Z938 u20 20),(R Z4836 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1815 u107 107),Z5590,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z2767 u118 118) u119 119),Z6470,(R (R Z2767 u118 118) u119 119),(R (R Z2767 u118 118) u119 119)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4035 u76 76),(R Z7485 u119 119),(R u102 Z292 102)⟩,⟨(R u120 (R u88 Z1223 88) 120),(R (R Z5119 u20 20) u84 84),(R u120 (R u88 Z1223 88) 120),(R u120 (R u88 Z1223 88) 120)⟩,⟨(R u71 Z2018 71),Z5775,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3069 u107 107),Z6758,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),Z4374,(R Z7745 u28 28),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R Z1472 u30 30),Z5241,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2258,Z6042,Z2258,Z2258⟩,⟨Z3385,Z6901,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z714 7),(R Z4615 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u88 Z1634 88),Z5465,(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),(R Z6230 u119 119),(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,⟨Z3616,(R Z7085 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,Z7303,(R u1 Z45 1)⟩,⟨Z1044,(R (R Z4868 u76 76) u107 107),Z1044,Z1044⟩,⟨(R u116 Z1847 116),(R Z5624 u107 107),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2850 u56 56),Z6572,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4154 u20 20) u84 84) u107 107),Z7536,(R u71 Z325 71)⟩,⟨(R u26 Z1296 26),(R (R Z5151 u20 20) u84 84),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u121 Z2126 121),(R Z5809 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6799,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R Z540 u76 76),Z4416,(R Z7782 u104 104),(R Z540 u76 76)⟩,⟨(R u126 Z1530 126),Z5272,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2316 u46 46),Z6090,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3446,(R Z6941 u104 104),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z751 71),Z4691,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1678 1),Z5494,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2567,Z6296,Z2567,Z2567⟩,⟨Z3663,(R Z7130 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3923,(R Z7401 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1076,(R (R Z5061 u20 20) u84 84),Z1076,Z1076⟩,⟨Z1897,Z5666,Z1897,Z1897⟩,⟨(R u121 Z2953 121),Z6644,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4216,Z7574,(R u71 Z361 71)⟩,⟨Z1369,(R (R Z5178 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2185,Z5856,Z2185,Z2185⟩,⟨(R Z3233 u64 64),Z6850,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z571 u28 28),Z4466,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1568,Z5302,Z1568,Z1568⟩,⟨(R u126 Z2380 126),Z6144,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3517,Z7010,Z3517,Z3517⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1735 u38 38),Z5520,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2632,Z6338,Z2632,Z2632⟩,⟨Z3722,(R Z7162 u119 119),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3784,Z7221,(R u1 Z16 1)⟩,⟨(R u26 Z884 26),(R Z4816 u76 76),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1770,Z5565,Z1770,Z1770⟩,⟨Z2722,Z6420,Z2722,Z2722⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4011 u76 76),(R Z7463 u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5102 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1977,Z5707,Z1977,Z1977⟩,⟨(R u57 Z3029 57),Z6732,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z440,Z4339,Z7667,Z440⟩,⟨(R (R Z1442 u84 84) u90 90),Z5222,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2246,Z5996,Z2246,Z2246⟩,⟨Z3351,Z6887,Z3351,Z3351⟩⟩,⟨⟨(R u14 Z653 14),Z4583,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1600,Z5437,Z1600,Z1600⟩,⟨(R (R Z2450 u107 107) u112 112),Z6188,(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩,⟨Z3593,(R Z7063 u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3840,Z7275,(R u65 Z33 65)⟩,⟨Z943,(R Z4843 u76 76),Z943,Z943⟩,⟨Z1819,Z5597,Z1819,Z1819⟩,⟨(R u62 Z2781 62),Z6484,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4123 u20 20) u84 84),Z7498,(R u7 Z305 7)⟩,⟨Z1235,(R (R Z5125 u20 20) u84 84),Z1235,Z1235⟩,⟨(R u48 Z2048 48),Z5782,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6769 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z493,(R Z4387 u107 107),(R Z7751 u28 28),Z493⟩,⟨Z1478,Z5246,Z1478,Z1478⟩,⟨Z2262,Z6052,Z2262,Z2262⟩,⟨Z3422,Z6919,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z722 7),Z4630,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u88 Z1640 88),Z5471,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨(R u57 Z2515 57),Z6240,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3632,(R Z7090 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3877,Z7326,(R u65 Z65 65)⟩,⟨Z1049,(R (R Z4875 u76 76) u107 107),Z1049,Z1049⟩,⟨(R u116 Z1854 116),Z5630,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u57 Z2940 57),Z6592,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4168 u20 20) u84 84),Z7542,(R u71 Z329 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5156 u20 20) u84 84),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2151,(R Z5816 u107 107),Z2151,Z2151⟩,⟨(R u62 Z3181 62),Z6812,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z545 u107 107),Z4422,(R Z7798 u104 104),(R Z545 u107 107)⟩,⟨Z1553,(R Z5277 u107 107),Z1553,Z1553⟩,⟨Z2321,Z6108,Z2321,Z2321⟩,⟨Z3455,(R Z6949 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u14 Z770 14),Z4718,(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R u65 Z1695 65),Z5499,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6310 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3689,(R Z7134 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3959,Z7407,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1101 u30 30),(R (R Z5067 u20 20) u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u102 Z1902 102),(R Z5672 u107 107),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z2957 121),Z6664,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),Z4246,(R Z7591 u28 28),(R u88 (R u71 Z366 71) 88)⟩,⟨Z1375,(R (R Z5183 u20 20) u84 84),Z1375,Z1375⟩,⟨Z2194,Z5868,Z2194,Z2194⟩,⟨(R (R Z3259 u119 119) u128 128),(R Z6858 u104 104),(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩,⟨⟨(R u14 Z605 14),Z4498,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1574,Z5309,Z1574,Z1574⟩,⟨(R u48 Z2402 48),(R Z6152 u104 104),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3524,(R Z7026 u119 119),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4767 u20 20) u76 76) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1740,Z5526,Z1740,Z1740⟩,⟨(R u116 Z2643 116),(R Z6362 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3737,Z7167,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3803,Z7232,(R u65 Z20 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4825 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1779,Z5577,Z1779,Z1779⟩,⟨Z2735,(R Z6432 u104 104),Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4016 u76 76) u107 107),(R Z7469 u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u88 (R u71 Z1163 71) 88),(R (R Z5107 u20 20) u84 84),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨(R u7 Z1987 7),(R Z5759 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3033 57),Z6740,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),Z4350,Z7675,(R u26 (R u14 Z452 14) 26)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5227,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2250,Z6016,Z2250,Z2250⟩,⟨Z3357,Z6892,Z3357,Z3357⟩⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),(R Z4591 u107 107),(R (R (R u14 Z675 14) u30 30) u46 46),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨Z1604,Z5442,Z1604,Z1604⟩,⟨(R u48 Z2459 48),Z6202,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3608,Z7073,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3859,(R Z7283 u104 104),(R u1 Z37 1)⟩,⟨(R Z966 u84 84),(R Z4848 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1825,Z5613,Z1825,Z1825⟩,⟨Z2838,(R Z6536 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4135 u20 20) u84 84),(R Z7522 u28 28),(R u7 Z314 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z5130 u20 20) u84 84),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u57 Z2089 57),(R Z5790 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3107,Z6786,Z3107,Z3107⟩⟩,⟨⟨Z509,Z4399,(R (R Z7760 u28 28) u104 104),Z509⟩,⟨Z1485,Z5252,Z1485,Z1485⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z6066,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3428,Z6925,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z736 71),Z4643,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u88 Z1649 88),(R Z5477 u107 107),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u121 Z2541 121),(R Z6256 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3642,(R Z7097 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R Z7355 u28 28),(R u65 Z69 65)⟩,⟨Z1058,(R Z4889 u76 76),Z1058,Z1058⟩,⟨(R u116 Z1864 116),Z5641,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u57 Z2944 57),(R Z6612 u104 104),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4182 u20 20) u84 84),Z7549,(R u71 Z333 71)⟩,⟨Z1355,(R (R (R Z5161 u20 20) u84 84) u107 107),Z1355,Z1355⟩,⟨(R (R Z2161 u46 46) u58 58),Z5827,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3205 126),(R Z6840 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z551,(R Z4435 u107 107),Z7812,Z551⟩,⟨Z1558,(R Z5284 u107 107),Z1558,Z1558⟩,⟨Z2332,Z6115,Z2332,Z2332⟩,⟨Z3491,(R Z6961 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u48 Z778 48),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R u65 Z1703 65),Z5508,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2590 116),Z6320,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3707,Z7145,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z163,(R Z3983 u76 76),Z7417,Z163⟩,⟨Z1107,(R (R Z5072 u20 20) u84 84),Z1107,Z1107⟩,⟨Z1914,(R Z5679 u107 107),Z1914,Z1914⟩,⟨(R u121 Z2961 121),(R Z6680 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4315,(R (R Z7596 u28 28) u119 119),(R u1 Z392 1)⟩,⟨Z1384,(R (R Z5189 u20 20) u84 84),Z1384,Z1384⟩,⟨Z2202,Z5956,Z2202,Z2202⟩,⟨Z3318,Z6866,Z3318,Z3318⟩⟩,⟨⟨Z612,Z4510,Z612,Z612⟩,⟨Z1580,Z5421,Z1580,Z1580⟩,⟨(R u48 Z2408 48),Z6158,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3534,Z7041,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z843 65),(R Z4774 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1749 102),Z5545,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R Z2665 u119 119),Z6376,(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3756,Z7189,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3763,Z7198,(R u1 Z6 1)⟩,⟨(R u65 Z853 65),(R Z4800 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1756 102),(R Z5555 u107 107),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u116 Z2700 116),(R Z6398 u119 119),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R Z189 u76 76),(R Z3995 u76 76),(R Z7445 u28 28),(R Z189 u76 76)⟩,⟨(R u88 Z1116 88),(R (R (R Z5093 u20 20) u84 84) u107 107),(R u88 Z1116 88),(R u88 Z1116 88)⟩,⟨(R u102 Z1968 102),Z5693,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6715,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4330,(R Z7618 u104 104),(R u65 Z422 65)⟩,⟨Z1389,(R Z5213 u107 107),Z1389,Z1389⟩,⟨Z2210,Z5968,Z2210,Z2210⟩,⟨Z3326,(R Z6875 u104 104),Z3326,Z3326⟩⟩,⟨⟨Z641,Z4566,Z641,Z641⟩,⟨Z1590,Z5427,Z1590,Z1590⟩,⟨Z2415,Z6174,Z2415,Z2415⟩,⟨Z3569,Z7049,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3823,(R Z7253 u28 28),(R u65 Z26 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4832 u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1791,Z5586,Z1791,Z1791⟩,⟨Z2745,Z6460,Z2745,Z2745⟩⟩,⟨⟨(R Z270 u38 38),(R Z4027 u76 76),(R Z7478 u119 119),(R Z270 u38 38)⟩,⟨(R u120 (R u88 Z1212 88) 120),(R (R Z5115 u20 20) u84 84),(R u120 (R u88 Z1212 88) 120),(R u120 (R u88 Z1212 88) 120)⟩,⟨(R u7 Z1996 7),Z5766,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3055 121),Z6745,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),Z4369,(R Z7742 u28 28),(R u26 (R u14 Z459 14) 26)⟩,⟨(R Z1469 u30 30),Z5237,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u48 Z2255 48),Z6034,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3380,Z6897,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z707 7),(R Z4606 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1630 u24 24) u30 30) u64 64),Z5450,(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R (R Z1630 u24 24) u30 30) u64 64)⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),(R Z6214 u104 104),(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,⟨Z3613,Z7078,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3864,Z7300,(R u1 Z42 1)⟩,⟨Z1025,(R Z4864 u76 76),Z1025,Z1025⟩,⟨Z1836,(R Z5620 u107 107),Z1836,Z1836⟩,⟨(R Z2847 u56 56),(R Z6554 u28 28),(R Z2847 u56 56),(R Z2847 u56 56)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4149 u20 20) u84 84),(R (R Z7530 u28 28) u119 119),(R u71 Z321 71)⟩,⟨(R u121 Z1279 121),(R (R Z5137 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2115 121),(R Z5803 u107 107),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6793,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z518,Z4408,Z7776,Z518⟩,⟨Z1497,(R Z5268 u107 107),Z1497,Z1497⟩,⟨Z2308,Z6080,Z2308,Z2308⟩,⟨Z3439,(R Z6936 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u71 Z746 71),Z4686,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),Z5484,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2551 121),(R Z6276 u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3651,Z7112,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3886,Z7377,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1073,(R (R Z5058 u20 20) u84 84),Z1073,Z1073⟩,⟨(R Z1893 u38 38),Z5649,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2949 121),(R Z6634 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4194,(R Z7565 u119 119),(R u7 Z339 7)⟩,⟨(R Z1363 u28 28),(R (R Z5168 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2175,Z5834,Z2175,Z2175⟩,⟨Z3229,(R Z6845 u28 28),Z3229,Z3229⟩⟩,⟨⟨Z561,Z4450,(R Z7843 u104 104),Z561⟩,⟨Z1564,Z5291,Z1564,Z1564⟩,⟨Z2345,Z6134,Z2345,Z2345⟩,⟨Z3503,(R (R Z6996 u28 28) u104 104),Z3503,Z3503⟩⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R (R (R Z4758 u20 20) u76 76) u84 84),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1726,Z5516,Z1726,Z1726⟩,⟨Z2625,(R Z6332 u104 104),Z2625,Z2625⟩,⟨Z3715,Z7155,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3778,Z7211,(R u1 Z13 1)⟩,⟨Z864,(R Z4807 u76 76),Z864,Z864⟩,⟨Z1765,Z5561,Z1765,Z1765⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6411 u28 28),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨Z194,(R Z4002 u76 76),(R Z7449 u28 28),Z194⟩,⟨(R u7 Z1143 7),(R (R Z5098 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z5700,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u57 Z3020 57),Z6725,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4335 u107 107),Z7627,(R u65 Z430 65)⟩,⟨Z1393,Z5218,Z1393,Z1393⟩,⟨(R u48 Z2243 48),Z5984,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3337,Z6884,Z3337,Z3337⟩⟩,⟨⟨(R Z649 u78 78),Z4575,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1595,Z5433,Z1595,Z1595⟩,⟨Z2443,Z6182,Z2443,Z2443⟩,⟨Z3579,(R Z7058 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3833,(R Z7267 u104 104),(R u65 Z30 65)⟩,⟨(R Z940 u20 20),(R Z4837 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1816 u107 107),Z5592,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R Z2769 u118 118) u119 119),Z6471,(R (R Z2769 u118 118) u119 119),(R (R Z2769 u118 118) u119 119)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4042 u76 76),(R Z7487 u119 119),(R Z294 u78 78)⟩,⟨(R u120 (R u88 Z1224 88) 120),(R (R Z5121 u20 20) u84 84),(R u120 (R u88 Z1224 88) 120),(R u120 (R u88 Z1224 88) 120)⟩,⟨(R u71 Z2021 71),Z5777,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3071,Z6760,Z3071,Z3071⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4383,(R Z7748 u28 28),(R (R Z490 u76 76) u90 90)⟩,⟨Z1474,Z5242,Z1474,Z1474⟩,⟨(R u48 Z2259 48),Z6044,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3386,Z6902,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z716 7),(R Z4618 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1635,Z5467,Z1635,Z1635⟩,⟨Z2507,(R Z6231 u119 119),Z2507,Z2507⟩,⟨Z3618,Z7086,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3874,(R Z7310 u28 28),(R u65 Z62 65)⟩,⟨Z1046,(R (R Z4870 u76 76) u107 107),Z1046,Z1046⟩,⟨Z1848,Z5626,Z1848,Z1848⟩,⟨Z2851,Z6576,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4156 u20 20) u84 84) u107 107),Z7539,(R u71 Z326 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z5152 u20 20) u84 84),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2128 121),(R Z5810 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6801 u104 104),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4418,Z7784,(R (R Z541 u76 76) u107 107)⟩,⟨(R u126 Z1535 126),Z5273,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2318 u46 46),Z6092,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3451,Z6942,Z3451,Z3451⟩⟩,⟨⟨Z754,Z4702,Z754,Z754⟩,⟨(R u65 Z1689 65),Z5495,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2579,Z6298,Z2579,Z2579⟩,⟨Z3665,(R Z7131 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3942,Z7402,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,(R (R Z5063 u20 20) u84 84),Z1082,Z1082⟩,⟨(R u102 Z1898 102),Z5668,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u121 Z2954 121),(R Z6650 u119 119),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4220 u107 107),(R Z7588 u28 28),(R u71 Z362 71)⟩,⟨Z1372,(R (R Z5179 u20 20) u84 84),Z1372,Z1372⟩,⟨Z2186,Z5858,Z2186,Z2186⟩,⟨(R Z3234 u64 64),(R Z6851 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z572 u28 28),Z4467,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1569,Z5305,Z1569,Z1569⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6148,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3519,Z7016,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1737 u38 38),Z5522,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2634 u52 52),Z6340,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3724,(R Z7163 u104 104),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3787,Z7223,(R u1 Z17 1)⟩,⟨(R Z887 u20 20),(R (R Z4817 u76 76) u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1771,Z5572,Z1771,Z1771⟩,⟨Z2723,Z6424,Z2723,Z2723⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4012 u76 76),Z7464,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5103 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1981 7),(R Z5755 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3030 57),Z6733,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u26 Z443 26),Z4340,Z7669,(R u26 Z443 26)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5223,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u48 Z2247 48),Z6004,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3352,Z6888,Z3352,Z3352⟩⟩,⟨⟨(R u14 Z654 14),Z4586,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1601,Z5438,Z1601,Z1601⟩,⟨(R Z2451 u112 112),(R Z6194 u28 28),(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3594,Z7068,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3841,(R Z7278 u104 104),(R u65 Z34 65)⟩,⟨Z958,(R Z4844 u76 76),Z958,Z958⟩,⟨Z1820,Z5609,Z1820,Z1820⟩,⟨(R u62 Z2790 62),(R Z6490 u119 119),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4130 u20 20) u84 84),(R Z7502 u28 28),(R u7 Z308 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5126 u20 20) u84 84),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R Z2053 u38 38) u56 56),Z5784,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6773,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z497,Z4390,(R (R Z7753 u28 28) u119 119),Z497⟩,⟨Z1479,Z5248,Z1479,Z1479⟩,⟨Z2282,Z6056,Z2282,Z2282⟩,⟨Z3424,(R Z6922 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z723 7),Z4632,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u88 Z1643 88),Z5472,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u57 Z2518 57),Z6244,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3633,Z7091,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3878,(R Z7333 u28 28),(R u65 Z66 65)⟩,⟨Z1051,(R Z4877 u76 76),Z1051,Z1051⟩,⟨(R u116 Z1858 116),Z5631,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u57 Z2941 57),(R Z6598 u119 119),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4171 u20 20) u84 84),Z7546,(R u71 Z330 71)⟩,⟨Z1341,(R (R (R Z5157 u20 20) u84 84) u107 107),Z1341,Z1341⟩,⟨(R (R Z2157 u46 46) u58 58),Z5823,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z6814,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨Z547,Z4430,Z7799,Z547⟩,⟨Z1554,(R Z5279 u107 107),Z1554,Z1554⟩,⟨Z2323,Z6110,Z2323,Z2323⟩,⟨Z3456,Z6952,Z3456,Z3456⟩⟩,⟨⟨(R u48 (R u14 Z771 14) 48),Z4719,(R u48 (R u14 Z771 14) 48),(R u48 (R u14 Z771 14) 48)⟩,⟨(R u65 Z1698 65),Z5502,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2585 u58 58),(R Z6312 u28 28),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3690,(R (R Z7136 u28 28) u119 119),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z3978 u20 20) u76 76) u84 84),(R Z7410 u119 119),Z141⟩,⟨(R u88 Z1103 88),(R (R Z5068 u20 20) u84 84),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R u102 Z1903 102),(R Z5674 u107 107),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u121 Z2958 121),(R Z6672 u119 119),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),Z4247,(R (R Z7592 u28 28) u104 104),(R u88 (R u71 Z368 71) 88)⟩,⟨Z1376,(R (R Z5185 u20 20) u84 84),Z1376,Z1376⟩,⟨Z2196,Z5871,Z2196,Z2196⟩,⟨(R Z3260 u128 128),Z6859,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u14 Z606 14),Z4499,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1577,Z5312,Z1577,Z1577⟩,⟨(R u48 Z2404 48),Z6154,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3525,(R Z7027 u104 104),Z3525,Z3525⟩⟩,⟨⟨(R u1 Z825 1),(R Z4770 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u102 Z1743 102),Z5530,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u116 Z2647 116),(R Z6364 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3739,(R Z7178 u28 28),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3805,(R Z7249 u28 28),(R u65 Z21 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4826 u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1787,Z5579,Z1787,Z1787⟩,⟨Z2738,Z6440,Z2738,Z2738⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4018 u76 76),Z7470,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5109 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1990 7),(R Z5760 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3034 57),Z6741,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u14 Z453 14),Z4354,(R Z7735 u28 28),(R u14 Z453 14)⟩,⟨Z1447,Z5231,Z1447,Z1447⟩,⟨Z2251,Z6020,Z2251,Z2251⟩,⟨Z3359,Z6893,Z3359,Z3359⟩⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),(R Z4592 u107 107),(R (R (R u14 Z676 14) u30 30) u46 46),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨Z1605,(R Z5445 u107 107),Z1605,Z1605⟩,⟨(R u48 Z2461 48),Z6204,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3609,Z7074,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3860,(R Z7284 u104 104),(R u1 Z38 1)⟩,⟨(R Z967 u84 84),(R (R Z4859 u76 76) u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1827,Z5615,Z1827,Z1827⟩,⟨Z2839,(R Z6544 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4136 u20 20) u84 84),(R Z7524 u28 28),(R u7 Z317 7)⟩,⟨(R u57 Z1248 57),(R (R Z5132 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2095 57),(R Z5792 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u116 Z3117 116),Z6787,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z512,Z4402,(R (R (R Z7762 u28 28) u104 104) u119 119),Z512⟩,⟨Z1487,Z5253,Z1487,Z1487⟩,⟨(R (R Z2292 u76 76) u107 107),Z6068,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3430,Z6926,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z739 71),Z4646,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1655 u128 128),(R Z5479 u107 107),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u121 Z2542 121),Z6260,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3644,Z7101,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,(R Z7356 u28 28),(R u65 Z70 65)⟩,⟨Z1064,(R Z4893 u76 76),Z1064,Z1064⟩,⟨(R Z1866 u104 104),Z5642,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u57 Z2945 57),Z6620,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z334,(R (R Z4183 u20 20) u84 84),Z7553,Z334⟩,⟨Z1358,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1358,Z1358⟩,⟨(R (R Z2162 u46 46) u58 58),Z5828,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3206 126),(R Z6841 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z553,Z4438,(R Z7823 u104 104),Z553⟩,⟨Z1559,Z5286,Z1559,Z1559⟩,⟨Z2334,Z6118,Z2334,Z2334⟩,⟨Z3495,Z6965,Z3495,Z3495⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R (R (R Z4753 u20 20) u76 76) u84 84),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨(R u65 Z1704 65),Z5509,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2596,Z6323,Z2596,Z2596⟩,⟨Z3708,(R Z7147 u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z3984 u76 76),(R Z7418 u104 104),(R Z164 u20 20)⟩,⟨Z1108,(R (R Z5088 u20 20) u84 84),Z1108,Z1108⟩,⟨Z1923,Z5681,Z1923,Z1923⟩,⟨(R u121 Z2962 121),(R (R Z6688 u104 104) u119 119),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4316,Z7599,(R u1 Z398 1)⟩,⟨Z1385,(R (R Z5192 u20 20) u84 84),Z1385,Z1385⟩,⟨Z2204,Z5958,Z2204,Z2204⟩,⟨Z3319,(R Z6869 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z615,(R Z4554 u107 107),Z615,Z615⟩,⟨Z1583,(R Z5422 u107 107),Z1583,Z1583⟩,⟨(R u48 Z2409 48),Z6159,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3563,(R Z7043 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4775 u76 76) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1750 102),Z5547,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6380,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3758,Z7190,Z3758,Z3758⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39221 ok39221)
