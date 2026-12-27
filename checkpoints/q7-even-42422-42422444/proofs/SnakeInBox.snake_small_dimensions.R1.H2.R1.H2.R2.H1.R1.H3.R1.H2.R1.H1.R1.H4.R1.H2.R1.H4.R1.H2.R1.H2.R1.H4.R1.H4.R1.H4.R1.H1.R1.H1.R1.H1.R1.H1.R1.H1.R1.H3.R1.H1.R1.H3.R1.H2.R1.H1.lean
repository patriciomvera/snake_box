import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s18408 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1130517869235929162) (lf 155653) (lf 155653)) (node (lf 12819226795) (lf 999903583229689918) (lf 12819226795) (lf 12819226795)) (lf 123710025179345) (lf 8412724198492798189612)) (node (node (lf 14026940557) (lf 6494019600652427411464) (lf 14026940557) (lf 14026940557)) (lf 15235326147) (lf 7449698347) (lf 9150612004428334268512)) (node (node (lf 981886983818403986) (lf 828753600833699860) (lf 981886983818403986) (lf 981886983818403986)) (lf 14631395522) (lf 1941725) (lf 1130493676490096662)) (node (node (lf 1324114368627269666) (lf 1044936279626416164) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 8120901717) (lf 3178833) (lf 1103509463195516966))) (node (node (node (lf 4630585349) (lf 1103509466953613406) (lf 4630585349) (lf 4630585349)) (node (lf 483379) (lf 1071967774337515594) (lf 483379) (lf 483379)) (lf 1603338648727339076) (lf 123158187999296)) (node (node (lf 12013723795) (lf 999900281473581064) (lf 12013723795) (lf 12013723795)) (lf 8412670170696942895236) (lf 811059) (lf 1103478674856214536)) (node (node (lf 4228112407) (lf 828753600967917590) (lf 4228112407) (lf 4228112407)) (lf 7449731143) (lf 3178761) (lf 1130493676758532122)) (node (node (lf 1400875) (lf 792724798580326438) (lf 1400875) (lf 1400875)) (lf 1794139) (lf 3408225) (lf 134701986136112))) (node (node (node (lf 4899086345) (lf 666607516339306504) (lf 4899086345) (lf 4899086345)) (node (lf 9224227824150619963546) (lf 7969903271426765963326) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 56631493189671) (lf 8043645209526441345082)) (node (node (lf 12416376981) (lf 7969903241739952013320) (lf 12416376981) (lf 12416376981)) (lf 48933703852101) (lf 1859763) (lf 1103509461182251016)) (node (node (lf 1581215) (lf 1044917583901933590) (lf 1581215) (lf 1581215)) (lf 114912791167120) (lf 3162391) (lf 1130496975964553252)) (node (node (lf 97318390292621) (lf 999890383050162214) (lf 97318390292621) (lf 97318390292621)) (lf 6510321755) (lf 3408249) (lf 138002266783818))) (node (node (node (lf 1433745) (lf 6493992579054663139336) (lf 1433745) (lf 1433745)) (node (lf 105015844126878) (lf 1071967769371164742) (lf 105015844126878) (lf 105015844126878)) (lf 66527500738633) (lf 8486529204579442917448)) (node (node (lf 50029859676187) (lf 8191093036038052151308) (lf 50029859676187) (lf 50029859676187)) (lf 128107668971721) (lf 9187586568371679461560) (lf 1130517865075179532)) (node (node (lf 12013854883) (lf 747687702794911780) (lf 12013854883) (lf 12013854883)) (lf 12544200348022960848916) (lf 3473717) (lf 1103509463061299236)) (node (node (lf 1433647) (lf 1044936280431722544) (lf 1433647) (lf 1433647)) (lf 6510338139) (lf 105563585773596) (lf 138001863196740)))) (node (node (node (node (lf 548899) (lf 1130534361910591562) (lf 548899) (lf 548899)) (node (lf 16040583343) (lf 972885284000301124) (lf 16040583343) (lf 16040583343)) (lf 141302345441489) (lf 126455380754476)) (node (node (lf 1450129) (lf 7010555456314998652936) (lf 1450129) (lf 1450129)) (lf 6778593349) (lf 199018987208746) (lf 136354743648356)) (node (node (lf 51129237069837) (lf 936830091722801172) (lf 51129237069837) (lf 51129237069837)) (lf 5033730061) (lf 7449862207) (lf 134702523662358)) (node (node (lf 15436464295) (lf 936838887815823396) (lf 15436464295) (lf 15436464295)) (lf 12691900407449987481672) (lf 3490133) (lf 138001058709546))) (node (node (node (lf 4630814725) (lf 1130534363923857512) (lf 4630814725) (lf 4630814725)) (node (lf 20669939732) (lf 999917876880851032) (lf 20669939732) (lf 20669939732)) (lf 128108474425541) (lf 136352327729216)) (node (node (lf 1220629) (lf 7674701293364533772296) (lf 1220629) (lf 1220629)) (lf 12027736546106405347394) (lf 2056437) (lf 1130507969201946632)) (node (node (lf 1302679) (lf 855785094336987158) (lf 1302679) (lf 1302679)) (lf 16040730831) (lf 3178765) (lf 134702523695130)) (node (node (lf 95669055742114) (lf 882806693175001126) (lf 95669055742114) (lf 95669055742114)) (lf 12765570287955625001034) (lf 3391845) (lf 1130517867491098672))) (node (node (node (lf 109960827576452) (lf 6124994647185017716744) (lf 109960827576452) (lf 109960827576452)) (node (lf 12685107373) (lf 8781623061066245931070) (lf 12685107373) (lf 12685107373)) (lf 9076870068535266394278) (lf 8412697184591615311930)) (node (node (lf 1777815) (lf 8560226073697495678984) (lf 1777815) (lf 1777815)) (lf 48933166948361) (lf 2007269) (lf 1130485979237498892)) (node (node (lf 1843357) (lf 8781623039076013375510) (lf 1843357) (lf 1843357)) (lf 1728595) (lf 3195163) (lf 138001058660388)) (node (node (lf 97318390243469) (lf 8781650069469870669862) (lf 97318390243469) (lf 97318390243469)) (lf 794717) (lf 3375485) (lf 138003608961118))) (node (node (node (lf 1695919) (lf 7674584199774221926408) (lf 1695919) (lf 1695919)) (node (lf 21475369008) (lf 1071975465952673862) (lf 21475369008) (lf 21475369008)) (lf 13282196222757368004680) (lf 136352864600136)) (node (node (lf 50031738707987) (lf 101164465569804) (lf 50031738707987) (lf 50031738707987)) (lf 1044953874766045380) (lf 3113052) (lf 1130494775867523092)) (node (node (lf 368677) (lf 828759099465662500) (lf 368677) (lf 368677)) (lf 9003002018649834406084) (lf 3522875) (lf 1103478676869480486)) (node (node (lf 7449485359) (lf 8191210149419573297200) (lf 7449485359) (lf 7449485359)) (lf 6510338079) (lf 123155772080156) (lf 1103509465208782916)))) (node (node (node (node (lf 1597573) (lf 1103509466014089296) (lf 1597573) (lf 1597573)) (node (lf 106114751783085) (lf 114361557975110) (lf 106114751783085) (lf 106114751783085)) (lf 827491) (lf 123157785346106)) (node (node (lf 1543675923) (lf 8191147077034557440008) (lf 1543675923) (lf 1543675923)) (lf 125908377182403) (lf 909415) (lf 1103464381204840456)) (node (node (lf 10537312397) (lf 8191291198819703324692) (lf 10537312397) (lf 10537312397)) (lf 5436465227) (lf 17249018081) (lf 134700241305622)) (node (node (lf 7046750245) (lf 8191291207615796346916) (lf 7046750245) (lf 7046750245)) (lf 136903762026697) (lf 3277145) (lf 1130517867088445482))) (node (node (node (lf 13221568645) (lf 6493884492663606050824) (lf 13221568645) (lf 13221568645)) (node (lf 16644571321) (lf 1071978769453793374) (lf 16644571321) (lf 16644571321)) (lf 9003074085041039229092) (lf 1736788)) (node (node (lf 14295474325) (lf 882780298453483528) (lf 14295474325) (lf 14295474325)) (lf 57729259987013) (lf 2056439) (lf 137997836664840)) (node (node (lf 12819095707) (lf 1044936278686892054) (lf 12819095707) (lf 12819095707)) (lf 1071978771065200842) (lf 3162383) (lf 137999044624410)) (node (node (lf 1417261) (lf 972878685722574886) (lf 1417261) (lf 1417261)) (lf 122610379350171) (lf 3539301) (lf 1130525564072607792))) (node (node (node (lf 95118293049477) (lf 7010438362724686807048) (lf 95118293049477) (lf 95118293049477)) (node (lf 1564735) (lf 1044942872669372484) (lf 1564735) (lf 1564735)) (lf 1108016365720846502) (lf 126456320278586)) (node (node (lf 1777813) (lf 8560289124092278980616) (lf 1777813) (lf 1777813)) (lf 57729796874249) (lf 25233924184) (lf 1130494775330652172)) (node (node (lf 1335331) (lf 8191210137324945391642) (lf 1335331) (lf 1335331)) (lf 14698586323) (lf 3195179) (lf 137999715713060)) (node (node (lf 103915460010125) (lf 999900283755282474) (lf 103915460010125) (lf 103915460010125)) (lf 761885) (lf 3473789) (lf 1130511271360757822))) (node (node (node (lf 3288473613) (lf 8781388844198808289288) (lf 3288473613) (lf 3288473613)) (node (lf 12953526449) (lf 8191327260602071187536) (lf 12953526449) (lf 12953526449)) (lf 136904835899593) (lf 9150611997831264501844)) (node (node (lf 10404369013426501148690) (lf 8191210129628363997196) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1044953874766045320) (lf 2056381) (lf 138001058529300)) (node (node (lf 125905692565667) (lf 8191147092427720228900) (lf 125905692565667) (lf 125905692565667)) (lf 6376071239) (lf 3408193) (lf 1103489671985922086)) (node (node (lf 4228243495) (lf 8191291214212866113584) (lf 4228243495) (lf 4228243495)) (lf 1008928926708908190) (lf 105564659515436) (lf 138002668585030)))) (node (node (node (node (lf 106663500726404) (lf 1103503968992739416) (lf 106663500726404) (lf 106663500726404)) (node (lf 97318457409680) (lf 130854232637510) (lf 97318457409680) (lf 97318457409680)) (lf 15504007363) (lf 136351925076026)) (node (node (lf 5570256915) (lf 882806691161735176) (lf 5570256915) (lf 5570256915)) (lf 125908377182341) (lf 16040706222) (lf 1130493675550572552)) (node (node (lf 1302559) (lf 6125057705276382412822) (lf 1302559) (lf 1302559)) (lf 5302214727) (lf 3285391) (lf 1103500666028621846)) (node (node (lf 3288637449) (lf 8781695104366632828964) (lf 3288637449) (lf 3288637449)) (lf 15101272265) (lf 3473755) (lf 134702523875376))) (node (node (node (lf 11074183301) (lf 8190984947447971807240) (lf 11074183301) (lf 11074183301)) (node (lf 32439015923739) (lf 7969876249829001691198) (lf 32439015923739) (lf 32439015923739)) (lf 1892455) (lf 1835104)) (node (node (lf 152834129715218) (lf 8560172030501967134728) (lf 152834129715218) (lf 152834129715218)) (lf 44535120453641) (lf 2056419) (lf 1103500665089097736)) (node (node (lf 14966841503) (lf 8191210135125922136086) (lf 14966841503) (lf 14966841503)) (lf 123709085573321) (lf 3293455) (lf 1130525562596212762)) (node (node (lf 26941055082509) (lf 7969849215037097885734) (lf 26941055082509) (lf 26941055082509)) (lf 9224371956933029675162) (lf 3285391) (lf 138001461477438))) (node (node (node (lf 94568470151309) (lf 693629114103578632) (lf 94568470151309) (lf 94568470151309)) (node (lf 105565935583406) (lf 8191327254005001420868) (lf 105565935583406) (lf 105565935583406)) (lf 7047274597) (lf 125357211287616)) (node (node (lf 1777849) (lf 666609715362562060) (lf 1777849) (lf 1777849)) (lf 114912455598217) (lf 136904835801273) (lf 134702523580428)) (node (node (lf 11476967587) (lf 7969930273233320935450) (lf 11476967587) (lf 11476967587)) (lf 1744981) (lf 3309873) (lf 1130517866685792292)) (node (node (lf 8707655931444491223180) (lf 101166881488944) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 15101305045) (lf 3383707) (lf 1130525565012131902))) (node (node (node (lf 5436219409) (lf 747672309632122888) (lf 5436219409) (lf 5436219409)) (lf 5033746499) (lf 136355080093896) (lf 123159932829786)) (node (node (lf 120409073868947) (lf 8191327223218675843084) (lf 120409073868947) (lf 120409073868947)) (lf 745547) (lf 2105533) (lf 1130525562193559572)) (node (node (lf 1026915284114751620) (lf 101166076182564) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1540282755513466950) (lf 3162439) (lf 1103496269055787046)) (node (node (lf 11879702695) (lf 8781695110963702595632) (lf 11879702695) (lf 11879702695)) (lf 53332690018385) (lf 8043618180232095678508) (lf 138003608223814))))) (node (node (node (node (node (lf 548869) (lf 1130522267282505802) (lf 548869) (lf 548869)) (node (lf 16040452267) (lf 107764488126532) (lf 16040452267) (lf 16040452267)) (lf 15101321433) (lf 123156845821996)) (node (node (lf 1187977) (lf 7969759126551875895304) (lf 1187977) (lf 1187977)) (lf 14161633475) (lf 6644391979) (lf 126458870415456)) (node (node (lf 981886983952621714) (lf 936849887495585812) (lf 981886983952621714) (lf 981886983952621714)) (lf 119860593516738) (lf 1941693) (lf 1130494776001740822)) (node (node (lf 11678310562) (lf 1071957877390688292) (lf 11678310562) (lf 11678310562)) (lf 6510288969) (lf 3244369) (lf 1130531060959739942))) (node (node (node (lf 1409392645) (lf 1130531064717836382) (lf 1409392645) (lf 1409392645)) (node (lf 12550824099) (lf 972891881070067792) (lf 12550824099) (lf 12550824099)) (lf 1603338648727339044) (lf 125357211287616)) (node (node (lf 14161207443) (lf 1044936277747367944) (lf 14161207443) (lf 14161207443)) (lf 1026937276495052932) (lf 679987) (lf 1130500272620437512)) (node (node (lf 6375596055) (lf 747680006213517334) (lf 6375596055) (lf 6375596055)) (lf 7449862223) (lf 3211529) (lf 1130494776270176282)) (node (node (lf 10994520702001000833058) (lf 7969786164642314584102) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 51133398212635) (lf 3490145) (lf 138000521019440))) (node (node (node (lf 1188989885118226436) (lf 7674512142180183867400) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 9224218816401005428890) (lf 7969930293024530235454) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 61029808136231) (lf 8043681238323460374586)) (node (node (lf 14563860629) (lf 8560199052099731406856) (lf 14563860629) (lf 14563860629)) (lf 57729796874309) (lf 1728691) (lf 1130531058946473992)) (node (node (lf 1843359) (lf 1071939182068809750) (lf 1843359) (lf 1843359)) (lf 123159329751184) (lf 3227927) (lf 1103478676735262756)) (node (node (lf 95119232770189) (lf 7969930279830390702118) (lf 95119232770189) (lf 95119232770189)) (lf 6241869909) (lf 3449251) (lf 134704134553680))) (node (node (node (lf 1695889) (lf 828752500516749320) (lf 1695889) (lf 1695889)) (node (lf 1581121) (lf 972891874627551302) (lf 1581121) (lf 1581121)) (lf 8121032805) (lf 125357748158536)) (node (node (lf 50029725442067) (lf 828753600296828940) (lf 50029725442067) (lf 50029725442067)) (lf 119311039013001) (lf 9445854496202495295672) (lf 1130525561656688652)) (node (node (lf 15235080355) (lf 7969741127546529169444) (lf 15235080355) (lf 15235080355)) (lf 119311307530437) (lf 3506485) (lf 1103512761596231716)) (node (node (lf 3288719403) (lf 1071957878195994672) (lf 3288719403) (lf 3288719403)) (lf 6510338139) (lf 1277980) (lf 1103496271069052996)))) (node (node (node (node (lf 1161964990027153412) (lf 1130522267685158992) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1450033) (lf 999906881764573252) (lf 1450033) (lf 1450033)) (lf 15101272273) (lf 136350985551916)) (node (node (lf 1712273) (lf 792708305905909768) (lf 1712273) (lf 1712273)) (lf 6778691653) (lf 199018181902378) (lf 136354877866086)) (node (node (lf 10537361557) (lf 972858889278636052) (lf 10537361557) (lf 10537361557)) (lf 6241787973) (lf 25636487262) (lf 138001058545686)) (node (node (lf 126455515504802) (lf 972867685371658276) (lf 126455515504802) (lf 126455515504802)) (lf 123709622493385) (lf 3539285) (lf 1130507971483648042))) (node (node (node (lf 9463472261) (lf 5534653800828964536328) (lf 9463472261) (lf 9463472261)) (node (lf 169328146415636) (lf 1044953873154637912) (lf 169328146415636) (lf 169328146415636)) (lf 125909316706469) (lf 123158724870216)) (node (node (lf 5704491029) (lf 7969849198544423469064) (lf 5704491029) (lf 5704491029)) (lf 1646665) (lf 2007267) (lf 1103489669972656136)) (node (node (lf 1564831) (lf 101165136658454) (lf 1564831) (lf 1564831)) (lf 14966972619) (lf 3195149) (lf 138001058578458)) (node (node (lf 102266259734699) (lf 101166210400294) (lf 102266259734699) (lf 102266259734699)) (lf 12765570287955625000986) (lf 3424613) (lf 1103500667773452336))) (node (node (node (lf 1155085) (lf 6272568599774962565128) (lf 1155085) (lf 1155085)) (node (lf 12685107357) (lf 8781695118660283990078) (lf 12685107357) (lf 12685107357)) (lf 1071984270166999206) (lf 8486484160886587736122)) (node (node (lf 12416376969) (lf 8191327221019652587528) (lf 12416376969) (lf 12416376969)) (lf 57729259970569) (lf 2007253) (lf 1130488178260787212)) (node (node (lf 1843345) (lf 8191093043734633545754) (lf 1843345) (lf 1843345)) (lf 696403) (lf 3227943) (lf 1130507971080994852)) (node (node (lf 130304007577765) (lf 8781695105466144456742) (lf 130304007577765) (lf 130304007577765)) (lf 6510321693) (lf 3391869) (lf 134705745166440))) (node (node (node (lf 113261375897744) (lf 7969732104954111623176) (lf 113261375897744) (lf 113261375897744)) (node (lf 106115691389105) (lf 1044957166320730182) (lf 106115691389105) (lf 106115691389105)) (lf 136904835916005) (lf 8412724220483030745172)) (node (node (lf 10404224882845128286226) (lf 909828289194442764) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 972891882211803272) (lf 2105595) (lf 1130496974890811412)) (node (node (lf 6778363941) (lf 7010555471708161441828) (lf 6778363941) (lf 6778363941)) (lf 9003002018649834406036) (lf 3244351) (lf 1130500274633703462)) (node (node (lf 3154468903) (lf 8560145030894435418160) (lf 3154468903) (lf 3154468903)) (lf 778331) (lf 125354795368476) (lf 1130534361507938372)))) (node (node (node (node (lf 1335443) (lf 1130531063778312272) (lf 1335443) (lf 1335443)) (node (lf 106114751766673) (lf 118759604551750) (lf 106114751766673) (lf 106114751766673)) (lf 843875) (lf 125356808634426)) (node (node (lf 1812111379) (lf 8560081958509419560968) (lf 1812111379) (lf 1812111379)) (lf 125908377215173) (lf 7449927759) (lf 1130485978969063432)) (node (node (lf 12684861581) (lf 8560226080294565445652) (lf 12684861581) (lf 12684861581)) (lf 5436465223) (lf 17249018049) (lf 137998776188950)) (node (node (lf 3288653833) (lf 8191327236412815376420) (lf 3288653833) (lf 3288653833)) (lf 14564368585) (lf 3359067) (lf 1130525563669954602))) (node (node (node (lf 10000375941) (lf 630578719320277000) (lf 10000375941) (lf 10000375941)) (node (lf 1531963) (lf 1071984267011932264) (lf 1531963) (lf 1531963)) (lf 9003056068993060733092) (lf 123159932829786)) (node (node (lf 14295408773) (lf 7674728314962298044424) (lf 14295408773) (lf 14295408773)) (lf 40136939708425) (lf 2023651) (lf 1130514566271811592)) (node (node (lf 14966579355) (lf 1071957876451164182) (lf 14966579355) (lf 14966579355)) (lf 1712209) (lf 3211535) (lf 1130514567479771162)) (node (node (lf 26941055131685) (lf 999900283486847014) (lf 26941055131685) (lf 26941055131685)) (lf 122610245066907) (lf 3228009) (lf 1103509463866605616))) (node (node (node (lf 774704907479523460) (lf 7453160220494521352200) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 4362592315) (lf 7969930296323065118788) (lf 4362592315) (lf 4362592315)) (lf 1908841) (lf 109964048269376)) (node (node (lf 12416360585) (lf 8781695088973470040072) (lf 12416360585) (lf 12416360585)) (lf 57730333745161) (lf 136905775456441) (lf 1130496974353940492)) (node (node (lf 2885984291) (lf 8781505947684724785178) (lf 2885984291) (lf 2885984291)) (lf 14295916739) (lf 3244331) (lf 1103492970386636836)) (node (node (lf 130303739076749) (lf 7969849217236121141290) (lf 130303739076749) (lf 130303739076749)) (lf 15101305051) (lf 3506557) (lf 138001460543550))) (node (node (node (lf 5435957261) (lf 6494001586253917896712) (lf 5435957261) (lf 5435957261)) (node (lf 9445602264933595545776) (lf 8560262142076933308496) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 136355080093924) (lf 126458065109076)) (node (node (lf 102814874558611) (lf 936825693676290060) (lf 102814874558611) (lf 102814874558611)) (lf 8560262142083443753096) (lf 2105589) (lf 1130507970007253012)) (node (node (lf 125905692565637) (lf 8560081973902582349860) (lf 125905692565637) (lf 125905692565637)) (lf 6376071191) (lf 3440961) (lf 134701315047462)) (node (node (lf 7449468967) (lf 8560226095687728234544) (lf 7449468967) (lf 7449468967)) (lf 123160269275294) (lf 125355869110316) (lf 134704670638150)))) (node (node (node (node (lf 872488965) (lf 1130525566756962392) (lf 872488965) (lf 872488965)) (node (lf 105564995960976) (lf 936859785516154954) (lf 105564995960976) (lf 105564995960976)) (lf 15504007331) (lf 109964048269376)) (node (node (lf 10134659219) (lf 101164197134344) (lf 10134659219) (lf 10134659219)) (lf 1026937276696404162) (lf 131407076245678) (lf 1103473177297993736)) (node (node (lf 2080595991) (lf 6493992586751244533782) (lf 2080595991) (lf 2080595991)) (lf 6375989323) (lf 3318163) (lf 1103503964563554326)) (node (node (lf 7046832165) (lf 828755801064947750) (lf 7046832165) (lf 7046832165)) (lf 16711950553) (lf 3490139) (lf 138001058758704))) (node (node (node (lf 13221666949) (lf 5534689829625983565832) (lf 13221666949) (lf 13221666949)) (node (lf 1414164371814629418) (lf 936853181466984510) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 61029942616135) (lf 1867876)) (node (node (lf 10604437650) (lf 936823494653034504) (lf 10604437650) (lf 10604437650)) (lf 57730333745223) (lf 2056403) (lf 1130522262853320712)) (node (node (lf 1302685) (lf 7969876227838769135638) (lf 1302685) (lf 1302685)) (lf 123709085524113) (lf 3326223) (lf 1130534358689366042)) (node (node (lf 1351106279510458404) (lf 8560145025396877279270) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 9224371956933029609626) (lf 3482023) (lf 134703329247300))) (node (node (node (lf 253969) (lf 8559982879317617229832) (lf 253969) (lf 253969)) (node (lf 105565935583390) (lf 8560262135479863541828) (lf 105565935583390) (lf 105565935583390)) (lf 66527500755017) (lf 126456722931776)) (node (node (lf 14564139145) (lf 7969660049559096819724) (lf 14564139145) (lf 14564139145)) (lf 128107668906181) (lf 9445854497302812360920) (lf 1130507969470382092)) (node (node (lf 12013838499) (lf 8191327230915257237530) (lf 12013838499) (lf 12013838499)) (lf 48933972254741) (lf 3375413) (lf 1103500666968145956)) (node (node (lf 8707709976289488486540) (lf 936849889374634032) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 15101304989) (lf 3408255) (lf 1130531062570352702))) (node (node (node (lf 9731940489) (lf 7969741112153366380552) (lf 9731940489) (lf 9731940489)) (lf 5570617411) (lf 136355080077512) (lf 9150593986731289870426)) (node (node (lf 837756402579759250) (lf 7674521155976508391444) (lf 837756402579759250) (lf 837756402579759250)) (lf 119860593516738) (lf 2007277) (lf 1130534358286712852)) (node (node (lf 125355399856260) (lf 936849888569327652) (lf 125355399856260) (lf 125355399856260)) (lf 1777753) (lf 3211591) (lf 1130517866820010022)) (node (node (lf 12819243183) (lf 104465953243198) (lf 12819243183) (lf 12819243183)) (lf 12986944728738600517712) (lf 8412580083304722071596) (lf 134705744511046))))) (node (node (node (node (node (lf 286739) (lf 1103503968053215306) (lf 286739) (lf 286739)) (node (lf 12819226791) (lf 909834889216999492) (lf 12819226791) (lf 12819226791)) (lf 15101321425) (lf 125355869110316)) (node (node (lf 11879456905) (lf 8191120055436793167880) (lf 11879456905) (lf 11879456905)) (lf 1613893) (lf 199018987405386) (lf 136354475212896)) (node (node (lf 1286173) (lf 8191210134026410508308) (lf 1286173) (lf 1286173)) (lf 5436432453) (lf 1810621) (lf 1130496975025029142)) (node (node (lf 126455515504802) (lf 8191210142822503530532) (lf 126455515504802) (lf 126455515504802)) (lf 8120967257) (lf 3375445) (lf 1130534359494672422))) (node (node (node (lf 2483134469) (lf 1130534363252768862) (lf 2483134469) (lf 2483134469)) (node (lf 12550824083) (lf 1044949475108126800) (lf 12550824083) (lf 12550824083)) (lf 13134550210374361710628) (lf 126456722931776)) (node (node (lf 14161240211) (lf 1071957875511640072) (lf 14161240211) (lf 14161240211)) (lf 1026937276696404100) (lf 203416228479026) (lf 134702523547656)) (node (node (lf 6375858207) (lf 828759098526138390) (lf 6375858207) (lf 6375858207)) (lf 14027448523) (lf 3227913) (lf 1130496975293464602)) (node (node (lf 102816082665643) (lf 8560081975002093977638) (lf 102816082665643) (lf 102816082665643)) (lf 52232909840411) (lf 3514795) (lf 1130514568956166192))) (node (node (node (lf 13490004101) (lf 8191020976244990836744) (lf 13490004101) (lf 13490004101)) (node (lf 9224227823600260169882) (lf 8191291221909447508030) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 131407277777063) (lf 116560715481146)) (node (node (lf 1237129) (lf 7969930263337716285448) (lf 1237129) (lf 1237129)) (lf 44535120437257) (lf 9224480056518695862450) (lf 1103512759717183496)) (node (node (lf 1286289) (lf 7969930271034297679894) (lf 1286289) (lf 1286289)) (lf 1008921229322158224) (lf 3277079) (lf 1130500274499485732)) (node (node (lf 130303739125925) (lf 8560262118987189125158) (lf 130303739125925) (lf 130303739125925)) (lf 761947) (lf 3187075) (lf 138002669437008))) (node (node (node (lf 1433759) (lf 7010501413119470108680) (lf 1433759) (lf 1433759)) (node (lf 175926223028272) (lf 1044949469739221062) (lf 175926223028272) (lf 175926223028272)) (lf 7047258185) (lf 9150611991234194735176)) (node (node (lf 50031738724379) (lf 7674638245168773726220) (lf 50031738724379) (lf 50031738724379)) (lf 128107132035209) (lf 2056411) (lf 1130534357749841932)) (node (node (lf 8338730055520019054755) (lf 8560036937906308562980) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 121510330785989) (lf 3522869) (lf 1130534359360454692)) (node (node (lf 3288719399) (lf 855780690921766960) (lf 3288719399) (lf 3288719399)) (lf 794719) (lf 116558702215196) (lf 1103503967650562116)))) (node (node (node (node (lf 1204357) (lf 1103503968455868496) (lf 1204357) (lf 1204357)) (node (lf 4362477613) (lf 1044942878038360132) (lf 4362477613) (lf 4362477613)) (lf 9445746397716005191888) (lf 109963645616186)) (node (node (lf 14027202705) (lf 7674638242969750470664) (lf 14027202705) (lf 14027202705)) (lf 117111478853827) (lf 15906676909) (lf 1130480481410842632)) (node (node (lf 10537361549) (lf 999880487445512212) (lf 10537361549) (lf 10537361549)) (lf 5436383245) (lf 25636487230) (lf 1130507970141470742)) (node (node (lf 3288653861) (lf 999889283538534436) (lf 3288653861) (lf 3288653861)) (lf 136904298930389) (lf 3359063) (lf 138000118366250))) (node (node (node (lf 10000343173) (lf 6051162634893771505672) (lf 10000343173) (lf 10000343173)) (node (lf 20669825044) (lf 1071975470918910040) (lf 20669825044) (lf 20669825044)) (lf 128108474179749) (lf 125357748158536)) (node (node (lf 10182981046450943836164) (lf 8191210127429340741640) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 44535120453701) (lf 2007251) (lf 1130511267736879112)) (node (node (lf 1826975) (lf 936849887629803542) (lf 1826975) (lf 1826975)) (lf 16040714443) (lf 3244301) (lf 1130507970409906202)) (node (node (lf 102266125508770) (lf 909828290939273254) (lf 102266125508770) (lf 102266125508770)) (lf 12765570287955624935450) (lf 3457381) (lf 1130522265537675312))) (node (node (node (lf 3020136461) (lf 6493929528659879837704) (lf 3020136461) (lf 3020136461)) (node (lf 12953559213) (lf 936856480001867844) (lf 12953559213) (lf 12953559213)) (lf 1108013067185963174) (lf 119859250413626)) (node (node (lf 1220745) (lf 8560262102494514708488) (lf 1220745) (lf 1220745)) (lf 57730333810761) (lf 16712130791) (lf 1103472078054785036)) (node (node (lf 1843393) (lf 828753601236353050) (lf 1843393) (lf 1843393)) (lf 745555) (lf 3260711) (lf 1103489671851704356)) (node (node (lf 103915728511117) (lf 936849888971980842) (lf 103915728511117) (lf 103915728511117)) (lf 761941) (lf 3416479) (lf 134706147819630))) (node (node (node (lf 1187857) (lf 8191093033839028895752) (lf 1187857) (lf 1187857)) (node (lf 12953575609) (lf 1071978764487606342) (lf 12953575609) (lf 12953575609)) (lf 128108608659657) (lf 123159530176596)) (node (node (lf 10404368998033204142098) (lf 936849886958714892) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1044949476249731208) (lf 2056429) (lf 1130500273425743892)) (node (node (lf 827429) (lf 792723699068698660) (lf 827429) (lf 827429)) (lf 9002984002601856041108) (lf 3309887) (lf 138001058676774)) (node (node (lf 4228243499) (lf 972874282441424944) (lf 4228243499) (lf 4228243499)) (lf 123160269373646) (lf 136349911810076) (lf 138002265882694)))) (node (node (node (node (lf 1597587) (lf 1103512764549021776) (lf 1597587) (lf 1597587)) (node (lf 864788446912544912) (lf 122058139484230) (lf 864788446912544912) (lf 864788446912544912)) (lf 15504023779) (lf 126456320278586)) (node (node (lf 1812127763) (lf 8781442887394336833544) (lf 1812127763) (lf 1812127763)) (lf 117111478853765) (lf 16040902862) (lf 1130488177992351752)) (node (node (lf 14832345229) (lf 8191327227616722354196) (lf 14832345229) (lf 14832345229)) (lf 6376005711) (lf 3195139) (lf 1130514567211335702)) (node (node (lf 7046832167) (lf 8560262117887677497380) (lf 7046832167) (lf 7046832167)) (lf 16711885013) (lf 3391835) (lf 1130531061228175402))) (node (node (node (lf 11074117765) (lf 7674476113383164837896) (lf 11074117765) (lf 11074117765)) (node (lf 34638576115739) (lf 882809985267433534) (lf 34638576115739) (lf 34638576115739)) (lf 9003074083391570215076) (lf 126458467762266)) (node (node (lf 954848892909928580) (lf 7969876220142187741192) (lf 954848892909928580) (lf 954848892909928580)) (lf 48933703852103) (lf 2023635) (lf 1103496267042521096)) (node (node (lf 12819095703) (lf 855766397270605846) (lf 12819095703) (lf 12819095703)) (lf 6510223433) (lf 3244303) (lf 1130517866014703642)) (node (node (lf 26941055131661) (lf 1044936279760633894) (lf 26941055131661) (lf 26941055131661)) (lf 122610245001371) (lf 3359083) (lf 1130534360165761072))) (node (node (node (lf 85771571798148) (lf 7969669054559328321544) (lf 85771571798148) (lf 85771571798148)) (node (lf 11732417495893935505438) (lf 8191291225207982391364) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 66527500755045) (lf 116561118134336)) (node (node (lf 1515657) (lf 5534689831825006821388) (lf 1515657) (lf 1515657)) (lf 119311039013061) (lf 141303956185273) (lf 1103478675124649996)) (node (node (lf 2886000675) (lf 936833390257684506) (lf 2886000675) (lf 2886000675)) (lf 14295916691) (lf 3309867) (lf 1130514568150859812)) (node (node (lf 6936768500368374268044) (lf 855785096081817648) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 14832853205) (lf 3539325) (lf 1130514569895690302))) (node (node (node (lf 3288473609) (lf 828753600028393480) (lf 3288473609) (lf 3288473609)) (node (lf 1597507) (lf 8781695136252470034526) (lf 1597507) (lf 1597507)) (lf 128108541542600) (lf 136353669906516)) (node (node (lf 120407060603027) (lf 972854491232124940) (lf 120407060603027) (lf 120407060603027)) (lf 1663051) (lf 2105581) (lf 1130514567077117972)) (node (node (lf 94569074278532) (lf 8781442902787499622436) (lf 94569074278532) (lf 94569074278532)) (lf 5973270551) (lf 3522881) (lf 137999849930790)) (node (node (lf 7449600047) (lf 8191327243009885143088) (lf 7449600047) (lf 7449600047)) (lf 122610177917086) (lf 126455380754476) (lf 138003205521478)))) (node (node (node (node (lf 1409359877) (lf 1103509466550960216) (lf 1409359877) (lf 1409359877)) (node (lf 105564995944592) (lf 972888582535184458) (lf 105564995944592) (lf 105564995944592)) (lf 1876069) (lf 116561118134336)) (node (node (lf 10403094675) (lf 936849886690279432) (lf 10403094675) (lf 10403094675)) (lf 954873085387358340) (lf 131407076245678) (lf 1130494775062216712)) (node (node (lf 4228112411) (lf 828752501456273430) (lf 4228112411) (lf 4228112411)) (lf 7449731147) (lf 3350935) (lf 1130525562327777302)) (node (node (lf 7046733833) (lf 828759099599880230) (lf 7046733833) (lf 7046733833)) (lf 16711885001) (lf 3318163) (lf 1130507971886301232))) (node (node (node (lf 13221798021) (lf 6272559592575707807752) (lf 13221798021) (lf 13221798021)) (node (lf 9224227824150620029098) (lf 972881979022819390) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 61029942616103) (lf 1884262)) (node (node (lf 1237141) (lf 972852292208869384) (lf 1237141) (lf 1237141)) (lf 48933166964745) (lf 2056371) (lf 1103503963624030216)) (node (node (lf 12953313437) (lf 936831191234428950) (lf 12953313437) (lf 12953313437)) (lf 123159329751240) (lf 3178773) (lf 1103473179177041956)) (node (node (lf 1351106279510409228) (lf 8781505954281794551846) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 9224362949183415074970) (lf 3359091) (lf 16443179078))) (node (node (node (lf 1216014783430770704) (lf 6125057697579801018376) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 864796144299262110) (lf 936859778536783942) (lf 864796144299262110) (lf 864796144299262110)) (lf 8121032807) (lf 136352327729216)) (node (node (lf 972878684649324680) (lf 6124994649384040972300) (lf 972878684649324680) (lf 972878684649324680)) (lf 119310502109321) (lf 9445854497302812360888) (lf 137998105100300)) (node (node (lf 15235063971) (lf 6494001601647080685604) (lf 15235063971) (lf 15235063971)) (lf 12544200349672429731908) (lf 3391797) (lf 1103503965503078436)) (node (node (lf 8707709974640019669132) (lf 972878686393663536) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 14832803997) (lf 3539327) (lf 1130534361105285182))) (node (node (node (lf 1187981) (lf 8560036922513145774088) (lf 1187981) (lf 1187981)) (lf 13624713411) (lf 7449894987) (lf 126458467762266)) (node (node (lf 981871590655615122) (lf 8191029990041315360788) (lf 981871590655615122) (lf 981871590655615122)) (lf 13826089154) (lf 2007261) (lf 1130488178931875862)) (node (node (lf 1026915284114751620) (lf 972878685588357156) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 6510288981) (lf 3227975) (lf 1130522264866586662)) (node (node (lf 16040468655) (lf 936853188446388286) (lf 16040468655) (lf 16040468655)) (lf 1585320401457348696) (lf 109962706092076) (lf 138004279394374))))) (node (node (node (node (node (lf 548883) (lf 1130525565817438282) (lf 548883) (lf 548883)) (node (lf 16040452263) (lf 936856486981271620) (lf 16040452263) (lf 16040452263)) (lf 15101305041) (lf 9150611975841031946284)) (node (node (lf 14026940553) (lf 828759097586614280) (lf 14026940553) (lf 14026940553)) (lf 5704851525) (lf 199018987405354) (lf 126459138850916)) (node (node (lf 15944730714125) (lf 7674728321559367811092) (lf 15944730714125) (lf 15944730714125)) (lf 5436432397) (lf 9445858999802391134396) (lf 1130500273559961622)) (node (node (lf 15436406946) (lf 8560145024297365651492) (lf 15436406946) (lf 15436406946)) (lf 8120901705) (lf 3391829) (lf 1130500274902138922))) (node (node (node (lf 4630683653) (lf 1103512766159634536) (lf 4630683653) (lf 4630683653)) (node (lf 20669939748) (lf 1071971072872398928) (lf 20669939748) (lf 20669939748)) (lf 1603338648727093284) (lf 1572928)) (node (node (lf 7748434236364146507923) (lf 855758700689211400) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 6912811079) (lf 2023669) (lf 138001058430984)) (node (node (lf 1302683) (lf 7010555464011580047382) (lf 1302683) (lf 1302683)) (lf 14966989007) (lf 3260681) (lf 1130500273828397082)) (node (node (lf 102815948431523) (lf 855785095410728998) (lf 102815948431523) (lf 102815948431523)) (lf 50033349713947) (lf 3375461) (lf 1103496269726875696))) (node (node (node (lf 13490069641) (lf 6051207670890045292552) (lf 13490069641) (lf 13490069641)) (node (lf 12953559227) (lf 8191327250706466537534) (lf 12953559227) (lf 12953559227)) (lf 1108016365787996386) (lf 8265123232001670463546)) (node (node (lf 1515671) (lf 8191291192222633558024) (lf 1515671) (lf 1515671)) (lf 57730333745221) (lf 2040053) (lf 1130534357481406472)) (node (node (lf 1581213) (lf 8560262110191096102934) (lf 1581213) (lf 1581213)) (lf 123159329702032) (lf 3162395) (lf 134702523777060)) (node (node (lf 103915728511141) (lf 8560289140584953397286) (lf 103915728511141) (lf 103915728511141)) (lf 6510321749) (lf 3219847) (lf 134704671424600))) (node (node (node (lf 1695903) (lf 738665110377365512) (lf 1695903) (lf 1695903)) (node (lf 21475369022) (lf 1044953867785797702) (lf 21475369022) (lf 21475369022)) (lf 8121032777) (lf 126457259802696)) (node (node (lf 50031738740763) (lf 882806691430170636) (lf 50031738740763) (lf 50031738740763)) (lf 128107668906121) (lf 2056379) (lf 1130485979774369812)) (node (node (lf 1351717) (lf 8781397866791225835556) (lf 1351717) (lf 1351717)) (lf 121510330671253) (lf 3359035) (lf 1130496976098770982)) (node (node (lf 4228259887) (lf 7969849220534656024624) (lf 4228259887) (lf 4228259887)) (lf 6510338079) (lf 119857237147676) (lf 1130525565414785092)))) (node (node (node (node (lf 1335429) (lf 1130525566220091472) (lf 1335429) (lf 1335429)) (node (lf 11215908654132681342992) (lf 111063023042630) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 6913040483) (lf 119859250413626)) (node (node (lf 1204243) (lf 7969786148149640167432) (lf 1204243) (lf 1204243)) (lf 125907571876035) (lf 1957999) (lf 1130484879457419272)) (node (node (lf 86322065875085) (lf 7969930269934786052116) (lf 86322065875085) (lf 86322065875085)) (lf 1695823) (lf 25636356158) (lf 1130511268676403222)) (node (node (lf 2617548809) (lf 7969930278730879074340) (lf 2617548809) (lf 2617548809)) (lf 15101272277) (lf 3178841) (lf 1130514568553513002))) (node (node (node (lf 11074084997) (lf 6272523563778688778248) (lf 11074084997) (lf 11074084997)) (node (lf 16711688377) (lf 1044957171689521246) (lf 16711688377) (lf 16711688377)) (lf 9003074085041039229124) (lf 1638472)) (node (node (lf 14295408787) (lf 8560145008904202862600) (lf 14295408787) (lf 14295408787)) (lf 48933166964805) (lf 2007219) (lf 134699301781512)) (node (node (lf 10671579287) (lf 999900282413105174) (lf 10671579287) (lf 10671579287)) (lf 16040845519) (lf 3293453) (lf 1130511268944838682)) (node (node (lf 102266259726498) (lf 936849888703545382) (lf 102266259726498) (lf 102266259726498)) (lf 12765561280206010400794) (lf 3506533) (lf 1103503966308384816))) (node (node (node (lf 9887652997286160605188) (lf 828744803935240200) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 12684992669) (lf 972885277557702724) (lf 12684992669) (lf 12684992669)) (lf 1108016365787996326) (lf 123157785346106)) (node (node (lf 1515669) (lf 8781623031379431981064) (lf 1515669) (lf 1515669)) (lf 48933703852041) (lf 25233924200) (lf 1130493675819008012)) (node (node (lf 1008911880251736208) (lf 936849887898239002) (lf 1008911880251736208) (lf 1008911880251736208)) (lf 680003) (lf 3162411) (lf 134701180829732)) (node (node (lf 130304007577741) (lf 972878685991010346) (lf 130304007577741) (lf 130304007577741)) (lf 6241820701) (lf 3441021) (lf 138004682702958))) (node (node (node (lf 1140957193) (lf 8560027915313891016712) (lf 1140957193) (lf 1140957193)) (node (lf 12953575601) (lf 8191291228506517274698) (lf 12953575601) (lf 12953575601)) (lf 136904835915977) (lf 125358553464916)) (node (node (lf 10404369013426501156891) (lf 972878683977744396) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1044953874296242312) (lf 2056413) (lf 134702523645972)) (node (node (lf 6778363941) (lf 7969786163542802956324) (lf 6778363941) (lf 6778363941)) (lf 9003002018649834291348) (lf 3375425) (lf 1130507971215212582)) (node (node (lf 7449468971) (lf 7969930285327948841008) (lf 7449468971) (lf 7449468971)) (lf 123160269373598) (lf 102266124582956) (lf 134704133701702)))) (node (node (node (node (lf 1597603) (lf 1130534362313244752) (lf 1597603) (lf 1597603)) (node (lf 105564995961004) (lf 127555697705030) (lf 105564995961004) (lf 105564995961004)) (lf 15369789603) (lf 1523770)) (node (node (lf 3422773267) (lf 855785093397463048) (lf 3422773267) (lf 3422773267)) (lf 125907571875973) (lf 16040902830) (lf 1103472077786349576)) (node (node (lf 8117414155484147122316) (lf 8781623037976501747732) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 7449747535) (lf 3227907) (lf 1130517865746268182)) (node (node (lf 7046750217) (lf 8560289139485441769508) (lf 7046750217) (lf 7046750217)) (lf 136904298930377) (lf 3440987) (lf 1130534359763107882))) (node (node (node (lf 13221601413) (lf 7969624018563054534664) (lf 13221601413) (lf 13221601413)) (node (lf 34638576050203) (lf 7674728344649111994430) (lf 34638576050203) (lf 34638576050203)) (lf 9003074085041038983332) (lf 1785946)) (node (node (lf 1237015) (lf 8191237149027105013768) (lf 1237015) (lf 1237015)) (lf 57729796874311) (lf 2023603) (lf 1130517864806744072)) (node (node (lf 14966579351) (lf 7969849206241004863510) (lf 14966579351) (lf 14966579351)) (lf 12396644407632502259728) (lf 3260687) (lf 1130522264061280282)) (node (node (lf 24741897609229) (lf 1071957877524906022) (lf 24741897609229) (lf 24741897609229)) (lf 9224371956933029675210) (lf 3457387) (lf 134702926594110))) (node (node (node (lf 94567664820356) (lf 8781325793804024987656) (lf 94567664820356) (lf 94567664820356)) (node (lf 864796144299262110) (lf 8560226106682844512324) (lf 864796144299262110) (lf 864796144299262110)) (lf 57731273498697) (lf 123158187999296)) (node (node (lf 1777801) (lf 828743704692031500) (lf 1777801) (lf 1777801)) (lf 128107132035269) (lf 141303956054201) (lf 1130500272888872972)) (node (node (lf 11208532131) (lf 972862187813519386) (lf 11208532131) (lf 11208532131)) (lf 14698569875) (lf 3457325) (lf 1103496268921569316)) (node (node (lf 8707709976289488486564) (lf 882806693846089776) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14832853149) (lf 3359103) (lf 1130517868430622782))) (node (node (node (lf 5435957257) (lf 7010510420318724866056) (lf 5435957257) (lf 5435957257)) (lf 4765294659) (lf 1117020816129425608) (lf 8412724223781565628506)) (node (node (lf 120409073885339) (lf 7969930265536739541004) (lf 120409073885339) (lf 120409073885339)) (lf 6107521091) (lf 2105565) (lf 1130517865612050452)) (node (node (lf 125355869642914) (lf 855785095276511268) (lf 125355869642914) (lf 125355869642914)) (lf 6375923735) (lf 3547567) (lf 1130514568285077542)) (node (node (lf 11879702699) (lf 8560262124484747264048) (lf 11879702699) (lf 11879702699)) (lf 1843297) (lf 1409068) (lf 134705073340486)))) (node (node (node (node (lf 2483101701) (lf 1130534362850115672) (lf 2483101701) (lf 2483101701)) (node (lf 1466419) (lf 999910180299456586) (lf 1466419) (lf 1466419)) (lf 57731139018789) (lf 119859653066816)) (node (node (lf 10403111059) (lf 972878683709308936) (lf 10403111059) (lf 10403111059)) (lf 1026930679425286276) (lf 811091) (lf 1130496974085505032)) (node (node (lf 6375596059) (lf 6494001593950499291158) (lf 6375596059) (lf 6375596059)) (lf 6375989319) (lf 3383707) (lf 1130534358420930582)) (node (node (lf 7046832137) (lf 7010555472807673069606) (lf 7046832137) (lf 7046832137)) (lf 1117015867454554312) (lf 3375457) (lf 1103489672657010736))) (node (node (node (lf 1122313) (lf 6493920521460625080328) (lf 1122313) (lf 1122313)) (node (lf 9224227824150620029082) (lf 999903577189695550) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 57731273252903) (lf 2031736)) (node (node (lf 10134659209) (lf 1044909887320539144) (lf 10134659209) (lf 10134659209)) (lf 57729259986953) (lf 1859795) (lf 1130525561388253192)) (node (node (lf 15100797085) (lf 972859988790263830) (lf 15100797085) (lf 15100797085)) (lf 1008921229322158224) (lf 3195157) (lf 1130494776941264932)) (node (node (lf 97318390292645) (lf 972868784883286054) (lf 97318390292645) (lf 97318390292645)) (lf 1810525) (lf 3252619) (lf 16845832262))) (node (node (node (lf 1302673) (lf 6272631650169745866760) (lf 1302673) (lf 1302673)) (node (lf 105565935485086) (lf 999910174259494982) (lf 105565935485086) (lf 105565935485086)) (lf 7047274569) (lf 8265123239698251857992)) (node (node (lf 1269787) (lf 6272568601973985820684) (lf 1269787) (lf 1269787)) (lf 128106595131529) (lf 9445854497302812229816) (lf 1130514566540247052)) (node (node (lf 11476983971) (lf 828753601907441700) (lf 11476983971) (lf 11476983971)) (lf 12544200349672429731860) (lf 3424565) (lf 1130525563267301412)) (node (node (lf 8707709976289488437388) (lf 999900284157935664) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1826911) (lf 102265050841116) (lf 134703328313412))) (node (node (node (lf 11879456909) (lf 8781397851398063046664) (lf 11879456909) (lf 11879456909)) (lf 14161584323) (lf 7449894955) (lf 125359358771296)) (node (node (lf 981886983952629915) (lf 8191093040436098662420) (lf 981886983952629915) (lf 981886983952629915)) (lf 14631420107) (lf 2007229) (lf 1103472078725873686)) (node (node (lf 125355869642884) (lf 999900283352629284) (lf 125355869642884) (lf 125355869642884)) (lf 5973385289) (lf 3342663) (lf 1130525563401519142)) (node (node (lf 11745452199) (lf 972881985465417790) (lf 11745452199) (lf 11745452199)) (lf 1585320401323098192) (lf 116559775957036) (lf 138004682096710))))))
set_option maxRecDepth 524288 in
private def p18408 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xddc3ff457b8f260ddc3c6456d825a1f640948adb0e1914ee29d87ff063220222b5c53100b9098e5b681e70f15095612a81f303ea1dba12ac78503e21f7209fc5090f15039609480e500ca139c381813f0e0a06bc0ac818f0e0104fe072806700ca2ce40728703025a1c742b68aef027e049c37e806709ca0c0c389827504fa110c387802105660aa42bd85c70a2a002c04986e7019e1c2a09fc06509ce05440aa81af0e0903965b98263157a07c4093811900ce064c0c780e516ee1cac393872116b615ac12a872481cb063c0c9812d01ca2dec3e482710f6103960328acb046e14e43a482710c3e03941f185e1027e18823a4c78916b61d22565c4e509ce0fac3074abd957a01940968adb16f92af60328abc84c704b40328b7516fa098c5658ada96fb2af43ec4b7584c62dcc5ba812d16f7017c032819304361ec25bcc155046e06c40d14b77825a1ce25bac3eb0b392dce096877f06ee1dd230fc4e50c3d2dc6033806509312dbe21c849c8ecb1e5c5ad876496db07b40f1879c96d7120440341018036007436881010dd12da60fa879695b70ddc3e94abf80ca2ada55dc06515751d1621c81848d970c8c55f459d89ca139c129860e8adb0c7c389456b80da01bc3658271039208722aac59d0aa914e6273874515b61e1a12ac1550a72095411b850916c61cea29cc56b0ada16fc2ce854b0a72060402e843906462a2455f4b5b82b22d6a5b3c06906892d960ac81da8383139c0e081aa96c707f424c4b6182b205d25afc53300b92d763c382370f392d6e27381bf035914b6037804f008614942964b59846e068a5abc1fb04b92d360328b4c96ab07ec0eb4269841a09a25a3c271168d2d4e129826496a313c427684e703be07745a7c1f7035d2d162738b44969b017c10d4b4b8112086a297c5550b3a14ba5a4c07f039208525a3c1f904352d160af81ff035d2d0e1fb83ec96831c74284871e967f07e40c14b3d899e2cee27485c10b9a172a561c05d1586010a59cc4990e3d2cde0fc8ab68b2b176c2e68594966b14e402e4b338e5a1bcc38645878b9a161a598c221044d2cbe3ea831d0fb92b1627381ad0356004c032825a8de704bc562410189ca139c080410f89ca139c00d801d0db61bcc080c09d021e0402560c07d15812cb619484988baf17642eb850e8a7f14fc2e38522963f1c942408732963b2c7c574817f097212c458e43ef87de1a52595c32f09312ca6194806a964f09e40054b25863e1dd2591c1990e7d2c861048498963f08242738b0d84c208242a6c0670931146618784988927146429b854d00ba124c0c0454f8b8a153a3a0c741161a1b4a58ec45115e12c6e05c8704963301d4038868c962f06340c986988e8306e40da87408a4b16fc2924b1589021dda589c4e506ee0fd43bf4b1180f201723fec43d08861ff2587c0d50d3d2c360d986ce95031ddc22187ec8b7b171c29544a5894a13a454085bc9617147c2874acf8846129456785a69613020401a8052960f031434f4b058056014a2bfc32515f114ee18e83210fd914762bf805d0a3a14ea581c53500b92c0602e82a90a6a2bfe2df857c95fb05440d74afb958e1f2257cc4e505fd2bde27283f495eb004c0d74af3840206ba578c4910c11083e10783170d6d2ba60958ae895db01742acc5430b7e14d228dc5190a6d083e0f48aed00ba14e4107851b0ab12bbe240871495db01e403a86b69583044456045418b8a1502561cac30a412bae102818295d308145694ae789ce09ac12c4ae58402098228cc5190a8a02e2571c20504c12b8608d80b895bf043407f446d88da05ea56ec4f109da139c0ed81df04022b6e0ac81ae95b30cac1fa45798b8a15e256bc12b15ab139c0fd826f04b903fe27384e501fd2b4e273826095a3171c29f4acf8bb216f2566c0d50d8d2b2e2738258958b139c2728ac495932a1c412417f958e1f3a0bbc177001e05fa563c4e704db09b412c4ac5813e040a561c5c50a612b060198052957f0c7c3ff4abd89ce04ac1304abb956e1d9255cc05f00c2098255bc15703052ad627684b9095200bc0188434956700c416c45c98a1a147e2eb851f0acf1724274425b89ce1394081425984b6019412c455b8ab6159a0b1c16102c61312558c4c7072211bc26d455d8b9a1572557c06907e52ab62eb855b8bb2156a48ac2290abf13a448a855e8b2717642c9458d8bb216320d4c4e7047e090411181a89557170c2af434783fe06a219ec33d00c60d1a554c4c9085e14041b44aa782b605645514aa5954a231415b88bc89c714442714aa59542232415d88ba8487139c12482429547139c1214aa1859a0ad445f4a9f826e02ea54ec4e90b5624562e185ce82bb056c0ae84c4921b0cbc03548fd922a23f41ba890c953713342704a99898e138a54bc405152b0c9c1a24a9384362a46032814e951f02140244a8d85be0122545c08904e2086a544c1fd09350fbe35983a50d7d0bee13e82fa87db0fbc03383ec85b3021c16c8048950f04b4542c405064e0fc217dc32505f515c627482650b9617342b84a83878a0be41d484e90b262a062ec85c889130be424445a9899e108c2e085cd0b5106ee0dd83af89d2155c2dd85d086770f1417c83ae86730ce419d806a94ff17642eb4a7d814a03f253dc207030529e61c283810cd929de1a983550031062e0af81ff0315) (ReplayFast.packedGroup 6 0x13940bc830f07e905e60bc8afb17862f1624087ec97872bec02c8bc181ca13941fa8bbf865e1ffa57dc05901ca139457d83f490070af415c88030802200257dc17903da047402e8afb090214d42df857d00b20f7c193880105721244154827b15052ef6031806904312eee540865095f7016457d82f910122e9e1978b85840e126257dcafb05f22c9a57dc05905f22024542c32f16c507d6193832f102d05e602c81f502f11f9e272832b05fd07d627280e515b105e602c81790a761f9c0fa811d00b2017429885c50b022a145a2878d15772d142728abb15ef039457b4abb864e1e4415c8748950b1f9c0fa811d00b2208c0718bb503ea0474367cb2701ca1394367876b0ea201a41fa475189ce06bc0ac8b228d9f017429a85bf0afa03942728443173a0fd419382f783261ea2071c05d09ce07dc5ad81c1035606bc0d8815101c61fb429985c70a2a14c42e285290ea21b7400f82f681c7017429985c70a2a14c42e285290d9e007c0c787770da209e407146cf8a66171c28a85310b8a14a43aa86cf04f2006c071c0e3009d208e0fa811d00ba14d42df857d0f1e1d9c3c680e509ca110c5ce8a850f211f9e02c81790f2e2d143c28ba70ecb1e5c5a28785031e1d923afc1e703e21daa0bcc4e501ca05e213ac4e502f30cbc1fa405980b20fac5dd8bbd00122bec3ec400982f2047411b800882f301dc55d4009904a07bc5e087f90642017429885350b8a16fc290857d170a09d43d8849100ba14d42df857d0a66171c2a882a9033e0664004827710461d7c0d187e702ae10b401e81b102f109d65e088250ff20c840f7805d0a62171429085350b7e15f45c280e503f22ecc407827516ff2dfc5cd427589ca09d25c2c8250ff20c843bf8443170a0aa25dec3eb0f262d143bf8bbf17792f0627287f905660ae43f382fb101d2efe0fb8b8c977701641f58825100e2eec03a806f0f621b8c5df81c183ee07025ddc05907d620944038bbb0fb22efc07284e715c92eee02c83eb104a2eec5a28bbe977701641f5882517762efe240879297770fac3bf8059104a0c7408e81f500ba2eec5dec1930f612eee29985c70a2a14c42e2852907d6139c0fb81c1035606bc37181b102a2006c17bc04f05ee038e071800a97731f5c57387c4976f0c9417f4ac7958e1db25dac77503261e8a3dfc7d304ba09ac3df4bb3864a2ec6046806a84eb09d41804baf8ede2eb60c9879c8fbb05fc3ee4bab80d20bfa5d4c785174f064c3da4ba5968a2e862848796972f031c3e04b9380c6086a02cc05917262e845cb4ba38a4a154a5c9c05917422cb402c8b93174307f410387b1173f064c3bf4b9d862209e45cdc2b905512e4e02c8807101e2e4c3ec8ad381ca2b4a5c9c0590ff20ae413c831100ee04745c6879303da017429a85bf0afa0aa45c8c439092d2e362738b45035e1dfc0ac818f0ebd016602c8069074a139417f8b8c8daf01d403786d6971b081c0fe8b278f4a1d160c9877681d30bfc3ea4059893201641d280e509ce0cb413087d480b32cb40748b9103da2e5c24c83a5100201dc08f831500ba14d42df857d0a66171c2a885490a62171429080630fda0ae43a281a300b203ac000c00100851d160a8800902aa0aa43a2877680b304140d88059009a1b7a074c0e701d22e345c98209164e1f625c9c0e509ce2c9c13087d8971b13945c68b93074a039427387d5173308241304b2789ce08dc3c98b4504062e540d7877f100e05440ac81f10ebe007c5938b2d101d2c9e03b831100ba14cc2e38515164e1fe25cbc32d09312e562738203035e005c272832d06052e4e11b8b91874a13945c68b8b89ce1e3c5a2820317152e3e194820309312e3619682fe971706bc3bb81590233063c3aa40e58232019c57c87ed0232019403380e509322e1e3ff8b4509021e32577c40b06890466096812b0252046403b80e5168a2dc45b48b871712120428487d115de1c725c4c82506ee1c7a5c3cb730fb12bbe1bb8abb8afe203a3e8c8090a12201a385c3a50902209208cc1270e161cc438580e5168a046455d8129025604b457787d100ba14cc2e385490e261e343e98095046e03c25c2c00300852aee38580e500ce01940968aba96f71c741d28714957713943fc83a515761fb2577caef03da1f4a577cb450f192af659c8aee8fa3019c03284990d961fe2385c7d10e1604ac55e8b7386ee1c32577c78b03de1f723e8c70b16e203945a281350f161f743e88abf89021f523e8c0e5168a2afc08c870b16e21f743c581ef00ba019c03284e506062bbc13e87d096832dcc078809516812dce11b8b6895970ae4021470b81ca2d145b98b7115962dec0728b45157e046459c805d0a66171c2a88237170a068c0d8870a970b0394032815103051c2e3858b8380be019410c4b8180ba14d42df857d056609dc1548b7f887206225bec3770e292dee0728b45024e2dd658f873a96e704a40968b698e0a2d0e1bb8792967307b45b44acb80ce1394181801715952bbe29a85bf0afa09d400b82b30e8a0aa2565c0e500ca060a397c72f00420acc0214abf96e20c8418f812d10492af6096812b0fb11d265a183368e171c2c3d1870b0e912aee181801703051d26094812d0e1f1c1c1bb87b08e17019c032849901ca2ba42b6812d01ca1c2c2848abf03321d7a385c0e503322aea373c71f104a)) (q (ReplayFast.packedGroup 6 0x1c00181f9168a01640728701157a025c04cc78b0fae1f745d98abe812f017429985c70a920f7c003800303f201642728765046e2e0407880ef0a121fac04c8097102e0bec3e8848303011d9628487648e030cb419488010fae1c043c84b4787ea1df257ec0e509ca2b561fa87f89577000c5a280e509ca0fd4004c8250f2600245b54007800e000c0fc80e5104702240354007800607e407284e704c2001a3f0c4e509ce0f943234007800e1f4c0018b45000e1b6e02c84e509ce1e34220c2370c99001e00180e5000e047408d88230e19001e0018b4508822af43f080070db61f62003c003168a110455e805d0a6a16fc2be85330b8e15243f081f900b220a411b80f1000e2dfa414cb450f2614c42e2858115751f86220800301ca1f844118b728fc3017429985c70a9214c42e28521057201643f08ba50005208e59f880b802602ea220c003168a0164197832d0efa11043e9878d0fda1c0611b81ed00ba120c29985c70a9203bc38080f08efb047408f87d88883110402e877d101607b43dc480b80062d143be878888830cb4220477d80c62d1c0014441800607e408ccb9101c714d42df857d0a66171c2a48b9d1736038c3ea4003800604260728ad48007042402c800316c604643e9418187a2129208cc7dd0ede139425c84b10231000e00181090fae1dbc02c84e5097212c419487d308a206043ee410981ca1394084830f07ea110237dc4e5061e0bfc29d444188821b2c41283210ef911061878b62821304240018af700b2139425c84b1064e0cbc0fa8afb0ef604662288180821304645b1880b023a04645b1825500ba095402c84e5097212c4228877d02120606221867c821314cc2e385510a92047402c84e509ce1d9411b815501de03c40d1864b0126026404b81b10882129437d810915821b9208cc003023209543be84b9096211440c0880b8efe152e28487848303047402e85350b7e152c034805909ca139c40584430c9608dc284879315fa0602405c11d00ba14cc2e3854900b2205c3b283250fa208dc07780f109061c061e88099012e129208cc069023a000c19683291002203c3bd87f104f207c402e85350b7e15f45c8837705521c5c15e80c91015000e08c800301ca13941fa832f0db70cac3ee86db0fa9046608c830f06260c5c5b187fe8233000c07284e502320fd2374c1f700d50466001832f0656095408c877710521e1208cc11d00ba14cc2e385510656046415c86e88233047402e85330b8e1544197832b02321ba637487ec8233047402e85330b8e152429885c50a4201643f0811d00ba14d42df857d0eca208c2218b5b173a0462001c0030e021f4a5bcc3150ff11c06380800316c61df23f0c23700030004078470180061c043e946db89021e2c18381c10db51c0600187010efb1fe428487fe8e030474187832d0fda1dd40f8805d0a66171c2a886e983e2018c18283070fc21b740e080370f1a2de402b400386260ae40018b6304aa1ba43ec811f0e011ba60018b6304aa0c4c02c80e509ca047402e85330b8e152404486e90606005403581f701762d02374c5350b7e15f418986e917361df4540844310531204183881f8ece0704368477d8a6a16fc2be831300b21ba45cd82b909ca139c41288090f0a1d941b8843f046e207c18288290c860b6c3f546e984f21f42001c2b90626000c3ec876f023e1ba412a870180ba14c42e2858107ca0cda374c06906260cb43ea86e917222e72374c57d0b7e14d402e830703d605e636d81c10f15000e15c8313023a05e412a805d0a6214d42e285bf0a4215f438080bd0086000c00e8b9b0df6110c3744701823a017429985c70a9201a402c8b41171a2d6c1bb8701031e1c0a0bcc11d062605e402e81f10efe0ddc1b8870301921df20bcc32d00d20c4c29985350b8e16fc2a4857d01c62e445cd40e3823a0164003827901e208dc5c5405980b205e4071807500ee2b9c56b8bca97732c843ee40e380b2139407280e307e92b9e2728a870fad1f1603f8bce8f7f13945438bb884bb139418140e382f2038c3e9825d0e931e8c57481930ee90976072806909ce05e43df80e382f2016419380e30fae09743d48ae904d7064c3bd425d81ca01a4273817900b20c9c07187d704ba09ac3e240e382f2016419787dd0656038c3a48ae9157d1d2602c832f0e9205e43ee80e306561204593474982f2016419587490faa2b9c3e0474982f2016419787dd0902038a328c5310b8a160415c84e50e91038e0bc80e3168a2ba43c540e380b20cbc07181790fba0cac18784b9096211445e886cf01ce124427386508d9f1b3c0f9c1e903e61daa5e8c787179b064c3b340e382f2038c5a28bd281c705e402c832f0fba0cac25c84b108a2038c5e6830717a207045e9cad70f152f460bc8ad70db52f362738bba81c705e403480e509ce039c5e6830701c607043c5825d04d61e22071c17900b20cbc3ee832b061e1b4c07186d0979b05e402c832f0fba0cac187878f0eee038e0f980e295f70c9c3f8417980b205e4037807700ea2f2c5e484e515f60bfc5e64bcf83f201aa57dc05906562bea5e6c4e516c62a1c4008481102d2f2e2728a870f512f262728a87178f1b840e0879097871e5c0e086e495f705e403b806f00ea016419381f510021ea437081c109021e420bcc4e500b2039456c805901ca) (ReplayFast.packedGroup 6 0xc3c09281f303fa039427284e7012e1cc40f682618de6040c02e8713011e146a0bfc001065e0cb40bf8261168a00041978009061e04940f981fd01ca1394273826b0de6040c00981850872000c0f68b6884d709845a28001065e0024187812503e607f439281ed000d0986000832f065a05fc000832f00120c3c0fe80e509ca139c1308103002606bc13581ed03e307c43b3426b824a07cc0fe800684c300041978009061e04940f981fd0e4607c4003423990460004599832f15b61f620f9c00101ca01bc03b86e115be1cd20c0c10300262cfa0bfc733100e1bcc5be413f8af21482092c32916c5016600080e509ca139c39680590f15046639a818101d31bcc1bb8716812f000407284e509ce1cc402c878c80db000407284e509ce1ccc3c7805995ea040a004c121024a1c743798738800f2e44001c51d17390006072800100da01d403b8003000e1ea411c82091651001e56b80038012000403a806f00ee000c00380590fba15fc55f405988fe0026000807500ee000c0048bcb03e50026000806f00ee000c5e48009168a010609f87928013000403780031786016400184b9096203a2003c7a90fae205c5e38509101e1204400832b0011000e000807500060ca45b187a300060ca45b1800100ea01dc5e5879b018e1c3a001c00100ee01bc03a806d01ca1ea43eb8bc703fa08dc035832f0302000402c84ef09ca13ac27380410c861f841cc840c8003000437d80010006081c28c4003800e13945438097173e000a04bc0010006064c5924007800e1fc4000800706320c7c40087e7101d000e00180970f4503c62ce861e812f00040018319063e1e943f387b0800b1394564400180020014574809681df01a413040c384122b4a002c0c3000a001c27280ef0fae1f742408bb70fa903be23f80c3800a001c0618b4501ca13943cb878b0f1203bc380817e81df030c5a280070f221e2c002826b0002000c131805d0a66171c2a4805909ca2a1c0638b40800b001c13580010006030c5a2826300ba14cc2e385510a92081c08c80050fae0ca424e8445033e1f6a002c207000e016411b80f101de00140498105034606c40da81b3165a1bdc3708759170a00e403180528233081c5a2879106521274222819f0f29038e58a87848187030c00080e3023212c425c84510006016427284e70c9612445d440e38002038c061800104f61e143b3853915ee14243bf453980d21d4213dc1930001030e00380c304d70474573877c818709ac061800316da000402c805d0a66171c2a4855103261dbc11b80f101de001408281a3036206d40d986d116121cfa135c00101862e3c5e640c38002001c1354001800e000c3d48001018608e6574876b0f6a063c11c84810afe1e9211cc787040214e2061c00104a2001c00187a9091e0ca45dc40018006000400387a903e60c9c57b40018006001c3d48329170a000c3ce811d0ebe017429985c70a921e8c001879d023a001c3d48059171e1e1c5ae800101e20af404980950185001e0038313062e2f045bc409783262b1a003c00700061d2404b417f8a122b5204bc007012e1f4c5a280070db5025e00380031769001e02c84b90962025c0038ae902fe03a6228854a800f001c07284e5168e025c11c8b45000e139413d87dd0f161204074427b812e08e45a28abd00ba14c42e28581000e0ae4072827b08ff08dc328427b89ca1e5c19b850907ee0fc43c942398006025c0038059096212e422880e509ca0fd40f9854b0ffd07ce3ce87b50a121ec204bc0071642001c5c280e509ca2d1c15c80970002194408cc23701c7064c3b7400180062db402e85330b8e152429885c50a42068402c8b5d0001025e001809701c61d7c0f2876e81c7025c003805d179a2e541018b6f01c5025e001879d0f0e2e541018118800f07cc5a2800715d2025c08e877d0fba1e2c1958abe812f07cc5a2800715d22af415c805d0a6214d42e285bf0b0215f404b8651046e08e43ee833708fe12441e48b9b04f61292328c0590c9b1394273864c812f1e2c3cb850909221e4c5ce832b0f1d001e03480e509ce0cbc3d6806901ca139c130832d00d2000c04b832d03e62d1403480030f161e1c0f3800683e7016425c84b10eca11440f9811d0fba152e27284910cf907ce03480e509ce0984001876503e61b3c0d0805d00b2152c3df81930ca21dfa3dfc4b10972114427284e70ed62d743da84430c95152e00187bf0326152c3b747bf8f3a14243da41f384aa07cc0bf46cf800601a427383330eca2f440d780170f7e1fac19886cf0fff064c3c247eb89ca0c023dfc76b031e14e23b2c06901ca139c19787650f5b09843be476580d2039427382610ec9030e38387ad01861bb23b2c32d00d2000c5d7811980061d7c003409796da001e08c805c8007000c0fc8007061e126437d400995f22002003c0070012047456b87bf0ef9002600181f901ca139c1308009000e000c0fc80e50e0212643b2809715f91d965d887d6827f04fc3cb470195f602643e984838a121fe204cc7ff06521fc2004c00303f203942738261000e000c0fc8b4501ca002424c80991576000c0fc80070012126407280978a1201ac04688168013001c0018b45012e060455e805d00121f5c19387d88013001c0c08003168a20a40048327065607d4240880083030cbc194880e812f))) (q (q (ReplayFast.packedGroup 6 0x139c3c6845108fe185431a8235074e0e8c23e84a48013002402c86fd150a1cc41bb873880b3002402c81fd150a01b404c8a8b0f71026654282370c9a2dec04c80c383e61fb204ccb7b074a1fe41ba80d7103501b600084e509ce1aa41f7844080b31c14542857a8013002402c80c500d9025e1728475156a0122036c0010d661204363405996c6000402c80c50d2901661978001172e016406286be80b3002406283a5065e049400084ef09ca13ac27386a9046e0f9432380c9081900260008b06800f001c0f681eb0edd001e0f8878a800b1f04001c3a50f91000627380e500022b8c00080e509ca139c00280030206005407783028007000c04b40058002039427284e7000a040c0098af309ca139c00280e50206003400980030002001c1358adf15ba2c740ba8740800f030c0004005800203942738ae5000203942738b990131000e08480018002039427284e700061cb40818015000a0c043ea40058002000c39684e509ce03940818013000a1dbc5a2878b090229ec3ee400580b22eb4001c059000203942728003000a2d1408c8009000e139400080e509ce01b4074873080db139407284e700da038c074c103002a0c02071c00101ca139437e851906ee0fd439c406d80021bcc393873b00ea0c8402e85310b8a148428c825d04fa1cba004c32d1709001e56c8008800b01645da80590006001427280e509ce025c3798103002a0c0c036832506561c5c1bb880e800b0004072832d04ba005412d80068007038c3f68003000a038c5c3400581c6152c379800502421c4a002c05901c600143a287a2800b000c12a805901c6152c379826309ca139c07281030026023c0f780e902020c6c18e8311000a205a080cac50362139427380e50206023c07f810504c61bcc02e85310a6a17142df85290a86043c0c98101009e1b440e18b22821f02e438340e984722bdc07440e3800601640fa8b4501321bcc13185390132139427380e50206027459c853b01c6043c37a801d00ba14c42e2852100860ae4401817f07e1043e27280e507ea2ce402e85310b8a148427284e701ca040c04e832702fe043c18384810a35038e04c86f304f6038c5a184811711038e071871e84d71e943c384810f6907d600180590002025c0fa800904d601b40bf41f580b2000c12a809709ca139c0728103011e004c379826303de0fd4001825500b2025c379826309ca139c07281030026023c0f781f500b2025c37981930e1d07ce1bb880683df139c03481af0ab1000e0018b8503de1dd40f7819300b21e8a0f7c003170a000c0f7826b00b2098c24c820303e62c9a135c00101ca13941fa800884c7039456f86d683e709e418c875f01ca1bcc02e85330b8e14545e881f303eb2c4c38141f389ca139c0728103013a023c0aa800b003a064c37641ef80062e1402c80978002001e393800103261c8a001c05901ca13942738069012e040c00980030f46064c0c1877480070164273806909ca039404b8103002606bc08c809d00020cbc0048329000e061421c8445000504665b682630f0d000e0018813033e1ea2087c1f30dd61e4400e8aca800f0164194810f000e2c9a087c2f70ef5001e18780590ebe00041978009065207cc0348006812f00041978009065207cc18780690e4e1ccc39a873103ce001a02cc00101ca13942738119012e1cb459987dd0206043c00a805903de12043ea83030fa60c3c192832b03e61f5c3ec82b902462b0a02cc09700b207dc3c5409781ca025c0fa81f9104507d60fa811904aa025c07284e50a960fd424180e88473139427380e50206023c379831d09021c1405c85450b7214dc02e806f15be1b4a074c0010012139427380e50206023c379882509261b2c2a285b90a6e03a402e41f5812e039427283f50232025c00080e509ca07d4181801504b608e20fac119012e039413586f3104607dc13081f5090209ee5be880683eb1bcc5c440e980de146a04cc00116e9025e04b809900d204645a2851d0002039439a873b17662c7a04cc001012e05fc03480e509ca139c07480990e62040c00981af0f1a12043f68bb30fe105fe034800101ca1394273832703ea0cac39a88010206120400981af0f2103a604b8069000203940bf8bb30e6a03a4407417f8002002408c825500d2039427284e702fe1bcc0818013011e06bc2ac806f04c2146c2408adf0dbd09865d0879282ff000439d872304f62c7a04bc0e509ca139c0bf80970302152a04bc00102fe025c004811904aa098204bc069177e0cac5e2809684c301dc18780e509ca139c130854a8ab30c3c2ac805d0a6a16fc2a18493090202e438a4559861e01742ac8b1a8a9700043984003857201dc18780030dea0074561417f823205fc036851d89ca139c072818080db139c03484e501ca040c00981af011e1bcc28e832b00da14e6090871f0e2a038e240870480db2ce403b830f00da11fc02e85350b7e150c0718443092702e438f406d80ee0c3c034800310121ddc03684930e29147627384e501ca040c00a833306020cc228dcadf0dc9124e0aa849288ff1e5c221876682ff000439d847f168a2c7c195817e88ff000439d872308fe2c7c28cc32b04d511fe000827b96b6063c390426b800208e639d817f8a121ce208cc0e503fa08e40fe8499024a0004135817f023109ae000832f0012) (ReplayFast.packedGroup 6 0x42627382448203139c12040ff89ce08f2003c2f5000d03c60178a8e8003000435d40ef80021ada075c0010d65038e00086b08187000435640b980021a8a04cc0010d39025e00086c2811f16ec2ab406d825a0fd202ec12d07e501660458340800f2b5c00140058b8a151a001c0030f82001400187b8800b000c275800709e209cc0024003800e000c00080d50d661aa409380ff0216041456f86f300021394351869316321a3434781e70242008c02c804f0a56171c29980eb00ba1adc18d8a870d7d016600081b1036a2b1434f4007800e000c27284e7024e0602029c1dd00fe086a012c0150545001e00184e509ce049c0818013000e139c5a7400780060004003805909ca139c0938103011e003400980ff01122b7c37984a9097212c42768025008201240a3805300da2a1c16c82e5085e1124130817b000a2d443aa88090dbe2a040db85f480db0014404871510021b7c09080b9062e01cc57640538de607f4035832f000a030a020c0010d4d009613880d501e2000417c86b2800b0be407840038082000c3dc8025000703bc001805300da035404c820701e22cac002406d80a601b4084405381de08dc0368003168a000427884e509da139c351809700a6038c320820d0bf2075c074c15714f5038e0008ba707dd014e0018a7b001e014a04bc0010d6603a43634053968a025c03e80010d4613c427284ed09ce081c53d81570d32075c0d980530bf204f448683ee812f000435186b309e2139427684e703b61a340da82f90bf101b6001806d01de025c06a80998f9e12043e04097811207e408c821a80db0004036800301de026404b802b01c5025e04481f9168a13c42768b37012d038e25c84a9020213b459b8431024a022427784bb0092035c0668b3f06d60ba400b82a28133049404c80010d62038c13c80010d62049435b81010d860adc11b81ed011207e425484e5097213b42738119042a2d240d886990862054c5ac85530b7e15f41548439093a0cbc1f784590c91046600082710d4d04060fc8445092d038e000812501c503be0018001168a1a7c06a878881cb055c0bd409986320c443f8409783ba0862001c00300831cac00080d50d29000e0018040804b000406a86a8801300bc0244003800201b4004800305f20262001c11d0012000c2728097150e009407780e50202139c087c2530c2d0396072879a81df000c01280ef09021e22012c0250f9d040606a800109ce1a7410781b1035a056458b40ef804a0354074c00109021a7a04bc097000201b204bc0e90002025c08786be81d313ac00484f104e6000c06a80ee81cb000406a86a2804b0004566400380020094001806c804b0094101854c800713b42788009004a080c27381ab035e05640ef807d00d60cbc07480e501aa000c04c40e589ce080c0d7815900022c5c34e402596e20004012806d8d6603543e0402580120094080806d01ca139454383a5021f03543e4410989e213ac06a827280db1394543806c81d3000435180e90f6104062728a870f260e9404c8001161d025e1d280f0804b002401281c10012009413a809681d70c4458840978ebe047404b8101046e0554074880f0622020c3d8807900ba14cc2e385490aa2068c0d88b051582041437c809301d504060748792812f13c427284ed09ce076c04b823702020c1c3d4880f036a0e942fc41018dc603a61d280e581aa026627884eb04e603c204bc6d3060e1e42012c75f023a000434e86b70d3e1a8c03c8311046e055402e85330b8e15242a881a3036206d40d9868d0d3200d4560807d0d1e014c049810501d500260008009004a1a545bb812901ae1bf41b987368083000402c4025801215b4258800900ce2d8c25c84510132002409684b1004a0104004806716c612e4228805f01de025c0874041896200240338b6309721144020809990122a0431e4041801204b4258800900ce2d8c25c84510132046402040258252002600480e90e761c8c39984b90962114439884430385002600481a101ca05e45ad874b004a03a459787d504aa139c0fb81af02a21f4c13c81010e1a025408d800b0a2a171c299805d06ee01cc57387d881cb03a400481f709ca12e4258845101ca0f7c084817f10122a0431a81ef869a2a0a0bfc4b1097211440d0811982fe04620e0c0d50ed905fe0e081a1038605fc40f83070ef5070e27282f90c6905fe22187f1060e1b7208cc817060e2f0a072c0e90fa200240fb81c101d2039404284b1097211440358331012e0404087c4b109721144272810f0f0a1dd43bf8783074a10ec31a410f89ca043c31a87fd0dcd043e27383a5074e0e8c41287fd0c2a11f411a84a481cb000435980e501de0426046832700d50406273800903ee202c0d740ef80021b1c28486be81d3139c00481f7035e03bc19780e90e721cc440583770df903be0fb849881d3049400481f709ce06bc0e08a8501d2202c07780c381861c52077ca8516c6018c0e0812509ce07dc0d7800f01de04041d2804909ca0ddc1b983e50fea0e643194101901e0c1c37140ef8e2e0c1c36440e980021acc072c00101c71adc183868c8013000400480598d5203543dc40098962002425c845100b22dd4273823701c62eec40440e380b200245ba823709ca139c17c860e813308dc385864c80b300245ba878b0f1e1e5c27284b90962)) (q (ReplayFast.packedGroup 6 0xea612582f907511b6e235811889a30f2426846d787ba02c41c981528da7087c1134363896a0d8c0f945bf8b7e14321d6c169044d06a6032813903510ea61e085670b26090413583e3075a0ea406f849f09162c2c2d1c1a10b451b461ca86d08b830e7411a458786fa161a2d4c27d060115762d485c109421572368c0b102a516be4d781931139168e1288100858f0b3416382bb14990d762d1835d0b5d1b3e0c184508d97129c25584468d93003c59f46c787ca142a361c5810459191e323825a8d7f09041358413092212120d6c1ad049603dc03480670352051c12f46bb806a015235bc4a306c1161e1f285870a351ace1be86808d630f942c546ad85d200c417846a980d2097a353c12702560402278c4e709e11a8e033825e8d3f131c28885068d3b04ec0354699955a143234ac46b082a1a3a349c53106c11a3e26684468ce7124434143a7892219ca1ccc3a707311a361f58a008cfb00440bd4667894e141a0b9c17302a9192e2f680ab0ce918ce093806a8c3f07dc10d452f80e214ba2bbc3270aed1696049864a8adb187c319445588aa15b22bac1fb0ae90eb61e083ac83db07b45ac452d803614b22c4c3d90b1105860b0818687e304cc1f8457b826615ea2a4c1fd1515146e1e38548814b04cc0524283805616920d6c2ff05fa005c141851b03591996197820300d519860fc81888c9b004c006817a8c1f055c0c340b5807202d22b5c3d903e10e9e2b583a68bb3021410d43998ad623241cc88cc8ad7183c2ec43b38cca15ac33040a5814a0eca0ecc07b03b1106e20d8018868f057c1a345c58b8a064c32643f186560ed41f84497826a097a24ac49500d2125a1ffc10d00a90b6616c83fe8af70ed407e4555834615542bd46519462287c24089d085970b2c3ef464d831e25b2325c023020e02b2324c24b01f9191e17b822c8c870aec16388b08c830ae45114635859e2842319c633149e0b4c528463385920b2c533461f85660afc15e8a5a8c1f0af415c82bf14e517e62c0842681d722fc15788b8800f001c07545f5831e25ea2ecc5d9059e0b4453345d994c60b4c53245d58822108a2e9c415041d16ee2dd887c889f103c210444b889e12cc22545d18566281a2aec55d044d16862e7889a8b0f161c2d083c707f9173e15c82c5140517362468506827f09dc09f45cb86ea21222e3c375123117164b081991341170e0c6818f111d167e2cf89c7138210ec4e4459f8b3e29ac21e8a6c8b3f10fc2218a748a9b15342cf45bf84ca0da42ee45bb831a224a2dcc193031e25a22dbc415089916d60c989d88b6712fc26181648b5b09240fa45ab87ba04921d9c3b30205058e0b181828a5f078c29740a3814602ea2d2c07b0091168e20884208b3b04ac10043a987820f8c1d44297851e0a5c00c4025801a00922cdc4cd0a2604822cac39b021516460b584268b170b641fe435d84ea0d72268c2450b820e142684589871604922c0c2630ac115fe2af8b3089d30bdc2c5448789d2121a2bec53106b9015e01b80568af7078c59a418582ae06122bbc3f300be0d0a2bac089025601aa2b9c12d00d515b623086668ad7116c22a86628ad316541d545659282250c21e89228a5f06d4027852f03450b6616c825487df009c1f74201840201aa29fc2c906b6010c29f80ac8ab7215c24088528ab300f400c455780c6018424c412f825e027c05d421d84a2068407f4217843a018410b4551955615ca2a6ca7f0a15152e1be83e50a92161c2d083fc8a930d2c1be835e8a8f103c567454587b204922a1c09d01f514ee09284bf030114e6100825e8a6f0d440924535865e126a152c08106850a6e14d8011054914ce0f984b3041d14c613a82548a570f541a881f08a530a4c0a9451d87ae146e07b81c28a330a4c55443ad87c60eb228bc35103551456259815489e3092428344ed816207c2274c26b0481138e59d84d089c300340ba44df806e015226ec03902f5136e03b806f00ea239209fc02105660aa409f804289530214252c03115190d060348340876f0b841db431f864e0fca18ac4a5062a0c7c52e44a594de0c4c52f449d87ba141a088c0330221124e034834284af04ac12b4483811a086a23fc26f03f62d2a04dc09b017511f61e6825a88f30e84543423b844208ea220cb310ab608ea0e9c01702f507460e981d10a0d10de00b829e886b150429e43ef86b602b2088c11107dd10ce13b82a883b300ac02a41d583b2140c0ea4431806a10be040805487f7096c1b4826685030a0413f84c487df01f402a43bd8412097a1ddc25505b20fea1dcc08b067d0ede26c8478874f114c55243a381122a4a1ccc2cf15410dbe2e185aa848b1734122400b8b7e002a1b6c5bf0b650dae2e2856a86d315dc2ba43318aee15a217bc5770ac90b662d285a284f716942cd42758b4a1622135c5bb0b6d098e2dd85ac84c317642da425d8b72164212dc5d509d109562e984e8848b172c27442418ba213a211fc5cf09d1002e28b800a847b02545704239899a2ac211bc4c709c508d62638a9a842b022c54b420f899210c20fac4e7047d07ce26384da83e3132c1b541c389ca0ee20e0c4e5077506be27283bc835713941db4181899210ba0bfc4c9086d05e6264843282ab132421a415389960dba09ec4cb06d9049626583688243131c26e4119898e1382085c4c709bd) (q (ReplayFast.packedGroup 6 0x4d2057c0af0166006228bc3d50a2d17361ec85cc8e8301bc3a042a5864a0a923eec4b10972113424a40818102137a3edc3d90e0903ce12580f28e971334228465f87ca197a39dc07d09bd0ffe03e83fe836b06d43a54625806e09f414f445588aa189415e82b5055e22ca22ac4550e760b2416088ba8e77293416788b088ab115452745a18b4228422e9c3d9071a14442064205840a06222dbc4cd0d2a16dc07485d28b9b0e340f8409b8146026c0f845c1851a049228bc5370e76145a2c0c4c90b99115622a8a62884711bc2e0422b88461604115468b89221a2a3ecc32906890ebe02683d1075e06f23ebc40b07711f560ff81890fa7081407f422b844208aa3c1c38d046d15560b684618482096c13182f70f06108a22dc2210aa9115e0498400813b027407e442f806610ba0e0c3e303810ece1d9845708c2116c343445788ae1a223e8c16d0fa208b2308c611139626640c788d28c23184443f819d12cd1f462c084248f9f00e401780dc8c93192407f4573865615ca3e4c3e50cf11f061f1868288ab189416288bc87670ecc22a86688f7f00dc38347b980c2060a2acc1570ab11ed60ff8b3703b91ea621c86608d930214364443386260ab421947a581160ca43d443ad91b20eb446a87a511ad1ec61d083f48f5b01d402147a985c22bba09ac13501751e961ba80d911b5156614085588f0f01e419b46c98d9201221d6c0c711ad099613285510759150e0f884ed0a85189631288b50572294a312c2ad0566231230ac19f03322652309c62304a6184a2f8c62504a618521abc3570be11bde12486f681cb13240724681807a0a8a335c4c9098e1e1c335838102da1a023c3c4c9098e132c1be83850f0d1c6e1ba83710e35133e38884cf0fe51e8e26382310f951e761cd81f28def090c09880fe8bf317e437b479b8df205da308c191032e21c22ddc2530c2106de2dd879d036e1e6c2dd879d036e21823cec5bb033606740c888728f37065442e4797810a1e5601880488f270b0c53142a1801e005c15046b781561adc48a479182ce191a1afc34b07020d7a294c3d9071614a2354c4b70982111a0dbc197033e06744ae41b38d5206dc41681b3106106de0da81b710c11e3e24c844a8ab7156c42546a9905e217c0dc888085331aa41f94173891a0a640b9478d83ba01fc02a478589921e123c5c6c110220ae43fd478980ee01d43d34449979e11223c3c16d0ce1074e01e81d3054118060b681690c011e160e481768f071284113477f8992131c23d466b8992132c0b6866a8e5f01dc39744cf86ea0dcc3fb449d8996093c24e4441844211020b7c16f099d1df60d382428ef721a415e8988886f003c21b4777891a083a386c1330e1916ee3bb85bb10dd1dde3bb8193031e25ca3bbc965033226923bac017001e092c373476f87a60f6c07e476b8a0214140ed476780760492101c2030e451d963b2898113c206344da47658eca066c0c8899c8ecb25a40ca895e8ebf022c20647598a220e340f942fd826e0bf400a80ba8eab1d643aa45f382da05a42f9475988ba118c34347558d121164345475188ca1a223a5c01b009d1d260ae84dc8e8b0e8407e427984f20c6415447418036010a39fc13701451cee19286dc82fb00f400c829102f905d6017817b02ea12340c04739882a11ac10741ff82be07fc0c1473783fa2e4c544455d840e0622267c55d099d05f601e817c86070cac18146e38dc6027c00c4735888610f450b457b834a06a207dc12701f514fe04f857a8803007429f42e385c6021c2008a9489d313a428d4733849607d2276c3dd09d9108654e84208e6321d4221889a835b0f740d640f587ae03d238ec48d0e3914de1ea85368e5f0b1401080428e5b084c108806a8e570f1411f472782ce06840ea472585060752391c08b16510e3e1c7856a8dfb15b445a86fd11991c8625a84b7014d040e1a8835502051c7e18080028e3b105c0b8820e8e2f049c0814715934e063c44b471385fe000a079c01901e61b8a34cc2530d322cc2387c50912ed08ee0d0823a8e1b04e40fa470b932623e40dc89f486af094c2f740f581ea0d5a37cc4c102b61be2270c01309c11c1e13e80188e0b0e3c0a9467b87d60f9433d4703913e27740c989b084cf094c13346fd856222f2314c9ff1452142451646198c3218a236fc2530c1916e636f88630b72257a36fc6fd0dbd1c064f588af032626ea37ec199031a21d237bc8a313c2064c4da4117822e04ec08146df933a16e4443461984a6186234ec1450d3917e62fc899d032e221a08ac11503a10d5e1ab81c28bf306540cf88748ad30f7c20645558bf2089a2a6c06100be097a22bc4570d1514760fd825e8a1f1bdc2b34397899a14441cb841b88de07ca20cc41908350ff6229844883c7078c2aa43a984a20d341f585690a1d06a631c8147075206a431b41c18a9a0ff20d6c0b1072a07c20d4c0f7049614742618aa3035a06a428541ad87ae03dc0d681c08a3b0f5c07b824b0dbe147237dc20702c51be60c0803d02e91bde2c983aa8bb700dc08b412b8256142a29cc2250a172a8c29c81f4848b09142ed850a8deb0cac17e46f394f2138a376c4f502fd1bae20a817884cb083413246e7844a03fa372c32b0db91b8e0fa82258446089400c46e195a22d7a36fc1af065606a41f946dd84fa0bf2368c3dd0da1) (ReplayFast.packedGroup 6 0x76a207c3cd081d1ade0d387748ccf12c4333467d802e19f22f3c2d705c204921e5c3c50cf20f2c2f342218442185a29dc29502a5137e0ec84df05d50f061e0853a8abf093c2af46b389ca207a34ac0cd0d291a8e38683f28ce311ec3e5465d840a06da107c5c50822219a0aac15505be083a310c97d113e06644ee45d58c360a9c2f84599850612a40ea45978a0a077a06ec0dd025202ea1cfc2db073d13160d3864289831c544bb448b832e268a0b2c4c502ca29da234c493090510462e28879031a222a1b7c4690cb909ae20885970b320dbc13585d50e4e122a053c4c1014d17763598670881f0a2c20745bb8b761882286c5dd0a19097e07f825f026303fc0988aa2837b06f441b409b8252026a305c0690d451796030806309350b1e2f282c70d6e295c15a8a508bcb17943058a53056e293a35bc2c1055e2992349c8ad147e0ae452246438f1a075a144c289050e19c2320ca4113a6120452445c387da138c514456d89ca1c4a0dec5c311ed013602681bc874b0e9446140eb8dfa15b432180ea8c6b223c4f782b913d9170e16782b911e914a629485c28b6f16dc43a45d18a261e1a2e7c5cf087a10fc50c45cf935610ec4db45c39426190444f45b793560ae44d745b38b66170c435819312dd16ce4d1869312c51686435898f0572262a2c4c87b137e0ae44e1420984122c322a1c01d00360eb2298c883119e120446040eb8ada03aa077c0ef01860ab407144d18b4213442e8889c8a5314a444e82b5113514a615e86348a330ddc50c451788d6166a271c3eb0f9113462e782ad1131119e248863c870b119c0a486eb0709119e268863886c3127c1b044638e76077a058c0b1049202bc11181a715461bdc04e445d85c211ea215c19313a90f4653b81a70b650cde03c8336836b01bc0da43c188e214620e0c3c103810f26288879c871711ac2db41038206150a14cc13905310bf619582fc870b04d459e42f394fa142a09ac64505e618e423383c9026a1b5c379435f89ea13e40eb42f3829204d216cc0f70a1505e6231866e826b05e409a846705b2114c322838b0a520a4c06682f285b31174215864508a618c42f1853105b104d609a838509c50b6632386df0d6d05e6322846702f20d7c16c83d086bf10ac0bcc64506be0ccc0bc42d985260d4428b85890aed05e616c84670526114c1c5852902f202a43c8435f84aa09d431885e301560d7a16cc639070a0b62322c4630c750e161c2863888bb117431e461d8c8a094c30e484981160d0a418c71d0306112a417ca770b830e4c0f883930b8202ba33bc3e50ced128e25784a28d771aec0eb482d80fa076a1e8c3d1078a179a375c3d10bc51b7e0b382850dd5119e233862e8d8f093c2c0442b879a10aa28fc3c90a3e1b1a0bfc3cd079219b20bcc17902fe12fc36f449380c2124a36bc2930dad1aee35d81da8df3130437c820e9053018c033814e8d7f0be435f467787d619da412c10712b5208e26584c509de07c240fc1ab09fa1312099c3f3026606ba40dc1d70fd6076a3b3c76703e1205e01e82ec8aa32cc42a88b528dbf1404092465f87d6197a30dc6df0c35204e53b81f0901f01845484809820e14b208bc3dd0a5607c41aa811686130c244048307060a239a404ca05061a23aa184c8ed14360c245034807924a24740cc884e8abf0f7429581f102a60d541a987170abe0a7a029c05303ad200e00981a70e2d187e044861e9003284c4d8844314591ffe189813e8feb063434d47b9831e247a2b5c759071a12d42b54421891a1272188c3111271103e2078420852f0a5c494479386ea26c237dc6fb12f11e1e266810a8ea325e44af86fb8886260a354c37712911a4e0cc887a8bb70c4449b455f8076176a25ec35114f9128e26084b7097a130c22686fb0d5108a62af822909461a4a29dc47105260e440f984f509ee14ea376c4710dda11c4390c1f3096605e234ac08301ae1e540a94519896612d41c88518882f105c0ab820e8cd31f2c331c66908c6119c33146698ea219a2305c2b10f25179652d8a67055a29ca04fc157005e027c3dc446d849203fa234c20d0c1510ae1e885e48703279c1ba89e486db09dc1b6431186220ddc1b98a3c862328fc1ba8a46813f183c188809e86db0c8458043118c1e00bc188409f813e055c017817b082a05d2053c4bf014d0c460ab846c813f027c307429786ea27ea04fc1570fe2031416e815705be060c1038069166e1fd4017842b052e1b74223809f06220354066872107fe23bc1838a1c86231b7418886950526107421c82ab0d0a0fdc3ff87870b060db423483810c611ffe06a87fd93b20dd449247f986ea24ca188c313062e0c44530409f818a027c06987f8813f1c8404f80d50ff30b74559892d0fe728441ba8a22813f055c017809f0fe51fd63fa80d50fef03144984337862e0cda3fac2dd0fea035450b47f586ea035451547f3852e05ea3f8c02f02f50d16241806906891fb6096840c8fd700d40bd468594f21a141be86748c93018c02f83f28c8f0f3c0558646821319240844425881e05b42124247848e03fa3dcc7b900911cd65198735136914e629c82588fcf0c8409f4345811a0d123f0c37106e624d228bc3930a2d109622c84248bc3020c00445df92fa27740c689b08833177c12985e0814f029c20c413587920f442f440b38142))))) (q (q (q (ReplayFast.packedGroup 6 0x148c56881b30159004601b807d000a0b7402440058402001400886f4800b1b944d4832b017a24040da894d0126047447189b100fa015408283ef0a7a001417f83a101da016c08d84010379079e2028342837b24840628874836b26c40de81e713660474471810d0a7d04764d880bd120206d443a806f13560af43a08239129a041c22b811d009609044d4423983ce26cc1da8a87009506d64d8823903690826164862e8367024449080930479012e12b804b136206cc4d586e5041106d60628920836706cc4d7404b935e06cc06b887504ae26bc4d5804b13660ddc0c2404b817a01cc02589ab04ce09f4201830307e206d2131c3350c5d095e4d7830d135106d61d0894d023b02f448081070126148429180050b7a0474076411f864a102c1a1411d817a2404083807d023e04744d989a7065616742ba81b484830e8417d423d825e25320dac99b036a2672068c541047902f605e892101a226c411cc37513550876195805c84130dc44d942019366079e4d58371136106f64d58375124106ee168862e830b0324490408b85da18ba03ec08b135e01f4471818503670c1c4d64185811626bc031830d0dba26a20b5c137063d050e13a8360827328c428c893281df1114103818481c710442d940c38622176a05cc47b0cd102661c2863e812f0e841f6401582ee1d84001c16d0005001e22a862e800705a43034001802204e4020862f002204e42738015002e050c00387dd0412000c0718707018603bc15787a50001001e0a1862f002204e425c84b1002a005c04c80070e0e038c22880ef01860ac404b4099802204e40a1862f09ce02e404c826d0005026604c84b90962004400a80170e0e038c22880ef0186065404bc2af012e0edc000414389ca005c57581831756000a09cc4e70092018c55c856c824304e410041178a221652084c4cd0db503f62668120813b08740dd406d86e20ddc4a34059872a01b402c878706a2027411c846f084613d427b84f90e1a035408b8285052a0e8c41783cb01fa190c0ac86de81fb0fb407e84e30482098c0bb825902120d5c0b581430b2104260bb898507f617ea04ec35100b20d540368717072a1e1c25f83590366157c04e80c701aa203c12b882907720e8c0d883ed03ce059c0ea81ff0e96123c08484e3037a1a4a0f3c82907720e8c1f684e3101e095c0f385e1037a1a4c48288ad11e220244a841bd8c3610642dd838311fa20940de426785721c9a0f3c99111fe25c447089851296263403c811d03ce169418986e083670d4402c83ed00da1e1c0bb825901fa06cc0b6861b0cbe26120d9c3510f0e0e5402c806d01fa027406a817707da05b4271899310da0af44c640fd84b2085c1f686770c2609a44f4406d80b20d541a884c3097e01b40d982490256037c09380fd07ba1b44133829f00d21c54135429f897e12d4237844684d70e543c38351096a01641a984bf06921a5414f8437007a060c17983fd0c5e0d1c1358678868f0e0c2d942f38c5a16cc1c1867e84cf1a743a5857b0fa506ce0368059072a130c25f81a9101e1d2c1a3825f09f2141411c815306ca01641ca87870d2a0cf41a8828504ce06ca134c6050cb1099e1a884e302ee085c1f6826713e2224416789f484cf099c30188c703322642133c70b041a0e0c32b41b382ee085c1f6865f0c5a05b4134814392e2067c436406d80b20e54247806d02120d4c1a884c3047211bc27c870d052a29dc5b883bd05e6142c37388030351042628f862a813b0e541aa84b50216037427b869480db0e5402c82ab067a0d4c3c3835516e2155c05d814f0da20a7c018803d01ba0e642a48445082201b431a818d0b1101b62d0877b059e0ad4433405986a21e1c1ec870500b22a1c1ef84b5072a14440858759094a0a140a48143013a0d540638453072e130c25f84bb09960d6403686eb0e2a182c2ac81ff03aa04240d982670bf6116c311426784ce094c2eb856e836707542f7860d06d206ca02cc4b5072e12fc2e9843500b201a419486ce886b0e5c21b4369886a16c41b481bd057a23ca2d8c955057a25621b4c5b1057a24f41b489088b6325141b4890e886b0b3c15c81bd12ae24fc48583698b4a10d411e426b85f209ac19d426982da109c2d8836904d2194a3c3c395096a12fc235844d06aa130c25d84cb03e61c3427a85590e71129604184a48eeb0da413347278a86010a380c9bf06e6248a37bc7010dee067c0cb899e8def22240ca88768bf705b40b485fa8d7f07740ef81f70bb119564f389b9032622aa2ffc4f909ea085c5a686e903b9172e23587768b8f0e1433d45c5878a1afa0d6c395035a12d408c44118dee17142e3818d0b9610422e3c86706ea211a2e2c5c50332064c2e343f58bfe083432a42d985b20fd237bc6f706ea246c3dc884c87030e0449343118fc20c420e5c1cb042d17f62fe898713d6066445745fd8e4e22240ce896a84d309a42fe47278336067c4324341890602341a0471580d22e4a389c195111d16b60ff866103a904ae09585ac8e1b04f40a984b509ee07ca37ec06116cd1bde208896c86430c8c1908a148c070cd430146f38652126a375c32f08a1048623581208c0b083430243af841a0eba321c6430c3e077a231c3a308c50a460928291015d05ce25f817314ed1b7e41686ba813b12f404e838e890f104c24346d7821a) (ReplayFast.packedGroup 6 0x1a9401f87cb08e610e43de805f0326001202fc01d0f3201d407787e70f9900fe00e819f0f31007603f801d0992131c23d801d00be00fc36486c080bf12ac253805f011a113202fc0b5003a132426384770ff6017c1948a88816b00fc00e862f0992131c05a847707661b043cb87e90ff60abc40e80db0f9502d604686ca80070e14001403f803a18bc26484cb0efe0a6c01f80b50309007e010801f0e9906ce0d980b5816a0b2c35740b585620afc355408d803a1dfa03fc01d0992131c331405f8c5e13242658811055a0a6c3f4401d803a2d2c0fd84af09fe131c11887b70c3e03fc1c28618803b09c400e807700be1a9203bc0c505ce1c243de83750f8d017e0a3826f04e20aac27e84c9095e13fc27984cb09f6017c3a3878502ee193412380b50db206c407d826b0a5a041c394405f829a09c400e84c7099619ac3e3839f05c21eec3de87c3062601dc0c7813f0f52001200ec2ab070a0074042808d00fe052c17882ed06f6017c26484ab094e13fc26384fb0f460d5c3da81ab889a1d5202fc285099605fc03f808d010a018c02f84c9098e084c1b08003002a1a5c366874f0eae19d43aa8741062610e4290857905520d3c2be401d86ee0e1400e8015042206ac10c84990d9506ae1c28015042213f426384ad068e0624365832d065e05340d5867b10410d1e1c284ab094e11341a3401d86ee0e1427e84c90956129c26384ad0eaa1134365801d06520cb4197814d035619ec402880d06fe1d7404f881701c90dfe26484c70996067418286bd0fca0b7440c816d0bb9007626384c90eaa1b2c1bb8385003a084424c4377870a0dda1b7c4c70bd9086626484c706dd007626484ab094e131c5c18bbd0432005400e875486ef1c545a684c90956129c263806b003a0dbe3aa834686d3131c2e3436189921cb40bb4357898e08c426481770be61d1a00ac4c9098e00521a3c4c7092a1a2c413431b87b6139c18d411d823a260a094c3cf02510d0e3ba850c867f0dc43544335892e1b8a199c249101e20a4319812a8663135426b88cc8637092c34f404986360122192c2bd0c5d0c8e503842d12f50a46220864e82c3183c0b0417382e60a440f8426d872a02a207ec0fd09ea1ce2079c26d01e50c761ce80a886370c6c0c9819f13890c6e24589f68623019405d42e381060b8a17fc2b50c5d0b8e1718a2f05fe035c51542ff86e61fda171ca170f2a283417f8a2505c60c0e157862e85c70b8c51542ff8f2a0a7450642fb84ea1fc2179c45505d618ba16ac4e904590b46517843f14290a7e266846b07910a76156862e850f0e6c054427d813e001213acb6503bd09ce00c82250ef90346068806084db1adc0d4426b8dde1bc4283403182a600c44094267825a2432054c22f0151095e0ab87ea849b0ddc49d422b873218ba003c33d000d07be214882280971844330804a81d703ac317416183fe19840eb40bd83160584102846c81630dfc31740a9829a02c43188513049a02a408584b504b6152c31c40b1849a095c05485131532114c08584b50ba2151409e81250a6e141427183ed04ce18bc23881ef019a14dc05e816702ee19f4058863b0c2e104c11542678a8a14dc1f684e30556099c19e826b04da0b2416088c684db295416788b684d7151429b85c2849b09ac2898a990c7611c431784a5029a0932135c28504ae02a4212816d0d85093619e8528848f093413981bf048d099e066813c84b70efc092817e817b02f44bf818f1141095e2e8863c83df081433082728153051c05480ab0bc502a63188513021612d4054852b0b9a138c0f78636848321544658377117908f62fa889c80e3136c03c8071106908ee266841a828702ac0b6822d0fa2050c2b142398ae215fc12d820b02ce0cc411d81d6836b14440da42298c1e16b2100c4150b95079e16f859883c30a1c317400189ca000438f41bd9206136448741b58a2616ea0d9c6c1030b1fec15987e882df1344317413387c60eea094c0ab0451047e08f831b0646298208fca5f063a29b208ec70f12fd03d6215889681db173c39a4023804614ba068c18f0df503261be86b080fb22940c989e280c31cc4452405b8c7617dc02d816f0c8a016e10b836f02ee000c11889688097012c02d88d30332266202dc19f033621c2025c9f9112a06744ba404990f61c4c466401d80c207f42244005803a04a44d5804b13620dc44d9805b000a0c7c4d740058092001202dc9ab009626c41b889b3009210144d78005800a26b418289a9060e1cec471404b81920072024c01d019226ac0a4801d02520014051812f00920f5c0d7404993620dc41f689b2803b24844d5807d003a26bc1bb89b3064e079a00ec005135a26ac183830511c626a401b83ff129a007403b887501ae1e4a00ec333017a24044d583751362035c43a85b7003a010c0688520802304cc1f64005800a01f408f89af135600140c28313000a00444d4804910ea1cbc292807700fa0ddc4d9840307e215cc4a681e102362c0a024c0d70009004600888e30096001419282d50fad004613e8005006e0044024839305450126002801105b601f402b871d0f7e1b7401b807d00aa0cac07a85a8802300dc03e805500ae09f4002876d053a18942108011135e0c94204833e802301f401b805504fa0a741ac80bd1202004443a801d020a26ac15c80770086)) (q (ReplayFast.packedGroup 6 0x124424385a30b9104061e282f90e5609542b38aab04f609842428489093e12840d0833b044e037c0b3810116aa014a13ec8d1074a216a13cc293067909c6077815d03e109be31e84590c7509ae3c180cf0ad5081e103863c84cf08e451240438556010a08fc2ab023d094e15b862e848f0acc3174239857218ba118c2c50c5d086615f862e84270b343174211857618ba103c45f0c5d080e232862e83f70b0c31741d1859e18ba0e1c2d30c5d06ce153862e835f0e0c31741ab87420c020cbc1c30c6d06160d7863682f30ed431b4165876218da07cc0f90c6d03de07b863682c70f5c31b415d87aa18da0a0c3d30c6d01c6105807081930f1c064412b849204aa09fc0ab0b0d01b60a0806d027e1592036c43b00d9050619f856506e629a209fc70106e610f4533413585d20b1c31740eb85de03aa08fc38507110456248868681df0d4431b40e9850603c417d40e58c12083432d40b9862a0c6408f40b78a02165a001c003022902d60018164813b000c2ac408d80061d22045c00309e101fe001816280f3000c0e8407780060a0202fc00302b9016e0018506807f096406185bb0be20f842cf40298b760a4200fc253047100760b4820d013a15c2001c00301aa13cc27d801d0052007c1bd800309fa132427f84c70996016c3dd814900ee03343e5826b0c960d6c0bc401d8052007400184c9098e0b7c365875501aa1f2a014c00300522acc26484c70efe198c317801f0992131c26587e9070e0a22014c01d0c5e007c26484c70efe1b2c1d987fb056a204200fc00301aa000c06b87c6803b007406a8002803b007c01487cb003a1e6400184c90956129c2638755007e113202dc0290f9600743cc80030f8e19ac0ca827d0e8d00a603b8002803f007c001805b0f7a1f0c3178029055a1eea02dc0870fb1007e00f87c300b618bc02f82b70f79017e02d84c9098e19c202dc00300b601dc3e5405b803a1e6400184c9098e016c16e87bb032a001404f8747083e04d4344405b803a1e6400f800309fa13cc206808304ce081c0ca8004803f000c26484ab094e131c00f82e50f9606ac001801f05ca1f2c00e8799007f027c0cd8746803f132426380b8802b0b043174003802a000c00f84c9098e00fc02d805f0d361a9404686c108f601e414280d905d501e6264867d09961a04355405f899219f40c987790872017c3b8872f0a4215e4219877280bf1324265868080b700742648003007e19f400a801f09961e9c350878900b61a043cf405b887200743ff87a0807f00fc02d807f0d2d016e0cc87f4807f0074350803f0e850056001801d0992131c23987550d821ecc0c987808007007426484c7000611cc3aa818b0d821ecc02f801d099213fc27d8157016d000e264807902ee000c2f98696800703a402d807900060054045405b803e132426382ab08f61e2a00ac05b088a0e1400a405b8c5e131c264805b02ee12ac253844705b606643ad84c709960534342408b899201e40bb800301d210e400f808b088a02d40a087ee81171e2c04540b5803a007c3c48439016a06643b140b5862e06643a7813f0e9901e600180e90872007c26484c7016a1b04222847b0d8a01e4072869702da0e1434440798d6a07a415586af00f21aac175843306da0dec57f8583066e0c2c1f4858a816b000c05a819901de1d3a05ac00301d2007c05a84450f1618bc17680e500bd02d621c801f099212ac25384c7088e11ec05a82eb02820c4c00e801f0f1210e406c813f0f75050600e8789102a1f9c3f140b5803a13fc27d80e50169000e00f801d09fe13ec3d38141016a007400f87a70282000c3a14141803a132407282570f3e0c3436a40e9803a132427f84fb01d200740a086a1033a1d0a072c03d01c905060cf801d099213fc27d819b01d21a5a05ac1ff03ad007e05a801f040e2cb200fc01f08a6132425584a7098e111c3aa40b5803e114c26484ab094e131c0d5407f83261cf201fc18f0ed1000e26484c7000500a626484cb0535007e00f80290d820b843bf4029803e0074014803f05c201fa01fc01f0efe03643e54029803e00fc26484c708ba1d8200fc029087200fc05a82ab02821a5c3b0874f0eb60b5c00f83710eba0614290857904f21d4c1ba82fd0dfd061600e87ad0e8505060a081850d5e065c1b886bc832f10143354185803a06140cc87a0830b050400e81990cd610141b887ae8283007435c81990f5502d626484c7016a11ec40e40b58c5e132426580b50d5e0abc14d86aa816b18bc26484cb05920af414d87de80ff06643d94029807e00a400e86c10f66017e0cc8760805313242638472803f007c35580290d2d00fe02f807f007e059c26384cb0462051c09a86750c8e0dba046c01d032e0654350407f811a01fc05a40ef803a132427f84fb01d3055c0ff80b7903605da05ac0b5016e183c3c040b7803a064c3d940b58956129c36580e9089901fe03f84c9098e0b8423980b5099205dc01f801d09fe13ec05b815703fe206a05bc0b7003a12ac25384af09fe131c27d84ad08a20ca4118814d0282080c1f981db099e0a94359836906ea206205ac4c7007e01fc17084cb018e1c64388871b080a1a12046c07f09921abc36082e10c9a1ae41ba869106e22a7c35e407f8c5e1dfc0d9403f807e1eec02fc03d0992132c33e82a2807f007426484c70f32) (q (ReplayFast.packedGroup 6 0x262157c72101310ab60548344835b06b404c42a58152182a150c0a90b75097e054825e853302a441442918152203a145c0a90c3d0a262b58098850f0f0404c42818dda026213cc0a9083109de054853884db0e2c04c426b8ba60262130c0a90c25096605485f0847b02a42ec42378152187211ac0a90e6d08be054854c84370d8c04c42198da2026210bc69f013108460548b4a83e708dc04c41ed846a02620f3c39d0131074e1cd8098837f2a6404c41bd83e602620dcc4d50131067628880988323134c04c417d899a02620b9c391013105be0548258829f02a40a741578152086a0a1c46b013104662378098821702a431340fd8152085a06dc4710131035e26c8098817f046404c409582160262049c4d7013101be1c68098808b02640228391000e07c4487890906ea0dc4488873f11f5011604c8045122606f40378909064a1294421406f8132002c0228913037a241c10480d510850116229800b12120a4410880db121d00e60548298806b026428884910b8a05042b48244804f02a412c860b04960b62005c00b025e026406b892d073a1fca005c09901ae108c0058a25004e183c0028035032a276a01ac0990152035c211839d0016009c3078005023212dc51282170e6e06fc5a68a2704862d5c21e85f113f9009e04c80d700162894211897b033606440a189da80170264005897b01ae11c42118495144e006e0b681148017026406b84710cfa19340bb803504e600640a8815902ae273400d80a90132035c238864d0cfa00d400c8159139a05440bb82730362253c16f8a07142209dc01c80270016154c0f6825913f9009e01380cd120500e604a8093125a02fc481401b815206c406b894f113a16bc4ed8b4d03922d5c47689fd00de006c0f68ba3008500d604c80d7073a288c4a78045007a00d401c889d140e23b4144890300de115a06bc0fd01ae28440dc8261085a086206bc09901fa05cc1ca81d301ae05ba07ec1b9047a001404c817d01fa067433089da833b0264054817d01fa067415780e4833b02640be80fd12f6082c0c68199000a22740c5872482fb25ec0b9817d13b6066406b889c82fb02644bd8173072a06e444e819d047a2894002847503f205f413041b981ae05ce04c80a902e61334084810b09ea13e40dc828301d21afc04c8173021206e4266810b09ea13e4074897b022e288c0d7860081d303a40bb41b9944622741928a1082e7288c5088325113a0a0c5118211064a22741818a0711da1e545128a070952276c2f28475144e0c8c21681b9031a00140c581e715e105c604c8395000e12340b9800f02e208ba133c26b0131089600b8225034e11b2117c249098907661ca8098815f02bc2e0414d81520fd20a3c1690bed02a604c822f0151050e3308004815302641438639028e053404c831d028602a41bd851b069616142c6863d07ca099a0a6c1d90c61051e0ec8147015618c20a3c1470bc5050e04c814703b2145c2cd8453029a0a1c0bf866d0bd219fc1458142829b02640a6851704da0b540b6863a84db02640ec83f702fe166c229851704f1053604c859b08a6145c0ec814d02fe051c13682798aaa19ba136c09903b205340bf80a906f602ac1a585eb05160d7211dc3df07c6058c15241f7898606120f7c3e50d0507760c4800483b309b404c407f8132062403f84bf0d1d060607b873280cb06240c38065101505f604c8ab7030603f4150415d926628c41b98a2c827b043c31340cb8a12277a02fc84f06ea226a01dc89712ee06644ea403388b2184a003c09909ee00cc54c815d07b2025c0f984cd096612dc25a83dd0a0a1404054800700be0f040c0803b0a6608ac270800902fa027c06585e5050200fa02fc0970be605dc09e8217077e14141a683eb12e2143c585826901be09440fa805e827b0fac4cb4033813213dc09e83c1006602a411d845307ba0f64407882902ee085c1df85f309361184134811512e900ce1ee83d90066001c1b280d5013202a4414884905e500ce04c84f7027a0f041ee83d90a0a1404054810b096a00cc1b382df01ba1934231413d82ba0f6404b813d067a098c1f081af14e104f61ec863880bf11642f840078132001c019815d07b2141428080a9027a118c04c850509de02a4326817b00be10dc0ab815905021334269809703b21dac5a68737017600fa0ecc43103b20bc209ec09909ee1404282803301520f6409e84b703e610b4231413d813200cc1e083d904f20d9c09e80d5045504f604c84d303dd00ce04c81250a0a14042a2813d0b5602a4019842f007611a413a84dd03bd00ee04c83c1067900ce156813c805b034c1154007813202a43b385010a0a001c14a813d005a00e401980b703ba07dc24182f2800f1d9c1ec803b027a00b4003403b81321d9c280803d0a0a00dc0ee80b703ee02a45a540078076001a018c275006104c62618131097a2a8a158c2a90ae502be1c9835314ee02bc29d4247913e28241238a12855f06cc50842ad819a0bca155c22b085a0bca153c28101de017a07cc01901f20a9a154c065155d099e0d9837884a7206c0ab835e8433099c10c82531139099e13388a2854f061437a8196854b03dc0cb42919086244c10c8908851323b44a7810712050a060098223154e0564098874484f7074444d4261940e22741238a1082670f0c1be813284ab) (ReplayFast.packedGroup 6 0xec08185b90bf2036c023864d0622126a023c00501ea018412c404180520094097801b008203a401d824903ea130c25b80a1017e02ec06e80db056602342dc4029804a04bc152822f016605bc2ce8242804b006c01d802508fe0014381805f03261ff2012c02502061252012c01b007600140f68029004a18a4023805e804b01540338063005203a410e801b064e0cac17882f301b6009404b814f030203dc0b181f6804b0924020819d012a12dc23681f500ba085c003802480bb00ec0364055805200ec074821d0492006c0208055033a07cc04a80db096e11b40fa81a5024e0ce403582f300ba1ec40b2821700db07142dc405d859609ac012c0250edd0156014803b000a07b400d800900be0174023c07d0326032a014c03b01d20874002801b05660ad404486e908da12dc04a819d00120fcc02f80bf031e036c08e81c9056a0acc374846d096e088c04a82b90f9e05ea00dc0e900520acc15a808505761ba400d80c5043a11b425b8223012a02fc15c80db0fe1006e062801a805f06fc07684f704b21a340cb401b80520acc15a823d039a073c01580850dd20aec08182350076006c25480bf00da12dc236401b81d200a40e4828100520724081823505660aec15a823d039a073c015811d00360572015c2a90f62067408b81410ccd00a6023819d01d200bc17282df01b600a401580b703aa1fb420680830cca015403c80c503d901e603c8573061101e601d80050206069412c826102da1bea02ac2a5024100ae03d802b02920152023c0e9005e036c229810901d200bc16f8007019a054a017c02900761d92014c079017e12cc0148ab3010e05d40ac80de8053040c03c81bf026a07cc005800909ee00bc0b380e9008e037c0d0815902f602bc14780f900520fe424a815a81f307cc02b81bf09f202fc25a84f7020600ec0d280f9092a0b0c04b80ed0f82044409c40df83e6008400480bf096e06fc27c84f502061aec24a81ad02fe0dc40ad824308da037c1d480f682b707cc0bf81b5161501e601780e901b60b7c0bd807909ea13e40ce827500f603a406d845300aa0864084c17f031501e601780e901b605ec0ac82df021206140a480790a02141435d407981d20b9401782df030a025425880db02f605640ad80790fda103406281dd0f6208dc1218179061108de0b7821d815207b614b89fe83bb0cac1844185812a12d412d80e901b6114c0c54109808e03a608180e903de07cc23a848d059d03a613d800b056e040c0c280e908ea10b401d85b881d307cc074403b83ba07fc0f6803b02fa042404a825706bd00ee0ee81ed03fe061c102860f0aba0194007835f044a06fc10e803b02ae25f44ff828302da036c130421d93b225e44fd819902da226c130820981b60a0a01dc7f9041225dc01d816d05aa0a0a104c49104b107b615982b50f8907760ff822902fa042404a84f509f21ed4129418b8aaa18ea0c2c209048d03c615a80f0820705f40f68119012a06740f740ff85fe0c0c192800b13ae2acc4434061800a01f403084430b69004604b821d001206fc05f84f709f212d425b803901fe00440c28067020619cc1be83a68223123c17a81ef043a277c088800503161942088c195032628bc45082df060a282a02bc1ef043a015c08881dd0c920b041588a2083bb125451841118042015c0f7821d00120dd431e8443000a01d60f7821d03120aa4032892e80af00841b88008804307bc4ec8057001608742498021142e06540ee40218aee285410e811109261bcc50c81e906420b9416b889b140601d41f38020843b04640f6411189261bcc3398a18804300841b585210085015e0f780090c720fe450a8649012e0174158829902c6283c183830511d2280c02b8051022204341388185096a09fc05f80db054507be00480e9067a002c10982e3094a002419e800b05fe005450140e980120b1c0f74009801207b408c821d01d207be19e800a81d305f404a84f909ea07b408c810903de277414180e912fa077c0b68268843b00240f6811902fa025415a82ad001607bc078c08501e20a0c15c41ef846e284a0abc7030c1e1882004c1ef145219241548157058228b400489cf043a120450e42d581b60452004c9dd0316001400487030bbe065401781591456036c0bd41ef85aa07ba004c7030012177a16ac49507be2004102862885a706cc50942c1855214d213dc23704f6284a11cca190a1227ea11bc2ff0472227a04dc0070135082611b889b0412280a11bc303064a2262095c16f045e0a942ce847f02561b5c16041b5837e06d412c823706fa28b4509843b145501b60b7806c859f020c0ce81f3012a12940048514859b0b3c16681d105fe229a167c8a914760c9452142cd915608e451e429d859a28f4521829d14710b361668a3b060628da166c01505fe28d2036c0c304b201b42cf42cb833a1d7a164c19d06790b1e0e882ff113504f626f81d4815302a409e4033815200ca029c0a900a50406054810081cb02a4072403f815200fa014c0a900510b1605485d4858702a419a409986360262160c0a906650afe1988098853f0a7c04c42bd879202620dac1b501310aee054851c8403080404c42b9815217fa02cc0990152016208bc117013109a60548268856f02a41a041cb8152072a15ac0a90e290ace0548b4c825702a409541098212)))) (q (q (ReplayFast.packedGroup 6 0x62415580e2802701bc1158037051100360b78005001a004c0138173000e00b401d815303e20b5c10d402d82e615dc0614027801a0cf4009c16f00de101404d80c2801b05bc006806f029600bc009800305e500360b781d901360034001802f05990036003812501de025c0614005800a13dc0068023800600540a94005859213d427c801109ee00a4006822b000a03c4141803080330324318400b90ee08244dd4003800e00540f8829506aa0a3400c80030516057c0ac8039005e038a001c28d002a09c400381f1096a004414a8355052600640208151036200e4017834906b20a14004800b006613d40de8453000605bc01183df025a025c3d880a507ee0524034830f056a1cec0c481d502ce01241c0802703d207944de402780e2002432a811f0b1e0dac0138427005a046c07080e7007a2142013c5eb022a03844a94023800e07c425a8009007205bc27a81bd08a609c402480c28007001c0f884f50a0609c40088355003206ac0a881b1007200bc26184bb06b2002411980bd0d4e1b9c1e881310576009c0018105017200f4011400b8082001c00a81f1002200e426182710526002416b847904360a2427c800b0926097c01f4033851a0054138800703e212d40088295052601040d58039005e130c25f84bb06920d641428009008e011401984f90492093c0de816f0e76114c26d85430086149c12e80490c82047c06183f7012d012612c8261089e0f1454e40338012085c02d816103ae04ac36f80f30052059c37b825904c200cc1108546808f001c33080b505e2071c014805a808b0a3400a8271000e07c4008829506aa0a4c0d5802f0976002402283ff0e76044c1398149027612740b08277012e00a413e86f700660962022c28d002a09c400381f100220a541aa8019008206ac01c802f04ea092412780fb008a011c2ad83750a61011e4208833020e2162022c16f04f21904453837510a1010600484948047010442288391122008c442404180820eb4022883f107620f4039812303c50106020837304810106425884d004620aa01ec4db0a86010c29085230a9e16f4568804f075a02b404888dd11be07ac0d1402d8b4e164c1e283aa800b00b4002403b8182001201cc0c7000900de0698004805f0354002402b81b20012014c1b9000900960c880048043035c002400d81260012004c005019e001400481190286009421b80d7001a001c0f8802110250096002800901ae003400380cf02a50036002800d0012046406a814301ae0a6c1794015819e0012006c00902320cf4002800d019e05243ed80810029003600280090286035c08c829b042a031c31881e10162293c1268a588013001406c817d037a0674004800d05320a4424c883102fa06f40ce80090016003414882990f1d00360a2813b001a0ad41088bcf03fa112a006c17d037a002427a800d04da002a006c005019e00240be80c7001a043402880a7089900360be81bd09f2002427a81db03fe113420a800502fa06f427c800909ea076c0ff81df04ea04ec06a819d02f600f409a82ef08961bf439140098022001406a800d05e205f40de819d0926001406a800d05de00240be81bd09d6128c03b84f504da060c00782a2801b05f40de819d09d600341dc86fd065201fc225400d82fa00140de819d01fa03540128029029a18e41be81bd01fa13ac27a8049005607ec0dd819b001a22d443586f909c20272015c005037a13ac27a82bf0462185452d84e10f360272014c0fd004a18c431c837d14e6067c4624025804a00a44f981c3111900a60e882131125009644789ef037627da010c03700b1005602c838e8023042c00881490c7217dc00d83f703b2004427680ef01fa0f840b4809712e227d40bb8287035d004608585f702d20ebc2f1400d82ee09a42f9820310dd002e27c84f503fe094c0fc8b3700a50026596844a800b00140f38009067a002c13186388013074c002c00d002a00140f980db02ee00441728021020617cc0ab85b912f201941ba8806800b00540108011001a002400280db05ca05dc2f9897906ea0dc4403816b12fd00160048011037e02fc27c84b7004a0dc4014800500560c9c01c831f0d4604dc10e402b8042040c00682d101ca277a014c009004a0dc41ba8074804b02fc25b81bf09f213d4081800d004a03940148189030e08142ae87d50552105c11c8a3f0066285a014c025000a065450b40258042276200ac01503dd008600680fc802b005400680fd0206008401281b301c9009607f89dc8043004450a8a13033a025425a837307d624ac203812f032d00562028011820600440f78011001a03f400a89dd05a6039200ac00b00220bfc00a8a0303e6004400584a504f5004600680fd002207cc06d81770c7605b44b4810b003708342fb40118016003407e80090036036c0df80bf0d5a0bc402b802109ea12cc0aa82f506e2027c5b0849501da03944ef801113c5006e00d800d02ee03f431d816d12fe25a415482c101ca06243a8401b801a05dc00483f90c020dc44bc4013859a1e5414e400d807603a400d8025001a019c15a80bb0b7217e406d864c801b00a400d803b020601040238235001a001426080d104b10036081802501d2011c15980bb001a004c10880a3046a0104014812f0076072c0e3817b0056036c0174047808200a4012801b01d2) (ReplayFast.packedGroup 4 0x191c07b85e2800f000c003800d083a09bc0be82bd003218e2006c003000e18c431d800d040e125431e846703ce0a040258ab301920f3401a8638801b000c31d8631053e032431c4007802202a40088251000e0af425b817d001a11b405e81a5005e08440db400d801a001c15e817d03a603f40178003036e061c0078017054603aa008c00d000e0af40be8011130e05b400f89bb031a27ac11a8012803f1574009c1151495004615e817d08fe00bc32e85fc801b000c003819d03a60abc14281490c6204a42f140078006001c0bf86390216003431d8011035217dc11080a904c90046085848d04021ddc1278467097e007c122823b0c2d0036001817f0aa9001e31c80030c6204fc2f140058c62000e0018005005600540f840058056001a001c003000a12d40ec81bc800700840038025001a139c0098011049202bc0078225034e000c15381310bce008a001c0030431008e117847f0279004e01080070026002423a4013801a139c00280110d8e05c2006c00d0012004c12c849103b20054003827102a6070400181ae80270034150806f07b2008c00682a104ce005400682a10026002403782c507b2054c0178149002211d40408229085a0adc107401380120034150806f01360f64002840d0fda004c00a82710f6201a4108802f08ea)) (q (ReplayFast.packedGroup 3 0x123404c808b0c72058c1318132802b000c00380210c6202ac002843900261234248801b092a005400c86388037124405483430c2d0056001863106fa005448b4019802e022c12481010281004e009863a800b006400285e28033000c2fb81690c6202ac1168561011e042c106804c800b042c00d81470922042c2df8005079a17dc087824b047e007455586d28027000c0098630802f00a4003401388b2103a008c475000d003e08c8006801b036c003c00d0006001c0b3810b0bee08342a886170c62191c23e83cd0bc60bdc1258227043e0072006c003000e059c0858631079a002431e84910d32185c12485c504aa) (q (ReplayFast.packedGroup 1 0x42c00280150026005c0038453091a003421c84910bc6093c0b08003015205bc30b85bf00021a6410581990b02059c0c6800b016d000e00180170c62) (ReplayFast.packedGroup 0 0x3001e0002001c003000e050c000c0010c79000e00480108003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18408 : (runProg 6 (evenMask 217) (s18408,get4 s18408 0) p18408).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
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
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h43 h56 h64 h76 h80 h84 h90 h91 h99 h102 h107 h117 h120 h127
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4357 u27 27) u56 56) u91 91) u120 120)
  have u67 := (R (R (R (R Z4358 u27 27) u56 56) u91 91) u120 120)
  have u5 := (R (R (R (R Z4359 u27 27) u56 56) u91 91) u120 120)
  have u69 := (R (R (R (R Z4360 u27 27) u56 56) u91 91) u120 120)
  have u20 := (R (R (R (R (R Z5099 u27 27) u56 56) u84 84) u91 91) u120 120)
  have u26 := (R (R (R (R (R Z5324 u27 27) u56 56) u90 90) u91 91) u120 120)
  have u38 := (R (R (R (R (R Z5461 u27 27) u56 56) u91 91) u102 102) u120 120)
  have u53 := (R (R (R (R (R Z5503 u27 27) u56 56) u91 91) u117 117) u120 120)
  have u63 := (R (R (R (R (R Z5507 u27 27) u56 56) u91 91) u120 120) u127 127)
  have u54 := (R u62 (R u53 (R u38 Z2780 38) 53) 62)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s18408 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6656,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1169 71),(R Z7738 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2485,Z5292⟩,⟨⟨(R u71 Z364 71),Z6818,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u65 Z1695 65),(R u53 Z2735 53),Z5841⟩,⟨⟨(R Z650 u69 69),(R Z7097 u28 28),(R Z650 u69 69),(R Z650 u69 69)⟩,(R (R (R Z1922 u69 69) u102 102) u117 117),(R u126 Z3207 126),Z6180⟩,⟨⟨(R (R Z943 u3 3) u27 27),(R Z7529 u28 28),(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,(R u43 Z2245 43),Z3689,Z6442⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6702,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z7758 u28 28),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,(R (R Z2581 u54 54) u58 58),(R (R Z5436 u27 27) u91 91)⟩,⟨⟨(R u65 Z427 65),(R Z6845 u28 28),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1762,(R u57 Z2946 57),Z5986⟩,⟨⟨(R u7 Z722 7),(R Z7217 u28 28),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u7 Z1996 7),Z3351,Z6240⟩,⟨⟨Z1023,(R Z7581 u99 99),Z1023,Z1023⟩,Z2295,Z3759,(R Z6506 u99 99)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z6741 u99 99),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1497,Z7783,Z1497,Z1497⟩,Z2629,Z5513⟩,⟨⟨(R u76 Z575 76),Z6870,(R u76 Z575 76),(R u76 Z575 76)⟩,Z1829,(R u121 Z2962 121),Z6022⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R Z7276 u99 99),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,(R (R Z2079 u102 102) u120 120),Z3422,Z6356⟩,⟨⟨Z1105,(R Z7615 u99 99),Z1105,Z1105⟩,(R u62 Z2351 62),Z3859,(R Z6548 u28 28)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6795,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z7822 u99 99),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,Z2680,Z5693⟩,⟨⟨Z603,Z6956,Z603,Z603⟩,Z1861,Z3121,Z6084⟩,⟨⟨(R u65 Z851 65),(R Z7494 u99 99),(R u65 Z851 65),(R u65 Z851 65)⟩,(R Z2161 u58 58),Z3568,Z6394⟩,⟨⟨Z1129,(R Z7695 u28 28),Z1129,Z1129⟩,(R u43 Z2402 43),(R (R Z4953 u27 27) u91 91),(R Z6604 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6672,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1175 71),(R Z7744 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2497,(R (R Z5304 u56 56) u120 120)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z6830,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,(R u38 Z1724 38),(R (R (R u53 Z2743 53) u54 54) u61 61),(R (R Z5860 u56 56) u120 120)⟩,⟨⟨Z661,(R Z7153 u99 99),Z661,Z661⟩,(R u38 Z1931 38),(R u63 Z3231 63),(R Z6194 u28 28)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R Z7547 u99 99),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,(R Z2268 u12 12),Z3713,(R Z6456 u28 28)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6712,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z7763 u28 28),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,Z2589,(R (R Z5441 u27 27) u91 91)⟩,⟨⟨Z440,Z6851,Z440,Z440⟩,(R Z1788 u3 3),(R u121 Z2950 121),Z5996⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z7248 u28 28),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,(R u71 Z2013 71),Z3372,(R Z6254 u28 28)⟩,⟨⟨(R (R Z1072 u69 69) u117 117),(R Z7589 u28 28),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,(R Z2316 u61 61),Z3776,Z6516⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z6751,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u126 Z1535 126),Z7793,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2661,Z5560⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z6876,(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,Z1833,(R u126 (R u121 Z2996 121) 126),Z6036⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z7289,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,Z2083,Z3443,(R Z6364 u28 28)⟩,⟨⟨Z1114,Z7631,Z1114,Z1114⟩,(R u62 (R u38 Z2362 38) 62),Z3873,(R Z6560 u28 28)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z6801,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z7829 u99 99),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,(R Z2687 u56 56),(R (R Z5705 u56 56) u120 120)⟩,⟨⟨Z618,(R (R Z6994 u28 28) u99 99),Z618,Z618⟩,(R Z1865 u99 99),(R (R u62 (R (R (R (R Z3194 u30 30) u54 54) u58 58) u61 61) 62) u64 64),Z6120⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R Z7512 u28 28),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,Z2183,Z3596,Z6406⟩,⟨⟨(R u7 Z1139 7),Z7702,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u63 Z2411 63),(R (R Z5039 u56 56) u120 120),Z6622⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6682,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1210,(R (R Z7749 u28 28) u99 99),Z1210,Z1210⟩,(R u57 (R u53 Z2512 53) 57),(R (R Z5424 u27 27) u91 91)⟩,⟨⟨(R u1 Z389 1),Z6836,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1746,(R u63 (R u53 Z2836 53) 63),Z5962⟩,⟨⟨(R u80 Z689 80),Z7164,(R u80 Z689 80),(R u80 Z689 80)⟩,(R u7 Z1981 7),(R u126 Z3302 126),(R Z6206 u99 99)⟩,⟨⟨(R u20 Z974 20),Z7558,(R u20 Z974 20),(R u20 Z974 20)⟩,Z2282,Z3729,Z6476⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6720,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z7767 u28 28),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,Z2608,(R (R (R (R Z5470 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨(R u76 Z479 76),(R Z6856 u99 99),(R u76 Z479 76),(R u76 Z479 76)⟩,Z1821,(R u121 Z2954 121),(R Z6004 u99 99)⟩,⟨⟨(R u71 Z745 71),(R Z7255 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z2024 u99 99),Z3382,(R Z6268 u99 99)⟩,⟨⟨Z1076,(R Z7593 u28 28),Z1076,Z1076⟩,Z2325,Z3783,Z6524⟩⟩,⟨⟨⟨Z290,Z6755,Z290,Z290⟩,⟨Z1553,(R Z7801 u99 99),Z1553,Z1553⟩,(R Z2665 u99 99),(R (R Z5578 u56 56) u120 120)⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z6881,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,Z1837,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),Z6052⟩,⟨⟨Z811,Z7367,Z811,Z811⟩,(R u121 Z2115 121),Z3519,(R Z6376 u99 99)⟩,⟨⟨Z1119,(R Z7649 u28 28),Z1119,Z1119⟩,(R u62 (R u38 Z2368 38) 62),Z3877,Z6572⟩⟩,⟨⟨⟨(R u7 Z337 7),Z6805,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u80 Z1649 80),Z7843,(R u80 Z1649 80),(R u80 Z1649 80)⟩,Z2706,Z5777⟩,⟨⟨(R Z625 u5 5),Z7006,(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1869 u99 99),(R u126 Z3199 126),(R Z6132 u28 28)⟩,⟨⟨Z897,Z7519,Z897,Z897⟩,(R u43 Z2194 43),Z3615,Z6418⟩,⟨⟨(R u7 Z1146 7),Z7724,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2451 u127 127),(R (R Z5209 u27 27) u91 91),(R Z6636 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6690,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z7753 u28 28) u99 99),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R u121 Z2547 121),(R (R Z5429 u27 27) u91 91)⟩,⟨⟨(R u1 Z405 1),(R Z6840 u28 28),(R u1 Z405 1),(R u1 Z405 1)⟩,Z1758,(R (R (R Z2875 u117 117) u120 120) u127 127),Z5976⟩,⟨⟨Z705,Z7202,Z705,Z705⟩,(R u7 Z1990 7),Z3324,Z6218⟩,⟨⟨(R u20 Z982 20),Z7566,(R u20 Z982 20),(R u20 Z982 20)⟩,(R u76 Z2286 76),Z3738,(R Z6494 u28 28)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6728,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1464,Z7772,Z1464,Z1464⟩,Z2613,(R (R (R (R Z5491 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u27 27),Z6861,(R (R (R Z514 u3 3) u12 12) u27 27),(R (R (R Z514 u3 3) u12 12) u27 27)⟩,Z1825,(R u121 Z2958 121),Z6014⟩,⟨⟨(R u71 Z751 71),Z7262,(R u71 Z751 71),(R u71 Z751 71)⟩,Z2061,Z3388,Z6284⟩,⟨⟨Z1088,Z7601,Z1088,Z1088⟩,Z2344,Z3823,(R Z6536 u28 28)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),(R Z6772 u99 99),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨(R (R Z1601 u91 91) u127 127),Z7812,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,(R u20 Z2670 20),(R (R Z5640 u56 56) u120 120)⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R Z6894 u99 99),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,Z1857,Z3117,(R Z6062 u28 28)⟩,⟨⟨(R u65 Z843 65),Z7388,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2136,Z3550,Z6384⟩,⟨⟨Z1125,(R (R Z7690 u28 28) u99 99),Z1125,Z1125⟩,(R u126 Z2386 126),Z3881,Z6592⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z6811 u99 99),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u1 Z1672 1),(R (R Z2717 u84 84) u120 120),(R (R Z5820 u56 56) u120 120)⟩,⟨⟨Z644,Z7031,Z644,Z644⟩,(R u53 (R u38 Z1879 38) 53),(R u126 Z3203 126),Z6160⟩,⟨⟨(R Z913 u84 84),(R (R Z7524 u28 28) u99 99),(R Z913 u84 84),(R Z913 u84 84)⟩,(R (R u43 Z2210 43) u59 59),Z3642,Z6430⟩,⟨⟨(R u71 Z1161 71),Z7732,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2459,Z5227,(R Z6644 u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6660,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1171 71),(R (R Z7741 u28 28) u99 99),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u80 Z2487 80),(R (R Z5295 u56 56) u120 120)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z6825,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,(R u65 Z1703 65),(R u53 Z2738 53),(R (R Z5844 u56 56) u120 120)⟩,⟨⟨(R Z651 u69 69),(R Z7132 u28 28),(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R Z1923 u69 69) u117 117),(R u126 Z3208 126),Z6184⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R Z7530 u28 28),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,(R u43 Z2247 43),Z3691,Z6444⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6704,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u121 Z1279 121),(R Z7759 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2582 u54 54) u58 58),(R (R Z5437 u27 27) u91 91)⟩,⟨⟨(R u65 Z428 65),(R Z6846 u28 28),(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1763 u102 102),(R u57 Z2947 57),Z5988⟩,⟨⟨(R u7 Z723 7),(R Z7220 u99 99),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u7 Z1997 7),Z3352,Z6244⟩,⟨⟨(R Z1044 u5 5),Z7584,(R Z1044 u5 5),(R Z1044 u5 5)⟩,Z2304,Z3762,(R Z6508 u99 99)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z6743,(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨Z1498,Z7787,Z1498,Z1498⟩,Z2632,Z5524⟩,⟨⟨(R u76 Z576 76),Z6872,(R u76 Z576 76),(R u76 Z576 76)⟩,Z1830,(R u121 Z2963 121),Z6024⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z7277 u99 99),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,(R (R Z2080 u102 102) u120 120),Z3425,Z6358⟩,⟨⟨Z1108,Z7623,Z1108,Z1108⟩,(R u62 Z2354 62),Z3861,(R Z6550 u28 28)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z6796 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1606,(R Z7823 u99 99),Z1606,Z1606⟩,(R u20 Z2681 20),(R (R Z5695 u56 56) u120 120)⟩,⟨⟨Z606,(R Z6961 u28 28),Z606,Z606⟩,Z1862,Z3123,Z6092⟩,⟨⟨(R u65 Z853 65),Z7497,(R u65 Z853 65),(R u65 Z853 65)⟩,Z2164,Z3569,Z6398⟩,⟨⟨(R u7 Z1132 7),(R Z7696 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u63 Z2404 63),(R (R (R (R Z4963 u27 27) u56 56) u91 91) u120 120),Z6610⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z6676,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1182,(R Z7745 u28 28),Z1182,Z1182⟩,(R u80 Z2498 80),(R (R Z5310 u56 56) u120 120)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z6832 u99 99),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,(R u38 Z1729 38),(R (R (R u53 Z2744 53) u54 54) u61 61),(R (R Z5866 u56 56) u120 120)⟩,⟨⟨(R u80 Z679 80),(R Z7154 u99 99),(R u80 Z679 80),(R u80 Z679 80)⟩,(R u38 Z1935 38),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R Z6196 u28 28)⟩,⟨⟨(R (R Z969 u67 67) u91 91),(R Z7548 u99 99),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,Z2279,Z3715,Z6460⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6714,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z7764 u28 28),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,Z2596,(R (R Z5447 u27 27) u91 91)⟩,⟨⟨(R u26 Z459 26),Z6852,(R u26 Z459 26),(R u26 Z459 26)⟩,Z1818,(R u121 Z2951 121),Z5998⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z7250 u28 28) u99 99),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,(R u71 Z2018 71),Z3373,(R Z6256 u28 28)⟩,⟨⟨(R (R Z1073 u69 69) u117 117),(R (R Z7590 u28 28) u99 99),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,(R Z2318 u61 61),Z3778,Z6518⟩⟩,⟨⟨⟨Z247,Z6752,Z247,Z247⟩,⟨(R u126 Z1536 126),Z7796,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R Z2662 u99 99),Z5561⟩,⟨⟨(R u76 Z580 76),Z6878,(R u76 Z580 76),(R u76 Z580 76)⟩,Z1834,(R u126 (R u121 Z2997 121) 126),Z6040⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z7317,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,(R u57 (R u43 Z2086 43) 57),Z3501,Z6368⟩,⟨⟨Z1115,Z7632,Z1115,Z1115⟩,(R u62 Z2364 62),Z3874,(R Z6562 u28 28)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z6802,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1637,(R Z7830 u99 99),Z1637,Z1637⟩,Z2694,Z5768⟩,⟨⟨(R Z620 u5 5),(R Z6995 u28 28),(R Z620 u5 5),(R Z620 u5 5)⟩,(R Z1866 u99 99),(R u126 Z3195 126),Z6124⟩,⟨⟨(R u20 Z877 20),Z7513,(R u20 Z877 20),(R u20 Z877 20)⟩,Z2185,Z3609,Z6408⟩,⟨⟨(R u7 Z1141 7),Z7703,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u63 (R u43 Z2413 43) 63),(R (R Z5044 u56 56) u120 120),Z6628⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6684,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1222,(R (R Z7750 u28 28) u99 99),Z1222,Z1222⟩,(R u57 (R u53 Z2518 53) 57),(R (R Z5425 u27 27) u91 91)⟩,⟨⟨(R u1 Z392 1),Z6837,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1752,(R u63 Z2842 63),Z5964⟩,⟨⟨(R u80 Z692 80),Z7165,(R u80 Z692 80),(R u80 Z692 80)⟩,(R u7 Z1984 7),(R u126 Z3303 126),(R Z6208 u99 99)⟩,⟨⟨(R u20 Z976 20),Z7561,(R u20 Z976 20),(R u20 Z976 20)⟩,(R u76 Z2283 76),Z3733,Z6484⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6724 u99 99),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1447,(R Z7768 u28 28),Z1447,Z1447⟩,Z2610,(R (R Z5481 u27 27) u91 91)⟩,⟨⟨(R u76 Z481 76),Z6858,(R u76 Z481 76),(R u76 Z481 76)⟩,Z1822,(R u121 Z2955 121),Z6008⟩,⟨⟨(R u71 Z746 71),(R Z7256 u28 28),(R u71 Z746 71),(R u71 Z746 71)⟩,Z2030,Z3384,Z6272⟩,⟨⟨Z1077,(R Z7594 u28 28),Z1077,Z1077⟩,Z2334,Z3795,Z6526⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6758,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u63 Z1557 63),Z7808,(R u63 Z1557 63),(R u63 Z1557 63)⟩,Z2666,(R (R Z5595 u56 56) u120 120)⟩,⟨⟨(R u76 Z586 76),Z6883,(R u76 Z586 76),(R u76 Z586 76)⟩,Z1838,Z3106,Z6056⟩,⟨⟨(R u1 Z817 1),Z7369,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u121 Z2117 121),Z3521,Z6378⟩,⟨⟨Z1121,Z7656,Z1121,Z1121⟩,(R u126 Z2377 126),Z3878,(R Z6576 u99 99)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z6807,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1654,Z7844,Z1654,Z1654⟩,(R (R Z2714 u84 84) u120 120),(R (R Z5780 u56 56) u120 120)⟩,⟨⟨Z631,(R Z7017 u99 99),Z631,Z631⟩,Z1870,(R u126 Z3200 126),Z6136⟩,⟨⟨Z909,Z7520,Z909,Z909⟩,(R u43 Z2196 43),Z3616,(R Z6422 u99 99)⟩,⟨⟨(R u7 Z1148 7),Z7725,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2452 u107 107) u127 127),(R (R Z5216 u27 27) u91 91),(R Z6638 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6692,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z7754 u28 28),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R u121 Z2548 121),(R (R Z5431 u27 27) u91 91)⟩,⟨⟨(R u65 Z415 65),(R (R Z6841 u28 28) u99 99),(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1759 u102 102),(R (R Z2876 u120 120) u127 127),Z5978⟩,⟨⟨(R u7 Z716 7),Z7204,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u7 Z1992 7),Z3326,Z6222⟩,⟨⟨(R u20 Z983 20),(R Z7568 u28 28),(R u20 Z983 20),(R u20 Z983 20)⟩,(R u76 Z2287 76),Z3739,(R Z6496 u28 28)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6731,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z7777 u99 99),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2619,(R (R (R (R Z5496 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),(R Z6864 u99 99),(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,Z1826,(R u121 Z2959 121),Z6016⟩,⟨⟨(R u80 (R u76 Z785 76) 80),Z7268,(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,Z2074,Z3390,Z6292⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z7603,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2345,Z3830,(R Z6538 u28 28)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z6777,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1602 u91 91) u127 127),Z7813,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,Z2674,(R (R Z5644 u56 56) u120 120)⟩,⟨⟨(R u76 Z592 76),Z6897,(R u76 Z592 76),(R u76 Z592 76)⟩,Z1858,Z3118,Z6068⟩,⟨⟨(R u65 Z845 65),Z7392,(R u65 Z845 65),(R u65 Z845 65)⟩,Z2151,Z3563,Z6386⟩,⟨⟨Z1126,(R Z7692 u28 28),Z1126,Z1126⟩,(R u126 Z2390 126),Z3882,Z6596⟩⟩,⟨⟨⟨(R u71 Z361 71),Z6814,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u1 Z1674 1),(R (R Z2718 u84 84) u120 120),Z5821⟩,⟨⟨(R Z646 u69 69),Z7048,(R Z646 u69 69),(R Z646 u69 69)⟩,(R (R Z1919 u69 69) u102 102),(R u126 Z3204 126),Z6168⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z7526 u28 28),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z2242,Z3644,Z6432⟩,⟨⟨(R u71 Z1163 71),(R (R Z7734 u28 28) u99 99),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2475 u64 64),Z5241,(R Z6646 u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6662,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1172 71),(R Z7742 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u80 Z2489 80),(R (R Z5300 u56 56) u120 120)⟩,⟨⟨(R u71 Z366 71),Z6826,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1712,(R (R (R u53 Z2740 53) u54 54) u61 61),(R (R Z5850 u56 56) u120 120)⟩,⟨⟨Z652,Z7142,Z652,Z652⟩,(R u38 Z1925 38),(R u126 Z3209 126),Z6188⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z7536,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R u43 Z2248 43),Z3707,Z6448⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6708,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 Z1280 121),(R Z7761 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2584 u58 58),(R (R Z5438 u27 27) u91 91)⟩,⟨⟨(R u65 Z431 65),(R Z6847 u28 28),(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1764 u102 102),(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),(R Z5990 u28 28)⟩,⟨⟨(R u7 Z725 7),(R Z7238 u28 28),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u71 Z2007 71),Z3353,Z6248⟩,⟨⟨Z1051,Z7586,Z1051,Z1051⟩,Z2310,Z3763,Z6512⟩⟩,⟨⟨⟨(R u76 Z182 76),Z6745,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1499,Z7788,Z1499,Z1499⟩,Z2646,(R (R Z5548 u56 56) u120 120)⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z6874,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,Z1831,(R u121 Z2964 121),Z6026⟩,⟨⟨(R u80 (R u76 Z795 76) 80),Z7283,(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,(R Z2081 u120 120),Z3427,Z6360⟩,⟨⟨Z1109,Z7628,Z1109,Z1109⟩,(R u62 (R u38 Z2356 38) 62),Z3866,(R Z6552 u28 28)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z6797,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7825 u99 99),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u20 Z2682 20),Z5696⟩,⟨⟨Z609,Z6987,Z609,Z609⟩,Z1863,(R u126 (R u121 Z3156 121) 126),Z6100⟩,⟨⟨Z859,Z7499,Z859,Z859⟩,Z2167,Z3570,Z6400⟩,⟨⟨(R u7 Z1135 7),(R Z7698 u99 99),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u63 (R u43 Z2407 43) 63),(R (R Z5018 u56 56) u120 120),Z6618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6678,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z1193 20),(R Z7746 u28 28),(R u20 Z1193 20),(R u20 Z1193 20)⟩,Z2501,(R (R Z5419 u27 27) u91 91)⟩,⟨⟨(R u71 Z370 71),Z6834,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1740,(R u126 Z2816 126),Z5956⟩,⟨⟨(R u80 Z680 80),(R Z7155 u99 99),(R u80 Z680 80),(R u80 Z680 80)⟩,(R u38 Z1937 38),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z6200⟩,⟨⟨(R u20 Z971 20),(R Z7549 u99 99),(R u20 Z971 20),(R u20 Z971 20)⟩,Z2280,Z3716,(R Z6468 u99 99)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6717,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z7765 u28 28),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,Z2602,(R (R Z5448 u27 27) u91 91)⟩,⟨⟨(R Z462 u12 12),Z6853,(R Z462 u12 12),(R Z462 u12 12)⟩,Z1819,(R u121 Z2952 121),Z6000⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z7252 u28 28),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,(R u71 Z2019 71),Z3375,Z6260⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R Z7591 u28 28),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,(R Z2319 u61 61),Z3780,Z6520⟩⟩,⟨⟨⟨(R u38 Z267 38),Z6753,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u126 Z1541 126),(R Z7798 u99 99),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R Z2663 u99 99),(R (R Z5563 u56 56) u120 120)⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z6879,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,Z1835,(R u121 Z3046 121),Z6046⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R Z7322 u28 28),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,(R u57 (R u43 Z2095 43) 57),Z3503,Z6370⟩,⟨⟨Z1116,(R Z7647 u28 28),Z1116,Z1116⟩,(R u62 (R u38 Z2365 38) 62),Z3875,(R Z6566 u28 28)⟩⟩,⟨⟨⟨Z334,Z6803,Z334,Z334⟩,⟨(R u80 Z1638 80),(R Z7831 u99 99),(R u80 Z1638 80),(R u80 Z1638 80)⟩,Z2695,(R (R Z5771 u56 56) u120 120)⟩,⟨⟨(R Z621 u5 5),(R Z6996 u28 28),(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1867 u99 99),(R u126 Z3197 126),Z6128⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R Z7515 u99 99),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,Z2186,Z3611,(R Z6412 u28 28)⟩,⟨⟨(R u7 Z1143 7),(R Z7714 u99 99),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2448 u107 107) u127 127),(R (R Z5054 u56 56) u120 120),(R Z6632 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6686,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1229 u84 84),(R (R Z7751 u28 28) u99 99),(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u121 Z2535 121),(R (R Z5426 u27 27) u91 91)⟩,⟨⟨(R u1 Z398 1),Z6838,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1753,(R (R (R Z2872 u117 117) u120 120) u127 127),Z5968⟩,⟨⟨(R u80 Z693 80),Z7167,(R u80 Z693 80),(R u80 Z693 80)⟩,(R u7 Z1986 7),Z3319,Z6212⟩,⟨⟨(R u20 Z977 20),Z7562,(R u20 Z977 20),(R u20 Z977 20)⟩,(R u76 Z2284 76),Z3735,Z6488⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6726,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1459,(R Z7769 u99 99),Z1459,Z1459⟩,Z2611,(R (R Z5483 u27 27) u91 91)⟩,⟨⟨(R Z491 u90 90),Z6859,(R Z491 u90 90),(R Z491 u90 90)⟩,Z1823,(R u121 Z2956 121),Z6010⟩,⟨⟨(R u71 Z748 71),(R Z7258 u99 99),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u38 Z2041 38),Z3385,Z6276⟩,⟨⟨Z1079,(R Z7595 u28 28),Z1079,Z1079⟩,Z2336,Z3801,Z6532⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),Z6760,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R Z1574 u27 27),Z7809,(R Z1574 u27 27),(R Z1574 u27 27)⟩,Z2668,(R (R Z5614 u56 56) u120 120)⟩,⟨⟨(R u80 (R u76 Z589 76) 80),Z6884,(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,Z1855,Z3115,Z6058⟩,⟨⟨(R u1 Z823 1),(R Z7378 u99 99),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u121 Z2119 121),Z3524,Z6380⟩,⟨⟨Z1123,(R Z7688 u28 28),Z1123,Z1123⟩,(R u126 Z2380 126),Z3879,Z6580⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z6808 u28 28),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1659,Z7852,Z1659,Z1659⟩,(R (R Z2715 u84 84) u120 120),(R (R Z5786 u56 56) u120 120)⟩,⟨⟨Z632,(R Z7018 u99 99),Z632,Z632⟩,Z1871,(R u126 Z3201 126),Z6148⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z7521,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u43 Z2198 43),Z3619,(R Z6424 u99 99)⟩,⟨⟨(R u7 Z1149 7),Z7727,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2453 u107 107) u127 127),(R (R Z5217 u27 27) u91 91),(R Z6640 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6694,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z7755 u28 28),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,Z2560,(R (R Z5433 u27 27) u91 91)⟩,⟨⟨(R u65 Z418 65),(R Z6843 u28 28),(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1760 u102 102),(R (R Z2877 u117 117) u127 127),Z5980⟩,⟨⟨(R u7 Z719 7),(R Z7205 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u7 Z1993 7),Z3328,Z6224⟩,⟨⟨(R u20 Z986 20),(R Z7578 u28 28),(R u20 Z986 20),(R u20 Z986 20)⟩,(R u76 Z2288 76),Z3756,Z6500⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6736,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1495,(R Z7778 u99 99),Z1495,Z1495⟩,Z2620,(R (R (R (R Z5500 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R Z6865 u99 99),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,Z1827,(R u121 Z2960 121),Z6018⟩,⟨⟨(R u80 Z787 80),(R Z7273 u99 99),(R u80 Z787 80),(R u80 Z787 80)⟩,(R (R Z2077 u102 102) u120 120),Z3412,Z6350⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z7604,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2346,Z3833,(R (R Z6542 u28 28) u99 99)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6793,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R Z1603 u127 127),(R Z7818 u99 99),(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u20 Z2675 20),(R (R Z5650 u56 56) u120 120)⟩,⟨⟨(R u76 Z596 76),Z6904,(R u76 Z596 76),(R u76 Z596 76)⟩,Z1859,Z3119,(R Z6076 u99 99)⟩,⟨⟨(R u65 Z847 65),Z7490,(R u65 Z847 65),(R u65 Z847 65)⟩,(R Z2157 u58 58),Z3564,Z6390⟩,⟨⟨Z1127,(R Z7693 u28 28),Z1127,Z1127⟩,(R u126 Z2393 126),Z3886,Z6600⟩⟩,⟨⟨⟨(R u80 (R u71 Z362 71) 80),Z6816,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,(R u65 Z1692 65),(R u53 Z2731 53),(R (R Z5829 u56 56) u120 120)⟩,⟨⟨(R Z647 u69 69),Z7050,(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R (R Z1920 u69 69) u102 102) u117 117),(R u126 Z3205 126),Z6172⟩,⟨⟨(R Z915 u90 90),(R Z7527 u28 28),(R Z915 u90 90),(R Z915 u90 90)⟩,(R u43 Z2243 43),Z3645,Z6436⟩,⟨⟨(R u71 Z1165 71),(R Z7736 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2477 u16 16) u64 64),(R (R Z5255 u56 56) u120 120),(R Z6648 u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z6664,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1174 71),(R Z7743 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u80 Z2495 80),Z5301⟩,⟨⟨(R u71 Z367 71),(R Z6829 u28 28),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u38 Z1723 38),(R (R (R u53 Z2741 53) u54 54) u61 61),(R (R Z5854 u56 56) u120 120)⟩,⟨⟨Z657,Z7147,Z657,Z657⟩,(R u38 Z1928 38),(R u126 Z3210 126),Z6192⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z7537,(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,(R u43 Z2250 43),Z3708,Z6452⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6710,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z7762 u28 28),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,(R (R Z2586 u54 54) u58 58),(R (R (R (R Z5440 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨Z436,(R Z6849 u99 99),Z436,Z436⟩,(R u43 Z1773 43),(R u121 Z2949 121),(R Z5992 u28 28)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z7239,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,(R u71 Z2012 71),Z3355,Z6252⟩,⟨⟨Z1054,(R Z7588 u28 28),Z1054,Z1054⟩,Z2313,Z3775,Z6514⟩⟩,⟨⟨⟨(R u76 Z185 76),Z6750,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u126 Z1530 126),Z7791,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R Z2660 u99 99),Z5559⟩,⟨⟨(R u80 (R u76 Z578 76) 80),Z6875,(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,Z1832,(R u126 (R u121 Z2992 121) 126),Z6028⟩,⟨⟨(R u80 (R u76 Z796 76) 80),Z7288,(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,(R (R Z2082 u102 102) u120 120),Z3441,(R Z6362 u28 28)⟩,⟨⟨Z1113,Z7630,Z1113,Z1113⟩,(R u62 Z2360 62),Z3868,(R Z6554 u28 28)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z6799 u99 99),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z7828 u99 99),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,(R u20 Z2686 20),(R (R Z5699 u56 56) u120 120)⟩,⟨⟨Z615,(R Z6993 u28 28),Z615,Z615⟩,Z1864,(R u126 (R u121 Z3157 121) 126),Z6104⟩,⟨⟨Z864,Z7500,Z864,Z864⟩,Z2180,Z3589,Z6404⟩,⟨⟨(R u7 Z1137 7),Z7701,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u43 Z2408 43),(R (R Z5033 u56 56) u120 120),Z6620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6680,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1206 u56 56),(R (R Z7748 u28 28) u99 99),(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R u57 Z2509 57),(R (R Z5423 u27 27) u91 91)⟩,⟨⟨Z387,Z6835,Z387,Z387⟩,Z1741,Z2825,Z5960⟩,⟨⟨Z683,Z7163,Z683,Z683⟩,Z1977,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z6204⟩,⟨⟨(R u20 Z973 20),Z7557,(R u20 Z973 20),(R u20 Z973 20)⟩,(R u76 Z2281 76),Z3725,Z6472⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6719,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u76 Z1439 76),(R Z7766 u28 28),(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2607,(R (R (R (R Z5451 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨(R u76 Z470 76),Z6854,(R u76 Z470 76),(R u76 Z470 76)⟩,Z1820,(R u121 Z2953 121),(R Z6002 u99 99)⟩,⟨⟨(R u71 Z742 71),(R Z7254 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u71 Z2023 71),Z3378,Z6264⟩,⟨⟨(R (R Z1075 u69 69) u117 117),(R Z7592 u28 28),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,(R Z2320 u61 61),Z3782,Z6522⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z6754 u28 28),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u126 Z1546 126),(R Z7799 u99 99),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R Z2664 u99 99),(R (R Z5569 u56 56) u120 120)⟩,⟨⟨(R u80 (R u76 Z584 76) 80),Z6880,(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,Z1836,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),Z6048⟩,⟨⟨(R u80 Z808 80),(R Z7357 u28 28),(R u80 Z808 80),(R u80 Z808 80)⟩,(R u57 (R u43 Z2097 43) 57),Z3517,(R Z6374 u99 99)⟩,⟨⟨Z1118,(R Z7648 u28 28),Z1118,Z1118⟩,(R u62 Z2367 62),Z3876,(R Z6568 u28 28)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z6804,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u80 Z1640 80),Z7834,(R u80 Z1640 80),(R u80 Z1640 80)⟩,Z2700,(R (R Z5776 u56 56) u120 120)⟩,⟨⟨(R Z623 u5 5),(R Z6997 u28 28),(R Z623 u5 5),(R Z623 u5 5)⟩,(R Z1868 u99 99),(R u126 Z3198 126),(R Z6130 u28 28)⟩,⟨⟨(R u26 Z882 26),Z7518,(R u26 Z882 26),(R u26 Z882 26)⟩,Z2188,Z3614,Z6416⟩,⟨⟨(R u7 Z1145 7),Z7723,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2450 u107 107) u127 127),(R (R Z5208 u27 27) u91 91),(R Z6634 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6688,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z7752 u28 28) u99 99),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R u121 Z2542 121),(R (R (R (R Z5428 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨(R u1 Z404 1),(R Z6839 u28 28),(R u1 Z404 1),(R u1 Z404 1)⟩,Z1754,(R (R (R Z2873 u117 117) u120 120) u127 127),Z5974⟩,⟨⟨Z703,Z7169,Z703,Z703⟩,(R u7 Z1987 7),Z3321,Z6216⟩,⟨⟨(R u20 Z980 20),Z7564,(R u20 Z980 20),(R u20 Z980 20)⟩,Z2285,Z3737,Z6492⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6727,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1461,Z7771,Z1461,Z1461⟩,Z2612,(R (R (R (R Z5485 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨Z493,Z6860,Z493,Z493⟩,Z1824,(R u121 Z2957 121),Z6012⟩,⟨⟨(R u71 Z749 71),Z7261,(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z2055 u56 56),Z3386,Z6280⟩,⟨⟨Z1082,(R Z7596 u28 28),Z1082,Z1082⟩,Z2342,Z3806,(R Z6534 u28 28)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z6763,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R Z1600 u91 91),Z7810,(R Z1600 u91 91),(R Z1600 u91 91)⟩,Z2669,(R (R Z5635 u56 56) u120 120)⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R Z6891 u28 28),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,Z1856,Z3116,Z6060⟩,⟨⟨(R u65 Z840 65),(R Z7379 u99 99),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u121 Z2128 121),Z3531,Z6382⟩,⟨⟨Z1124,(R Z7689 u28 28),Z1124,Z1124⟩,(R u126 Z2384 126),Z3880,Z6584⟩⟩,⟨⟨⟨(R u7 Z341 7),Z6809,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u1 Z1663 1),(R Z2716 u84 84),Z5817⟩,⟨⟨Z635,Z7027,Z635,Z635⟩,(R u38 Z1876 38),(R u126 Z3202 126),Z6152⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z7522 u28 28),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u43 Z2207 43),Z3620,Z6428⟩,⟨⟨(R u71 Z1158 71),Z7728,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2454,(R (R (R (R Z5219 u27 27) u56 56) u91 91) u120 120),(R Z6642 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6700,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1235,(R Z7756 u28 28),Z1235,Z1235⟩,Z2576,(R (R Z5435 u27 27) u91 91)⟩,⟨⟨(R u65 Z424 65),(R Z6844 u28 28),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1761 u102 102),(R u57 Z2945 57),Z5984⟩,⟨⟨(R u7 Z720 7),Z7216,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u7 Z1995 7),Z3341,Z6232⟩,⟨⟨(R u20 Z989 20),Z7579,(R u20 Z989 20),(R u20 Z989 20)⟩,(R Z2289 u107 107),Z3758,Z6502⟩⟩,⟨⟨⟨Z141,Z6737,Z141,Z141⟩,⟨Z1496,(R Z7779 u99 99),Z1496,Z1496⟩,Z2623,(R (R (R (R Z5506 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨(R u76 Z574 76),(R Z6867 u99 99),(R u76 Z574 76),(R u76 Z574 76)⟩,Z1828,(R u121 Z2961 121),Z6020⟩,⟨⟨(R u80 Z788 80),(R Z7274 u99 99),(R u80 Z788 80),(R u80 Z788 80)⟩,(R Z2078 u102 102),Z3413,Z6352⟩,⟨⟨Z1103,(R Z7614 u99 99),Z1103,Z1103⟩,Z2348,Z3854,(R (R Z6544 u28 28) u99 99)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6794,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z7820 u99 99),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,(R u20 Z2676 20),Z5680⟩,⟨⟨Z599,Z6905,Z599,Z599⟩,Z1860,Z3120,Z6080⟩,⟨⟨(R u65 Z849 65),(R Z7491 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z2159 u58 58),Z3566,Z6392⟩,⟨⟨Z1128,(R Z7694 u28 28),Z1128,Z1128⟩,Z2401,(R (R Z4952 u27 27) u91 91),(R Z6602 u99 99)⟩⟩,⟨⟨⟨(R u71 Z363 71),Z6817,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u65 Z1694 65),(R u53 Z2732 53),(R (R Z5840 u56 56) u120 120)⟩,⟨⟨(R Z649 u69 69),Z7092,(R Z649 u69 69),(R Z649 u69 69)⟩,(R (R (R Z1921 u69 69) u102 102) u117 117),(R u126 Z3206 126),Z6178⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z7528 u28 28),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u43 Z2244 43),Z3651,Z6440⟩,⟨⟨(R u71 Z1167 71),(R Z7737 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2480 u16 16) u64 64),(R (R Z5274 u56 56) u120 120),(R Z6652 u99 99)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18408 ok18408)
