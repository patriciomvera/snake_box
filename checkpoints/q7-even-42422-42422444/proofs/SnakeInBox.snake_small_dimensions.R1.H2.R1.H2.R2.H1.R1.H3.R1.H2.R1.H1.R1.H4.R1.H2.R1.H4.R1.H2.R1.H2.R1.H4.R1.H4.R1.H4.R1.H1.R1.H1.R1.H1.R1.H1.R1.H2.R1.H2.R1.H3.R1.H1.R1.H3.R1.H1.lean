import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s38745 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424615) (lf 127557308907600) (lf 57349)) (node (lf 14966841503) (lf 15301640232) (lf 14966841503) (lf 14966841503)) (node (lf 6644359235) (lf 1117012562409111638) (lf 6644359235) (lf 6644359235)) (node (lf 128108608643271) (lf 7305649324896429572116) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 79174032212100) (lf 123154362794024) (lf 8781650092559614853200) (lf 79174032212100)) (node (lf 56628540153895) (lf 1116987274044571692) (lf 56628540153895) (lf 56628540153895)) (node (lf 14698520779) (lf 5903588682303826657288) (lf 14698520779) (lf 14698520779)) (node (lf 1859795) (lf 891809493309505558) (lf 1859795) (lf 1859795))) (node (node (lf 7674638256168252833928) (lf 1008918473160097803) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879678096) (lf 102266795671606) (lf 11879678096) (lf 11879678096)) (node (lf 123159329751184) (lf 972874285662797832) (lf 123159329751184) (lf 123159329751184)) (node (lf 3350935) (lf 7305658338692754096160) (lf 3350935) (lf 3350935))) (node (node (lf 32437673631771) (lf 8486367050803601473564) (lf 32437673631771) (lf 32437673631771)) (node (lf 855787295844221098) (lf 1116998268757803072) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 123160269373598) (lf 8191075021639542636556) (lf 123160269373598) (lf 123160269373598)) (node (lf 3424565) (lf 1044953871812329508) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335429) (lf 3408249) (lf 909835988728627270) (lf 1335429)) (node (lf 15100813469) (lf 981879282806980652) (lf 15100813469) (lf 15100813469)) (node (lf 11953940561512800755716) (lf 134701986676744) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 9076870068535266394278) (lf 936845489449074708) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 112709673787525) (lf 1116987274648551468) (lf 112709673787525) (lf 112709673787525)) (node (lf 1400875) (lf 1026922976333217844) (lf 1400875) (lf 1400875)) (node (lf 130305886871749) (lf 7453151213295266594824) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986667575) (lf 8191210135125922136086) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 125351037157387) (lf 14161240211) (lf 14161240211)) (node (lf 169328347856916) (lf 8486421108292781178934) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232641372183) (lf 1044942874816839688) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326221) (lf 7305766425083811184672) (lf 3326221) (lf 3326221))) (node (node (lf 8043618172539944263818) (lf 9150593952646429409308) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 69823350956087) (lf 8486529200181396406336) (lf 69823350956087) (lf 69823350956087)) (node (lf 141302345490649) (lf 882802293383659532) (lf 141302345490649) (lf 141302345490649)) (node (lf 3408193) (lf 1071957877524906022) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483101701) (lf 112159246352395) (lf 127558248497246) (lf 2483101701)) (node (lf 11208532131) (lf 8043618180232095678508) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 1103489671583268896) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130857723052202) (lf 7674737328758622568468) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 385031) (lf 100064618414134) (lf 385031) (lf 385031)) (node (lf 1351104630041640972) (lf 136347495497780) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449747535) (lf 1044917586049024008) (lf 7449747535) (lf 7449747535)) (node (lf 141303956185273) (lf 6272613645666841002010) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 84023517546408279781031942) (lf 774704901304713244) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802102669463) (lf 1026920779055136822) (lf 135802102669463) (lf 135802102669463)) (node (lf 6107521051) (lf 6051198665889813790732) (lf 6107521051) (lf 6107521051)) (node (lf 3162395) (lf 8781587015776552484896) (lf 3162395) (lf 3162395))) (node (node (lf 103914654638235) (lf 105557411659816) (lf 103914654638235) (lf 103914654638235)) (node (lf 105015844192414) (lf 1117015860944044104) (lf 105015844192414) (lf 105015844192414)) (node (lf 6778806339) (lf 7674737324360576057356) (lf 6778806339) (lf 6778806339)) (node (lf 3457353) (lf 891809494651682858) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221798021) (lf 10470121500) (lf 8781587035567761784900) (lf 13221798021)) (node (lf 55528894341157) (lf 8486421102795223040044) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120437257) (lf 16443572408) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040902862) (lf 7010456384819777716246) (lf 16040902862) (lf 16040902862))) (node (node (lf 1140957193) (lf 105562176667712) (lf 1140957193) (lf 1140957193)) (node (lf 130303739076749) (lf 123151745466420) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040845519) (lf 7305649318299359805448) (lf 16040845519) (lf 16040845519)) (node (lf 1720444884563640382) (lf 891813891624452122) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12416458901) (lf 1035913683047710748) (lf 12416458901) (lf 12416458901)) (node (lf 16711688377) (lf 123157785346106) (lf 16711688377) (lf 16711688377)) (node (lf 794653) (lf 7674521151578461880332) (lf 794653) (lf 794653)) (node (lf 3309863) (lf 882806693040783396) (lf 3309863) (lf 3309863))) (node (node (lf 6375612447) (lf 12482723880) (lf 6375612447) (lf 6375612447)) (node (lf 106115288670369) (lf 16643981398) (lf 106115288670369) (lf 106115288670369)) (node (lf 128108474425541) (lf 6272586620770541846548) (lf 128108474425541) (lf 128108474425541)) (node (lf 3342681) (lf 936853187909517374) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 548869) (lf 3309935) (lf 127558248431710) (lf 548869)) (node (lf 10625612834976808796176) (lf 1026940568519524392) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15235326147) (lf 126452293746774) (lf 15235326147) (lf 15235326147)) (node (lf 131407277777063) (lf 792724803814735892) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 352267) (lf 136348770959400) (lf 352267) (lf 352267)) (node (lf 88859811084653856798556166) (lf 918834384642424884) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1679437) (lf 7305541231908302716936) (lf 1679437) (lf 1679437)) (node (lf 2040053) (lf 127555161210902) (lf 2040053) (lf 2040053))) (node (node (lf 3422724115) (lf 15033491552) (lf 3422724115) (lf 3422724115)) (node (lf 3691421747) (lf 8412553067204515938358) (lf 3691421747) (lf 3691421747)) (node (lf 5839151171) (lf 882806691161735176) (lf 5839151171) (lf 5839151171)) (node (lf 3383707) (lf 855780696961564704) (lf 3383707) (lf 3383707))) (node (node (lf 85232590831888008332066826) (lf 1116978477548503068) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 855786745484361882) (lf 12885606464) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1843297) (lf 7674584201973245181964) (lf 1843297) (lf 1843297)) (node (lf 3408183) (lf 891809494383247398) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335431) (lf 3506553) (lf 127556637884486) (lf 1335431)) (node (lf 12953329809) (lf 94566456131628) (lf 12953329809) (lf 12953329809)) (node (lf 112163408068740) (lf 1103500665089097736) (lf 112163408068740) (lf 112163408068740)) (node (lf 136355080093924) (lf 891813891221798932) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 95118293049477) (lf 105562444922932) (lf 95118293049477) (lf 95118293049477)) (node (lf 10994520702000933650442) (lf 105557948629044) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 114912724033677) (lf 1044916486537379848) (lf 114912724033677) (lf 114912724033677)) (node (lf 136356019617974) (lf 7674737329858134196246) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1243008891726479364) (lf 8456421387) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 30239992635415) (lf 125356540198966) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348809) (lf 1044943974328483848) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260687) (lf 7969876233336327274528) (lf 3260687) (lf 3260687))) (node (node (lf 18143888236565) (lf 837764092583575592) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823216705591) (lf 1117004865827602504) (lf 69823216705591) (lf 69823216705591)) (node (lf 141302345490593) (lf 999895883695505420) (lf 141302345490593) (lf 141302345490593)) (node (lf 3547567) (lf 7674728331454972461094) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 85771235426332) (lf 7969885257028256448574) (lf 2483200005)) (node (lf 11476983971) (lf 864785691287486508) (lf 11476983971) (lf 11476983971)) (node (lf 113263053914246) (lf 1103490771363348516) (lf 113263053914246) (lf 113263053914246)) (node (lf 1941709) (lf 8781541973183208931348) (lf 1941709) (lf 1941709))) (node (node (lf 81605370723245044590002182) (lf 100061329932299) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292621) (lf 1008918473160097844) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 7305604282303086018568) (lf 6375989319) (lf 6375989319)) (node (lf 9445854497302812229816) (lf 7674566195271317061658) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 819742003734659206) (lf 8412490002516081475612) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015642742935) (lf 864793388808405050) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245066955) (lf 828743704692031500) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326235) (lf 6272640672762163413028) (lf 3326235) (lf 3326235))) (node (node (lf 88521223348365) (lf 119852807651368) (lf 88521223348365) (lf 88521223348365)) (node (lf 21475368992) (lf 123158993305676) (lf 21475368992) (lf 21475368992)) (node (lf 15369789635) (lf 7969930265536739541004) (lf 15369789635) (lf 15369789635)) (node (lf 3260747) (lf 127555698245674) (lf 3260747) (lf 3260747)))) (node (node (node (lf 319495) (lf 1008892084880637963) (lf 7969930297422576746566) (lf 319495)) (node (lf 125905692565637) (lf 123156845821996) (lf 125905692565637) (lf 125905692565637)) (node (lf 12101460469257547055112) (lf 134705745264708) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 3014736) (lf 1044919786011836438) (lf 3014736) (lf 3014736))) (node (node (lf 5435957257) (lf 589831) (lf 5435957257) (lf 5435957257)) (node (lf 8707709976289488486540) (lf 1035947767908483124) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436465225) (lf 7305658325498614562824) (lf 5436465225) (lf 5436465225)) (node (lf 17249018049) (lf 8191210137324945391642) (lf 17249018049) (lf 17249018049))) (node (node (lf 14564139157) (lf 819740898920677404) (lf 14564139157) (lf 14564139157)) (node (lf 1414164371814629418) (lf 12483280954) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 69825498701915) (lf 792718206208000012) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522857) (lf 7305766427282834440228) (lf 3522857) (lf 3522857))) (node (node (lf 4228112407) (lf 12885426216) (lf 4228112407) (lf 4228112407)) (node (lf 7121298999747529801888) (lf 126458467762266) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9003074085041039229124) (lf 7674539170375017906196) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3277151) (lf 936856486444400708) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548875) (lf 3457393) (lf 972881985465417790) (lf 548875)) (node (lf 10805829789) (lf 1117018059967332392) (lf 10805829789) (lf 10805829789)) (node (lf 14161633475) (lf 8486529214475047567450) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526599) (lf 8191102047635353419796) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1400971) (lf 864785690750451723) (lf 1400971) (lf 1400971)) (node (lf 100066766635142) (lf 1026920777309929524) (lf 100066766635142) (lf 100066766635142)) (node (lf 42336231399437) (lf 5903624711100845686792) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147495) (lf 909828289865531414) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659219) (lf 15435874315) (lf 10134659219) (lf 10134659219)) (node (lf 3959873587) (lf 864791189785149494) (lf 3959873587) (lf 3959873587)) (node (lf 14698569875) (lf 972878683709308936) (lf 14698569875) (lf 14698569875)) (node (lf 3260681) (lf 972874287273410592) (lf 3260681) (lf 3260681))) (node (node (lf 102814874558611) (lf 119857237147676) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953559213) (lf 126456722931776) (lf 12953559213) (lf 12953559213)) (node (lf 53332690018337) (lf 7231871351402665394188) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391803) (lf 855785095410728998) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597579) (lf 3416479) (lf 127556906319946) (lf 1597579)) (node (lf 8265006124671624773776) (lf 100067101294636) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125358017388676) (lf 134705744805900) (lf 125358017388676) (lf 125358017388676)) (node (lf 16644907236) (lf 1044939577087213588) (lf 16644907236) (lf 16644907236))) (node (node (lf 6346382602072256233604) (lf 1105972) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12550758563) (lf 981890277923356724) (lf 12550758563) (lf 12550758563)) (node (lf 936861435992506508) (lf 792716006916276232) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 206716307161176) (lf 8781541974282720559126) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 85771907383428) (lf 1117015861950873696) (lf 85771907383428) (lf 85771907383428)) (node (lf 11437512784544503578646) (lf 100064014549046) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1549291054346977352) (lf 1044949471886704648) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3195157) (lf 7674737335355692335136) (lf 3195157) (lf 3195157))) (node (node (lf 1946378261) (lf 94563771711528) (lf 1946378261) (lf 1946378261)) (node (lf 106115691405495) (lf 15435874376) (lf 106115691405495) (lf 106115691405495)) (node (lf 141302345375905) (lf 936849886958714892) (lf 141302345375905) (lf 141302345375905)) (node (lf 3342661) (lf 7969885243834116915238) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10000343173) (lf 819740897712504843) (lf 8191327250706466537534) (lf 10000343173)) (node (lf 15235113123) (lf 8486367059599694495788) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177349128326) (lf 1103490771497566246) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906480301) (lf 7969930269934786052116) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695889) (lf 102263641669690) (lf 1695889) (lf 1695889)) (node (lf 130303739125925) (lf 112158642372660) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027448519) (lf 828750301493461000) (lf 14027448519) (lf 14027448519)) (node (lf 2105581) (lf 7305649328194964455450) (lf 2105581) (lf 2105581))) (node (node (lf 14563860629) (lf 864776894657495068) (lf 14563860629) (lf 14563860629)) (node (lf 9076653869361651925158) (lf 8486367067296275890234) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122060489244874) (lf 7453151215494289850380) (lf 122060489244874) (lf 122060489244874)) (node (lf 3277089) (lf 855780697230000164) (lf 3277089) (lf 3277089))) (node (node (lf 846764701413228692) (lf 8456142888) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 106115691389089) (lf 13691240524) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504007331) (lf 1044953870201716748) (lf 15504007331) (lf 15504007331)) (node (lf 3244369) (lf 108864000622662) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1368199) (lf 102263909990440) (lf 1044953874094030918) (lf 1368199)) (node (lf 125355399856260) (lf 11543756844) (lf 125355399856260) (lf 125355399856260)) (node (lf 99739700883462732043010058) (lf 134705745313866) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1666396739890462770) (lf 1044923084546768918) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 11879456909) (lf 125353386082376) (lf 11879456909) (lf 11879456909)) (node (lf 4228243499) (lf 1117015860944044084) (lf 4228243499) (lf 4228243499)) (node (lf 5436416017) (lf 828755799051681800) (lf 5436416017) (lf 5436416017)) (node (lf 3187075) (lf 7969885237237047148570) (lf 3187075) (lf 3187075))) (node (node (lf 14564139145) (lf 7084387479601361141788) (lf 14564139145) (lf 14564139145)) (node (lf 105016045559979) (lf 9150566947541339553850) (lf 105016045559979) (lf 105016045559979)) (node (lf 105784551419033653416149022) (lf 7305604284502109274124) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260715) (lf 1044942876695887908) (lf 3260715) (lf 3260715))) (node (node (lf 10805829783) (lf 1116998268757737512) (lf 10805829783) (lf 10805829783)) (node (lf 9445602264933327044768) (lf 126458870415456) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9003074085041038983332) (lf 828750302298767380) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3514795) (lf 909835988191756358) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391859) (lf 936856486981271620) (lf 77978150488493595035746308)) (node (lf 15100813471) (lf 864785690750517292) (lf 15100813471) (lf 15100813471)) (node (lf 55530505183301) (lf 1117015861346893920) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805726941351) (lf 855780696156258324) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 80999653353768227677749252) (lf 11543085067) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 22542605918217) (lf 102259413696564) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436448781) (lf 828743704423596040) (lf 5436448781) (lf 5436448781)) (node (lf 8523800663) (lf 127555698081814) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403111059) (lf 1032203) (lf 10403111059) (lf 10403111059)) (node (lf 12550824099) (lf 8486367065097252634678) (lf 12550824099) (lf 12550824099)) (node (lf 52232775720983) (lf 7305766411889671651336) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195149) (lf 891813892027105312) (lf 3195149) (lf 3195149))) (node (node (lf 120409073901723) (lf 136349911810076) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564735) (lf 8412697187890150195264) (lf 1564735) (lf 1564735)) (node (lf 6510223393) (lf 1044926382410612748) (lf 6510223393) (lf 6510223393)) (node (lf 3277119) (lf 936849888703545382) (lf 3277119) (lf 3277119)))) (node (node (node (lf 7158066364012550996100) (lf 3441023) (lf 1071971072872398928) (lf 7158066364012550996100)) (node (lf 3422855203) (lf 819749698637578284) (lf 3422855203) (lf 3422855203)) (node (lf 47834058006599) (lf 1103489670912180246) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040681643) (lf 8191237155624174780436) (lf 16040681643) (lf 16040681643))) (node (node (lf 7527046286980775231620) (lf 125353654517812) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1351104630041640972) (lf 105561572507700) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1695823) (lf 7453160220494521352200) (lf 1695823) (lf 1695823)) (node (lf 141303956299961) (lf 1044949472826228758) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10256632915856606773254) (lf 85765396955164) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015777091751) (lf 9150566945342316298294) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711950553) (lf 1044957168468213768) (lf 16711950553) (lf 16711950553)) (node (lf 3227927) (lf 8781541979780278698016) (lf 3227927) (lf 3227927))) (node (node (lf 2214830093) (lf 1116987273641295912) (lf 2214830093) (lf 2214830093)) (node (lf 864796144299327646) (lf 123151745466440) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1153045214564843680) (lf 8191210129628363997196) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3260743) (lf 8191327237512327004198) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074117765) (lf 918820090991050763) (lf 1044943978355015748) (lf 11074117765)) (node (lf 55528894275619) (lf 1116987273641525292) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933703852103) (lf 16443572400) (lf 48933703852103) (lf 48933703852103)) (node (lf 8523735119) (lf 8191327227616722354196) (lf 8523735119) (lf 8523735119))) (node (node (lf 1695879) (lf 105562176553024) (lf 1695879) (lf 1695879)) (node (lf 130304007577765) (lf 15301640244) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966972619) (lf 7969714090555602108424) (lf 14966972619) (lf 14966972619)) (node (lf 1941693) (lf 7305676349792728727578) (lf 1941693) (lf 1941693))) (node (node (lf 12416376969) (lf 85767678754844) (lf 12416376969) (lf 12416376969)) (node (lf 9076653868811560468630) (lf 112162668904506) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794715) (lf 1044916486805815308) (lf 794715) (lf 794715)) (node (lf 3162407) (lf 936845490522816548) (lf 3162407) (lf 3162407))) (node (node (lf 1302559) (lf 981884780365135912) (lf 1302559) (lf 1302559)) (node (lf 141300197744801) (lf 1035940072937799756) (lf 141300197744801) (lf 141300197744801)) (node (lf 195719848542276) (lf 7305586274501646270484) (lf 195719848542276) (lf 195719848542276)) (node (lf 3178841) (lf 15570763952) (lf 3178841) (lf 3178841)))) (node (node (node (lf 9740205138888510980100) (lf 1138728) (lf 8191327260602071187536) (lf 9740205138888510980100)) (node (lf 25841275035683) (lf 8486529189186280128556) (lf 25841275035683) (lf 25841275035683)) (node (lf 120410416455883) (lf 134706148212846) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007219) (lf 828753600967917590) (lf 2007219) (lf 2007219))) (node (node (lf 14026940553) (lf 13691314252) (lf 14026940553) (lf 14026940553)) (node (lf 7449600047) (lf 125352782102580) (lf 7449600047) (lf 7449600047)) (node (lf 123159329751244) (lf 882802293115224072) (lf 123159329751244) (lf 123159329751244)) (node (lf 3260675) (lf 1044925284241145888) (lf 3260675) (lf 3260675))) (node (node (lf 972878684649324680) (lf 8043618171436002656284) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 105015911276715) (lf 1026922978078392378) (lf 105015911276715) (lf 105015911276715)) (node (lf 123710025195727) (lf 828750301761896460) (lf 123710025195727) (lf 123710025195727)) (node (lf 3457325) (lf 1044946175230820388) (lf 3457325) (lf 3457325))) (node (node (lf 12819095707) (lf 1117004865827602472) (lf 12819095707) (lf 12819095707)) (node (lf 5033730115) (lf 15301853284) (lf 5033730115) (lf 5033730115)) (node (lf 13208400242012121219142) (lf 8191075026037589147668) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3457381) (lf 127556637818950) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 90117) (lf 3457383) (lf 999917876343980120) (lf 90117)) (node (lf 8191210140627843104918) (lf 15435874344) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13356277955) (lf 119855223881814) (lf 13356277955) (lf 13356277955)) (node (lf 128108608643239) (lf 7674584206371291693076) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1138699) (lf 125353654517800) (lf 1044957173836922968) (lf 1138699)) (node (lf 30239724199971) (lf 837769590141796404) (lf 30239724199971) (lf 30239724199971)) (node (lf 14698537163) (lf 792710509358055432) (lf 14698537163) (lf 14698537163)) (node (lf 1859763) (lf 936845489583292438) (lf 1859763) (lf 1859763))) (node (node (lf 1204243) (lf 1106006) (lf 1204243) (lf 1204243)) (node (lf 105564995944592) (lf 837769592020877366) (lf 105564995944592) (lf 105564995944592)) (node (lf 123159329734800) (lf 999895883427069960) (lf 123159329734800) (lf 123159329734800)) (node (lf 3449251) (lf 7674593220167616217120) (lf 3449251) (lf 3449251))) (node (node (lf 50031738724379) (lf 9150449837458353291292) (lf 50031738724379) (lf 50031738724379)) (node (lf 855787295844221082) (lf 105561572573248) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1008928926708908190) (lf 1044923083875680268) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3473717) (lf 8781623046772594769956) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597573) (lf 3424633) (lf 936857586492899398) (lf 1597573)) (node (lf 106113677893777) (lf 1008900880973856812) (lf 106113677893777) (lf 106113677893777)) (node (lf 125907840311491) (lf 134702523547656) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076843046387410583718) (lf 972874286468104212) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 95118293082253) (lf 94566456066059) (lf 95118293082253) (lf 95118293082253)) (node (lf 90067113590792198824411146) (lf 1035930175722176564) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713566560397) (lf 7674512142180183867400) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130791) (lf 7674728322658879438870) (lf 16712130791) (lf 16712130791))) (node (node (lf 7748434236364146507923) (lf 126452897726550) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387137825643986964) (lf 12214517814) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 65426780905495) (lf 7674737322161552801800) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162383) (lf 7674701306558673305632) (lf 3162383) (lf 3162383))) (node (node (lf 8043618171440365453450) (lf 1026906485403975708) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 69823350956079) (lf 1026926276613275712) (lf 69823350956079) (lf 69823350956079)) (node (lf 123710025179297) (lf 891809492638416908) (lf 123710025179297) (lf 123710025179297)) (node (lf 3440961) (lf 7969849215037097885734) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630585349) (lf 1105931) (lf 7305793463174249873470) (lf 4630585349)) (node (lf 11476967587) (lf 8412553061706957799468) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821732469624815622) (lf 1103490771094913056) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 129757540335786) (lf 7969885233938512265236) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 385055) (lf 12214919222) (lf 385055) (lf 385055)) (node (lf 164929764360204) (lf 8456306740) (lf 164929764360204) (lf 164929764360204)) (node (lf 5302214727) (lf 5903651732698609958920) (lf 5302214727) (lf 5302214727)) (node (lf 136904835801273) (lf 828750302701420570) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12282159251) (lf 6715389547731715719196) (lf 12282159251) (lf 12282159251)) (node (lf 105015642841255) (lf 1035927978309894198) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909905995) (lf 6124985642184786214924) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195163) (lf 1044953871543894048) (lf 3195163) (lf 3195163))) (node (node (lf 86322065875085) (lf 4832264232) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581121) (lf 123153758814280) (lf 1581121) (lf 1581121)) (node (lf 6913024035) (lf 7969885229540465754124) (lf 6913024035) (lf 6913024035)) (node (lf 3162443) (lf 972874287944499242) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1105927) (lf 85770967367708) (lf 8191327254005001420868) (lf 1105927)) (node (lf 55528894275589) (lf 9150503889449974857772) (lf 55528894275589) (lf 55528894275589)) (node (lf 48933166948361) (lf 1103490773510832196) (lf 48933166948361) (lf 48933166948361)) (node (lf 24696963152) (lf 7305604289999667413014) (lf 24696963152) (lf 24696963152))) (node (node (lf 2214731789) (lf 1008911878707740736) (lf 2214731789) (lf 2214731789)) (node (lf 6936768500368374268044) (lf 136347495612468) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781650092566125297862) (lf 1044925282630533128) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1720444884563509310) (lf 936849887898239002) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14563942549) (lf 85770363109404) (lf 14563942549) (lf 14563942549)) (node (lf 136352328261814) (lf 125356808634426) (lf 136352328261814) (lf 136352328261814)) (node (lf 630813) (lf 1044917586317459468) (lf 630813) (lf 630813)) (node (lf 3408169) (lf 891813892295540772) (lf 3408169) (lf 3408169))) (node (node (lf 2080595991) (lf 981886979388424232) (lf 2080595991) (lf 2080595991)) (node (lf 141300197695665) (lf 1032278) (lf 141300197695665) (lf 141300197695665)) (node (lf 130307766132933) (lf 828747003763834900) (lf 130307766132933) (lf 130307766132933)) (node (lf 3391835) (lf 972881984928546878) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 155655) (lf 3375473) (lf 882809992917844030) (lf 155655)) (node (lf 10625756950164884652048) (lf 1035947767908483112) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13624729795) (lf 136347898544214) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288199) (lf 828753600833699860) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 614411) (lf 8456044555) (lf 614411) (lf 614411)) (node (lf 88859811120682653817520134) (lf 12214255668) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388921925) (lf 7674476113383164837896) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007269) (lf 1071953478404653078) (lf 2007269) (lf 2007269))) (node (node (lf 5570207763) (lf 15301927012) (lf 5570207763) (lf 5570207763)) (node (lf 3959857203) (lf 8486340043499488362550) (lf 3959857203) (lf 3959857203)) (node (lf 5839151123) (lf 891813890416492552) (lf 5839151123) (lf 5839151123)) (node (lf 3178761) (lf 882802294725836832) (lf 3178761) (lf 3178761))) (node (node (lf 85232590957989897410068490) (lf 112160655638556) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953559227) (lf 119859653066816) (lf 12953559227) (lf 12953559227)) (node (lf 6510338129) (lf 1044925282898968588) (lf 6510338129) (lf 6510338129)) (node (lf 3424567) (lf 936845490657034278) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597575) (lf 3539321) (lf 1071965575314260038) (lf 1597575)) (node (lf 15100813457) (lf 6863008545114027376684) (lf 15100813457) (lf 15100813457)) (node (lf 1026932878448541828) (lf 134705744773128) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638249700) (lf 936849887495585812) (lf 15638249700) (lf 15638249700))) (node (node (lf 112710479093893) (lf 9060286516) (lf 112710479093893) (lf 112710479093893)) (node (lf 102815948431523) (lf 918839882200645684) (lf 102815948431523) (lf 102815948431523)) (node (lf 130306155323533) (lf 8781316786604770230280) (lf 130306155323533) (lf 130306155323533)) (node (lf 2039929) (lf 7969885235038023893014) (lf 2039929) (lf 2039929))) (node (node (lf 1243022085866012676) (lf 1026940571136852058) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 34638307581975) (lf 126456051843126) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769431) (lf 8191264170624869285896) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293455) (lf 8191237162221244547104) (lf 3293455) (lf 3293455))) (node (node (lf 18143888236557) (lf 864785690750451752) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823216705567) (lf 704584) (lf 69823216705567) (lf 69823216705567)) (node (lf 141302345441489) (lf 127555161128972) (lf 141302345441489) (lf 141302345441489)) (node (lf 3178821) (lf 8191237165519779430438) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630683653) (lf 774704900767711243) (lf 8191246185913173721150) (lf 4630683653)) (node (lf 12013854883) (lf 105564659515436) (lf 12013854883) (lf 12013854883)) (node (lf 1035941177349128326) (lf 134705745002532) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941677) (lf 7674755343157132083220) (lf 1941677) (lf 1941677))) (node (node (lf 1187979) (lf 1008906381149601846) (lf 1187979) (lf 1187979)) (node (lf 130304007577771) (lf 1026932871938015284) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449731143) (lf 7453178234893030866952) (lf 7449731143) (lf 7449731143)) (node (lf 9187586568371679461560) (lf 1044923084815204378) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10805764245) (lf 774704906270769180) (lf 10805764245) (lf 10805764245)) (node (lf 135802505322663) (lf 8043645209526441345082) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245066907) (lf 7010429357724455305228) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178785) (lf 828753601907441700) (lf 3178785) (lf 3178785))) (node (node (lf 103914654638221) (lf 123151745187880) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691421881) (lf 125358016593996) (lf 106115691421881) (lf 106115691421881)) (node (lf 15369789603) (lf 8191291194421656813580) (lf 15369789603) (lf 15369789603)) (node (lf 3342667) (lf 7674737340853250474026) (lf 3342667) (lf 3342667)))) (node (node (node (lf 581639) (lf 1026906483658555403) (lf 8191291226307494019142) (lf 581639)) (node (lf 94569074278532) (lf 125355869110316) (lf 94569074278532) (lf 94569074278532)) (node (lf 12101460473106039095304) (lf 1103496271203270726) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 974947) (lf 792721505414021142) (lf 974947) (lf 974947))) (node (node (lf 5436088337) (lf 1105992) (lf 5436088337) (lf 5436088337)) (node (lf 8707709974640019669132) (lf 1117012562409111604) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436448841) (lf 7674593206973476683784) (lf 5436448841) (lf 5436448841)) (node (lf 17248821441) (lf 7305793443383040573466) (lf 17248821441) (lf 17248821441))) (node (node (lf 12416458889) (lf 100066027552796) (lf 12416458889) (lf 12416458889)) (node (lf 1414164371814629402) (lf 1008908577555529786) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332690001999) (lf 828747003226963980) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162411) (lf 1044939578160955428) (lf 3162411) (lf 3162411))) (node (node (lf 6375596055) (lf 981890277923356712) (lf 6375596055) (lf 6375596055)) (node (lf 9445602264933595545776) (lf 136354072559706) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9003074085041039229092) (lf 8191048004439824875540) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3318163) (lf 972885283463430212) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286739) (lf 3482023) (lf 999903583229689918) (lf 286739)) (node (lf 106113677910173) (lf 125352782102568) (lf 106113677910173) (lf 106113677910173)) (node (lf 15235375299) (lf 9150612001129799385178) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526567) (lf 1044926382947483668) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1663115) (lf 94562832187399) (lf 1663115) (lf 1663115)) (node (lf 126455045701766) (lf 1035927976698888244) (lf 126455045701766) (lf 126455045701766)) (node (lf 5167996941) (lf 6051198663690790535176) (lf 5167996941) (lf 5167996941)) (node (lf 8121147479) (lf 936849887629803542) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 16643981323) (lf 10403094675) (lf 10403094675)) (node (lf 12550856883) (lf 8043645207327418089526) (lf 12550856883) (lf 12550856883)) (node (lf 119860928987282) (lf 999900281473581064) (lf 119860928987282) (lf 119860928987282)) (node (lf 3293449) (lf 127555161292832) (lf 3293449) (lf 3293449))) (node (node (lf 120407060603027) (lf 123155772080156) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953559197) (lf 136352327729216) (lf 12953559197) (lf 12953559197)) (node (lf 53332689952801) (lf 7453232280287582666764) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440955) (lf 882806693175001126) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335443) (lf 3359103) (lf 972891881070067792) (lf 1335443)) (node (lf 1335331) (lf 8043600165833586163756) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 1103489670777962516) (lf 1630279) (lf 1630279)) (node (lf 16040960227) (lf 7305793440084505690132) (lf 16040960227) (lf 16040960227))) (node (node (lf 7526974222789667537028) (lf 425995) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 837764100167843978) (lf 1026926274868150324) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1062963875027697804) (lf 828744803935240200) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 25233924184) (lf 1044946174291296278) (lf 25233924184) (lf 25233924184))) (node (node (lf 1237015) (lf 123154363039840) (lf 1237015) (lf 1237015)) (node (lf 11437512780695877238806) (lf 8265123229802647207990) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1549304248486510664) (lf 8191327221019652587528) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3227925) (lf 7969885240535582031904) (lf 3227925) (lf 3227925))) (node (node (lf 1946378253) (lf 981879282806915112) (lf 1946378253) (lf 1946378253)) (node (lf 106115691405471) (lf 16643981384) (lf 106115691405471) (lf 106115691405471)) (node (lf 1153045214564909264) (lf 972878683977744396) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3162439) (lf 1044943976341749798) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074084997) (lf 819740903416971292) (lf 1044953873557159998) (lf 11074084997)) (node (lf 8338730055520019054755) (lf 864785694911365164) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120453701) (lf 134705745051690) (lf 44535120453701) (lf 44535120453701)) (node (lf 1957999) (lf 8191291198819703324692) (lf 1957999) (lf 1957999))) (node (node (lf 1302667) (lf 12482723851) (lf 1302667) (lf 1302667)) (node (lf 103915460059277) (lf 704564) (lf 103915460059277) (lf 103915460059277)) (node (lf 14966989007) (lf 7231844327605877866504) (lf 14966989007) (lf 14966989007)) (node (lf 2105533) (lf 828753601236353050) (lf 2105533) (lf 2105533))) (node (node (lf 10805764233) (lf 85766739230748) (lf 10805764233) (lf 10805764233)) (node (lf 9076653869361651925142) (lf 12482838586) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122060489244826) (lf 7674512144379207122956) (lf 122060489244826) (lf 122060489244826)) (node (lf 3326241) (lf 882802294994272292) (lf 3326241) (lf 3326241))) (node (node (lf 846764701413228684) (lf 837769590141796392) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 141300197744825) (lf 8412697194487219961932) (lf 141300197744825) (lf 141300197744825)) (node (lf 1859779) (lf 1044957168736649228) (lf 1859779) (lf 1859779)) (node (lf 3260753) (lf 114361558761552) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1630343) (lf 112159514787880) (lf 8781650087062056714310) (lf 1630343)) (node (lf 1026915284114751620) (lf 8412697176895033917484) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12175202411205714526218) (lf 134705745363024) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2023669) (lf 6272631657866327261206) (lf 2023669) (lf 2023669))) (node (node (lf 14026940557) (lf 126452897726536) (lf 14026940557) (lf 14026940557)) (node (lf 7449468971) (lf 123153758814260) (lf 7449468971) (lf 7449468971)) (node (lf 101553310987325458780586000) (lf 7305676339897124077576) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3195139) (lf 792723705108398112) (lf 3195139) (lf 3195139))) (node (node (lf 828750302433935496) (lf 837755297430192156) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 105016045559963) (lf 9150593969139103825978) (lf 105016045559963) (lf 105016045559963)) (node (lf 105785658228184424664121374) (lf 1044919785340747788) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309867) (lf 7674737337554715590692) (lf 3309867) (lf 3309867))) (node (node (lf 12819112095) (lf 105561572507688) (lf 12819112095) (lf 12819112095)) (node (lf 9445602263833815416992) (lf 136354475212896) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1892455) (lf 7010483405318030360596) (lf 1892455) (lf 1892455)) (node (lf 3375461) (lf 936857585956028486) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1106053) (lf 3506547) (lf 972885284000301124) (lf 1106053)) (node (lf 123708011454623) (lf 94562832252972) (lf 123708011454623) (lf 123708011454623)) (node (lf 11953832472922519257092) (lf 1117019159881777254) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131407143297191) (lf 882802293920530452) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000833945388945089052676) (lf 11543863340) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 162730472685604) (lf 918836583665713204) (lf 162730472685604) (lf 162730472685604)) (node (lf 5167947789) (lf 7010429355525432049672) (lf 5167947789) (lf 5167947789)) (node (lf 8523800631) (lf 7305766419586253045782) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013723795) (lf 119855827861590) (lf 12013723795) (lf 12013723795)) (node (lf 12550824083) (lf 12214403126) (lf 12550824083) (lf 12550824083)) (node (lf 65426915254343) (lf 8191210127429340741640) (lf 65426915254343) (lf 65426915254343)) (node (lf 3244301) (lf 936849888300892192) (lf 3244301) (lf 3244301))) (node (node (lf 120409073868947) (lf 10470015004) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356244535) (lf 8486484164185122619456) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332287299617) (lf 7010528436916257636364) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309887) (lf 972878685722574886) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1089541) (lf 3539327) (lf 999917876880851032) (lf 1089541)) (node (lf 6644080675) (lf 7084387488397454164012) (lf 6644080675) (lf 6644080675)) (node (lf 56630687899719) (lf 1103490770423824406) (lf 56630687899719) (lf 56630687899719)) (node (lf 15235375275) (lf 1044942875622146068) (lf 15235375275) (lf 15235375275))) (node (node (lf 253969) (lf 8456142859) (lf 253969) (lf 253969)) (node (lf 164929764409380) (lf 112155286896692) (lf 164929764409380) (lf 164929764409380)) (node (lf 5436465227) (lf 7674521149379438624776) (lf 5436465227) (lf 5436465227)) (node (lf 136905775456441) (lf 8781587010278994346006) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10256777031044682629126) (lf 10469310492) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015777091735) (lf 981884782781349942) (lf 105015777091735) (lf 105015777091735)) (node (lf 16644833497) (lf 5534689831825006821388) (lf 16644833497) (lf 16644833497)) (node (lf 3277079) (lf 7969930276531855818784) (lf 3277079) (lf 3277079))) (node (node (lf 1946329101) (lf 94566456066088) (lf 1946329101) (lf 1946329101)) (node (lf 105565935583414) (lf 8456421448) (lf 105565935583414) (lf 105565935583414)) (node (lf 1153045214162190496) (lf 7305793435686459179020) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3293511) (lf 8781623047872106397734) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221601413) (lf 918820095219302428) (lf 8781541999571487998020) (lf 13221601413)) (node (lf 29140078370853) (lf 94566456295468) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120453641) (lf 134703329247300) (lf 44535120453641) (lf 44535120453641)) (node (lf 8523735087) (lf 1044953870738587668) (lf 8523735087) (lf 8523735087))) (node (node (lf 1695903) (lf 12886007872) (lf 1695903) (lf 1695903)) (node (lf 103915728511117) (lf 15435874356) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040714443) (lf 792723703497785352) (lf 16040714443) (lf 16040714443)) (node (lf 140753864851644) (lf 101166882177050) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 14563860617) (lf 981870486713958428) (lf 14563860617) (lf 14563860617)) (node (lf 12953526455) (lf 8043699252721969889338) (lf 12953526455) (lf 12953526455)) (node (lf 745549) (lf 8781316788803793485836) (lf 745549) (lf 745549)) (node (lf 3211559) (lf 972874287541846052) (lf 3211559) (lf 3211559))) (node (node (lf 2214846491) (lf 1026920777309929512) (lf 2214846491) (lf 2214846491)) (node (lf 106115557171377) (lf 15033172054) (lf 106115557171377) (lf 106115557171377)) (node (lf 195719848542244) (lf 7674521155976508391444) (lf 195719848542244) (lf 195719848542244)) (node (lf 3211609) (lf 130854233178222) (lf 3211609) (lf 3211609)))) (node (node (node (lf 79791760605864921497911300) (lf 9060401192) (lf 1044953874765119568) (lf 79791760605864921497911300)) (node (lf 30239321546787) (lf 9150611975841031946284) (lf 30239321546787) (lf 30239321546787)) (node (lf 13893214411) (lf 5460866824533992112136) (lf 13893214411) (lf 13893214411)) (node (lf 2023651) (lf 7305658333195195957270) (lf 2023651) (lf 2023651))) (node (node (lf 11879587985) (lf 13690830859) (lf 11879587985) (lf 11879587985)) (node (lf 106114751766673) (lf 126452293746740) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008921229322190992) (lf 891809492369981448) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3285391) (lf 792724804620042272) (lf 3285391) (lf 3285391))) (node (node (lf 972878685320429704) (lf 837755301054070812) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 105015911276699) (lf 1035930177333149754) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025195679) (lf 7010483400919983849484) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522861) (lf 7969930278730879074340) (lf 3522861) (lf 3522861))) (node (node (lf 14966579355) (lf 704552) (lf 14966579355) (lf 14966579355)) (node (lf 6644342851) (lf 136354877866086) (lf 6644342851) (lf 6644342851)) (node (lf 13208400242012121219110) (lf 1044923084412551188) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3539301) (lf 1071965574777389126) (lf 3539301) (lf 3539301)))))) (node (node (node (node (node (lf 155653) (lf 3260783) (lf 127557845778520) (lf 155653)) (node (lf 1318945) (lf 16643981352) (lf 1318945) (lf 1318945)) (node (lf 13624713411) (lf 1117015860944044118) (lf 13624713411) (lf 13624713411)) (node (lf 135805726957799) (lf 8191093040436098662420) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 106507) (lf 126453166161960) (lf 1071984269159415896) (lf 106507)) (node (lf 56628540203047) (lf 864791188308672564) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698504387) (lf 828739306377019400) (lf 14698504387) (lf 14698504387)) (node (lf 1728691) (lf 972874286602321942) (lf 1728691) (lf 1728691))) (node (node (lf 1543675923) (lf 14630469643) (lf 1543675923) (lf 1543675923)) (node (lf 12886352016) (lf 8043618185729653817398) (lf 12886352016) (lf 12886352016)) (node (lf 1728595) (lf 127555161096200) (lf 1728595) (lf 1728595)) (node (lf 3482023) (lf 7305676353091263610912) (lf 3482023) (lf 3482023))) (node (node (lf 50031738740763) (lf 864776898818342940) (lf 50031738740763) (lf 50031738740763)) (node (lf 855787295844155546) (lf 112163071557696) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 123160269275294) (lf 6125057699778824273932) (lf 123160269275294) (lf 123160269275294)) (node (lf 3522869) (lf 828755801064947750) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1138823) (lf 3449251) (lf 972886383511928902) (lf 1138823)) (node (lf 123705863938193) (lf 1035922479140732972) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907840311429) (lf 1103489669972656136) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076870067985174806694) (lf 127555161194516) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112710479126669) (lf 100059182432267) (lf 112710479126669) (lf 112710479126669)) (node (lf 10994466657705893576714) (lf 1116994970222805044) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 130305886871693) (lf 7969660047360073564168) (lf 130305886871693) (lf 130305886871693)) (node (lf 16712130743) (lf 7969876227838769135638) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220629) (lf 136348502523990) (lf 1220629) (lf 1220629)) (node (lf 169328347742228) (lf 119858981978166) (lf 169328347742228) (lf 169328347742228)) (node (lf 103367511432038939215151126) (lf 7969885227341442498568) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211535) (lf 7305793446681575456800) (lf 3211535) (lf 3211535))) (node (node (lf 8043618172539877081226) (lf 94561490010152) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 69823350956063) (lf 1035933475868033088) (lf 69823350956063) (lf 69823350956063)) (node (lf 141302345490641) (lf 936845488912203788) (lf 141302345490641) (lf 141302345490641)) (node (lf 3473729) (lf 8191210143922015158310) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1409392645) (lf 9060401163) (lf 8191237178713918963774) (lf 1409392645)) (node (lf 12013838499) (lf 8486340038001930223660) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768226848774) (lf 134705744969760) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 130857051963562) (lf 8191246162823429537812) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 647199) (lf 12214255627) (lf 647199) (lf 647199)) (node (lf 97318390292645) (lf 13690830900) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 792718205939564552) (lf 6375989323) (lf 6375989323)) (node (lf 9445854497302812360920) (lf 7010483408616565243930) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12282224791) (lf 7084324429206577840156) (lf 12282224791) (lf 12282224791)) (node (lf 105015642841239) (lf 864793387868880954) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909840411) (lf 6272559594774731063308) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244315) (lf 8781623044573571514400) (lf 3244315) (lf 3244315))) (node (node (lf 103914386186389) (lf 426024) (lf 103914386186389) (lf 103914386186389)) (node (lf 21475369022) (lf 13690912844) (lf 21475369022) (lf 21475369022)) (node (lf 15504023779) (lf 1044943974596919308) (lf 15504023779) (lf 15504023779)) (node (lf 3195211) (lf 127555161374762) (lf 3195211) (lf 3195211)))) (node (node (node (lf 73735) (lf 85767678558219) (lf 1044953873959813188) (lf 73735)) (node (lf 88255274378863047984037892) (lf 11543429164) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933703852041) (lf 1103496271069052996) (lf 48933703852041) (lf 48933703852041)) (node (lf 3014766) (lf 7674539171474529533974) (lf 3014766) (lf 3014766))) (node (node (lf 5435957261) (lf 1035933476472012864) (lf 5435957261) (lf 5435957261)) (node (lf 8707709976289488486564) (lf 8456421428) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1712209) (lf 792724803009429512) (lf 1712209) (lf 1712209)) (node (lf 1720444884026638398) (lf 999900282681540634) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 12416360585) (lf 6863008536317934354460) (lf 12416360585) (lf 12416360585)) (node (lf 1531963) (lf 126456320278586) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 6125012663782550487052) (lf 1826911) (lf 1826911)) (node (lf 3424553) (lf 936849888569327652) (lf 3424553) (lf 3424553))) (node (node (lf 4228112411) (lf 1008908577555300392) (lf 4228112411) (lf 4228112411)) (node (lf 141300197695649) (lf 123159932829786) (lf 141300197695649) (lf 141300197695649)) (node (lf 130307766132901) (lf 7010456383720266088468) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162463) (lf 127556100948030) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 155659) (lf 3408241) (lf 891817192172601406) (lf 155659)) (node (lf 10625756967207516225552) (lf 1117012562409111592) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14161600707) (lf 8412724223781565628506) (lf 14161600707) (lf 14161600707)) (node (lf 135805324288167) (lf 7305658332095684329492) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1155211) (lf 819749693805658123) (lf 1155211) (lf 1155211)) (node (lf 88859811120685952352403462) (lf 100061329932340) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436448843) (lf 8190984947447971807240) (lf 5436448843) (lf 5436448843)) (node (lf 2023543) (lf 882806692101259286) (lf 2023543) (lf 2023543))) (node (node (lf 1812127763) (lf 15301640203) (lf 1812127763) (lf 1812127763)) (node (lf 3557187619) (lf 864791188845625398) (lf 3557187619) (lf 3557187619)) (node (lf 6107586627) (lf 909828288926007304) (lf 6107586627) (lf 6107586627)) (node (lf 3211529) (lf 891809493980594208) (lf 3211529) (lf 3211529))) (node (node (lf 102815008792731) (lf 9150503880653881835548) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685107373) (lf 123158187999296) (lf 12685107373) (lf 12685107373)) (node (lf 6510338081) (lf 6272640659568023879692) (lf 6510338081) (lf 6510338081)) (node (lf 3522871) (lf 972874287676063782) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1204363) (lf 3187075) (lf 936859785516154954) (lf 1204363)) (node (lf 15101075617) (lf 7084369473998944649260) (lf 15101075617) (lf 15101075617)) (node (lf 125357547602052) (lf 1103463281961631756) (lf 125357547602052) (lf 125357547602052)) (node (lf 136355080093924) (lf 127555698065428) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 112711552835717) (lf 112155286732811) (lf 112711552835717) (lf 112711552835717)) (node (lf 11611234467) (lf 12885426228) (lf 11611234467) (lf 11611234467)) (node (lf 130305886822541) (lf 5682272789415183171592) (lf 130305886822541) (lf 130305886822541)) (node (lf 206716307161176) (lf 8191246163922941165590) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10537312403) (lf 1117012563684425818) (lf 10537312403) (lf 10537312403)) (node (lf 65424633159703) (lf 136351656640566) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426882121) (lf 7969930263337716285448) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326223) (lf 1044942876427452448) (lf 3326223) (lf 3326223))) (node (node (lf 2214830107) (lf 94562832187432) (lf 2214830107) (lf 2214830107)) (node (lf 96111964126363120197550110) (lf 15033172040) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123709622460577) (lf 855785093665898508) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195205) (lf 1044942876830105638) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630814725) (lf 85765396856843) (lf 1044943977952362558) (lf 4630814725)) (node (lf 15235080355) (lf 8043645201829859950636) (lf 15235080355) (lf 15235080355)) (node (lf 126457193447558) (lf 134702523793446) (lf 126457193447558) (lf 126457193447558)) (node (lf 15906676941) (lf 8191264177221939052564) (lf 15906676941) (lf 15906676941))) (node (node (lf 1187975) (lf 1008906381418037302) (lf 1187975) (lf 1187975)) (node (lf 103915460059301) (lf 1035940071326974004) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449862223) (lf 6125039683181291503624) (lf 7449862223) (lf 7449862223)) (node (lf 9445854496202495295672) (lf 792723704705744922) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10134659209) (lf 819740897712701468) (lf 10134659209) (lf 10134659209)) (node (lf 135802505322647) (lf 8265006138411358617658) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245001371) (lf 7231790286609372577804) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211553) (lf 7010528450110397169700) (lf 3211553) (lf 3211553))) (node (node (lf 103914386137229) (lf 126450682724392) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691421873) (lf 126457528238156) (lf 106115691421873) (lf 106115691421873)) (node (lf 1892579) (lf 1044949472155140108) (lf 1892579) (lf 1892579)) (node (lf 3178833) (lf 104465954111550) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1122439) (lf 1116978478555529244) (lf 1044949476047454278) (lf 1122439)) (node (lf 125355869642914) (lf 126455380754476) (lf 125355869642914) (lf 125355869642914)) (node (lf 12101460473106039078920) (lf 1103500669249847366) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 974899) (lf 7305631311597431685142) (lf 974899) (lf 974899))) (node (node (lf 9731940489) (lf 589835) (lf 9731940489) (lf 9731940489)) (node (lf 8707709976289488437388) (lf 119855223881780) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510223437) (lf 1044926382142177288) (lf 6510223437) (lf 6510223437)) (node (lf 141303889002688) (lf 7453376403172240179226) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 14563942537) (lf 8412535038512355262492) (lf 14563942537) (lf 14563942537)) (node (lf 1414164371814563866) (lf 102263037804602) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 69825498701911) (lf 7010456379322219577356) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195179) (lf 7305793448880598712356) (lf 3195179) (lf 3195179))) (node (node (lf 6375858207) (lf 1026926274868150312) (lf 6375858207) (lf 6375858207)) (node (lf 9445602264933595545760) (lf 14630764634) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9003056068993060733092) (lf 1044919785877618708) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3342687) (lf 999906881227702340) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 548883) (lf 3539313) (lf 127556101013566) (lf 548883)) (node (lf 123705863954589) (lf 819749693805723692) (lf 123705863954589) (lf 123705863954589)) (node (lf 1613893) (lf 1117012562812010586) (lf 1613893) (lf 1613893)) (node (lf 127008828350631) (lf 7305676346494193844244) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1155085) (lf 94567328710700) (lf 1155085) (lf 1155085)) (node (lf 1035927981061849222) (lf 100064014286900) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436448837) (lf 6124985639985762959368) (lf 5436448837) (lf 5436448837)) (node (lf 8121147447) (lf 972878684648833046) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 16644137080) (lf 12013707411) (lf 12013707411)) (node (lf 12282388643) (lf 8265006136212335362102) (lf 12282388643) (lf 12282388643)) (node (lf 48934106587207) (lf 127555697967112) (lf 48934106587207) (lf 48934106587207)) (node (lf 3326217) (lf 855785095008075808) (lf 3326217) (lf 3326217))) (node (node (lf 120409073885339) (lf 125354795368476) (lf 120409073885339) (lf 120409073885339)) (node (lf 12684992669) (lf 12885934144) (lf 12684992669) (lf 12684992669)) (node (lf 6510288977) (lf 7674593209172499939340) (lf 6510288977) (lf 6510288977)) (node (lf 3473723) (lf 891813892429758502) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597587) (lf 3383707) (lf 999913478834339920) (lf 1597587)) (node (lf 2617548835) (lf 8412535047308448284716) (lf 2617548835) (lf 2617548835)) (node (lf 47833655337027) (lf 1103490770289606676) (lf 47833655337027) (lf 47833655337027)) (node (lf 15906463915) (lf 7674728321559367811092) (lf 15906463915) (lf 15906463915))) (node (node (lf 7527046280383705464964) (lf 9060401204) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1417261) (lf 1035933474257109044) (lf 1417261) (lf 1417261)) (node (lf 1062962225558880396) (lf 7231799291609604079624) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 141303956300009) (lf 7969930271034297679894) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 47830836371475) (lf 126452897923174) (lf 47830836371475) (lf 47830836371475)) (node (lf 101717107957927) (lf 8412697182392592056374) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691900407449987498056) (lf 1044953869933281288) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3162391) (lf 8191246169420499304480) (lf 3162391) (lf 3162391))) (node (node (lf 18143888187405) (lf 1008900880973791272) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691372703) (lf 1032264) (lf 106115691372703) (lf 106115691372703)) (node (lf 1013431976446263456) (lf 999900281742016524) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3211591) (lf 7969930279830390702118) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221568645) (lf 837755296490422283) (lf 7674737355146901635140) (lf 13221568645)) (node (lf 1351717) (lf 918828887084433452) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 16443179184) (lf 48933166964805) (lf 48933166964805)) (node (lf 8523735143) (lf 1044949472692011028) (lf 8523735143) (lf 8523735143))) (node (node (lf 1695883) (lf 12483387450) (lf 1695883) (lf 1695883)) (node (lf 103915728511141) (lf 14630469684) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040730831) (lf 7305631303900850290696) (lf 16040730831) (lf 16040730831)) (node (lf 2007277) (lf 7305658335394219212826) (lf 2007277) (lf 2007277))) (node (node (lf 12416458903) (lf 918820090991247388) (lf 12416458903) (lf 12416458903)) (node (lf 9076626847213796245654) (lf 981886979388538938) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122060489179290) (lf 7969660049559096819724) (lf 122060489179290) (lf 122060489179290)) (node (lf 3195173) (lf 891809494249029668) (lf 3195173) (lf 3195173))) (node (node (lf 846763051944411276) (lf 864791188308672552) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115691323553) (lf 8412724216084984234060) (lf 106115691323553) (lf 106115691323553)) (node (lf 1859747) (lf 792716007721582612) (lf 1859747) (lf 1859747)) (node (lf 3342673) (lf 118759605272664) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1122313) (lf 1105960) (lf 1044949476315889738) (lf 1122313)) (node (lf 125355869642884) (lf 9150566939844758159404) (lf 125355869642884) (lf 125355869642884)) (node (lf 12175256455500821782538) (lf 134705745428568) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 2007267) (lf 828752501456273430) (lf 2007267) (lf 2007267))) (node (node (lf 10805715081) (lf 136348502523976) (lf 10805715081) (lf 10805715081)) (node (lf 4228243495) (lf 1035953265466703924) (lf 4228243495) (lf 4228243495)) (node (lf 123709085573325) (lf 101166882029576) (lf 123709085573325) (lf 123709085573325)) (node (lf 3227907) (lf 7305649331493499338784) (lf 3227907) (lf 3227907))) (node (node (lf 972865490509791368) (lf 7527109337371195686940) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 103916399648939) (lf 1008908579568877626) (lf 103916399648939) (lf 103916399648939)) (node (lf 105785658228184424395685918) (lf 6272613637970259607564) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3391789) (lf 7969885242734605287460) (lf 3391789) (lf 3391789))) (node (node (lf 14966595743) (lf 589864) (lf 14966595743) (lf 14966595743)) (node (lf 1597507) (lf 15033417824) (lf 1597507) (lf 1597507)) (node (lf 61029808365639) (lf 7305631310497920057364) (lf 61029808365639) (lf 61029808365639)) (node (lf 3391845) (lf 972886382975057990) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 999906881764573252) (lf 1138821)) (node (lf 10805813393) (lf 11543150636) (lf 10805813393) (lf 10805813393)) (node (lf 97926681079912863791333380) (lf 1103463281693196296) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805189808295) (lf 891809493175287828) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81000834017446539126980612) (lf 94563771711499) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 162730472685576) (lf 12482723892) (lf 162730472685576) (lf 162730472685576)) (node (lf 114912724082885) (lf 7231790284410349322248) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986798679) (lf 7674701301061115166742) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161207443) (lf 123154362794070) (lf 14161207443) (lf 14161207443)) (node (lf 837769598262853778) (lf 100064014434358) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48934106488855) (lf 1044939576281907208) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260685) (lf 999900283084193824) (lf 3260685) (lf 3260685))) (node (node (lf 6862900449933387776138) (lf 981870486714236956) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 69823350956091) (lf 9150566950839874437184) (lf 69823350956091) (lf 69823350956091)) (node (lf 12986944728738332016672) (lf 101166882062348) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3350935) (lf 999900283486847014) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 85771235328007) (lf 127557845844056) (lf 872488965)) (node (lf 2886000675) (lf 837764093523214380) (lf 2886000675) (lf 2886000675)) (node (lf 47834057990211) (lf 134705744887830) (lf 47834057990211) (lf 47834057990211)) (node (lf 130857723248842) (lf 8781532965983954173972) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 385041) (lf 9329164340) (lf 385041) (lf 385041)) (node (lf 1351104630041640972) (lf 589876) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436465223) (lf 7969669054559328321544) (lf 5436465223) (lf 5436465223)) (node (lf 136905775325369) (lf 1044953870872805398) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10256777044238822162438) (lf 1026906483658653724) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 101717107859607) (lf 1008906380545622070) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 5682263784414951669772) (lf 1794139) (lf 1794139)) (node (lf 3293463) (lf 8191291205416773091360) (lf 3293463) (lf 3293463))) (node (node (lf 88521223397525) (lf 100059182432296) (lf 88521223397525) (lf 88521223397525)) (node (lf 105565935583390) (lf 1008926169741606984) (lf 105565935583390) (lf 105565935583390)) (node (lf 1859683) (lf 7674728317161321299980) (lf 1859683) (lf 1859683)) (node (lf 3342663) (lf 1044957170481479718) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074183301) (lf 10470088732) (lf 7969930296323065118788) (lf 11074183301)) (node (lf 55528357437477) (lf 112161729380396) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933166964745) (lf 134703463465030) (lf 48933166964745) (lf 48933166964745)) (node (lf 13503584176538181550126) (lf 1044957169273520148) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 927828394321723526) (lf 12885426187) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 130304007577741) (lf 16643981364) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972615) (lf 828752500516749320) (lf 14966972615) (lf 14966972615)) (node (lf 69826438225983) (lf 891809493577941018) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14564139159) (lf 1008892084880834588) (lf 14564139159) (lf 14564139159)) (node (lf 136902151184567) (lf 12482953274) (lf 136902151184567) (lf 136902151184567)) (node (lf 745501) (lf 6272568601973985820684) (lf 745501) (lf 745501)) (node (lf 3227943) (lf 127555161325604) (lf 3227943) (lf 3227943))) (node (node (lf 2214846487) (lf 100064014286888) (lf 2214846487) (lf 2214846487)) (node (lf 106115557171361) (lf 15301640278) (lf 106115557171361) (lf 106115557171361)) (node (lf 1603336999258325028) (lf 8191029990041315360788) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3227993) (lf 882809992380973118) (lf 3227993) (lf 3227993)))) (node (node (node (lf 9740205152082650513412) (lf 119855827861544) (lf 8781623070961850581072) (lf 9740205152082650513412)) (node (lf 30239724216359) (lf 1026915281496997932) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410282221763) (lf 5534653800828964536328) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023635) (lf 855780696290476054) (lf 2023635) (lf 2023635))) (node (node (lf 14027071633) (lf 13691347020) (lf 14027071633) (lf 14027071633)) (node (lf 105564995944592) (lf 136347898544180) (lf 105564995944592) (lf 105564995944592)) (node (lf 114912791199888) (lf 909823890879496200) (lf 114912791199888) (lf 114912791199888)) (node (lf 3293443) (lf 828753601639006240) (lf 3293443) (lf 3293443))) (node (node (lf 972878685320413320) (lf 864776895194464284) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 105015911211163) (lf 918839882200711232) (lf 105015911211163) (lf 105015911211163)) (node (lf 123160269373646) (lf 7305631306099873546252) (lf 123160269373646) (lf 123160269373646)) (node (lf 3375413) (lf 1044949473765752868) (lf 3375413) (lf 3375413))) (node (node (lf 12819095703) (lf 14630469672) (lf 12819095703) (lf 12819095703)) (node (lf 5033746499) (lf 15436071014) (lf 5033746499) (lf 5033746499)) (node (lf 13208400242012120989734) (lf 8781370836397368541204) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3359079) (lf 936859784979284042) (lf 3359079) (lf 3359079)))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 1071975470382039128) (lf 286725)) (node (lf 53328528777233) (lf 1032232) (lf 53328528777233) (lf 53328528777233)) (node (lf 14161584323) (lf 123153758814294) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777095) (lf 1044925283435839508) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 221195) (lf 136348502523944) (lf 221195) (lf 221195)) (node (lf 88858040197222780681601030) (lf 100060390408244) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8043708269824413548682) (lf 7231754255613330292744) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1108019663920054450) (lf 999895884366594070) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1812111379) (lf 14630871130) (lf 1812111379) (lf 1812111379)) (node (lf 1466419) (lf 8264979114614571089974) (lf 1466419) (lf 1466419)) (node (lf 6107619411) (lf 855785093397463048) (lf 6107619411) (lf 6107619411)) (node (lf 3547567) (lf 101166882226208) (lf 3547567) (lf 3547567))) (node (node (lf 85231410240267290920763402) (lf 10469572636) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 846779546229620890) (lf 9150503900445091135552) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610177917086) (lf 792723703766220812) (lf 122610177917086) (lf 122610177917086)) (node (lf 3359031) (lf 101166882275366) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1204359) (lf 3473785) (lf 999907981276201030) (lf 1204359)) (node (lf 123708011454621) (lf 1116987273641361452) (lf 123708011454621) (lf 123708011454621)) (node (lf 125358017388738) (lf 1103490769484300296) (lf 125358017388738) (lf 125358017388738)) (node (lf 136904835916005) (lf 855785094202769428) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 112711552868493) (lf 102263909990452) (lf 112711552868493) (lf 112711552868493)) (node (lf 10994520702001000833034) (lf 102263037575220) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 130306155323589) (lf 8191020976244990836744) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577781943) (lf 1044942875756363798) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182836931262867980292) (lf 9060728918) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1499191) (lf 123157516910646) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 8191246156226359771144) (lf 1777753) (lf 1777753)) (node (lf 3244303) (lf 7674728328156437577760) (lf 3244303) (lf 3244303))) (node (node (lf 1286173) (lf 819749693805658152) (lf 1286173) (lf 1286173)) (node (lf 34638576148527) (lf 13690830920) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025113761) (lf 972874285931233292) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522881) (lf 1044939578295173158) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630618117) (lf 85764591550475) (lf 7674737351848366751806) (lf 4630618117)) (node (lf 15235063971) (lf 837764097147093036) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768159698950) (lf 1103489671851704356) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941733) (lf 1044943975133790228) (lf 1941733) (lf 1941733))) (node (node (lf 647215) (lf 100064618528822) (lf 647215) (lf 647215)) (node (lf 103915728511147) (lf 981896874993221684) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449731147) (lf 828747002958528520) (lf 7449731147) (lf 7449731147)) (node (lf 9445854497302812360888) (lf 7305631313796454940698) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 100615985488019) (lf 94568469331996) (lf 100615985488019) (lf 100615985488019)) (node (lf 100617327796375) (lf 105565599039546) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765570287405265141786) (lf 792714907673067532) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3277083) (lf 1044957170078826528) (lf 3277083) (lf 3277083))) (node (node (lf 103914386186381) (lf 5771788328) (lf 103914386186381) (lf 103914386186381)) (node (lf 175926223028256) (lf 119860458373196) (lf 175926223028256) (lf 175926223028256)) (node (lf 1876195) (lf 8781541968785162420236) (lf 1876195) (lf 1876195)) (node (lf 3244363) (lf 855785095679164458) (lf 3244363) (lf 3244363)))) (node (node (node (lf 188423) (lf 981870490002604060) (lf 1044957172494745668) (lf 188423)) (node (lf 125905692565667) (lf 119858310889516) (lf 125905692565667) (lf 125905692565667)) (node (lf 12101460473106039095364) (lf 1103500669115629636) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 24696963152) (lf 8191048005539336503318) (lf 24696963152) (lf 24696963152))) (node (node (lf 2214731785) (lf 112155286896647) (lf 2214731785) (lf 2214731785)) (node (lf 8707655931444491223180) (lf 1026940568519524404) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436465229) (lf 828753600028393480) (lf 5436465229) (lf 5436465229)) (node (lf 17249018081) (lf 127555698114586) (lf 17249018081) (lf 17249018081))) (node (node (lf 14563844233) (lf 7084369465202851627036) (lf 14563844233) (lf 14563844233)) (node (lf 34638576050203) (lf 136351925076026) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034775) (lf 6272586616372495335436) (lf 53332690034775) (lf 53332690034775)) (node (lf 3457321) (lf 127555698196516) (lf 3457321) (lf 3457321))) (node (node (lf 6375596059) (lf 102263037575208) (lf 6375596059) (lf 6375596059)) (node (lf 141300197630113) (lf 125358956118106) (lf 141300197630113) (lf 141300197630113)) (node (lf 128108474179749) (lf 7305604288900155785236) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211615) (lf 891820490170613828) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 286731) (lf 3441009) (lf 936853188446388286) (lf 286731)) (node (lf 10625756967207516209168) (lf 1026943867054456872) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 15235342531) (lf 9150593986731289870426) (lf 15235342531) (lf 15235342531)) (node (lf 128108608413863) (lf 7674593213570546450452) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1269899) (lf 837764092583575563) (lf 1269899) (lf 1269899)) (node (lf 127005875298467) (lf 981884780365135924) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921869) (lf 5534689829625983565832) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523817079) (lf 891813891356016662) (lf 8523817079) (lf 8523817079))) (node (node (lf 5570224147) (lf 15436144742) (lf 5570224147) (lf 5570224147)) (node (lf 3557187603) (lf 105565330604086) (lf 3557187603) (lf 3557187603)) (node (lf 14698569923) (lf 936849886690279432) (lf 14698569923) (lf 14698569923)) (node (lf 3227913) (lf 936845490254381088) (lf 3227913) (lf 3227913))) (node (node (lf 120407194837147) (lf 10469687324) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685107357) (lf 125357211287616) (lf 12685107357) (lf 12685107357)) (node (lf 53332690018385) (lf 828753600296828940) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359035) (lf 127555161341990) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335435) (lf 3219847) (lf 999910180299456586) (lf 1335435)) (node (lf 123708011454609) (lf 819749695013699628) (lf 123708011454609) (lf 123708011454609)) (node (lf 1026932878448541828) (lf 1103490769752735756) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16644907238) (lf 7305766418486741418004) (lf 16644907238) (lf 16644907238))) (node (node (lf 112711552966797) (lf 112159514787892) (lf 112711552966797) (lf 112711552966797)) (node (lf 12550774955) (lf 105558888153140) (lf 12550774955) (lf 12550774955)) (node (lf 1062963875027697860) (lf 5903633718300100444168) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 25233924214) (lf 1044943975268007958) (lf 25233924214) (lf 25233924214))) (node (node (lf 10537312389) (lf 1035951068658057312) (lf 10537312389) (lf 10537312389)) (node (lf 11437512784544503578662) (lf 12214845494) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769417) (lf 8191291192222633558024) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178773) (lf 8781532972581023940640) (lf 3178773) (lf 3178773))) (node (node (lf 15944730714125) (lf 11543085096) (lf 15944730714125) (lf 15944730714125)) (node (lf 96114251527134608588390430) (lf 15301640264) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 141302345441441) (lf 891813890684928012) (lf 141302345441441) (lf 141302345441441)) (node (lf 3227973) (lf 7674737338654227218470) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9463472261) (lf 85771235524636) (lf 7969930293024530235454) (lf 9463472261)) (node (lf 12013887651) (lf 8412580083304722071596) (lf 12013887651) (lf 12013887651)) (node (lf 126457663250566) (lf 1103489671985922086) (lf 126457663250566) (lf 126457663250566)) (node (lf 15906676909) (lf 1044946174157078548) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302673) (lf 1116992772206690358) (lf 1302673) (lf 1302673)) (node (lf 95119232770189) (lf 1117004865827602484) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 792721504474497032) (lf 14027448523) (lf 14027448523)) (node (lf 2105589) (lf 7231862351899992031258) (lf 2105589) (lf 2105589))) (node (node (lf 12416376981) (lf 837755296490618908) (lf 12416376981) (lf 12416376981)) (node (lf 7010591510958326464662) (lf 8412580091001303466042) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120410684874907) (lf 7305577262904345001996) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244321) (lf 101166882258980) (lf 3244321) (lf 3244321))) (node (node (lf 720662262378037388) (lf 136347495333928) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691389105) (lf 136353133035596) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007363) (lf 8781587004781436207116) (lf 15504007363) (lf 15504007363)) (node (lf 3211601) (lf 107764488994884) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1237127) (lf 9328558120) (lf 8781587036667273412678) (lf 1237127)) (node (lf 1026915284114751620) (lf 136350985551916) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663051) (lf 134705745281094) (lf 1663051) (lf 1663051)) (node (lf 811059) (lf 7674566193072293806102) (lf 811059) (lf 811059))) (node (node (lf 10805715085) (lf 123154362794056) (lf 10805715085) (lf 10805715085)) (node (lf 3154468903) (lf 1026943867054456884) (lf 3154468903) (lf 3154468903)) (node (lf 6510223433) (lf 792727002032717832) (lf 6510223433) (lf 6510223433)) (node (lf 3162371) (lf 7674737332057157451802) (lf 3162371) (lf 3162371))) (node (node (lf 14564139169) (lf 819740902544556060) (lf 14564139169) (lf 14564139169)) (node (lf 1414162721943142426) (lf 8412697184591615311930) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825364451415) (lf 7231817308207136849932) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244331) (lf 7969876235535350530084) (lf 3244331) (lf 3244331))) (node (node (lf 10805829787) (lf 1035933474257109032) (lf 10805829787) (lf 10805829787)) (node (lf 9445602264933595480224) (lf 125359358771296) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9003074083391570215076) (lf 6272613642368306118676) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490145) (lf 127556503601220) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 548899) (lf 3359091) (lf 891820490707484740) (lf 548899)) (node (lf 12953329823) (lf 837764092583641132) (lf 12953329823) (lf 12953329823)) (node (lf 42336097181763) (lf 1035951068054077536) (lf 42336097181763) (lf 42336097181763)) (node (lf 135805726941383) (lf 7674611227969055965204) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 42334217805837) (lf 918828887084204039) (lf 42334217805837) (lf 42334217805837)) (node (lf 126456052375686) (lf 864793387331960884) (lf 126456052375686) (lf 126456052375686)) (node (lf 44535388872717) (lf 792714907404632072) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523800679) (lf 999900282413105174) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161191059) (lf 1106046) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 8412580088802280210486) (lf 12282388627) (lf 12282388627)) (node (lf 52232775721031) (lf 1071957875511640072) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178765) (lf 882806692772347936) (lf 3178765) (lf 3178765))) (node (node (lf 120407194820755) (lf 126454307012636) (lf 120407194820755) (lf 120407194820755)) (node (lf 864795044787617948) (lf 105561572687936) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 6510288929) (lf 8191102043237306908684) (lf 6510288929) (lf 6510288929)) (node (lf 3522875) (lf 909828290939273254) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597603) (lf 3408255) (lf 127557308973136) (lf 1597603)) (node (lf 2885984291) (lf 8486322023603420708908) (lf 2885984291) (lf 2885984291)) (node (lf 56629748359235) (lf 134705744871444) (lf 56629748359235) (lf 56629748359235)) (node (lf 16040878251) (lf 7969876226739257507860) (lf 16040878251) (lf 16040878251))) (node (node (lf 7527046286980976582794) (lf 5771788299) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 24741897609229) (lf 1116998268757737524) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062963875027648652) (lf 7305586267904576503816) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 141303956299993) (lf 8191291199919214952470) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 47832447049751) (lf 774704900767809564) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107957911) (lf 8486484158687564480566) (lf 101717107957911) (lf 101717107957911)) (node (lf 1549304248956297288) (lf 8781623031379431981064) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3211543) (lf 1044943975939096608) (lf 3211543) (lf 3211543))) (node (node (lf 2214830101) (lf 1035922479140667432) (lf 2214830101) (lf 2214830101)) (node (lf 105015911309471) (lf 119852807929928) (lf 105015911309471) (lf 105015911309471)) (node (lf 1153045214564909216) (lf 127555697999884) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3227975) (lf 1044949473899970598) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000375941) (lf 864776894657298443) (lf 7969885260326791331908) (lf 10000375941)) (node (lf 29139809902627) (lf 11543314476) (lf 29139809902627) (lf 29139809902627)) (node (lf 40136939708425) (lf 134703329181764) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927727) (lf 8781587009179482718228) (lf 7449927727) (lf 7449927727))) (node (node (lf 1302663) (lf 102263037575179) (lf 1302663) (lf 1302663)) (node (lf 97318390243469) (lf 15033172020) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198023) (lf 7674566185375712411656) (lf 13893198023) (lf 13893198023)) (node (lf 2007229) (lf 792727003240677402) (lf 2007229) (lf 2007229))) (node (node (lf 14563942551) (lf 10469408796) (lf 14563942551) (lf 14563942551)) (node (lf 9076653869361651826838) (lf 102263037689914) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410617757850) (lf 8191020978444014092300) (lf 120410617757850) (lf 120410617757850)) (node (lf 3309861) (lf 909823892758544420) (lf 3309861) (lf 3309861))) (node (node (lf 846764701413179532) (lf 12214255656) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 141300197744817) (lf 9150593979034708475980) (lf 141300197744817) (lf 141300197744817)) (node (lf 1876069) (lf 7231799298206673846292) (lf 1876069) (lf 1876069)) (node (lf 3490135) (lf 122058140155998) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9740061023700435124228) (lf 327691) (lf 1044953874362466378) (lf 9740061023700435124228)) (node (lf 1368103) (lf 8412724198492798189612) (lf 1368103) (lf 1368103)) (node (lf 12175256455500754599946) (lf 134705745477726) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2007251) (lf 1044925283570057238) (lf 2007251) (lf 2007251))) (node (node (lf 11879456905) (lf 9060728904) (lf 11879456905) (lf 11879456905)) (node (lf 7449468967) (lf 1117018059967332404) (lf 7449468967) (lf 7449468967)) (node (lf 123709085556881) (lf 855780695350951944) (lf 123709085556881) (lf 123709085556881)) (node (lf 3252619) (lf 7674584212968361459744) (lf 3252619) (lf 3252619))) (node (node (lf 972878685320429716) (lf 102265050841116) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 103916399583387) (lf 8486529196882861523002) (lf 103916399583387) (lf 103916399583387)) (node (lf 105785658223678075989245982) (lf 792721504742932492) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3440941) (lf 1044943976207532068) (lf 3440941) (lf 3440941))) (node (node (lf 10671579287) (lf 13690830888) (lf 10671579287) (lf 10671579287)) (node (lf 4765294659) (lf 136354743648356) (lf 4765294659) (lf 4765294659)) (node (lf 61029808136231) (lf 7674566191972782178324) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424613) (lf 999907980739330118) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1204357) (lf 3375481) (lf 127556503666756) (lf 1204357)) (node (lf 12953329821) (lf 94563771777068) (lf 12953329821) (lf 12953329821)) (node (lf 11953940561512599404548) (lf 1103464381204840456) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9076870068535266394310) (lf 909823891684802580) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 81000834017453136196747268) (lf 981879282806915079) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 162730472669192) (lf 981886979388424244) (lf 162730472669192) (lf 162730472669192)) (node (lf 114912724082829) (lf 7305577260705321746440) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986798647) (lf 7969849206241004863510) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 123151745466379) (lf 12013756563) (lf 12013756563)) (node (lf 169328347856932) (lf 112162400469046) (lf 169328347856932) (lf 169328347856932)) (node (lf 52232641470487) (lf 7305793433487435923464) (lf 52232641470487) (lf 52232641470487)) (node (lf 3293453) (lf 127555698163744) (lf 3293453) (lf 3293453))) (node (node (lf 8043492070650799079562) (lf 8412697168098940895260) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738356211743) (lf 1008911878103760960) (lf 35738356211743) (lf 35738356211743)) (node (lf 123710025179345) (lf 855780695619387404) (lf 123710025179345) (lf 123710025179345)) (node (lf 3375425) (lf 127555698212902) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409359877) (lf 100064618266635) (lf 1071975470918910040) (lf 1409359877)) (node (lf 3422871587) (lf 102266124582956) (lf 3422871587) (lf 3422871587)) (node (lf 98530627489893313900199942) (lf 1103490770692259866) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130857723248810) (lf 7453376399873705295892) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 647185) (lf 837769595577647158) (lf 647185) (lf 647185)) (node (lf 164929764409356) (lf 119852807815220) (lf 164929764409356) (lf 164929764409356)) (node (lf 6376005711) (lf 8191029983444245594120) (lf 6376005711) (lf 6376005711)) (node (lf 141303956185305) (lf 1044957169407737878) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10256777044239291965446) (lf 1116978477548240924) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 135802102669479) (lf 8486529194683838267446) (lf 135802102669479) (lf 135802102669479)) (node (lf 6107586587) (lf 5903624713299868942348) (lf 6107586587) (lf 6107586587)) (node (lf 3326231) (lf 1044949473497317408) (lf 3326231) (lf 3326231))) (node (node (lf 88521223397517) (lf 102258474123304) (lf 88521223397517) (lf 88521223397517)) (node (lf 105565935550622) (lf 119855223881800) (lf 105565935550622) (lf 105565935550622)) (node (lf 6913040483) (lf 8781532961585907662860) (lf 6913040483) (lf 6913040483)) (node (lf 3424585) (lf 101166882308138) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13221666949) (lf 10469212171) (lf 1044949475913236548) (lf 13221666949)) (node (lf 55528894308389) (lf 8043699245025388494892) (lf 55528894308389) (lf 55528894308389)) (node (lf 48933703852101) (lf 134704134553680) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911055) (lf 828747003898052630) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 12886040640) (lf 1187857) (lf 1187857)) (node (lf 103915460010125) (lf 1032244) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714439) (lf 7231862342004387381256) (lf 16040714439) (lf 16040714439)) (node (lf 1720444884563640414) (lf 972874286870757402) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10805747849) (lf 1026906483658752028) (lf 10805747849) (lf 10805747849)) (node (lf 16711622839) (lf 119859250413626) (lf 16711622839) (lf 16711622839)) (node (lf 794701) (lf 792716007184711692) (lf 794701) (lf 794701)) (node (lf 3260711) (lf 855785095276511268) (lf 3260711) (lf 3260711))) (node (node (lf 4228128799) (lf 864793387331960872) (lf 4228128799) (lf 4228128799)) (node (lf 106115557105825) (lf 15435874390) (lf 106115557105825) (lf 106115557105825)) (node (lf 195719848296484) (lf 1044917586854330388) (lf 195719848296484) (lf 195719848296484)) (node (lf 3277145) (lf 891817191635730494) (lf 3277145) (lf 3277145)))) (node (node (node (lf 9740205152083120300038) (lf 119856096297000) (lf 1044957173300052048) (lf 9740205152083120300038)) (node (lf 56628003282983) (lf 1035922480751755308) (lf 56628003282983) (lf 56628003282983)) (node (lf 13758980291) (lf 5682227753418909384712) (lf 13758980291) (lf 13758980291)) (node (lf 2023603) (lf 882802294054748182) (lf 2023603) (lf 2023603))) (node (node (lf 14027202705) (lf 981896878281670732) (lf 14027202705) (lf 14027202705)) (node (lf 12886352044) (lf 837769591081353270) (lf 12886352044) (lf 12886352044)) (node (lf 1008921229322190992) (lf 936845488643768328) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3318163) (lf 7231871362397781671968) (lf 3318163) (lf 3318163))) (node (node (lf 1269787) (lf 105563585773596) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 12885491776) (lf 102816351084699) (lf 102816351084699)) (node (lf 1008928926708908190) (lf 7674566187574735667212) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391797) (lf 8191327236412815376420) (lf 3391797) (lf 3391797))) (node (node (lf 14966579351) (lf 15033172008) (lf 14966579351) (lf 14966579351)) (node (lf 5570617411) (lf 16644030584) (lf 5570617411) (lf 5570617411)) (node (lf 131407277777123) (lf 792723704303091732) (lf 131407277777123) (lf 131407277777123)) (node (lf 3408231) (lf 972891880533196880) (lf 3408231) (lf 3408231)))))))
set_option maxRecDepth 524288 in
private def p38745 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x194064806505221c9c19386f6a41b037407880fb03ad482e3d9870a8dff019404586ff23c9482640a87a90f4e0f22903c7430f69481624484fca3434684106520387fa11da893c2ef224d480607f91fca3ff1ed43e2c82f0f8947f604880dc8aef1b742bb51dd80ca47728a5c06523f91ede064914b02751c8e06487230e4e20b440e870b0f6e47f603c8009087d47ee07891f980e203728fbc46109e547be0f2808723dd47d60688300a3e7134c2cf8582a3e30cac89a51ef821a0cac8b951ed807a02728f5c0d1060947a6387876ea3cb12ec03283fd23c9479e03291e588b611028f1c09301b9478607780dca3bf16b428051dd801201e2396c72d0191476e032813aa3b3033c18051d7873608228eac70f0fa1474e39180c8a3a309d414448199062206433851cf873a274a8e6c0650532010403b515787860c1289ac06522ae1fac3b082870026001c89a515780ca1c4c39e9156875f1b741d74799900e1e628e5c3c323930ad417e513b8032032489d86f28ee71fac3b947af903a1eba8e3c271238b090c17447bd8f3a1ef28e1c3cf0609470687f910d23011d663ac80c8a37f016416791bd848609aa392c725019142ee06484f321761c8a8ddd191079146e639c8208a36f09048a151b580ba45d28d9c06501c2026403c91b18e1e1c6a151c367054546be0fc83bca35b022415151ab85361d9c413477f90621dfa8d4c39d0789469e0788304a34b20dc3c8c8310f21468e03280e703ba082409c91a1a29a1d3a3b8c8070ee1467e0678304a33b43fc8cdc30b221d462e078918aa3331f543ce8720889301cc26884030891465e3b987eb0e3d465607d8304a2d3023407882d722d1464e11685baa323208c3d1518f905643fa8c6c7eb0df9462e16b8300a3131e0c3b3c8130ecd43fe34786ae8fc720c43f1478fa1fe1e3a8c3c35b06a5208e41288228e571cac064518586160c82882c3c5220a1e3a8c1c6990ada1b8a8c0c30b063d45fe0fc83c0a2fb0c441d4836a906720d441991108e631cc4417870ca2f70c2c1b5878f106a207c357517989aa03728bbc4e10b051c060768700a2eb0904135476b905a1daa3aec81d0eb91ce63a7870f903a1c3a37bc6f70e7145ce03380c9229605028b8c8350f1d45be06d83c0a2db0c7c8b5d10d0d5d1dfe3bf831e8e3320bc38c47f3a11e1fca895c5db0ce244ac3f9516980b202c28adc08900d208f48ad82a522cf1d6c3b6c82f0ed9459611383f2a2c701a48ad514983b606ac064809b0eb31c8c41687168e03023402780b08dff1ef406487010e591bc63ac87610de21bfc38587bb2291458639380c8a293452403d515f81921104393915d903a1eda8adc23d051145661fe8521088d1ce639c8138a2af01dc0028138a2ab014c86051538126454626780dca29f452c06446fb8df603228a6c81d0e71452e39c881d0e4d1bee37d8728a29300242204735905a1cd28a3c0670082039c8a2c077224b0324892870aa28701c419c82908e77201c3a346fb8df61cec09c5131a2621d628a0c1e3027144fe41687588e8720bc3a1513d89b2161a3d9c82d0f6544ee4178724a2730f541de47c98e8e201c3e451378e96082a0d0c08f03411d7e39d88070ebd44d609c807722671cd4898c82d0e1544be3a6912d905e1cc2895c835102d44a637f876084eb1d8406486ff0e5509b6136802104e9069604781a4a24f08f414341a582320692892c82d0e45448e03882410521204633287058e0a2042890c6ad0e07208c381880f0cc9447e34787090dc1447603984030899446e011803704d5446602a90b2a22f03dc1805091811e06923c6c68f21211c1e383878ca1f743ec3c751158496093434350ef872643ba384c7091065444e05284b6a2231a3c37150f7a1ee1e3a887c321221b2084885c8310efd442641187030f460f12384c709103e1ac2883c6a50d121ba41ae86c8a1ab435401c51058e121e7a881c05904dd440634d86e2a1ff1c243cf83c6a1fb1e7c3c3c8350f0d1e063c083c70e061e8a87dc8350ef943e61848281065d43de41a881ea1eb089c2dd50f3904a1e02878c0a5044a074a877c223014a074a876c649090212ba281c6df0cc620cc41a880a89f313e40688502a1d7007c01a8428a1d309141218386a1cf090c16682b2a173102c85c46cd8dce1b32872c38d070d438e1c886daa1c3116469450df80e61122000c009000a000425e84590a3a10fc09d90dd8f72436e403873a8897112c86cc6010c161a1a86bc0d501b200e286ac245048e1a1a869c07309ae1122868c4e101b9433e0fa857ea19b1a8c36550cb806a04c23f2c82d0fc9432606680d70461431e2d390c589a61402861c06d01ee0202860c06d010142fe07d90bd87c20c1285dc82d0f9942e604984d7090d16c62d886daa16f169436d50b58dd61b6a857c093080a42ba2c0c0730806112a2bec58101b615f2859c06d01f20202858c1f50b4e134c2c150af893a133c24350ad89a21122855c6510cee42a61ca86daa14f19dc852c3930db5428e12482b2a1431abc2ed88210feb20c43fa509f8cee427632886daa1371a1433e81f703f20d4a84cc0ab0da61b4427b8225096e425e02f81d6a12b045c09081d0a1271a3c312865321231abc370881f211f20d4419508d8242067a845c6950d614226188839b06d1421e27584ef17ad) (ReplayFast.packedGroup 6 0x7b473352ff83ce079475052fd8e321ed297dc441241601ea6cfc2f91b3d483e0fa80fd241d05060338521105a43740a052f9808a019c07192f5103a4bde39a8716a5eb06d404c52f38d1609c2978c5cd0c794bbe021845708824bb69058078a5d74ba47fa84631fcd4ba622b845d1fd54b9e02780b2a5cb07dc08c819ca5c7194425a52e18a96423296fc0992516082a96ec0f725b7015486052d983d20cac09c52d781ca011c24b809ca503191c94041a1833a06840908550a5ab03fc180523d8baa48f230bc4d30b09184601a8115022e114430886170d0d103e207840d0d0d4b4e2d684f8a5a30f3c96252cf881210a2966c30525970f9c1ef86daa5931344228520385ba480a963c3cd060544c611a91cd22620a1a962c0ff06094b0e15a82fea58312fc3e152bf80de07f406e52bd87b61b6a95dc03d08c2125c95cc079236346c404d52b78c92190a95ad0fd078944de39a9136a567171c2f452a5877a0efc1c792a4a43701bc90d52b187aa4652957c2f322c14ab61ea8304a5570b7436d52a986ce0bc43a0876b2552004c15452a986ce07940c352a7877e4a961898386a5470ecc06e52a18402484294fc20121a14a76330929b8b9a190a94cc59b09e54a5e1fb843ea52b192c175529382220522948c1fd00de45e2947c03521bd4a36105809b25171c643a65289881210b2943c4e10cc14a1626e8450a507137422752818b8e190a93fc7330e3549f68968128a4f7475427952798e72082a93bc40324eb137486f52738e820622938c7330251465e01e80e1232d49be1858368a4db125c04d526b807a01da934c42d0c9a12ca933c31f24cb442c3d083c4a4c7166c10552618c0e114292fc5e723cd497609d875f0519496e09d90db0df10d5e0778356a4b3179c92bc6c30c6149562ab858685c30b8416f86daa4a717cc31743d387a61b6a928c40321bd493e2908140a49b1f0c89b524b8b3e1402924c1a7026148d6014826aa4530fdc220521386ca0ee2901c4ab01690b9e26f80dc85c70b9c36c82e2a3ef016407782df039602c28f7c6490db51f5e2f3842c8ce31f5c33851ed81e612a405a51e7880610b28edc64b05d1465e04c91970549474e3d383c6881310242038686a3a3016417084ad016946ce15a80b0a2f7079c3e1515b80ee44cc8a043578a0248d427e434f869e19fc1ab46f780e21bda865c02321951d660428758a2b301a48e851498d2a45ea8a3c0e32291112e039844a8dff130c37f46f180d61bc2870c1dd228d0a8e04482a2906b03a48fb48318116480a2bbc4cd0aed20be17a91ee905b13148ac4825810a46ca40ec1dd245102060398080903701cc909481783ba476a409c4bd23cd202604291ec900f0bbc8ad480380ba09aa400c46521c101ee032807a80ef019403b407d80ca01f203cc06500f101fe032807e830f021c0c3428780d20a1a04ec0850139027e042809e854b02241524189810e06220c5c0870315110e0358442888301ac2204099810a0262239c08b08e510fe035843e888f01ac223444580d61112145c06905150a36034828c851301a4144414180ce050209dc067027504f6033813c827f019c09f413980ce04e2238c08b08e111d604584748137021404d42a981120aa223bc08b08ed0a9e04482a68fef209440047bf904a1efa3c5c8250f151d9641287648fe320943fb477590621dd237ac81d0de91f7640e87dc8e67207439947c3905a474a377c82d0ddd1ea641687c28f4f1ea43d347978f521e5a3c2c7a90f091dee3d4877a8ed31ea43b447ef8fe21fba3ebc7f10fad1ff640988028f83204c3e047f990261fe237ec8350df91fb641a87fc8f3b1e743f647e18f3a1f823eac79d0fa91ec63ce87b08fd71fac40447578fd61d5a3f4c8070fd11f7e40387de8ea3201c3a846f3905e1bca3d6c82f0f591d5641787548ce3206c33846fd902e19c200cc6fd00311be637c80188deb1bd400c46f38de60062377c6ef003146e607380652371449e0349126a28304340339140a47f076c91f46cd8d121b32866c6892199439e04890e6a15b01cc85650c781fa431a243c093090d02e604680b8816b023405a45eb8d1617aa148c07105210a560388294852701c4149429780e20a5a159c0910565428e04890a28d8b1a24362414980de0522059c08d016502c604680b0816f023405b45e98d1617a22f8c68b0be117b634585ec8bdf1a2c2f746c78d121b1a365c6890d951b2634486c8a11b023c846419f811e067a0cec08f0339068e04781a2889b01cc226444f80e6113a869c40b21a5491e02990c2a48b03e48aa52438c9a1b6a8dcd1b900ed490615a826aa47f021c08381a9030d48f62e98038a47712a427e52398dda1b6a91bc7830ef3204c3bc5235895616c2919c6eb07224272918c651095d48be2f3842a88a301cc228522d83ea161a3cdc5a30ee307d42c247478ee21d1a1f8c7eb0f350fa61f886d307d11f2e3ce87caa4571c5c3a0c82d0e8109d613a828ca31b009c01982908ec300648c68760a453041409c522781ee488a912c035085d488e1ad8304a443023c0fd9210a43f03dc182521d81f60c0290dc1f101b948661208270a42f09041375215819e03442c3472989ba1892064c7290191484e07f84d101b9484607f920f89a603723acc759013925964b283a112e11c9e10f83f28def)) (q (ReplayFast.packedGroup 6 0x4fde08f811503a14fd61c68382a45703940f381af0a8a49b491593dea7e70fdc22a843ea7e308d49f7c2f705114fb625d848b08e2106c3d787c6a7d7435c22853e989be11429f3c60f27694f961658300a7c7128c9f0c405090d4f7e08381af0311152e2a59090a7bb445414853db81624f661c786daa7af15140c553d580ce07ac39553d381de06fc058441388261a1a9e8c0cd0196101402f8038a79f153485c53cd85de0a329e2c0ed21814d3698886b2a67f071499f422f845e13dc2dc5337872a074c0eb811321214a6e1c5934ca4d301bc036822d02e948960388293005e03728b6c8210fea17628b5c38b0db5438e37590e2a21b45ac3fc85db0cd619bc357910d064545ae3c1882706463d4633686ae9e9b20343344f4983a6074402b80b49daf120425a4ecd8bd617a403093369d8b1b4423d84b29ce70e5432880af05d137ce00f92249be309741614def87420f1a6f1c05b0171366e0498091253536363fa8d75901a1992439c39110e535b66738f9308ae3e526b4c7f1101d1b1e37486c69acf49a42584d5d84ba177a495c4eb0cc52456049808f0aa923f629c86c890c33b1443088bf0ac623f245fc09301224a040468031003a192445f48ff8cc21912466c6530dc121c66f88de3035635221b3c36710e2226a45fc42d096921c6438864b0722023400e8091005e09c4175487190e20f8c441c39110ff1a2c439c64f0db521c61c8886f811a024417482e30c9e35ea433c7f90f05213e184832086cf0d8448a8367109e22fa42dc393011a023c7a4484f90e21a54453825b10930c248b643d187521e321b3cdf3056a024c00e8091005e216c1f0836707a2213c766928104dd0f46048808f1dad0d9e762822d07ba0f941e883e1005e0a4415a8093003a0244135884910e6219c1b3928110de3d42439c5611199219e15a801d005e09ac04680911ce621bc34586db0c9a21cc04b8d8d1aba0cac6cd485b9d8a21fc44182b501963b0418088af0126024494080d510ce216c32488b9a53a190242dc85b030623fa433c55b10ce24aa457c0d501a6024c04785850aa9220e15a801d005e220c7a6884f04d63b32441c2b50196024404783011dad213e046808f056e35a2424c2b5003a00bc13582910122214c424884f04b63b3473983671ea121fe1b089151d8a21fc4298849109e1a5412d916b230121fe15a801d005e359c13583db07963b140498091278a21fc6b6836725023b34437c86f04b60984441486f90de097445c487390e6096c4574d678dd60ad406980cb06020f041f7487f8122359c43f81ab035e37ba43fcd67011a02446a281a91ae9219e046855b10ce21fc04b825d1b0d3d3615a8de49e93089c0e94e739e9a39cc1958f48a77b189c1384ecd811e3b32762c393011a023c10f81d29d830074017826a9be7034c01681488bff17fc3434de1a5e60baa6b3c08d0122023c6b38ec1036a37826bdc01d005e09c26b6c08d011e35b49de8df3035e35ea6b6cd6d1d894f2e3838330a79302340478ec31ad606d46f147078e0e20aa9e3c50109654f16016801d02614f0e10f83eca783023404793bf8442074a6f2c0cb060135b66f281b51ad94ef60d481ab1a954eee1248292a77344cc09c53b780b602d2128c24f04a21a1a9dac24105254ece99e839501654ec603482350ddd4ebe26383fd0bee111a9d6c10d0f6d4eae04584c50f85418e2c8859b1a5d3cae02b93a89e533ca42c7859b1e553ca683185931e514ea607882c901694e9e0fc837d03394e9634b86e0a74703ec0f980dca7430f8417f539f81f64e760fa80dca737137c227539989a213f29cbc2c5272b090c15953939e323f4480681f307aa0ee2419c833103d4e46247848b1a994e3e3828826a5db4bb421f538d81fa03bc6a9538b807a4e26247809aa70f151423853858e761c7404d538383c604340c3538181d212ec3db537f81d247329bec04b02514dee324863ea6f3118c3988078a6ef04140868d3c8e631cc409453758806016c25680b526e7193c21753718de61c323dbc0670f6d47a68f491aca6df01849b6c5e704e14dae0308038a6d308dc15b91aca6cf173c9b2c6a70d0d4d8e17d83910ca2029c174536181a20a4c9afc02121814d760fb81190291177626b85dca29f07748a7813ea6b707e41be83b8a6b30df4159535787320a841c05355877a0dec952535385ba4d4607880b4a69f43cc3d1534d87620c4c1c0534b815e075a9a3d34707e54d2632a8664a68f4a842dd53458b7e176a895c5bf22554d0e29c85b6a6831ba436d533f822606722eec40b08a110c633785dc884f109c0118430a67b03cc05a533b80b64ce62519337880a10a299ac6c50cf617aa999c2050b6d151e2b78546a6630e741b6532f810a022415f532d815e06540ea532b8d1e171c24085510c7a194c994c5650dbd4c9e18483a106614c963c990f323094c8e15790e4a643171c31e531f844e0fb298ec4810aa14c6e2e58038a6331a3c35852438d16490a98bc5cb0b9200e298ac67b0bdd4c4e1c686daa62346441e3530f844a085406e530d857e1de43ca530b87320f1a984c2af0c7d4c1e0b481d0a60b0abc1c0530386160dba8bfc37d22fd478604691e0a603007c13552ff84124a2c04c4ee980b602ca733c05d04e1398673081e325fd39867338e6103d63ba2733c1e903ca) (q (ReplayFast.packedGroup 6 0x10041ff9173065a0ca435686fd103d17866528459194509d60368ca700de323c64c888704ea32440b78ca508b2147465185a7123909d60368071192a329c0378c8f183a326403980630056006c10281dd02ea50cc2cf85a1194623bc7dc84bd01d610b4a0188010bc2324c36d8235281e32ac2fb82f7121e1894353927f19360cac41f8274a81f01b460e806f040a05d42d0859f194623bc7dc88010db600ac00d842d0bc210a407584bd0a72326406c80cd004e00a4a1b843b121e503c289854909664a7416993db056550de329806d00e232540378c8f00c6211449294390f1a249aa07c06d183a03343028687281e0d6c1828c96910f0364066806d0b1213bc44394370a02328aa28c7b922ba436c8b0800d027550de2c48379286e13bc44380d9019a01b4a2885011a1d51460b4888700da036406684ef0a0234b2a27c5c50bd5451e318862f0b8a17ba49ac0cd0c62193c18048b1810e451a443d451110e05a4a27488789de516c22e88870d662084414910b0fde16742b0893504aa0c94458545f81ce01c40378eb51f6a3dec0ee804123720f14a2cc2f523e124d606c80cd00e201bc2808eb51f6a3dec0ee8041053246e41e18934910f516c22e845728b25144277837901b2033403880290a023ed482e945d1ef60a64443545d8bce399aa2dc379286e13bc06c80cd00e65172a2cd451289e5164a2d545d8a0241a2a2dc379286e01cc0b49070a8b31174a28944f09de036406681690a0241eaa28c4ef01b20334a2894578a023952a2ad10b0649514627780d9019a01cca2885011c815146277845727fe38d40388e0f2806380c14c8874986700ac00d868b085a30caa27c4ef01b20334a2785011c55513ea28816309de0364066944f06f250daa29d03d08ba40a2a28c06f00da50cc0bd544f8a0240caa26d01f08ae40a2a25d0232893115c80c5415a8265052a23c011088d51160e680b0a887009c00d81c50261500e2f39402a883179c16b826e9d8f021401e809b0e361c5c387914d0f8601dc13e8138918706d44614d719ae23b1c0d78d7c9ae306d40d48d70a87f1cd409c543d8d1e1b7aa1dc4810c7950e619582f5229d50de2978529124950d632880af096d50ce1bc853aa2230e74888542f87fa11c2a0ec1e32759504606b8027033e4f64848540f804e00a418e838b06c549fe06b83cb077d466e3bf88209903097c8c04c7fa3361aca478c8f1190206bc66148f1836a06a463f48db84c2177a461c09b24fe04a2420c06d010a022c4208c85094634321bcc8db06f223c446192fb11d54d561828cf4a5f71b0c066807300da0c1467a845b1fa1499e4728d0a9faf01b468a4fb980da32a2003c017000e4bea7bfc06f00da3302497c92f1fae503a491c38f283923c61b088f111b601cc48b902708b623aa478c0d901ae01b42c28d1291df01cc477845b08c238ca477c07300da327c2298c9c91cb116c2309016900300ac00d85e308591b1e352835d0d8d0de648b8378850b473438582850f850de61bc88db00e201b400d80291a663ee443a829920763dfc841835f11ca09c21bcc87500e601c403783790dd2441c1b089171f3a1b248138e970d4623ba1bcc8010d4a035c038806f00da0d7c0bd834f06aa43241de837926a923be28e892291570c249334801a85e236c066807300da200422c8465060a33ea400c80111b222ac47788c111e2166c184825f063e23ce88587a107912006039806d11ca2004460828111e61a8ca0548e58c4e504427788e4a5df0fdc977543180e601c47c4542f91b623aca16c07300e201b422c846519d1236e48b88daa85301c47c554118c4e5042a00c2991a0141e69a2906b90ce0c7a49ac3051ffd23964658281125d236e49a836111b62394809d079258a400a472c06f11ca3adc809806f258a3a1a809c36112693f5e465892f05022202472c93506c201cc472851d20d601cc68dd2c51fed239649a80d71a363f5c1b0835f077e23944634fd7926a0d840378927126a035c4708fd706be0efc46383a11d413f5e47089351a3622d61af887b118e22d414c832b1f4b0ca49334d1b924e035c038836106be23841df88c707423e9249ac8db122e01bc0398071207640d48138e971f3a147449a86a30d4a248e49188c7050221ea49ac6c90dd24b147eb491781b2035c2c248e580de01b465f832b1a35236e46186c301b2035c2c294009187035c472836106be21d41df88c3122e01b446d88b1074250a2472d42d118650cca1680d701b21614a179431077e404c47289350876240a49ac8f707422362472c8e5074224d2a19c07300e21a8c2e68622a863035c06c8585285e1b1c351890311d610ec487542f80e6409aa16c0d700e201bc1a786a506aa1b1c18983bca857195436f542986121a6c88088371072442c3c5831f065e347614c8d1ca84f0f0ca0d542587424404a11c3c528431e9c41d541f803600a4326865104e54d2e1ca934aa83b06540e8541b819a0c12a0cc38b07dd505e038806d1a623edc14c8f7ca82b01c47c3541385323d3aa08c8c1050223caa07c07300e210ec7d9540d8c9e17c2a05c07300e250262e28622a80f01cc0368d0b05323d8aa02c0731fa1500e00d802904e1500681a93ff81b203342804de18dae37829fec0210521452e38887b908b6452a9fdc6f105114fe6340868504a5) (ReplayFast.packedGroup 6 0x24242008cc50b4a01cc4018e5308ca3c748114e5380e63c748124803880201cc729880320e1346e17791629007331420080731ca6242413a8d1b0b4e3ccc0738c6d00e23ec481285a5110e00a4924902f239a3dd44018e6725d6193c76386daa05f01bc0398eab0b4e3ccc0ee80e7205d4926200806f00e6394c755890904ea331468d85a71e66077407380711f62221c014945d1eea4734817c7110ea208341e192c51fe9394e48482750802331468d85a700de01b40bd8cc508c6242413a84011a36169c2d2807300de40bc79b8eaf20b231bc07381dd2492381436d806f00e63abc0388fb324fe413417a91f10532394c7bb4e0581b20334702524980e63fe40669222a13b0a64898502f998a118c48484010b4a0364066807309fa40bc63192eb258a411e1ed909d060140be06680d909fa122448482750802331468d85a70b4a00a4697945d094e12a48175045804e006c098502f8db6035c039807100de40bc8b583cb07b64cfc7ef8f891d023c346d18f551dba0cac073803d0532456a817c07300e2506c7c48f0d1b463d54073803d239a1c3438c880901360ad415b81a703563f041cb83771db9346e2d280731c2e409a2d2c0730dd640bc82285a51a354116039941b1fe611947fa502f8dd6116c22e90130b4a4076a0d8ffe998b1004484827500e601b46628d03203a3c74375941b19f54076681901d1e3a01b4375941b1a014076681806d08b23c74375941b19fd3fb641990fe9e3b05842dd4d0380e601b46858d1108b2343a662c27512121004681806f00da169c0bd80d9019a331427e4ee599923a5e1c6819c9c9b34a422a8d20998b242413a84011a0633146148e4c9cb3033400d9444985301cc0368c29184e11546124e4d8b4a03340368e4d1cb21b6c32883011a0139660368ec71a01393672685a500e601b472c8e97216e33ec763c3db25893a5e0368073019a19441808cfa9cb3033403684551a42396436d8651060233e272cc6d9228e01b40668361060a33e2726c027003600a4a0f880325e6393485b4e53804e006c01488031c9b0e540984d3380da3412662cd2f094e12a424e890904ea100468185a70b4a035c039807100de01b4699916b216e0f2c1ed933f19ee33ec6728d01199e32c467e8c83198a147426180e3105d34ce13a8d2f094e12a424e89090802340c2d392c5216e34cc039807100de01b40318cfb19ca34046678cb119fa320c0ee851d0116130c071943919ee0dcc1b88cc519de0bbc9d64d3384ea34bc25389090802340c24e90b70056009c00d8029085a04c41ca82b3250134be015801b0d1610b2681c07300da34cc6898d2708b234bc70b86eb258a340a70bc1610b6d381625384fc8803242413a806d080238142cf8e169c0b100413a806d1c0a385e0b48d129c0b09d448484011c0a221c066807100da168c2d08e1708a605a46738c231a12334471a86db1c9a0bbc17a8cf11a0e33d416392c69c9b114c0368d090056006c2148489108203ac0378cb303ba12f406680630f861d2c10683c326a938e606683009c2f10040368e1704e9242e0ca8313070523e647c84191215385e0b48d0e9c0b100413a807300da05a46854401921209d4200845708c210540398e170b3e381270bc07302d2512a200c90904ea221c039807100de018c015801b0802167c2d185a11c2e039c0b48e39085a38d434586db288639148118e931dc63e64043810d206e500c7b28041046a473438587350dde10d440b4e458036039c039807100de009c22d8e8f20523e540ee94031ec6473438887512492082a71cc8e5203138d6015801b085a19342144e1780e605a470acf1b08b63c62708cf2508b63c9a200c40102d2058c78e440180e61004702c169204d100622d8e050b561002707d04525a23fb2200c40102d240726dac4fd0c9a18c2200c0e700e201bc031802b003610b4214868b0c9a122424e84a90db605a4a218ee51f3a3a5c8178db5021a078c2004e0582d240d2701d0190b3e40726fcc2991ec9242644389089bd30cac823490f80e601c47d8942d1f5d2006836846520e109d6443827500e6243c720880100e601b464f8e4711de01c470694031bd23802400c27500e601b464f890f1c82391c2328e4301d223bc61a8e4500de37640388e0d110e0334015801b0b4616846fa81dd280620042168e010db6175c02082350532473438687110eaa1d44132820b041a0ad40d383c3072e02c46a781ab056e379c1bb8e149bd723bc6eec02b003610a2487c06d00e609d4722806f1bba4ffa13ac0d9019a09d422d845d121e396c72a924b1cb9243e13a8887121e4ffc22b845b1c6a37aca018e029bd701c47078de985322202487c27508ae30cc22e845b110e0334038806f0056006c4878deb1bb6383c71a8e510b4616846fb80e703ba500c400842d1c061b6c2eb8041046a0a648e6870d0e221d543a882650416083415a81a7078602c41cb8d5303560adc6f483771c2d37ae037806d1bbb167c2d38174921f30cc038806f00c639647298e111bba38e42d685ab1bf2039c6538489094e12744878e4d1bd6130c1fe94110a7a11c43e394030e1e47347024ca781b2033427e490f821a07740738489093a12a47268d570803130c1ffc1ab1d8d0cb60368071192a033417a8c9b2386325a194c5f705ee45848ae8447002a)))) (q (q (ReplayFast.packedGroup 6 0x9d42f0832d124e34bc64b8c9d1a8e12a47104c9d9a5e326c3618c971c42127407086310c5e179c2f9807100c6382470f8dff105a482c8e64c9b9a5e01bc6ed8e050b561b6c7638dd4924f0cb41428161124e34bc9ff86c31c42325e49a8c93a83630761f192bc924f03640669456865b09d42f084c9050a0584037806d08b6323c6548521124e0cb42c9816f19210cb60368c1d0bce324c278832c983b02140458c7b09463282196c06d00e2325411a832d00de323c0f5806322c21cb43ae879d0aea3274146832b192e307464d4c9d81b201b42f986550cc232aa493c5e108b60a140368ca924ae05822f0c28502c209d403985e1124e390427780731c8e05bc6fa8deb00e601bc6ec806d193e32740f580e900e238340318ca51a9e128c71f93ab0e16500c8e68e00994b01cc0378dd900da327c64e81eb097e03a4031808501921d4410694271c39327603880731c1a0bd470e8e2f183b0f3ca0d4927850a246e0b481608bf319542fc49098caa0e849d245e1850a058413a93ff02d201cc6978e050b561b6c2d6802b003637d42f0842890fb035c0139091071e067a2f0c06d00e6327c0378dd901ce07ac0388e0d0b12159406b8063091212742548e3f1a9e131401e83db1bce17840d081a72519178603980cd07160e341818e1c87b7039c1ed42859a5e058413a80d9019a01cc037802b00360a1470284290912127425485e11c523a3c8108daf03d61314280806d00e6342c07080711f2a01bc74780630b5a16ac78c86db28860f6c77045e1850a00ac00d8429093a38140368d2f02c209d42b2806f0bc232646598d0d0a424ffc2d586db2886331c2aa85451235178613a806f0bc23a64400c521120517862f082850056006c214849d1c0a34bc0b082750aca01c4037940327fe16ac48186db0a42510c7488e791cbe39d42aa8545053221f22f0c28500da058406c80cd00de14042d68172850b01b40b0827500e201bc03185e1099220047158d0f1d263e640f58521206e500c0b18f651e36010414c80e700ee1c2c3d98735027e205c0068015050a111a400c2750bc21324015801b0852122403681610aca01c4037845b1fae32646738cb31082058c0f5852119a203ac2c988010b721afc2938063287224946528926900301b40378909196517860b0827500e638a481181631e32164c03680731a16391478c43ff87fe342c231901687ff117422a8d0887b704341ff416184ea01b41ed88011852178460e8d011a5a159403684590a2e327448e81611a0534b6039806d0aca01bc6918d25196e163c28c8c9d123930760398c1d1a5a11947f94d2d80e63fd264ec1610b69307622e845b1ffd20061ed806f100238dc22e8e8507b6200471b845d200a09d471b83db100234b49ff845d1c4614842b28c1d193a4ba271bc3db00e601bc740827507b6200469693ff0aca01cc70e92eb1fea307428c8c9d1ff1385e88786ae9a67035c37583be9a5b20041ed8fd508ba501243dc51910f520061ed806d19ea4ffc1ed806d10023402652c329223d200613a880107b634cc039806d19f6159460e806d0a2e115467c8c9d89ca34bc70286db0d8224944938669271e43fa60ec6d31c2d20061ed806d192d0f6e06c80cd00e601b41ed85e11002327c60e8ca508aa32749628e0519b33364280480187b61784066880108ae11746198e3727fe4b147028cd9a1c60c02400c5e100e601bc0368e2902ea0f8496245e180e617844008e4308ca3902400c45d08b639422f0c07300da178464f43db84ea200466c83db1851340e2c88cd687b70f6ca0d4cd98dae1b4c36c856501b2033428085b725964b12400c0d9019a01cc037806d100230a46818d0b1a22308c22a8d0919b21402681cc2901b20334039806f00da1404681902518ba118c66c90169a0730a4037806d08ae1174633901b19b338142d8817a985301cc6818c2908ba331622d9032985340942d2c4652045100603684010b4a1164698480184ea20041f1941a910f416423190709003159406c80cd00e620046978161185216dc280888698d7115c22e9064910f200c22d845708ba4172401cc6b08c2318a400c5650db605842db88012835100622e840090034ffc03683cf1002221c662845906c224d44014cc580de01b466c8d2d197a164c484c5211239221e264807100de018c22d845d1e763ed475a904f01ce1484422943890034ffc039888710020d8449a48878aca01cc037806d19aa34948318cb70a322472401c45d1a6116960368d348803116c83d427584ea24242008cc50b4a200c22d845d110e394c81990bf0b75394e22b845d18ce1694037806d1ca6381436d8f751d8e05ea729cc6701b2033480d92c5208e13f2443ccc51006117422d8275121210042d28e5308023314401888725d1396611e9158910f1004662880308ba401413a890908023314401845d1e3a01bc742827512121004662880308ba3dd444380d700e200ac00d80291f1a3c44a2e80e703ba3d6c0208299046a4734385870d0e221dac3aa8751041608341e18e59056a0e34132933f0bae3b7c21581ab0952369a72cc1a700e23e3472c83971b4e0d940d58edf06ee3f0c17793689eeb169c0b0903a9e67219c2ef4f1d88ae117463385a51e663c72633cd2f18cd3cce36d8e0525d13c7622e845b1ca73c74819480384ea) (q (ReplayFast.packedGroup 6 0x4d2c180826b193d0b4e169870f007e01cc038806f189239ec08292709893039c036812500de47346438073003600a49798c48984f05840928c6303ae309c42e4c63850a0584073803f0e9a1c6406c80cd18c63224902809a993f50c48e68f549937006c91a4c95819a324660e82fc99131b5c36c80731b5e32546d14c6381ae03340398027034e06d46b8819d0716318a636c589050a058407380d7019a01cc013820b041a069c0da83c305a635c40ce8c2718c70e3417e8da2984f01cc0b0828505a606d46d78125184e38146dd84631b8637142cf86c31935309e0378073185e01b436d85ab02e90b4e0d481a700e601b409280d7019a01bc013801b016612a424f82d3184e067c6368c63190d31b6066801b0166127c0398463191219dc636859f0aa13226092806f00da321e6478174984f01cc61f8eeb191e118c77842d3819a069c00d80b10352039c01f80d700e601c40378063004e0b4c16f838d033a3bb47688ed91dd63b5473183f9239a04141ee870c850b0a144814329836a0ca2477c0cd00360b3c05843dd811208f4379432981c6026a142c16100da01cc0378cb7020a01c46748d0b184e049406b80cd0056009c00d82850652348c4778d250a32117c6938d1f192216ec64386d907ba346496c8737225a327c6448cc910fa06742a6838d27b612cc2144c8980da01cc0378cb7020a01c467492d90e6e44b464f876d05ea033400d8ca1191247dc05882d319c20ad467982350545328602281af0251327e036807300de32dc08281a7039604a40228c8887bb0f74036807301ae326466483bd0db201b4039806f196e041461380cd00360d941c693db191201140d7938302521d1639987449933035c01381c106e60672643c07300da309c6434c9180de01b42d48174990f38d436d48ef80da01cc685816f190e23ba645c04b2455321e0b0806d00e6342c142832902de348c66a80eb00de32dc0ee8589020a01c467480631916082c3a7914d103a4b641938c86991706dc0b04c879a663462477c16100da01cc68582850b1233541948d2301d623bc61380cd00361b6c71a8d1f190e069c0da8c89016619440584c8782c2012c03680730652348c075806f196e07741428589020a24be10592710e9d23be036807300de32dc0ee810500e233a406b806311de082c3a7874d229a1d0c40e92d9064e34641e583b906ca0dcc91f8cc891df01cc03681b51912035c066807300da009c00d81a703523b9405848cf836a4a32194c32900e601b469446bd80da01bc0ba432982c201b403782850652049435e8174918701143e0c0e311851af6036807309ca342c293846b0f82209c35986bd06b64b1467d46bd80da01cc361806f196e01c467488cf065634649688cfa865301b4039806f196e169c2d68d270a323492142c0d9019a140403680731a1601bc65b82851a4a05bc66a802b0036348c194859311de1b0c35e835f123610b4a05892e91df01b4039806f196e0a1429d8d24865301cc036806f196e0a14a198d24850b1464294852d06f224c20b0c0d9019a05842808329050a01cc03688ef1a1634242298d0e91df0a1419488ee924f01cc0368cd319ae114c66a491b80e601b46948d2108a634c2477c91b11dd20066458453190d09d667c845319fd0586194828502c209d4400806d194216b40b48c90900309d4194828502c201cc0368d0b1a12334422985ad1a1d09d64938329050a058413a807300da07844008c231932342c68484c908a60fdc6878c9f1952321464781cd208932a639080d9019a01b40318027010a038c023872d05ea0bbc27e8d0719e2122404d81a703564e9c6634c9f80da01cc685806f1966148426480d90f7a111c2f985f70cc2345a400c32902c201cc036880102d2327a647c5ab0db6036406684ab09f9200613a832900de01b448d8801191d328e037806d196a114c65d4ca182d223be03688ef1945326e3688c9b0b7130d6037806d183e32d42298cbb198216ac3618c34992b3074962492786520584038806d19ce05a464a432982c201cc0388329124e3e540b48e0c986b326c36d4927924e010c194816104ea01cc6508ca9195616242d685ab1a06078461a8e2918ba1b6c82280e7003600a40d38395194a09aca034c3580e605a46968c35183a3872696d2c51c39340e0398df502d23c62655d3ff1953249c230832902c201cc81181691c81329693c80769943249c230832902c2328448d80731c82391c3618c9a9943249c2308329050a03640668073289613f432883011fa1326e06c80cd1b6930ce2d693fe924f01cc1428329202e05840b48e3288db17142f4432988b6115c13a828502c20364066807308da249ca25850100e23e4c29081eb0992149c03185ad1e2e14e40738845124a0ca4359938f0ccd249e0b0828508ae05a46198e3b0d86325c70d45e18ae21e7439f446d80de3a340b48dd6865b16b478b42858056006c214828502c205a419643db80de01b40f081eb195d0cb624482750bc213241428d2f02c2159406b80cd00e2018c1968927193607ac290846d1f7239547098e05093a12a42d685ab1c9e35646fd86db011603841ed94391bda38947188373183a0c0c9a581a0993b1f14239446d84ea17840b08285065a249c64d8521082a149c3618c9d08da1f0441386b3124932760b082850d86) (ReplayFast.packedGroup 6 0x116c13c80e11b62039c70a8c5f019a0c1418083e707be4aaa13cc28508b601cc03882d304f2512c7cc9037239a20fa13cc2d3050a115c06c80cd00e209e462d8f93239a3d847e78301258a0b64871850084f3058401f82d300ee09e440194032829200e7028d2f01b2033466c92c484f30364066827920620f6624e84fc84f30a14169816100e23e7c7ec91cd1ece01bc74c810500e6514c01f807700c6022c26183fd04f21cdc6198f1f103a0774624827d22c109e60378e9900e23e7c06680630de60f7413d82791f921bec16281dd03d20bf478f83d520290b4e142845b01b20334039870b0f520b4ca269453206e321c2d684fb0912127481884c307fa11ca169c70b0e6a1c34142845b02c201c403782d3190e1c7c6148e931f32041496c900f10f60f642d1841720690f660b0828508b634bc38c803f0056006c21480d7004e122425084a31b62026c0d381af21923b8c1ec880290f70584142845b00de3a4c08280711f321c2c01f902d01160ff49d8883fa8063d9238fcc8701b203348ef806d02c204940378178882f07ac1f8c52102750b4e3858735050a116c22b845d02c201bc80d90191d1a041416985ad1c063c5c290881685a70a1422b845b27fe4062142c0d9019a01cc14282d307e2105c38f88e5107d1c7e03983f10e3e40a241fd1df2045200e8b5819c8e3f105c03983f1050a01c47ca82d3003600a4619902301d21c7c38591cd26da3d8a38fc3f1050a058403780731d1e041416984171866408c07488030b46409c0f584bf107e0e642d78c5d040a033400d87350e8204e41938fd127260f541b2871f0db632641c7838d1dc202c49c181af1b5d200e1f880731fa20fc4142816100de01cc747810505a6105c619902301d2200c81381eb097e20fc06692ac907f01bc0398e8f00e23e54031834f201a0bd4195883f0df5200e1f8807305a601bc74784171866408c29380711f2a15941bc84ef1262200c1cc832b069e232a401c0731fa2081480683d5269a238a20bc16100de0fc4036812502f10fc6169828502c20364066807300de00ac00d83f1082e200c7fa8e8108ca3fcc7fc8c2f09f610ac2d385e71fee309c43d4c2f80e60d5c6d180e100e23e242448c2f0e1a4734a018f54985f0384039806f1d0201c47c4803f004e1c6404d809d2806069c0d78c271eaa3b7415b8c891f8244c49d3832b1fbd243e015801b1013127421443579a5e0364066801b06ae12a49d9480382de0b4a39ec1eb0271105e142807305a61cf40b784168e7b0fc40398c3325d51c7e066802b00360c0c3289372882f105c232846320a9105e82b846120d10fc61f0941a8397072c36d42d3850a058403982d31e323c341f88e3905ba01cc6218c9287e301cc0378e6d020a01c4780803f00c600ac00d8d7d010a03841f8871f0e36026404d82b50912326c77a91cd046a1c34379841708523c9238fc0731afa03840378e6d020a01c4780870f229a473496c8ef51e423cdca0192d11e4a118479843f180e635f4070806f1cda04140388f01007e035c0668027034e35c40ce836510063c840f482f506564b648f8873d05320fc477a83ad07860bf415a82c50e3e3c12401c02701ae06741b280cd00e60f3c9d38f0523921c7e03880731e0208f417780e1010a018c015801b235a1dbc3b9870f0dea1c7c8e688091dea122420b8f37245e3c92169c07300de0b4c401890f185e07747404c2f80e63fcc142816101ce00fc23084ef04161d3c3878077184e01cc7f394031ff1243e6438c5109de0a142328461187e200c0b080e7024a033403980630056006c61d81dd121e0f3c105874f05fa45349a5881d064e10a41b1905725f64162487c161050a200c628846105a6243c2328c3b020a509c64f490f80e601c4617890e987701cc0378c3b1d5623bc7574c9f807e01cc0ee91a323720cac14c9043209a500c7b44c5190060b4c142816100e601c403790231f5e3aa4082941b07860f3c6f491a2987f200c42e4c2f98a23ecc477c6c3192d15ae0ee810501ce018c38587110e6a1f0c3a88817041616242b5943290070b4c142816101ce035c066807300e2009c00d81a7036a06a44018faf1b823bbc058819d056a0d94477916905923dcc7e591cd046a0bbc8f448ef80e63fca401c28500e601bc232880318763a3c7558eaf0d86325c740480385a601cc0388803121e31447ca8fb30d86325c7c4480382c2069c1428461187e11940da8073100636bc6e28c2f1b861b0c64b8da290070b4c142806d02c20494066806f003602cc058865111de05cc4018d2f1925200e0398803192523be47780cd003602cc230807309463f9a477cc8901ae009c0ce836500e6327c27488ee993f022c7f84c8980e6009c17a82ef1fbe4e9c7e048ef819a006c05882b503ba0414073803f00e6018c3e187250df61c2c3b68077184e09ec47791ad1f8130fe0d481a700e6033400d8c3f1ae23b8477580b3095a324c76e4c8782c20494037806d02e531b606b80cd004e006c0e38e9701610b4e16981dd00de01cc0f08ead02c201b409293ff18c7167c0ba42d381b20334169850098934534082881d04f61bd2613c07328621af614c8f5485a70a140b080e7024a0334039801b18da1d3c3878c2705a61b649d984a90d7a3124058853905b60b7c8a38ff898930334039801b0052))) (q (ReplayFast.packedGroup 6 0x1b5c36986d9019a006c1c693da8b3b01b467c45758db205bc06c80cd00da12d427d859f19f21b6425a80d7004e006c01488f90aea21f41b98551033a1a041ca826b0bdd15d6092806d11e2073c42e456b865a08e413a83790ad64ffc2d585750db61924653457580da1b543458c25096a23e22b5c06d27fe308464745438b561b6a21bc737086e1c9213ac285047201b41bc827488731d3c3a5914d0f8610de21c813a86f308e4196809d02de0a140b0806d06f2249c48d81dd0d8624d471c941b228e0ad41e182d7100201140da83df81c64bfa1bcc06d047630ac13ec23b02de036406684fd0a0238e42cf85ab0ca2035c066806d004e307436d8303072a0b6c1c6819d11e2218c2908d388477036406686c3258a24d4280863106021a2c8714239865a02740b78285019a006c22b827d047208ec1698c411e16480c649423b847209f41428457065a02740b7807104763bfc4018efa847708e413e828508ae0cb404e816f04760de46208f2d0d864b1449a8c1c86f334bc7028c92847708e4196809d02de0a140b0823b06f203846bb437982de00fc08280631aee3c4c21b94031de508ee11c828508ae0cb404e816f1e1508e613e828508ae0584196809d01b2033411c850103ba039c01f81050056006c2c4859f0b560de411d84290912233c1ef841725b236e49688da887bf039c066914d21b61d3c388820d239a0f0c1828dab2806361a11dc1dd020a08ec8a6874f041608340da83c3258a36821bcc58903ba039c066801b05a608ec8a690db0e9e1c44105820d239a069c1e180b1060a315c1708f528477105c96c8e0e84730774073827d050a115c0b0803f065a041403893ff0b3e16ac29c82390476105c1698faa8477162407380cd00e2006c8a6874f0416069c05980b1095612a47d68c4f05c2451a11cc32d0b3e16240ee8161020a0a1403882391b223eac0da9137082d08e6196859f0b1207742938161020a0a1403880630056006c2148489093a0de41ef9403119e364c6cb8d8509860ff42908417124a1cdc39f86b30f8a1bcc3de882108e208ec11c882d0a861a4440c43df820a36647de832925ee105a1bcc0850116364a13ec28508b6115c0b0832d013a05bc03883df06f2167413e856b1f6e1b0c64b94288ad7039c22b845b07be15d43f786c30e3e20a42b5471fa39a1c7a414c45708b60f7c01f81050e161cd440b8ddd086a12b42518c931ffa3d6404593b08fdf039c22d8457007e0414031905f282e3df403b82350e161c346ee87350946205c83a843501161bca2bac45708b60f7c066857520be474480082d7192915d622b845b07be1b0ca01856b992e3fa213ec45708b615d413e8dbd2806373213ec45b08ae01c413e8fb728063ea213ec1b5010a0954073803f00c6006c014856b00ee09f439b87192482026213ec1dd01ce00fc082881d102e09f413d8435087244ea2bac0e708b600fc082807100c61fbc2ba8fb7086e3df23f7c0e708b6036406b80711b2a36248e6870b0e6a105c2c28dca8e3f325c7ac456b836a02140ee80e7007e0414031870b0e1a1c442b58735225a1d4417a881d024e3e941044437810a10da2cec45708b60f7c01f810500e601c40318e111e063cfc2ce8d7f010a0384a018ef7086f08d421b91cd086a4dc22cecddd095a324c7874437846a0a6404280e1239a1c2c39a913f276204ec21b80c3051115d6361853a86f314e42c4845708b605bc1bc941b007e0334038802b00363c3c8008fe91f16039c0ee842d2806175c7ac8299239a08d4652870d034e06d43aa8da5236609921bcc3df00e221d41bc90011fd23e2ca0182991eb10f7e6978c6486f3307464b8e3520bd0d5e2898686865b05841428125065a117422d835706f249a480e437982c20494037806d02ea0584092835724d2169c1028589050a0cb422e8105013a0f7c290837911c210068dd86b287bf0a1422d845d20250de606b807103d613242908417124a238439f835f0f3a231c2ba83a1077e22d47d14357865a0a1422d845d013a01c41ab83790a4224941b088e1116a4ffc7da4379850a0cb422e845718ce116c04e837927fe100464b8ffe86af03640668501050a0cb422d845d08ae41740388fb508020d5c29085230d5a20a441587ef0f4e500c7bd8299110201c47da8f7b053216742b0945e86af0584196828508b600fc22e8105024a01bc036891d0d6605d441482050fde167420b856124fa1cda196c32d050a1474481432d82c20494037806d02ea02740368279a17e340204ec28502c201b400d802904f21c7c68784531fae342467a809d008a0124642944119b902761ef848906ae01b413c816100de32cc082871f1a1e0a142298d0919ea0cb439b8719190e3f5c0388ce7184603340318e352806337411a86f307fa343425192cb190a03948e4809c87bf01b413c871f1a1e0a142298ddd1a110d5e13c806d050a1c7c68784531a1221042448ddc865b321c13c806d050a1c7c6878c2902c201bc659810500e2339c96c84171a26168c277837912623fb44994283808a021408281dd0652038c38d8717229a1bd43e1828302710b4e06c80cd247509e613c80e701c20a1422d845705a63f4c7e78d9d06ae3c1a169c27901ce0384142845708ba036406682d309fa14041ef84a9065a406a1efcd790b5a36ca169c073050a) (q (ReplayFast.packedGroup 6 0x328e0fb8119033d32868cd86b29937189c2e28c9a88db189c2364c9f8d2e50aa64dc6a30c3d32668798324992f14ac2978baa992b018413848f391e6213a649c02304e1324612f910c90eb21d40bd4c8f85f60bb2646c6892681322698190fb230120ce41986b0990f018425b4c85884a09a42f74c83904643fa63ec36f154d31b632a93a498d707bc06e4c67884a12da632c067229d317e1ad834e91d7006c4754c5d822604c262dc1ef0461315e8d286e098a319541e84c4f8d1e1a5454a4c4981ce3292621c0e325bd31060ff8148987f19249954c3b809604aa11cc0e3047130e636a8de08bf31a5c2fc4c3581d2452a619c3f927d930be073820a828307ac0a0461189be184237fc0e90dfd200e0468802865b192c1964c29820e3282443cc6b110d309e0f393d6984b08849a14c2381ca49b2610c0ff2731307e02292f48a8f141c2a34c1b871e4cb24a4c0e525750a8e17882a2927b130c418457783da15da416c06b1059209601e882492731b342be48c78496231a3e4c0610f911b7e25d86de886b07ec21a493783f60f72194c045065124d61d09100926708041df493181e6480a40ec0671039020607b8080924f191c990454b83f6152a142c603050924960fd92e0923b43a4881491b8bee218a487c1950aa9240e0ca88f98aa61a141c348f1810e022498148ef844e16e2471c31306a1238612f85da919f09749a248cb8066007c13847238e46000c00892ec918f0cd414a48b584820a52450c5c70c8e17aa440c669271e1aca43ed13300f121ee029917488870fdc2214875a52605f2436c0f3016d218e00393fa90bb08f49e6484580ba04c2421c69d0d261a6460d484181fe03ec2da483f8d4e171430f48299b1a177a2a5c1210a95200e03680ed21a1200602793c4850f08d417a82868fdf03b497347c9858a179c3e0c24304dd1c7e07284c10eb11c262e8803884eb1a3c13a46df87f2122c23846bd87820efc1c583868ad7181c9f445238d7a3e2221cc609052d10d626c854d0b050f6e32485d308fe18f21bcc37907b6250412f894887b7096c12e895e86f324dc49e826112710cb615782e485a7195437088390f161fdc197866f0bf50a1633d86750d024454149423b8eaa1d6a0b0c05b0161027634885bf22da1aba031c5f727dd006e00d8063050a01bc04e845d08ae3a9422d8eb510063a1204ec06f00da32f422c8455197632d44018cb08037006c0378063013a0a140b0845708b60b4c9ff837882c301b4031806f183e02747bf86c3192e32c200dc063013a0a140b0832d0476006a169c06f1a5e30e211dc59f0b5a01bc16983db03c23afc11d8e8687b701bc1ed42d38b5a01bc16983db9ce208ec73542d388ae01bc1ed82d31d4e08ec73f42d380de0b4c6b1823b1abd0f6e073803f0b12233c2448ca680370cb42cf85ad00de01b4031809d050a058460f8caf197e0f6c21a8543003610e463e401b899201bc03680cd00360b4c9d98c6d196a122424f8cad07ee32e408381a90a8a11c43e48188887301bc0368063065a0a1404e84350b5a167c65f83db195e16240b0804501c606d421c82b525bd10e6036806300de307c04e80cd192232c221ac6d91c0a30d2196c063086a0274142832d1a5e01bc0368e35192632c221ac28500c60cb4697806f013a116c1bcceb90d86325c741432d80de328c22b845b1d4509f60df80b284eb1c2436f4239808a233a031c161050a0cb404e823906f209d413e8063012a1394015801b085238d42594063813a0cb411c82751a5e01c4036806319da1b0c64b8ce480c70274196823904ea34bc0b7806d1c6a018c6498cce80c709d4015801b065a10d42148161050a027411c837904fa139471a84b30a72162425e8d2f0a4e0414036856b0a42148c031808b010e34ac66585a118da1b6a031c0eb03ba041403184390b3b06dc1054523850a0584082832d0a4e027411c827504fa12f421a85390056006c214856b0a4605bc17b82ef02c244840928665101a1dd40db82bf10da4d2c450456b81d607742c48063108a249409d914d28721d3c10684a1a2121aca21ac161050a0274196823904ea09f4277891d0a4250ca141d129051109f60b7807100da018c015801b086a09f46758cd7050610de244842884fb10d4697816f1bba122413e8045020a01c403684370f82333221bc06d00c6333c141c045010a04140ee80e305060ca221ac06d086a0b4c6418d2f04f910d6697806d19fe23bc698437984ea00ac00d842904ea34bc04e84a119260de2141c71b0e32453421b813b018e10d41414379865a08e404e816f00da333c13a84a30912243c11c806d06f2320a1eec54d033d0de60ee823902c201b402280e3119e13bc67f427584720cb404e8161050a0de413a83dd27fe05bc2b585890b3e16741fb804b194e07740368489093e1c7c05f84c9119e323238fc07100da018c6728283190515ae0368cce87bb0a14196823910860de404e816f02c201b42b5871f09860ff467c806d199e012c082807100da018c0ee8cf719ca4b6419582f50e6e1bec37983dd01c608d46778c83237e336a38fc06d19f915ae11c837900da15ac67e457586e2439a2b5c09d050a0cb411c827506f205bc0b080d7019a01b4031801b09860ff42b583cb0aea31b49d984890e3e0ee41938c9d0e6e20748a08cc28e3f) (ReplayFast.packedGroup 6 0xeec32583951972171c32181a704ce09a41b18547052223e248bc39b115523e615a8f9f1f9240547ec823d05ea0b5c90f8db7232e3452460c4db012619f42888039281619822a3c4db0126171c2a3848511f219f4288803900e201cc00d866111ea23dc46088d10752424a47cc4db0126171c34587e30c0a1a1c18e93f7004e4c3a3f1c4db0cc1151e26d85c70d16121c01a8411063a1a1c30286a886470a04541402b872a0abc48b802b032a23e41c28201254900ae015832317c900ae191802b0c960e5465c8ef08647245c2e3864b055e190c0498395015e3214739847f05d6099c18280cd01f600e40c881d28057245c2e3864b055e18fc32184db012611bc32983950d16121c0158405082217bc12a8f251e363ccc1838ca105ae0c1498781d703a604940bf8f2d0a4e1acc410910b0fc60c8c77b8f050a8e447c55783a115193bde77b8f369e5b21042b28d931907320ca1e4ca1855e171c325863f122e1a2c32184db090e10442028f25072a3c6c79983070bde0954015809305d2028c79682af072a3282799c39521ca0e040c683be9943149c3298f33070a0e643c68ca115bd3cde6508aec9e5b3cb41c28f33831a0372796d29f261e13f42da4f2586264d9c3304f1b8d56245c325868b0dda4c4a48bc5c70c960abc31f864301261a2c78e89171e4a1a2c78e82af0b8e192c321863f09b63c6478d867f01260e540578c8508fe0bac70686612816179c28084b6922f3c641ca819511f20e1448b929e9e4b1a2c5f28f1d8c96438a78dc093072a43941c0818d032a037401584871bc20f5c7394f19872a028c17d82e895cb2b0c2968ae49e2f0e843c64a6594ca14b452b4f0f96fe14b45c44f079e660c7a782cad10ab62bb2780c1950aad3bfe06783be9df70e841e24ef78e064c6277ac25d057533f61308cfc9de750843704ef197d6156c5e74eef88323572776c4f709ea03726dcd35707891c266dc85da8b9f173c38448338d1e20ca775c6690b320f22772d19909e53b8e3d487169dc30a8415d4edf8156075a68fc2611a3d365e12f8d969dbb05fc0e84d1f9a3e28a276cc6990d362a3264cc26119320b0276ac14b03a5236e13088db05821dec3fd4ed18ab22f9a75ad2090cd13abe3348ead9d220f12754cd690cd13a9614085fa829f053c0aa81d09d2f0c2483c4e93881e1142748c7050f493a3632a8dda9cf74e3c3344e75a25a1ed2731cad70ab22b5271dce3b1cbf016c0ea4e558ab22fb2709ce130aad394e1df83829c9f05bc9834e05806e3812723c55f158939165f9855f179d390e41387fd0bf538fe12d8a0c8bdb17142f64e3b83a2075407780b49c73008401b842897cb2f942af8559178d38de34585c526c92eb65d3855f175938d621185ee98cf19340558c669c631a6c3704e2f97ea14bc5da42d38d360b4a578c3090d2a0cba571ce1f15822b8c5784e1f95ae14bc55e4c97811a024c06580d5278d009604780251c2114a670f8c970a5138a683d8f430b26420a702c0330a263812711ce0d070138862ac8bea9c3f2f6c5f9852d175914a65f085291765385634786950d222d0a571c52915c5384e26c85849c230e0c1c280911c19383e04780910709383618c831b0071382604593809c0b1a2c18c85cb0d0d1b2e31386ca9c07088c1f74e01a8461b826c2c3b11b0937fe12d831e9bd719543314de98c4618846f3c4df21bd3786345864d27b1377665a83a128452f965f2855b1791376e38190fe993332643bb4dd985761de43d283c49baf1dd415d4dcd84b633aa6dec2610d1e36f26e2c261115536f687f8dbba1422084337877e9b7319b48354db580ae02c26d9c3991a652f4e2af855917a536961af88e2936b098412f89b49b33098412f89b8981b15bc2b48c04936f097c4db4bd597aa156c6064c038d1e300a6cbc2611365300e3498c029b2b1a443498c0895931a0c1c04a0f824a213a4d0c25b141d2636564898d0abe2682564c5630ac22f5a4aecd951592158c4ae4d958abe15844aa4d9397da156c5e84d918d120c4c35286869b132c942ac8b269b0b0d6c4714d7d94ce15645344d7184b60aea69ccd390ab215744c94d3997ca15844c84d33a2121aba697c2611a5b0e8445545078a0e2f82695c25f115526ae130825f135534a6030842c9a4f03bc058461f8ce619d430f4ccb833e332c1c24d259a9e14846ab4d2384b6280268fc25f13753466352835d06a11fb63f6881e9a2f08149854d138b7e1a448504d0d86121a7c37e4d038be217ac212931a99ff0e641e24cfd84be26ba65bccb717dd219e433832499f71a9c1aa4cf38a9e1a1a672c38f032a3392678c205079133be34886ae99db0984675c309063d240e1c78902882710442094ce987163232672c5530cee1b6a670c38b06260ec41c14cdd99ba262c2af899299bb15842b18bc899b301640594cd79332158c5e74cd5970a158c4bf498f8a56263a669c309199d33462958bc4999f095418f4ccda3a620ea665c19f254d3326872838103f2067a663c0db077d330e1c88c8c91eb006c47a4cc1a28e17c265fc17f260532f62ac8b8c99770e643714cb98d121b9c36d46b1a3761ac265bc52b17b932d634d83a10dc132ce10880dc996304940bf81d4995f06340e94cad89ca198a655d0fb24dd32a61ce90ff21ee49ba653cc9f1907320c41c4ca586a6))))) (q (q (q (ReplayFast.packedGroup 6 0x1762765d4211bdd35e68568023218135ae6bc81a91ad53b0e22a89869bf706bc7614ded9bf635640d58dec95ef06d40d78eca937328444e78261137128d612d825d15ed285650a8a9104b628d250ac25f04ba2852107c0e3036a0ca4945820ea66f010403c4f77852e0a4c19f911499c7338c22e8f76a667043409d532d821a0622995c39303a54c9e26c854d27c14c860fc837d03414c6e29e819ea633179c139425184a20aca988c32b027d4c2e1fe84c308814c2601e8078a60f033c06d84fc86d70c441b5530583f60672655c037006a32aa8d0c1dd234204e23d8d1190b751c863d88720a603014c138826b25ff193c2f452fb872a192c65c52f78dce16ea931c0eb24c54bd62e286270bd54bce1248290a5db508c63652eba3d6198294cc459253148e63239238899b133432e4509a29a1bd4284902e9b7712042ab47099b7619ac3844dbb9b761aba139c06104e54ba6147826aa5cf0a8432052e389b2121a970c57103121d0c3f352df8c923232966c4eb083235a63318d690bb1085e10b83b5876a0fa2963c4850aa11fce63687f326894af61ad821f07d14aee2a28ed2a5730e3c1c1867922a319249ec40fd83de023c07e9150a55b07bc0ce52ab8ca20bfa37cc3f9009a1be289cc1f322714a9e3668500a24300fc08381a901ce06248908078918f231c2288e93006e0cfc14a52a583d61464817529389924fca946c4bd0a3a4fca93fc4c307fa10fa93ec10703b6062293cc46309224ae2617c59103c230ba938c119126d49b601f9378a49f07ac927526987ee115420d524986524bdc40e524181f2167c7c4523b81e6133c24f80b30046121a91cc5c70c7d482690487a0a46b3e6c1959010a0f3097c83c45258b9a474a285c1050a161492917c19524570e3c1c152098f224816185836aa4070c4419742758ca609d28fbc30b0df947c6188839b065d47b61c69304a3d3474c1578ac8a3a7192c98447618c360a4a143c2350ec20a1a61ac4bd1869474605792e291df1bac4774c858ca23212401c20110050cb61c6832c9daf192476b4c258dce309260fc0e3183d4426327910891fb1a94373835f11f91bee03386faa39f03cc96651c980ce51428ddc1dd205d46e6230804300f1205e61a845b21b6205c00a800525d946ce043941ca3470bec06e519b80be4b3a73dce7b0d5d46663298662a32f017c214517581fa45e28b6d3110d5d323e0518c8ea2c7016c02f81cea29f18fc8518624a2970e74700513b811e024c2ab5137910e34d23c0c30b073a1e02091c67d0cfe048a012c38f011e024406992a5004903b607680b4a26705b40eb50c9a1922e2a898c39d153144863a1870c8c331864343510f8726089c0eb510d8d4e188a884c5cb04ce17aa881c317212143ee7c882991a0d302601c81911c21210e4218c08a1d3159499983c6a1cf2b542ad8ac4a193156c5c250478616411a800c25b200142860478091070d41d671f8aeaa0d71b4c0eb50639efe2fd281ac0932069415e10083829f873f0c6d382b71eb541561d0839d1455411e1ce836a8383063c0e09046a09f0e6c54a4f2583263c927d4c5c70bd63ea4826c0610bd1411e08080dc9847011c611504583f24242821c033260140d62028038a05f041409d4c0d8822121a00dc5c7003530066068c010ada303a3c0c781063d40b61a8815d06b1409e0df81c302f9408634d9326a03b1484a0e5013873a0f1a800c3c5269e46027fec47d095d3fc624289268a0f141c5f54fd7831e154a7e5c68f27964c627e4c67d1bd13ef63538f8b0d0d3ee61ce8afe9f6f00fc03c4fb593ba279c1cd89f29f67096c6444fb193be473c4ea4faf84b60a6a7d6c25b2301395672a8bf49f570d5408e86869f53171c32191bd0bd53e2e18a8f8a9f4b016c8f64fa383fe05ea00dc01b0c7d3e2e18b80389f13134c27d49df87420ea44ef436d873a1b8c8d2836c9eff157c5e84211831e08440e84f7b83ae075410890909eeb15946414f739c5e2ffa101c21104053da65b4918115bd3d8e05784b29e6f1a141a84c57873a315c1b64b03873a0e845814f1b844216d2659cf87282633d2655c31d08111c8e035872299432d1c1d48b0e954b063c2ab4a8d96ba15bc5af48f9822a045c34348f78b5e1bb210ec21d196523d60f983bc91b30d7c1a848c1a3020e74655401b8c96171c47a85eb04ce17a40308643080a006c26d8093072a1a2c47b88c10db61bb446c85c70d161a8ca058687007204549fb811f03aa154c0fa91e091ef101426d8093072a121c9f18e73060a033407d80392696044c0e948f58c9623e400d864b072a1a2c2f388d908da48e246cc5c70c9623463f186428a8f0e74636401b8c96171c32184db0d1623e40158a8d0a8e09a413382550ca6198432583951972024c552801b11ea3cdc2428f1a8037024c79b84851e36006c47b88d91942234278dc395261e00e478d81931eab028c0e94f37890e10449b38307063e3cce40887829e5b4c3c06e80a3266d3c6e79680dc954b192c1ca8cb91e362a9455b8acf15fa2b041ce84eb078a3a443334f1b8e063c6a796c18f0af600e4792c5110aa53c6e35990ff15c92abe558856f155d3c16a2a880c9b2b1abc87f8d9498131a446044ef7825a0742650c39d0f192a360578e7309020c140678225266d23e61ca82eb05ca028c18245478056) (ReplayFast.packedGroup 6 0x350ca678d4f29420a4aa67c0fb1a7e03dc63d81dd0112019407f8d5301be116c40b8521266e355c38587c305e653369438d5aa94300dc0688450a91b12ec25e94599aa217746a75391811207741778299213a4384a2c8327097e35246a58d5726230f3c49952558a42528285dc2010c7249523afcd49236e350200bc015002e04ec3af82889acb44646a680f9218242ec6a78d651a92351c3dc92d121b64c446a550bb9a8e352407b816b1a7e356401190bb215a354a85dd48d0976022c07592db218235349c880230ad6356ca668d4300d20bdc6a4817102b2355469d859b08be077485d54cd8c1e4d8422854cb803a032c86054c98be61982a63c06d01ee0372a62cd3f29660c9c032807501be05f419e835b0676350c6a582f503be1f0c84e80891a82530e6a294c1858a0bfaa5cc08905e24582a59d4b3297a52e40aa8d48a97f4d3c6a354bd82ba3522a59c15b296548061778d4724023512a59c153297a52cc6a954bd897a12eca5dd48d1a9d52e625c8c2d02fa0d0419b94b31aa6356425e84c11a9e356c3038e92a96752cca5bc0ff1a8d52ce0a2806f185a41540be8341066e52cc6a794b5881e42b2a59c4b90986478e8f18d50a963102c85654af8532352419e8d42a6d710249b554ad867a34eaa53d4a91a8e03ac1fe84bb00da03dc96e9391294e355ca5681df03ba076c6a58d3b1a7a056c0478d55253e4a646ad87d122ba11042fb935d0692350aa56d2dd272203dca4880eb0976166c94c87d30ea2455e8ab820ca94f4b749c880eb0976164c27987d122ba529aa55c0d10cc152a622c9490a94f49fc29085171a76056c6aa54a5849209041c69294a9470f3c6a454a1829234ea9afd35f01ee351aa4fd0df01a24302a4ec0e900f5526e0b58d48a9330cf46a453fda7fa4302a4bc3391a9139660448e58a92b0c9ca49cd4526b634f2a48cd55291f05c46a4491b88b6246aa46d0d31aa1522e1c781d6a9134c946a45487a7763512a42c15902ba31ec22e8d54a64b055469f81db26ba34f282ac1591a9135962fb83f70996111a5bdd32524092d3e16b8fa48bff18142ff4b43872a028c0eb48719aca21c258ccb1916f60e6c5a14b1796822e8c1cd8b7896132c2458b83a9169d2c261d0839d16112c2e58c83a1073a2c2a5a6cb4d145a28ec1d48a52969b415451c839b148d2c5658a83a9169943961c690e49c97521472584911aa5521624b848b1aa11d8626f8760a9071a2c90c47618ec2186c01b8450a903077428e813ea8ff041437d545f8112517aa3ec1c928f151ee030842ea8f3015c098547780be04c2a3ad3bb276a0baaa39c68906c631829e3c05b278d51c63db91c928df005421f546d9ece3e7c14c8d14a8d714e436250e5a1ca07e41c04b07873a0e8458354698ac224ea2c1c583115e0372a33c11f03393ee61d08fb8972f2cbc5b4839b17292db65b68b3107362e5a8ebc9c1135627b20c3c10d0e361c5c38e914d0e821d448a091d7030d09ce216803704e551962b18bcc9acf023c0498555011a00c400e90c71acd518e3428556a1ef422c87b90889d973b2c49a5461806200b4289545f85e21beaa2ec38b2141516e3258d9aa153194485454578d16193c87154538c9a325aa28c31321415136048808f06264392a25d10b19d55116891944e91ff0354049809111fd510e0d5820aa88302440479206a87b0244047838d0709481e1c58384905b20b49038c26a8730c141714d038c9a340aa1bc037006a0c722f4c64d0bd150ce4bb856116c150c601a850f260b155c9828550930326146368980a85b1bb435283bea8572e342b0897ea8530e34164838703f20372a13c5611329508e5af855d12ed0aae1c694230556388aa11c03903363842a0fc4790af21542a0ec65123463bb423c84b2a82f171c01a82af0636474c94090e509b6066c24350cf8122024c9404ef3855e0e3419682eb01e202ca577c39d1de6404a53bc2c90e011dfe0ab835288631fd4218877e93971534867413d820a04f211fc235047e0c7a424c695109126d64e58aef04ba288a4d0c9b5134229daa0ac66f063d504e34586890c6150463d987d8a81f0654670520ba41649faa05c2270b6d501e157929aa80b1c64194540383c208e29ffc58909fd4fee3d987aaa7ef12a477453ef8e32026a9f6c1e9205d4f6e07491b8a7af1b3c10c93cd840216da9e5c69522d94f1e34591e6a78b04cc0bc520d8dae4832934c04b24d14ece3538358a75b192c9d5c5cd0c7d4e9612f91c09d4b1a7c75253939f3e3a641959014a31346247d7538f822624da9c0c39b07894de647c8038a6e7098438453698d0e189488a9368a6e30aac872536986860a429b2c25f0e114d5e32785eaa6ab13ac334534f89c24e7a754cea90bbd3e3e240890e8e0f0ea434a8f8f0e0e43fa901c4e109b24bc282bc1fb20ad3e3e14092029bf734147c782991eb929465298c6d14a1290e36c81d2942f00dc017802900420e3c711492f820a077449740ed809e03b24d4c05926790da65218a1704be26a2188c3a906220da2679ccf3070d35ae34a86ae9acb35946fd8d6a8be319342f851758caa1a5c2814f37812245d26b2c1b51ad52e960da81a91ac92d4633e8f3696332e945a883a916314d3612083490521246e265891aa687077c075872ca6831344227533fa1120e6c882528b8832)) (q (ReplayFast.packedGroup 6 0x1ac1f8872d0f7a1f0c385845b0be60a9e8ee8812830b0c0415a8653050a12f42198c2d09b23b1c6a891e50f6a1eec3b687c50fd649ec30692d91a8a0bcc49e86ff0cba0a9c1b283ab030a352c69e935f8a964da296cc2b509b235448f287b50eda49ec1659202a4f74eec14992599a8a08cc8e4c2f305493b1e2f98e4b1a860a5c1828301072251d4327862906ba3522725c5f30bee533243ec0f909a601b406b94cb01b9218e8e4843e8fc349d401180811a8d051ea6780d7828e31ec06b93e91aa6033c6a481711aaa4b6c22f8d4c828f035c9f48d53028e353c06d846126bd035e9f48d5301ae12ec6a8814721a6353a06bd3e91aa607647638d3f01ae352c0fe81f9040234ec9bb8d570b26218c6aa85190fc204ea431c87d291d035e9f48d5307e2218c7258ec71a7e035c6a1806903b20bd4064875124b234ec0ff8d570b26083406783c3060a351a92cc0d71a8601a49f48d5307e2392c0ec82f522c21d74195828d00261bea725c1471a9e036c0458d510816437a43ed3e91aa60fc406b8d431c96021c001800d1a7a07dc0fc8d3b1a9621f496c4e4b9ab23b1c69f93e91aa60fc40a38d4f01ae350c06d92591ab6181c2c08d4d29220bd41778d4b1a8a080431c8d572372392c2c9927aa9931f54279549181b6051c6a792591ab6181c2c08d4d27d2354c1f880d71a8601a40ec91610e1e46e292cd3e91aa60fc40a38d4f01ae350c03481d901b60bdc8b0870f23724d7a763d3e91aa60fc406b8d4303b207c40f781f31d8e34ea1f8c0e901d60fc2431c5f3028e353c06d844e905f01e40048440828f035c6a181471a7607f46a582f503b207dc69e808727d2354c0f88d3f01d601a4a488c7b08b612f48b0915d105e218c2fb94c91ab5218e431844105320fdc6a08d491ab249646a654c981b65322a48c1471a76056c417548d88a64a5a417d3e91aa6051c69d81f11a7e07fc6ab85931aaa16d422c85171771051e9f48d53097a035c6a181d9105e34fc07581470a42355c10081fb1d8f352c69e937705ea0caca744147a7d2354c4178d3f097a03ac40b8c7b028e5242417d3e91aa612f406b8d43293607bc0fa81f318f634f46ab8d4b01d214844174147a7d2354c25e80d71a8614740a38d3f293607bc0f98c7b1a7a352c074882e828f14749f48d5308b2166c0a387e18e7e1f84298414781ae350ca4081471d8d4fa66168d47260f036c0678301258a14049199306a7cf17cc3308d5aa7730b1496a535fa4a2353294ac6391a893b1e1958d4a918f18e46a843f19a7e526c63d414783b207f40fc82011a764ddc1f88d5681af3b1c06b8c7b29324d7a06bc0d71d8e07c469f80e703ee34f40fe8d4b118e033c03b870b0ed653d4a4c8ec681af3b1c06b80d3185a01040218d411a9a090414982910d4e0d1c0a3936aa17b183c1494ec7a91a42f47638d3aa17b033c69f8d49217a351a763cec71ab653ac12092949d8f31ec9f48ec700824f9c6a04ec7918e3b1c07381d929de01dc00693b8a9df019446381d901ce3b1c8ad91451a7a0be40fc8d4aa91b489c9afd35f0521231ea469227118d52be39f87bd088952361488021019e430446352279a92489c6a348c783b231eca7893b527760a5c6a092951a8a0c9ca578d5b01120bcc6a38d3b1a9253bc19c92c5118e354c69f948d01d207bc9bb86faa9e3356463d806503b2033c2f986090c1e18346ad8d4f099653c469d81fd03ee07c46a58d3d1a7e0be404380e725de1c946a6876d29e653d614892f30466351415182b50602351aa79c0d701a630b414794af068e051c9b58d40a9e3033c6a3830529df35246a383e1079e231c69f54eda1ba04faa75d4a105254a566ac92951a8d52ee3f487b8a7d3132c26394baa1c314842224ec7864e4bcc6a282f301120a441208d4100420a5c06790c118f643846ac84cb0c1e353a463cd5918f6039c6a581d9019e019461688c7064e448c14892f3052e35246a08021006e09341258d450be6183c30686090d0e353c6ad8d47099652e4977870f1a9a4cdc22d8d53258a3b1c21483e3213e0c02463cd5918f6039c6a580db185a4f9c6a38d49252a356c9f48d4f0c1e231a94ac0cf0c120c0418293bb07224a529f4c1d905f2132c9f485211aae07ec69e937729d3021c37d53e9a392319404480111a8a111c2f993baa7cf356463d80e704824f9c9da8d4f0be618246ad84cb25de4dbc6a646bd858a0c0209ac327052100a61248d45011209046a08d3b27d214846ab8201046617cc01486bd1aa204d4a5bd4b71aa51af614782490496080490a854d0d7900a66a08d3b0a3a35542908d57046600bc01480dd09a613646a98d51026a523ea478c7a826b0ff4035804123ca1bfc3da81350de54fa61248d450482350401b802f00520bcc6ad9391253e355c2908d4f0c364fa29c8c2f31ab6351ca509390a9cf07f40a45223a4464bcaa72c2f91a8e356c07f84d523f1538e9798d44a9c3147409c8d5503ba05bc69f522381ee488c6a454df84824db2a6ed3b5052e52bc6a054db81f6486aa6cc3470d0e102408e8512a9af12eca6ac3f908e549760f480670656003c8b091730eba004c146400f801a003c92e54d383ba077ca68cd3b0692352aa67d4c71a8d52863048d58851308dc177829905114e4607f8d53291a037c07b8c7b01fe354c07d8d3f2722) (q (ReplayFast.packedGroup 6 0x40c3db87230116115c6a88d4d0a9a42ba09ac027005a035c06f83f101ba134c6a9400f8066003c6a18135001e350c0c580c91a7607ac3f48d4f0a42048c69e8121023e0bec0818033185a493c39f87bd028245cc044808b002235146a884470be60a5431d834b0d0d050601981408317003c6a1803303160cec0a0c1410be60a4a19dcd4b0fd2353c08180c91a76062c0f5852105f645cc30c8d5b0dba24a20c5c00f0676350a007c0c91a76003c195872d1a95003e3f48d4f0316356c2fb80c91a7607ac29082fb0206050400791728e5b1cb469f8d470fd2353c0918d3d019234ec17d8103064e35241e7935b1a8a022439d80e7243e31ea39dc1eb0a421eda396cd470fd2353c0c58d5b0bee032469d872d07e205046a9832b0e76352a396c7e91a9e062c6ad85f71a8e032469d852105f60a9e92e82a71a95062e0648d3b03d61fa46a7852105f6040c0c587b70c33022404588c71a89048e6a3882d1ab6048c6a180c91a76078c04387e91a9e0bec0818027005a035c0c5861901ba03fc6a984bd1a92407437d8d57064e0cac9888d4a8c3320b46ad80c91a76078c04387e91a9e019c17d84b909b6138426a872d1aa2355c6a987bd07fa148430c843e905b1fa46a781231a8617dc0648d3b0206009c01680d7217620c406f83f1028203746a98d470656134c2678d4b1a92355c6a883cf242620b2418cd47019234ec0918d43106235241958d4b2176035c61348318fd220c46a750bb8fd2353c26581231a8617dc0648d3b03c6021c17d8103064e1bec0a0c7e91a9e032469d8103004e00b406b80df07e203746a984d3099e355c0a08d50824700cc149803302463596a4b8290824703240bf8123006635941f88d531a8e0a4443e92c5062e0d4c63d83e101ce34fa6b2cd590c120cec3f48d4f1ab620c626580c91a76021c0f1810305f61bea3f4c0c91a761fa44188d431a920cac6a5832701ae351c613c3cf077d20c619d87e8900b034486f47e9a51e13746ab80c91a7612e40f584d11aa60fc408182fb09ae354404586fa867700cc09a420786ca309a064c02d004e035c10380dd0192352c6a38d4906760f3c77f47cb8676352239dd2d11a91081e06880c91a96351ca518304819342ec6a18069023234f404382fb03ca03240c582070972137c27084db0e5a353c6ab8d510f96151441842078192047408d8c2d040e17fc6ac465d8eb61db415445778a7a161a103c6610191062e013802d01ae037c1f880dd09aa354a064c1191a7a079485d8d4305f6040c013802d01ae356c06480df07e203746a984d109a6133c6a78d571aa217dc36e85450316145c6aa8207100a1332103c3f11aa6134c6ab84cf1aa2151405f873b0fd206242b9820702ae34fa0c5d3af297615da064cd5b0192046469e808705f6079485d8d4300d2062c39587eb006a19746ab8d650bee11346a74d658dba0bec266465d831600d49428d4f1a9242ec6a185f700d2046469e808705f607948b0870f22ba0564a42882f18f5062e26584c728b103266ad90bb1a8601a408c8035227219ec06484c1099635946a940c98be6356c69e81e50732021c17d8035003e009c019872b01921fac39d87510cba1b746ab818b09b2480c32286d90c963844159418b83ca040c013802d01ae03742c385850a7a1624115818b1a7e0e741065139823a046c61685cd0d0d42eea4c918c8e93185430e868685f71d246ad82fb29420bec01982928e930bec019829105f2352ca4b82fa8c33116ca548c7a88ef184c30c42fb9a860bbc6a282f51a960bec1be913905ee356c06b84771aae42ec288858688ef350c1778d4505ee356c31c8d5105ea352c17d837d1a7a0d940638103006a151461387490f9611dc1fe8de71a9d0bee6a18d4701ae00b489c82f51a96009c06e82ef1a8a00cc15982fb077944e60138d432402354c1778d451a8e0bd46a582f71ab602f408180d7185a13846ab9491078244e41de8327062e34fc1e183cf0c6e164c7d5834d234234eaa48c2f71ab6136c6a884df1a9e0ff42708d5705de351417a8d4b018e040c1b2837d1a7a151461387490f9611da900c2f71ab6035c26a9200a64b07b4992833b1a95473601b844c8faf194c1198037004217cc2e89491064e1a9c14786211a86020417b828d18f644fc38590ad1aa60fc48dc91cd1a9a1f5c6a054918066035c0a4548f8982132c2638d531a9e3544049881aa44707a4387806707e252e46a2870b0f66003400a87c305ea350c6a3922318f64eec2f9861b1026353aa43c1e900ce0fc496c93e90e161c3c3d987350272003400a927b1ab61d846a784bd102652e42f99486a7d30fc461691b91a9a102403c845b1a9e3564307844ca5b307a403383f10006002400280410272350439f914d276a1ef42f988131a9e186c6ad927b89820be48b051dd80d23514044870b0f863524763cd4b03d234ec0ef81551a7d21f607f80d700da532c8bc8d5b2182008c7638d4310fa35968568d4e90fb526c69f887d1aae078482a8d3b0a423592763c0ff243e4ff41ad8d48927b039c03c407b80f607b40f08d4b1a7e0a9ea51919480f7116c1f884cb00d60bcc04480c90f861cb486d870b0f7a24f415385f71a864ed414b8d41064e010403d94dd1a761484a37924e854f022417984cb00d60fc439687bd0f861c2c22d82a6927b) (ReplayFast.packedGroup 6 0x35240318d5307e2351c00380650972137426f8d571ab601ec99281eb1a7501ee044872b0ee61c8a037c14718f601bc14c879a80df018c6a983f11a8e001c039875701ae352403d91fd00de12e426e84d709be35046ab8d511ab608d404593f105ee44a40c2915880f735240318d5307e2351c00380730eae35640a38c7b00ca035c6a2808905de346c894807b01ba12e426e872b1aae061699293d51a7501ee04988850c02181c322406f8d7a351a031cd4701ae356400384d100de350c031807323fa351411e850105f6356c610875705fe4aac15a807b0eb61db48e4407b85fe051c63d828910ba350419382d51a9232e41b1406f8c1e4892031c00709a230b40378300800f30b400382a700c501be27e92330a01018e0038d4f0eae035c6a980631aa206146a2809123fa47e46a1823b00de34ec0a38c7b050a1bfc17a807a850b07740f487e0830b353c3ab814718f6354c0318d5123ca1eec8948305050a350c177885d030a1bfc19394891a750a161508063000e356406b828506961912031cd5300c60c1211dc0d7283647f2031c00701ae024c8fc8d431a9e1d5c0318d5b01ba01bc69d9295030b12f40a38c7b07e201946a483cf1a963b1c1958123a97203663ae885c80c712f40a38c7b08b60fc43ab806505ee018c14c8d411a920f841e78d3f1a96077c35e8d4523ba52e48ae882e80f7528c6a54063828e31ec1f8891a804f4bcc89182ea800f001c18084b9028e31ec032800301ae0ad403186d9060a0b2c16c8d451a82022411b82991a86352485f83cf1a7e075c6a580e703be009c178872b05221dcca5282a30e59018e1828c2d00c5001e3ab8d4f028e31ec61680d91aa6001c180830509b635448f287bd0e2a20b40208d4105b2018a003cd4f028e31ec06c8d53185a356c0038d5109b2355c03d8d4527ca0c14031cc1d1a91001e25c8d4f0eae051c63d80d91aa6116c1f880070de2356c0318d431ab211bc0c284e281b31d5c25c80d901aa35640a38c7b01ae0bec9629211099e356c1808d571aa20e440918043008235346a085e705b232343184123856a4b140918d43047635049dc88071a8908ee9f8823b1061048e1fe87e9088e1ed43dc876d21b61e644318327067e048c09f8d3a90c70a44979925882470cfc091834905f2352a3f4c00301ae1fa2418c2b527e208d43ad82650eda175c31891c919860b2c6a2482d88b652723f0c7e11a951d5e180882d1a86218c6a982b50be635640a38c7b0c56175c4188d4f0bee116c6ad87131a820b1433084db25011c4e14c82350082527413287570e2520c66ac85f30c56035c2ee883110fa137c6ad487d8ca6249a418c07310620372431c5f301ae0bec6ad85f71a9e134440d883180621142416c5f306020c141c8864b28e91fa66a48521295a49523f0c3d51a7d1e6e6a386bd1a811c8e18082b52391004625e81dd08b21474391801128e1051e0a38d468e471164391473b8c1e4d8422741479a92532c96e8d4d20aa34ec0b88d55028e147428c8d4f0fc2355a0a3c73b1aa6355422f949b1a7e166c5dc85b50fc2353ca538d5109b2051a39dc87d1a8d1cb60ce8d3c8e47077428e88628def12f42299228867f07ac0f694d0867b35648e690bc804f35246a382f10112534c073832700e2035c19e833f1a76354c0138c6528be4ddc047922110363492013c0ff01ae12e4a4791f9004e356a30cc29701fe354c2bfcd49067f0c9c19e8339067e0cd469d94871a950ebe2e385ee85f70bec6a3434b8c12489219dc4030ad50bee26a8c2d01fe0a9e27e8d4901fe4b1460e827b8ca20c0209ac4d50cc1048e1938349258a352c1e183ae819303fc8bc4027800600bc00e8031012635446ac84c31a9e181c9f5400f8972035c2c2813318c5000e06b802d004e00d43f48d4f024634f400184b90992130c25e8d571aa2354c2a684871dda10d2001c003019234fa001c02d004e000c6ad800f297e355a064c0031ab618640078d57026a09ec0648d3b05f6040c0ee87b68007003c6ab813504f6048c69e87e91a9e032469d82fb0206009c01680d71a8e48846a980031a7e077440b8c7b298e13646a8808b0f6d000e0078d571a8e09ec0648d3b0006350c09a82fb0fd2353c2fb82a684f7003c6ab81350fd2353c0648d3b0a3a35540018d43001e355c0918d3d0206009c016827b03ba04dc69f949b0b460cec63d818b1ab635442fb83fd241e354c40987b921b653846a4427b8696032469d80031a8615fc6a483270dee352c3f48d4f001e355c0918d3d00ce0bec06b87250eda392c391827b1a8e0f3c9ad83b91a8a0d9496191ac8e47000c6a181231a7a0bec72c91591a8a08d41be8d41272e351a37bc0c91a76000c6a1832b0aff032469d82fb02061bec1a5c00f1aae048c69e8027005a035c0458d5109b2153490a80dc828315342c34003800631ec01992270521000e0648d3b0282003c6ab813505f6040c01980030dee07a46a580331ac90cee270879a831713644e540038fd2353c22d800f1aae048c69e803501ae022c0018d5100f213642a684870e2a15fc24487d50b1213ca0a0c00f1aae04d40918d3d0fd2353c0648d3b05f6040c013802d0066035c6a9920f09a634fc06e81dd01f231ec0a0851d1aaa167c2bf854d1aa2022c37b4141801e355c0918d3d0fd2353c0648d3b05f6)))) (q (q (ReplayFast.packedGroup 6 0x40ca6acc4e50cd1355e3519445281135563de86f68fd30e4c3f44d53a7760e026a8c28f04a5353e110853925ed17662de85d89a9b1bac1c993470679352e38186ae9a93049476e4d478caa1e326a2c68f0d5e20ac6a1c7a71df5350632893129a7f189c363427380c209ca69ec427085a016c2594d3b8c9a11f421184b49a4b13542804d1b8626047c9564cc983c2077c4194c7b8cc218f211dc6550475318e02f842c9893442c616c7a12351309e158825290cf219c9a24c1d84be219c47045e38bc618aa197d0fd065d30661d092ec97e715844a343af8c8e0eba5a1c6690e0a1e0a390c04708361c8404d4b1184c21fd488594150bb523362de866b119a18fa4e5c28513631a046dd491b84be26c2463c39d230522167038ef91b1639dc7bc8f7d091e492243ec587032a0f02431c1dd04150b3e1858f068497171c142864d075e3b5c02c82cf049520c60ce81a303f61542416c40f21bd205e0ee8c48806700cc01b8e391a0610b2409c6eb22d51fa61ad93c28fc313242c88517087e504429840bf8f6a1c3421f80bf00f11f5e1cd83a917051f2e26285910ae11ce62318c2f0e7224f23e4d263225e4df23ddc10724d91e6e26293868ee7074c02b81d08ebf017402c81d48ebb0e341579417005633223abc64b19851d1e089819e8e5b015c059427584ea1892395cb0316211c8e32182eb09b64f8a37fcc0118311bc62bd8fd68d7b1924a1d4619806e0aca306c5d50509180667a8fd308c23f3a2c0c04701c606ac9c281888aff19546c688ce89c7192c157838d05d5137e8d586ae88770e540e843f19d5a19921f5ce910cc90f8604984d9273901ee03d8daa87b31b4436c83ea86cf0e2c1f6434b8626440a19fc43b0bf90cf63758393263d0cde32884fc847716fc6b4407180e208ea195c2b9246e0c7a17dc64f0bdd0bde329923885970cc428c9100856f1d1c0c442a7a75a0a8e3298664851b04b49a542898c960abc321428589024ada125c0b101e643b2124c9990ac22fca0c2ce2117e505d607980b0828f19447b141238d0619ec1a840d787260fba03dcfc5056e3d72014c0eb2581004e02d9034801b02341c7800c801f03c41648300801b02ac604400788f6001632492f08007000c19380131a8601ec69d8005000e448c6a0939129c5000e6a380131a86001403d8d3b000e035c6a580031a8a4e443af400381ae352c0098d43001a01ec69d814718f6003c00380df000609240148d3d22b600ec0208d41058a09aa06bc00701fe354c0098d43001a01ec69d814718f6001406380c301be0be496c8d5b00ee1c2c911943e80534e9c5a193588027352403d8d3b028e31ec007800701be004c6a08041000a0bd46a58d47079e0bbc6a2800d00060bfc1638d5900520c9c8ad8d3d03ae4e9a014c3630d8605d2009c00505ea352c6a383cf05de530a006c005028e31ec0068d4305ea0bbc14c8d471a9635146a08d49079e5302006c005018e001c065814718f6035c0068d4b29ca351c6a9857f0309003600280c70019003e00380fb1a8d0016002800f1a9e001c0688285098212ec6ad8d51081649846ac400f80f634ec0038147097a13246a9938d001e355a002c013000a350c006d49700f634ec00380df028e31ec14882971a8e356407f80fb0c1e354c69f8d4f0052205a002cd47000a004c03d8d3b000e037c0a38c7b01f634fc0ee91351a920c9c1e7800d0112021ca49400d80f634ec00380fb1a7e077407f8d5301be03440a38c7b00ca1f0c8a2870b0086092c03f4005802601ec69d800701be03440a38c7b00ca0a646a38d591a82352407f80fb079e354c69f81dd001a1f0c8b0870b22ba46e41448d4d0012001437d82811026048a006c07b1a76001c07d8d3f03ba0224043949500190a2600380df01a2051c63d91b900f2092e6a6845b024749446a7401380f634ec00380df01a2051c63d80651a9607a46a380ff1aa6048c6a1832b213a35640098d408247351c0918d4b030b051c63d91231a820104003861900f634ec07f8d5303d2037c032829125e635641258d450c1a52e438793e88247048c0c28d428317168c0c54185830a0a16a5b8006847709049b54185828e15fc63d4123864e01ec69d8d4b03d2001c06f80d1028e31ec032909d1a8235646a380ff1aa6004e00687c322c21bec385875d000a004c8dc8079051a353422d85f30b02353a006c00701fe354c03d8d3b01be051c63d8089001a351409c87c921b6353438891b880f7351c00180d7029201ec3e58d4a80f7001c03d8d4f0006035c0a494b3064e03440c28d43024617dc9f34123800e037c0a38c7b05ea42746a080fb1a7e077c03292ef1a9a35643e481231a89061600180d72932052203dd4bd000e52dc00180d70292001c0688147185a01ec6ad8d4701f605f41a083371d26181c6ac40cd8a562e2203dcd47028e31ec6aa84650006035c0a4800701be034406680cb185a03ec0be8341066e5314749840f0e161f5c01c803b00f101ce26783d880df167c862406384824dba003cd471ab2001c0318d430c1e0cf2031c0631aa6351c003807301ae01ec03784bb23c501be0c2807b00de35141778089028e31ec6a480631aa60fc46a3800700e61d5c03280d722c21d7442e8327060a03741b383cf288106166a48d4723863b1a03dc06f1a8a08f4177814718f6) (q (ReplayFast.packedGroup 6 0x2076168806300a643049da8241052217cc06f92471ae6200440e4ae1868639a490a46f78dee301c3da85d70e32485c15a92d6903b014c40e8167200e3c446d38feb03ba02142298ebe903b0c9c13885d715c2000c6bb8da11aaa2072570c4bd010a301c7858e1b03ba51fa168c05321824ed41208291107e17cc07c92471ae6200457082d11cd6357c7418e8502ce09c46ea85e7036a39fc61192fd0ded301e24b804708a60fdc37b93fb08392b861688eab02e23a3a168d24702b2056c7ea406384820a4419392471ae62004031887b056a0b445708e8102b63fd2570cff51e1a368c0b3921285a3491c0318fc100a643049da806d01960904148883f0c0621ec16886a701f203440678d73290609542938dbf2432189c063863d180e367c7c584850b0e16d457082f91fbd2b868378ae120e536fe02993b504820a4441f93bd0a4e491c0318fc100a643049da806d01960904148883f0c0621ec16886a701f203440678d73290618f46038d9f068e3ac417c8e9a9b3f149c7348ffa980f09040298291276a1a9c6b99483269a46dc1a18c0702ed031e29380cb062639a4061c529242a16d2031c87b0186014c86093b504820a4441f85f3064e03e46b98801056a39f403180c7027e367c7a2816704e237f42f381051e5e355409c4d9f900235cc02990c101f209041488327056a04fc9da85f31b3e05940b3903e9b3f0c9c13885e71b3e4be440e8dbf1aab355439f4d9f800638f484186f6827f41f47a08dcf02ce4be472b40c7818e030c193851d027e1cfc3de844527e611649b6906080c739f402990c1276a0904148883f018617cc19380f9248e367c28e921108b211540318fe89b3f39f41208291056a0c9c9238d731002367c02990c10196090403693b5052220fc82586030d4e520c9b483431cd20b4407c80d1100209c42f384b7181a18f26cfc2f91b3e3c247f192f902ce386273ec2b50186491c74582f91cfa3f849a6815b1fc53f8602993b504820a4441f92471ae620047428e6b1abe059c1388dd50c4e01140da853b0b12310a73ece8b05f2014c9da8241052220fc82582d1056a180c35392471ae6520c2938fe11cfa46dc1a18177180e18f27f0c2f90186014c86080f9248e35cc400934d029a367c7f08f091c32166c02281b518853a2e9238e8b02b23f6a825d3ad27694126293805321824ed4301824105221a9c07c80d1019e032c6b9948300da0d1c1388e690c4e3fee2c385b50a513f067fd82f31f813c8e0f5852129da41526e3c1dd03d23c8a603c0930d0e104472e45498a9213646064c05a0b6125c6e34b6b9dce407c78f8db703c6011c0d583de888741bc221906095c314642c78ae1180a2dac8e08c0696631a4c5984ff79ba242148298e5b20ee039417c90d49d7f0fdc7534eb98a3a14647fb4eb39d66148428c90489d67412c28e90509d4f01ac265915e9cd31a1c6efc5110a1e00e26b1c05304e217149804c8b9d4e3ae46b18e691bbe3afc6458eb2a1ab011486a5213a5f2387241fc241107e09c2908c4cb295e04fa907c045035e4e22904c2b510f5480e0298270a4032114a3b85eea3ff0a2426d91d2a3b7016413842a5847a0bbc152517b81a2033c2c250d18c961754156863ea17b0e3415791daa1074bf496b507f81224342833c08722f53d1e28c8d689e7f07e41bd946692cb259485e897a977715a42b38bba9ce30e2c1c04e2983c207ac7384dd39ba63cfc2c78e289cbb01b402893789ba71644714420f9cba420c8338f471ba641fc2cd8497041d347e68f89d104ba097c51451fb8ac6261a8fcc12d039d47961dd8e0d1ca5478e06a84830aaa155c94f86810c89477680e91ff24fd33366668c6ca39b145c28c8e9aa38712cc0b084aea373097c16751ad890200128adc17f22b5468615685d504a5464631788a0865f0cbc1e3518d956225440c18a968f1f0e6c3c7836a9c2f1a5470b518389da19a26c1cfb916ad35ce07a915495ef2bdc6c181a91ae545e69b289e8a2e70e748a2515ba4120f1a8acc4db090d45161e3919121fd44e63f782e2a26b0e341c883bc8ad7102c2ee856b275944be0aa85b6a207440c3a7512980c2497a4b2d0bd12c9440e8a68d68a17b42f48818984a24343aca3b51038752259a870c0e124d5435624784bb0eb1413e8278aa6a18b2a5c8be8a8486d70e6c1b54bf5933615845fa50bd873a0e6c4b750bba8560e74a195013873a4bb2178c2f505e23e1203bc70d00ed2c5e0d4901296132c2458b411b8236539a598c6950d1e2cc260acc01182936360ed8d8ca13b076c890473980861ce282ac4c921c10046075801088fb11f4a184e038726380a647c393191d2ef63408bbca03b130ca174fc98916535a692c0ff1a493f16375940a9f5712f4a464f7d81ee4ff27bcc0ff05f93d8e04691fa9e0f03849844edd8a2e4a4a763c1a924f9085e1ad8216804b00c401248438d56210a756c647256506960fb81a49d2303cc9fb41c1811e0702604c38f18112efe18b8faa977b143c7e44025803a0092421c68f108508be375822e8adb2edc5df856d177917862f0902e9cb3434c22484b285cf0b9c31e40ef81de3ba2725d3df0e8a30a213ec0ef04f9388602e90d49b1b038ca214d6983c64cca215c5bb0da212ba1ebc05b080a128c21543cd879a0f5c36d4d65a4ce408a6adcd11248a) (ReplayFast.packedGroup 6 0x6860d085549b9323ac057934b286a474407e81d49b8f17348a74dc387264b7a6e0c0cf0602085a6dfc2a10c7d36be3288cc29b4f194405782ea976f15145db461d871a1872564c2af15920a2205cc0b91bc601641d74d3d9a7a43b26d1cda306fa36ea6d1c64909020a1432085cd250d367e98e8f8f0d02367a6d0c4e10b090dd6475864727b2433c2e391ef06ea092a6cfc481050a4c842aa4375850a109415883751cd136064758ddf258e00e2672c90f19ca18d44814d7f91d648f21f5c3eb07910bde15082f69aef1204324931d0aaa429c288819c9ac706448fc44518d4e11426b0c6eb045a0fb26afc6531bb5356e375839322c9355614082d29a370e44645c64b0db531ae1c98c658dd61a2c32386da980f139473d490b871e242a602c4bd087d2dae3fa910b282a2382570ceb31d41288e1848e16936b0e54057865105d926861ca864f1971247e2908e84910b02ec03c487b83c2082a41fd2351d2920762df8e42900b1af4340931c8e933acc74f473b84463d5237dc6851bbe1bde15883868c47017c72f461d855e4c8c1c283131265186e9728d8526b91856343837f04a1184e341867f0d0a4f7431145ed9e9e1b0c7ad44cba1a6249a222c5cb048217aa221c0512181083e4d089b483d31fbc0acd2310e0101ee0478c6a80db01ec30a861b00da1cec4008159088603dc90f830121820f0c15a8391003e01440f4815b02da437c06d84d109ae137410783b103ae06745b58c8a841f0e441f686d10c7907a615a807b21be1cec36383c30c3a186c03684d109ae13740f4820f02ee16d46e983490a5241ec8298f431ba2419472d849703da08e20f4c6c702a60f54116821f06a6346c7308c8b0a52019c0f4444380f61cec7ec42d19b6e06d478f41e99fee41ea0acd0df01a24ff203dd49f00420a440b8815902d60594193835b03d22004008806d0e7617b490f82e300f6200486990df215a137480488850b6a374c4d08a2283d3186c16886d903d10b46168949f0042450c400817102d6059430d84430da207a2221c6770db6110c32590a2888719dc36d81d70d0a0e0c49285b70c923372168c2d1293e00843a4833505210b4636a861b03d3434c978413fa43e0bb2063c42d08521934a27406d80aa430420188048023014c12090c101a24ed4008873b24a2358a031d06520e2114c83d4011827e01b4029824129060a4486080cb276a004430986091ac61a9c031826b056a031c1938d73100205940b88ebd1e86374497c8e5a827f090402990c1276a00443048d6300da520c14880cb0d4e184c031813f1ae63c7c029826b056a0c9c4008e9925f236da09fd3b50022182409f81671c5904fe9da80110c1240f4063d24700a6430400893b50c26182412082910d4e032ca41806d018e39a419a8fd8818f01b4029824129060a4486080cb0a4e4ed435380110c2603e406886091ae6358c031826b019e031c2048e5d02ee0d7c06140c78a4e0cd41898317219a05dc4228f2d0a51018e1a38e6929b100461208053052243049da85f301f2037c06880cf248e35cc400948300da20fc301806329be04fc82481e9018e004473f86f71abd004625e8459064e004428e8f23088a45743e882d10a4e16242c28d810dee3ca2168c4f31e16125c6bb40c78d4e17cc19380df01a2033c1688e6f1e4e35fc7a0851d07ee115404284cb1e463a9c8d98f3d1b8e3b242c2936911fa031c2a542d18d4e17cc19380df01a2033c37d82d10b0a23f4063881d0a3a520439f87bd0886132ca238c648887418422a8442903b17cc75d8d611d46021422a8ebf03be076c74e935f1cc90b4629385b505a2145c2648bb9123e11546328ea28df70c9c2c485910b0a0b4675b90811b961474265808518c907a602990c101f207a49238ff283d320049238da300a64ed41208291107e04fc824924729be35cc0f48e6d05a2166c7408fe7029a125c11c8e1c85a307a402982410522491c9da883f04e2189c16881df1d024d347ef42d1827e014c86093b500da032c1208291107e180c35380f901a2033c6b994831cda0d1c6cf41e9a48e35cc78680531002090414890c1276a20fca6f8063064e037c60281e91c92059481541e99002014c86080df04820a441938063248e4ed441f94df180a0774033808509821f0c38b8e1d00a6090414893b5107e537c0b2887b056a4b5c80b413f827e07a40b28167204907a609f880103d2370c0b88dae83d3207409f82d100c6014c86093b500da032c1208291107e180c353832701be35cca418085180e37d479c810509821bec0f481eb1e422b8479a4c07903a04fc168806700a62004120829121824ed441f94df00c60c9c06f81dd180a392471984c1092e011c9048758980b0774042810524921bec2608c04903b04fc168805321820904148832701f235cc4008dc120d23cc40b38e4124124be209fc2d100a62004120829121824ed441f94df064e03e46b9881d180e04fc0b88f3b1b92394413582b525f104fe02990c1276a0904148883f100203e4a6f881d1b62014c86093b500da032c1208291107e520c6b980df01f20c9c353860300c6537c168881d180e021409f8df71e82041426586fb03d6371c5708f3c827f02146b9824100a60a4419390c101f2037c4008d550996482409f4d5583ba1bec0828e2a980f01d40b281671ab5))) (q (ReplayFast.packedGroup 6 0x4c12709c5d323f2435c3304c1588fe4ada605ce130aa530061f3932a8dff300437f8c150ace302a832c64b05d93e9e23f92809a6316ec2db80ff1a43134c27e42e78b8e191c1734887910e44da5e0cbc11a42118c22f8d309a433484232905e9ed700d42164d019a023ffc22d8ff49783419483d84611a692ea65d484ed178134767b58d1d1f4d33162d28cc4a413434c9cd892688734bcc21c9238a3cb482467343ff87fe4792908d037203e125c6db520f875e38cc940520d80461132662d025198a3442904cf9508b63e62468c8d10c7d47f68698607124d47ee8fc866111a2174c86b51f98c7e19040498d7e9c9b3e34a008f5a9787118c22e901697733f447e7845719e9182e305882c8adb2ee42b68bbb1785000e01f803d0005221e4438e4c9acb134c2db48e59aca2394a248d0e8b4b169468784591a15169622e85a4a3d3345481b845b205147968f2901a91cb23942298d08a3cb344422b9024a3c71d8c14f43ed87e60fb48ec83c08fdb1fb435751e1933615745f651b7928e158c52e4ac79bea1dca1cfc39f0ac62b1a576c9630aba2bb256ac9570aba2b528d9c97f0aba2e2a823cbe70aba2652750c3c904b63a822e7c5cf1cad2c5e8238b172309468e59886aea327024404682eaa31b2004673516584aa21225c6cb850abe2e328afc03d07bd334655e852d15a52d765a9852d16b92f266688bc8a2a729c46e68a06a29f1aac317495b90024b7417649558abe2d621cfc9550ab6256a09bc39f026e0cc28a3c39b06d606a49e5513d8a9a07ec89e45f18c9a451c2f8514384be33aa886cdcd13d143d69a58a19a32a26d24d5c9ab23ae097450c50d5a6e628c2853c1b70791421607090848e770e4439d507f81ca483a019c02f00653e2e075907e9a070d146814ac98dd643d2284c38d15910d162e48f8a82370d1408d42cb8d320b2a087c10f0a111c8e391863e850f01a414341c1838e0702845c6e728d539760468e5c830f07940c35085808e49e2841c1e725c1355e3138d568067008401947cb83c21f2a014c1e100514206100942c9de7192c779507f897a4a6237cc08b0df13ea63238fa88037192c00d452f8a5e29ba155d43d0555388e7078e22958f1574563452f94ae14bc534498f931e264a5eac64d0bd52f4e5e98bd4a0fb37d40e85077976a14b45f14b25964a15744b54ed196be15645b04bef9da22fba839c227221e044c99550718da21b4c172506f84020f02834c2d726a141861e489e8a0b71bac8c94b27964e14ac591498b9316158c2ae8bc6a0ab2fc42b089969d6f255c2b18ac493173adc4c55051845a05f2825c17d022205ea824c1f9077d40fe0c880389633066458c85550d0a415a58cc1990aad2c2e5858b188c2719e43094bcb9796156c5f34ea79d4e2fba791cf23132940d6a3289969c8f46348624ad79c8e2b5a815cb270abe2c7a804c99b0ac62f42797cb270ac225aa10dc21b1e5d401e11580dc9ff72c7c2b1896a9fef509c5f74ff3a8d227fa55fcabb0ab62afa7f3cb250ab62c7a7f0cfb10dc13f0629689fa82c7058c0b483ec9f7b156c5334fb9872a21fa7c5c4230bd13d564ff855f13ed0d4e08e83529e8b0d6c1a84f4180b201740eb421d843a075a79ec5c52812100c6f44f3b92ae158456b4f398dd6429279bcddf0aa13c9e7938bf087a727dc2b1893a87970f2c1e94f35866a0d1c0bc4f31a59616e2797c57b0b71086610c81729aa71b4c6a943b7828a0edc1a74f2d96ba14ac5b040cd819a2e32794c55917d13c9e2af8bcc9a2f345c485426f806e008c1374f238ac62f2a790cfad14113c463b980b526553c360bb817b00a242ca785c39303ad3c266cb89c89ddb016c0eb4ec993f614ac4ff4ebf876e03721aac351257e0d5275ec4031bcd3aee2c281fb0aad028625985510142377a75bc55b13213ace10080dc9d6315bc8884d179a2e248a652c31307623294670436787620d9a624cc4923013aae147910c9d4f157c5e54ea3871a47a2750c1b905853a7e8fd8ba69d3b089c375868f180e16ea74dc4850c792ee62b685690ade2ee274ac3951d1f02bc0e94e8b824a05fc21d40d78dd6089c06b4e41854223326e5d08b1b0720ac3d391a89a9b089c42d8d4d1f892c7632f80dc8faf2c743eb8b0c902f010440b47d7963a1f5c5a24b1d9b060e6c7dc8b1c96ab372c978497392e615745aa49c3831a39024d6c9ad13853a166ac94349d07213c73fc1251cf926b613089ac9cfb33c49a54e6f872a02bc7bd4da7872a369a475d43710591bee47586fa9cdb23ac83f407b91d601ea734c8eb1cd1377e4758dde9c4323ac7104e6b91d6478a732c8eb23c90b9e47582e69a9b23ac6a643e191d60f82019c8eb0065173e47585ce801b23ac0064e6191d6454a009c8eb0025397e475936a819323ac0644e5d91d650a272dc8eb28390aae47582aa9caf23ac7de4e5191d64c5a2c1c8eb0b053926475920c9c8723ac79b4e2391d6388a720c8eb234503f647580fc9c7b23ac9a741c191d60702604c8eb18110876475821c9c6723ac81a4e2b91d64a8a70ec8eb1dd9386e4758f8a9c1b23ac7064e1191d63842681c8eb1a053866475939e9c2f23ac8fe4dfd91d64e8a6fbc8eb23c137d6475930e9bc723ac94f4dd591d64a826e9c8eb2441037647580dc807323ac01c4dcf88fe318a6e5d0d30c49) (q (ReplayFast.packedGroup 6 0x1aac45083af00ef171c323862f1c724a6432f93e10566190a009c0132056004c7f3864700ee1a2c79c831d00360a8486783af07c6004c1f289d513a626f465489dc87cb220c18ec07700261aac30a89d68027004c18e8f54802721cc327868b00ee0f9418e86950d5600ac87186af0026207c84783bb0b8e0ebc450864f056a175c1b1843913ce277c7f086530c7a42e49f090af01a24b6c2d2401390e601dc327868b21c6403c01585c7075e433c18e86950d5e207c847839513ce277c7f08fed0ca6159431e8f251b02120c009805f244121ce18e926100ee1a2c3238f39219e0ebc1f188a107ca1aac1b182ff087221cc36982210a4e16dc2dd856522324a7c83b4873863a1a5403b868b0c8e3ce435586af1042433c1d783e3221621cc427812507ca0d8c41587a71c76242410290609213149c0eb80ed204d21ce34a86af10561e9c4e089bf235227421f2c3e50c9e1a2c03b83950d2a1ab418e81a7216a21fc00d83af00560a84439830907761624355836313ce256c4ef8f5f2022341c7e585af102e3c52439c9c121ee26fa1f2c64700ee1a2c79c83e50d2a1ab441587a721923bec6c943e58c8e01dc34586950d5a208488590cf075e0f8c1f28791063a27848a983d1107f0bdc18846fb854248e21f3caa71546242454b43e58c8e01dc3458f39219e0ebc1f18a9d15be372c55643e39e720e3c0ca8b6d0c46384437d86f11cc90c764398077072a21fc441831d0d56228421c83e30dda00ac1d78695072a21fc35788210f22193c64792db07ca38bc796919d1d1645f21f1c3af00ee21cc45084390d2a0e5443f86af11062084885864f063a1a2c35586ed191e4b6c1f283e3141e10ea1f1cc8f25b614ec9ae8e4d07c60f3441f43e587ce0f94659488380ee0e54327868b0d56438c1b188a1075e10e454448738d5601dc30a831d0d2a1abc410910b1b9a297434a86af1042442c6e6855f14d118562e388a108720ebc86786470d163ce41b182ff110632cc293862f21d638e402a911910024b6c07a8e330072483c2dd8927080e1b4c302861503a50c76439831c951300ac1dd895b172e43ea18ec6ab00ee33441b188a108720ebc323868b11060e54015895b0c5e43ac71c831d1966006c8ca800f060a075c8cd93d10c0a4bc2441c363114210e41d782ff21d638e47ea8cb300aa059c581920f071e0aca439c64700ee1a2c79c8ad68d533f044fa40779ff601dc75b869506121abc410910b19ba1bac354856307a637fc4418a5c8d5301dc66e86eb0d2a1abc410910b0d1624ec43992ac84cb2a242b1894c8187519c6054077914210e43558363075e01dc21185c70186321432390cf0d161aa46d692a30776149c7878b9720ee4514132820512b64a5482580388d53120435e8285055a00e46ef8557023e39a42ff86a884cb0ebc450862f0be609941638fcc8343120435e828918f6138406d81a09b5b0e34157872284cb3e4415a92b31f8e43ec403407793161aac06183af1de60eec15a88a1219e175c89083630872416483d805500b63d7c7c88e27009208d487d8d071b5a09940708076a0f743ac71c84291bbe41ea959c80125ba0b8a779cef32447016c271514fa29e2282613c1fb01b9030e1d788a10b8e1aac911836305fe030c9598423084a1af43028c2707762e5c7e64c278b8e433c3458e0d184e39a2959c3af114210e417f86ab06c60f4c65992db1dfe41647e640c391420bfc21c86ab06c60ebc92a8cb325b6446407a92a30a4e030a951d2a30d65309e18c8c26a55b255c4a38dcd12d5488e32385c724464aac70a86af254720ac3d392a2a44738543578827103e1c148479222a557120435e8c7b295613548e152a3a3c246cc77d8b24a447488c951500f855a006a4f9c0a301521c4e58e8e9a8b4b341c7c8900f1ebe169438949e790561e9c4ee89e7270227ca951cbd126aa2ed2613c8a10872309a87dd0fb1ebd17860f585e0a543158c4bb529f9fda32cc7d85299856648e2927c64d249d4a561568722a527191c2e3924ea4fb39447345167812202340659438a24f449c8b382a48f6305ac3d852798b9a2d52935c47b01b9499e21185f0a4c729a42af8a5ca0d30164834526193ee156c4fe525fa3fa18c292ec6810c79496632382950872111292ac93b0aba27f270ece1d0965493e8fc85eea47b10942f748f5a35e23d40e95087a10e2eca04bca6f179e025c4cc47558c7e19042e9848680ef1d5403b51f988120d5a30ccd7f0c3200e274dd1f9012235fc74d8038a46f138463d5235928e15745334f2986d6272c8444b3d8ac62d6258acf2917e12c1e59e8b071629272e150817f139548ce2118038a453195481a52278aca48963298804a44740d466a89091ff548866fa81d6a42717349bd90a30c4144ce1c083bf20db0e040fc8386a0bf1bb46fa81d2a0b340249098cd48c6717543194e139c6612ca43acfa310e918ce6bf8633012247e25bac9151bbe154a5b6c1950a1e12142ab4b498ba6186630c8c14967b2dd45cf839b167918ce31b86331c252c0e07691328e572db439583a916062d22031c06320da417c22c9058a0db117c22a906ca10f421c5fb521997d615744cc4b97972e3286650839d07422c0290bc2b3256d421e20c8bce9753421c5d452158dce1b22909c3a11ff544de304863ea1af0acc468507b890a) (ReplayFast.packedGroup 6 0x43e033810e8143032c05043758d160dd2391c64b0e45279e48a8d8093bf368c6cf49d381a239aa2c0c1db0b01262e0788e5c868f18a41a391171fb1087610e8f54868f18a41a3454993163ada172c3090616274a153c549054e0b944e1d365140d1526153801317f10a9e2a482a705ca277c4e1855f26ca27fa4efc2a713cd15262a4833d13bd279e0098ea6867b192c19684e3191e0234054833d1c5647fc3418d7f03224c8a153c549054e277a4c5c01313163c8a4efc9df13160b924efc0131e45270e5ac93a513ed262e9b283d285cb0b9456f461586b60d9a172c2e515ad0cf61578509240e3a8c26d89c285cb152475b82a780263c7415386ab0c290a9e78e86750c9643fc413870505ca0cf415388d0867b089c1c882c9221e074c8bf833d02d2416c6e98fc4912f192c15791d321ca2c7446842e59e3a192c1c88d5b01ae0cb4172917f0782393c9eb461586b618c463045498a921d6430a45498c2a004c44b8dbd135e36f42a44897943a262c87f88210fea357444b8ac48a5f14bc1e94615802618545fc49bb8cda20348858dfe8c2b18540098a6b1e4643fc410910b14022f2ca078b631f5a2b62495c6551255185630a8013140e262e50089af1b7a271230ac6150026262c3acc75914e1262e57c8b4114fa37343c2882b1ad51d669b98ade8e2710645da4615802643fc41087f50c2a1c4c6de8758912f09743ba887389360b0a3accac51dde2af2389d0ff1042442c5948dcd15b118565358549a6ca2872297d3651d6d13c64dd8a1326e627421a3c29728d90bee12e82e384be2872163c6ab15c636f4297421d9d4e4d9456b41c1852e37ea061ca6520ee36f466840138382030c00990771e1e43fc41587a723522d72009c0c3229e1acc410910b038201dc009821d058e0c1c1718305019e03ec078834b21ce0c8409281cf068d0b8e8a780770b8a0bec32782e3072a0bb499d892709d3194c38186b285c708744c542c78b8a0bec87586a70d164a4a10ec0c3229e1acc41087912216070403b864f0b8a0bec71c90eb22ce004c171830501a203ec07884e9060e0b1c1ca801b10e608740e982a11b023a6c092817f0aca194c641832118f90b1e00980c3229e01dc2e282fb0c9e0704171830501f613a434280f1019e4b74875868b28ee33740ce93050aa6159427882c72472194c641900889e31a9c36d82eb0b4218e479a8b5489d31a9c34592cf068e0e5443943478d6620ac3d38cd520123a7c44091a909d62d62171c07701861aac17186ed1f723372171c1c1229e01dc32785c505f638e487580c322ce004c274868505c61bc41ca89f305d90b8e353868521d641eca3b930500b6015424182e30c722d5419a83470432401c0b944e98186453c359882b0f4e171403b82fb0c9e004c353868b1c6e4b3c02d82ed0da60e5466a9009079222046ed820509ca194c30a85b88383453c2e2807705f6004c353868b0626488c96740b99f7a297203bc0b90026453c35386ab0c8e22841d791fd00ee070483b85290d1e08843898d4b0ca6371a0e0c6ab0026453c3538077114247f4359882710561c143d384e919e20702274c0c3229e004c05c86b3104e1c1445091fd0d4e13a41108b8c80ef0ebc87588a10d164a4c18980768383453c061864705fe0ebc71c90eb0172004c35381c089d3191c17f83af1c7243ac86481c18e26371c329865f0566483c02a916310e632b40e040b9a29e0ebc4508013018647f405c90770d1e3a7c73d852d09d62f1205cc2ff0c8e1a9c1e980b90626371c6af900881731acc41587a7104e1d9c05c86470d4e17143458e37259e00ec02a8cd51d6e402474f88810792139427584e909e212846ed8cc91a020e641d186dd0ca640b431e82770a923ebc6d488970eb124267198f36910746548354873825e3bb2393cd650b751c4e5b69197124518562a4863c8b4b48a46ed443987260d6c3934359851e0d621dad29b19c24eec1da43e5844e0e4c78843e391f248021dacca3069d0c7618a8d50842f096c8e040c3863a0ebc2e390cf1142191c009868b0d5638e487583e301860e444ad862f07ca00ac10b83b50e460b2496586470d1614ec0bd81a5180242921dacc8f259614ec0be817b025e051438942178c8e323c1c883af219e0bb499d8927163a084c1da40c387c60ebc8758e390b8e228432380130d161aac061862f0d4e085c90e91f5060210e403b93e10762238c3048926887303c421c8f0b05664f44321421780262284355862f0d4e0ebc87585c70d16085c03b831323f1085e355831d0a76030c00988a107c61aac31783af21d638e434586471142171c21c8217056604bc90740c387c60ebc8758e39063a171c450864700261a2c3559121229e1a9c30a84390b4a0c041e682b3019e48e43048b5101860d4230ad0eb0b8e1a2c03b831319c21a1c84d819e8b4b14ec10bc68b0c8e22842e384390d4e433c10b85a504522c7431e8ff11b8e120c86f45a5875e05f41598055241d10e635383130762338447186870c12153c31e43e599ba0c76323868b21c60f8c355831d0a4e191c3458f39075e433c4508813224201dc83d805520a10c76323868b21c6191c3458f3918ca0e2c18e83af07a60f8c37585c7219e228400986ab0c5e41ec353805524be371c3048cb325aa3cc42b2827520110f8e1ad8012863b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x58c123810f10c2027410986790ede1734117409d90c2058c123810f072602742ea85cd0422186409681d1032608ba108c12f1dbd027643082471692058c08785d704220fb404e878722de41bc2ec421182c63b247178e1f274a3cb204ec09d10c2091c5a485d704da058c087839307da1af414286530cbe4bcc3c38301163a17640fd82110aca320c27883e91c9e05947264787814a3c2c6318ed6813b058c70a86af10421e44123864907da120435e828518f6138415084d50aaa43b40bf8415013a4dcc98187868c770e4c34190a10baa174c0068c09212e17542e986830c9239c4006863b0969214e2408f009067205c3298d4a902f1924935863c900f120435e8f8f163236823c3ca471d1a29123b7c6810c92120498e8dbb037e185c2594679821e088c1098163048e0fb432484810d7a0a1490b8b1d1cda390c0108c7b1aee15549e98ec48bb3192424086bd031e2c7463d43ed87da2a7472a8d5b1b11063e240818f0aa908be11783eda6e635f204ec09d15b508be72a8d651b11058e0878247045e02bc3758227265641cc9a590ab10b6270c0b181fb20de424472d80d682c71bac1c9931d1f8a41140b1422f821e08bc29383ed26e63a7453843ed8a4e3a7456f422f8bb21acc4108b11021e1bac12383930d56175c8f783ed045e15943c38678845f1bac1c991ef10b623bc1178fc509ea18c47158c6101ae05a48ec8e4887db1bac1c991ef0bae09b41138589034e0fb44038fc502e205743188c3d188a30ac625825f102d1766627810f0dd6091c1c986ab0bae47bc2ec8565100e19e41cc876e8cf319e41c9905701ae48bc8fa8586900f1bac1c991ef10b641bc06b91d923ea18c4724816318e91e1e1cc8fed14e11dbe7f68ade8bb3043c60388ee848f0a9c12a8709048d14fe01b8c9287cf3c64715424795ae0a9c68082a70bae043c11383931e8209c41218247006e216c12a81811a26192c78e90d10c863c6433b8adb09b62c743788486866346146a49204858f09541cc82b7919a176a152cdbd181106b635582c71ee5060613682a6826f447c9138832821f2504297810f026e06049b981ad109209541318a70835b14bc4a0810f026e060434a89410d5e4dcc41587a70a5e2124511825504c606b40db8def1495098e1c682af065a138c544808d015a38347118cc7131506b69b986950d5e20ac3d3894b1289060634a8181035a28a42848aec835b1abc413870510421fd432486651b4619a4329848109ca1af42ec84ae83031a54357882b0f4e3bec5564137821e14bc5459373026e060451c85090aba2cea0c0c52f1282043c5459373026e060487f88211056442c3d38a31214e0c841838cac830328b4284855d162504de4a093730a5e259c4a1896f10a60abc87f8709151220ac12a87a71b95043e4a0852f035a0ad415b83e70d2a288c357882110561e443d38137021e451c5b481b71bdd043e34a86af1042207c3c38a23109209641318b47172a1e4447883090d2a0ea46ad831122fa2bc419885bd054a060440c810f0edd04de4a086950d5e20ac3d3881f0f0e20843c8884904be288c18482b50a5e2594578894d12e23ca4844836b100e16fc686853f026d25c677d897a929b1a54357881f211e26144b8899d13010f9e15b91a307ce20ac3d3894d160233fc59745d9882a17624a6c3e7128225941e243e792822c3a15bc9410a5e313c3578821103e20ac3c8908f0f4e0adc4a683e727022a7c2ae894e87cf12047948aa71e2e277c1f3494d95722a5c8628dc71ab605fc4d842b79282313c357881f211e14bc5428a9515060e74888878d0aca194c402894c835b25042978d9f0d5e208440f882b22161e4484787a7035a4dcc5a682b7144628ac1e381b712973bec4a54a2b94a628ec528899d8b9a356a15bca39128628b458b8a2a835b25046cf86af10561e9c41087910a5e0adc7088dc71c4e26741b5839b035a0f1a713c94112ca34ca708c791155a3ca44cecefb154d0ade5428a9523522a0a09bc979133a42241b591f1026e0a9408382b68307060c8a44dcb89c632b40568e0c9b9332d491389349b8f391c55c4dbd8562388a6cfc68f0d2a367c6274da3a6e62bb24a6c94d0aba2a3a4a0c9411b4536a69b292549387194445f90e30cf219d458149419282270a1b7c17f05420dba6d1c94115bd367e9b98a3893bf194c002450989020a24284868113bd2c0e15791ed23fe4d8c7154941928243fc410910b1e5e3cec8a18ff2928314bc324894121c619d43758391213e360487f882122162c9456a914324a9250629789410b9a2c0c6af8d5b153a4dcc51f4b038c92204c33b8b031b031af498e86531ee9356e87f88210f220f44188865305424dea4a0d0ff104214bc3c8910b1ab625046af8d65109e4dcc0d8917d147d359656d8c511539357e86a8a8a9ab71924409867525562c0e5818ad49283356c2eb8d5f26e625026afc96118a2253a6adc9431b7a25324a0c94312820de44244d51855e44ca680c2550e110b2e8478787059533fe410882b22161e443d38b1699e30c4c6564cc985423bd2656ccff23d932a632993ac98fb173472b4c658612213c19981252789305664f85170bf12f16566856312c12d5607c84fc96074dcc91a42e7a19e0b9a571c3951b910c762e8831c84371bac10d4a898ba63052507c6eb1e61) (ReplayFast.packedGroup 6 0xd6c1a38ca51ac21fa40c892bd043e1b44367800f0d0e41ac28991f9236a104425a83af054e201a492c00f03ad18565088a351b32289a050c5cd0d4e0c4ca2e8ce103320284241854f01ba1a1c36786148143501c1d8835b01420f6636883d90c2a0c02050c38b07620d6c6b0831328ba4a6c1588a7b19c20664a07892525e22c7411483e90192028466e4a7b99c2066435383130b9a517434386d50d9e4bc458e861584521852508ca11146a29ea69ec6ab24ce004a69dc2011c2d1b2e35186ca9a6b10941d74b038c9a394471a8c088fc7171c642868b071a142415791d305123e9c70687e326462c0c8728d51211a31f21b3c385070618d4a31435d8d4a1ba41ae8367220d348e36486cb1aa5343632785c700560abc1d78dad050a3bca681c5c50c4e1a8c8918de89a033ccc7d64ccb84aa0a9a65ec28123123732656c6471971326e34593129927097c6244c91962235d24ddcd4b13761992643c6a70b8a0d142f484251bd24ba406347f184be0aec3bb90f30fe237fc33788e098c7192c9d692f324f12f565ea80128997132c64d4c4f9dfe0c1260ac45b00050d66342867d06b1301e07a92da962f1e9c3c28797162d2d5e561918116ad2fce1c682af19952ea68988aa8933309a413380388e7b041439e4003800601e24c7c98f1331184e706838888ef294c7fa43359eee11dc30483350c25293e035808b0986458225bc6d1096d0b6616c91d71566096c5274b6d8c4e4d5a4d6ca6b1a462b62216c4b3095e02ac216497192e226b25a6c08d012612ca58ccbc12592221a052c0a50781068632481a12555231e99186830511214e41d88c6814b0e3c324848110a63e3c58c86770d0242dc0524b3ba72a4a02439c7f50eea21cc6ae4b278dd6490a475c8eb21bd2bc6303939a95c34eec4684ab98976122c41a4aa78f521b7a54bc7350f661484264946f082d2a0e021807927b6039c7814a69a006294e75c8e870a2e3a02528d1cd15c1291e7d88fb49477007c7b54a398826121a516c6a5242928ae07093ef0eb528a632389b68e5313843944a259f2a13247ce49ffa32a0bb24f3c035015e34ec737428d868a0a342e5d109007209a468145078c9e172c13385ee8a07195434b85650a051416282876f0a0d0d4e1a9868693bf12047d449c38c9a171c95549b78b8e23424d8c481260904de09b87ff050a0e648518b509357194c4cec5c70d79262e2e690a3226d261621184251c35083e32584850796083a4c0c2ff0c623d724bdc4271ee10ed61da86a71949094632486bd09021a0433a867b04a219024b8c25f04ba286a4b3c9ff0ab227f24a6c4e51d51252e5ca89e90afe2e424a2c9b7144925065f98a6885c70b8c12e894085c70b8c4d749439e12365c12e8a20928309844e249338ca646b247fc6d10db20fca27ac64901a211ec27a91c2835b2d241c986490902008405592171dae12cc34081ad218e4c72466c47f23a11dfe2758ea886cf0c4c1d8877f06cd225e1c9821f0421201e27c84270a76201a419c31323d9205e8698e590969201e843852917524172389c71317a11ffe98e86bd050a36ec8bd81fb1cd91dbe324931d09020f2a0bac48121da3b5c90b802102e90b662eb89aa8433194416c8548828307ec0a04145828a08623acc7ff106e305233cd13b283e03721a3c3b111c5091e1c78246848b35fc35e41ad885a318c76f40cda2161e4419840c3813a192408786ab0bae03341a3852701860e54122863128e616c49a592c5035909160a78147090219242b480af072a088478d88cb04e2074c12281fb212224cc8f645698156321a061c0c3068f02741a386ab0bae0d8c318903c868f043c33c80af072a033432486ab0bae08841a386310ad231842a14679813a175c355863105fe0d8c7ec463b855a369a2b4c649096612dc6e781d6814b1924259863d256e029473644f183220e1a274c4810c9234f21f6cb6d16910f2e91b863c845f11fc01c414f815e0e543248a191b4e26d49a581d3055a4b14089830509664f4425b40cd821e053c04e822f07da0334357422f8d5602741b185d70c6214ec81e414f829e0f2c11743ed8d2a2c9a1efccbd1715033641587a71042442c0668e1f1d062c9a1e5c09d021e0f043ac8ca1026d0f061c788530d02201a1a3c16f02d24d2a123c21104061862117cd7d26e6398a107cf2513cd080e0c88ef682c7192423d84d5095d053e7648b271c3e0bec424409d821e087c123809d0ca2043c057932b02c619d40a7917f079a39ca0fcc53f1c41058e0878247013a02bc995808f0726175c0a781f922fe4d8c6d383c11e8209c41228896829f043c123809d269604940b186ab0bae053c7648c911c3d053e9a580af056a0f0c0d38631029d06b673989b50486399a0a7c14f207a3c7c80a8db702ce077c1ef803d1a29053e0b281691e86414c6e88d3503be457a04ec10f043e02742eb826d048e19240b1810f0d56053c34086750b9a18ec42983cb0c520e641a38f6709e2083c7f685691e11053e1238649029e366c47f414f821e0e4c1238163013a201c0a781ad07d9053e1c983b3031a08bc0a7857d04050fb60878393048e084404e867907da02946b184e90c330f6c30c937a8cf3091c0878393013a084470a88330c920294a5588d11ac60f6c30cc2b100710fb658e8816845f47641d983e8813b)) (q (ReplayFast.packedGroup 6 0x1b0435f895b1989220e3278395015209a444146238d121a942838fb90c9e0e543118193119e49f40548883875e0bb402f88828a0f38e428348cf84ce09a493e46238d4a0e54344862304ce1d7c2e38e688c471a243528623259e0eba311c3950c460eba363cf550d8e418c0cd839515ae097c5c68c491052065418982af070d20a64aa8b608d8f418c7aa902b0d8e2b5a370d4251719162e2c586688d8f097c6968b8c872f0ea41d08b46856f35f41ef8e55072e0adc1cc83a11066362215bce5503362f9431d8bef015e194427182af04aa0f143d0879f0fea423c15b43978d12066c6be839517ca194436d8e55015e0f7c768839d072e15641e292ed0f4a2fa438286650ca6053c36393ac872f0f7c6be8ed103362f9472a839d0d120e5432886db015e053c97686c717e232a41cb46c7872a23d49cb8fcd0d823f921cbcd7d03362f941ca80af0ca20bac739825503362f9431d8bef258a50d420a8828849302ac21284b48337066c3298bf519ba34e432a91ad20a9066e0cd83971fee043c1248bf51a723cbc66e8649088a50cc674942b196a20ec3d38bf503363bec79744458d360ea4370439783363cbc5fa869b1a723374345864d072e111412486e922d650cc1d486c70dc31b8441b87910622272c8be46c799ba26ac69c444599ba34e44d58bf503363cbc34d8d4a872f2fd40cd8f2f19ba34e4a1583a1072e09244ce86530f190e5ea15819b1e5e3cec5fa83a119ba193469692ed04aa4bd482a435d8496171c14282ad187e10946ef419b83360e5c3638ff68337066c1248ff3088a0d747fb44458336092466e864d088a2fd2363ccdd1a72171c0d04397872e3fca222ccdd1a72376c329848125e10e5e0cd824906bb4d9479d419b86ba1b1c0cd8bf51a723fcca158ff719ba3cec12f8c49286614241bac26d05fe3d721aec68906ea33741ae86c123dd0d76222819b1fee233c1ae83971e75233e7f9894103363fdc12e82ff04da3d3a222cd3919ba142466e8bf51b5e50ac0cd8ff71fe650cc6498f3a83373fcc69c837519ba19345fa8c8d2856514c4678345088a4154976839921763cec189838313ce066c2e58940888b1934352868908da171421289850d0e39a42228bbc919f1a241ba8cdd0c9a1b6c5fa8c8d28561a9431386bf0d824154976839921760c4c69188e286eb3cec7f9837512820e34a1988cf13321e9c8d48bf49333294412f8ff719ba34e440a899894a30dd44a0838d2866233c6248bf486eb0dd482a88cf13ce3fca50cc25b14a1279e12d8cdd091228647fb89e714a3203440a8a358eea442c3d382c31bfe0c941e4830f118528662bf8bf493cf337469c899993561992467c37528560e441c5899928663fcc185894120aa337469c8dff0f061fe446789c31fed0dd61ba942b07220e2c4cc8bf5286625041cb8ff71a7e09248e0825b1fe50e5ea19894119ba34e413091810f061fe47f98d5d0bb610542de817486eb1b6469c8cdd06ea25041c68f3b28663fcc1cb8d9b17ea279c6498ff693cf1a9c36b86d90b8a11b497a8985190a099c73443978db20dd44a0838d0786092466e8d3909024bc43298bf521761e321bacff306ea0ad41e183970d4e279a508cb1113f31e844068eea86eb0ad41e183970da60dd24f3cf3b1fee4d941248b110ec61e847d783c504ee0e646d243758d4e33741ba8d3893330e4c79d49039afa2fbc1ef8e631b1234bc72a46b78d461b1231dc3950d6e4d2c74781130c7523360a38dd30aa11ade35b812d0c7723342e38c85219e266431d8038919b108c46646b78056279c1ca89030d1647bc14686b70dd9240e867868b072a47bc057864f0b623b146fa46b7872a02bc0ea90cf0d1647bc2e3828d1206286408c8121023e35cc34386b90d6e05e2481c28d13322862146d0cf051a171c64290cf072a240c9a58e8f022627e46d383af055a48ca4fcd0cf0bce23344cc49038c9e1a2c9658223042626d42f391d11cc250d2146c21f05191f8e01587e28c3b187448149b98f4e39fa4c6c98d024a49948c2498d815e0e549a581d5040a456a44bc39d015e46a43d0910b0f2246146589204903b193c403c2af136d1fa6073924c8edf366c58e47498dce16ca37fc609276918a652887488c2b27e4567825b14c510462a692e287d30fe4248879b076b3b8c04d43b18d222074677434781124aba1a0c53d0af908be2a290828247088c06e40a182464a6c15880a1280e0d7411785c707d219f41a0876f054e09ac030862f1d590d0611780a106ba464494d82b1280e0ec41a0835b07690d061c5821f069d08be050929b05620a4c1d88c5f0246501c13682a70142192494d82b10626517467083b10232104433e867b06821dbc1da8347112e08ba208c0a125360ac41f4c2931b09048e050940706ba048c345862904da312c1ecc61513710d3e7a0826a845334d4581412386265174a0383b107160d6c6e083d90db60d1c09192bd07d20ed4114848301b9048e670838b07620d6c6b0940725360f641a3843501420ac4149834f06ba003c90e8123281e41ac37f81510a5240ea091d29b280e0f641d8838b05620284149835b024635841ae83b5255626321ecc35b07620f621a3c3b125360ac4050829306b6048c5a89407079631ec2a891f5257a0ed2050d29b0626501c67083b107160d7435385cd0142) (q (ReplayFast.packedGroup 6 0x188c214421d828e066c09b83c10afe08748d6865319222a72107c20f1cc508760cd8137162a0f045b2420f84b6064c3578cef0cda37fc3c187670ef23ebc14f82bb0586217401e8a2a8327096c4108a35105504de0a38f55026e096c56b413795ae051c03b8b8d17ca066c09b902b032620a4624906283270e3c189819512160e1c0c7c3990542376209bc14700ee2e347aa8be50336373448b88ab0f0620a41cc8779071e0654770838480ef04dc0c78147056a064c04e902b1d4e0b4c03b4193826e051c7aa818f0d56028430e88291042442c7d68ad6826f04dc0c7819b041e051c15a83c10326278450389c526e626b48e04193826e063c0c9820f04a224cc6ed4137831e083c0cd814707821aac09b8adf1ee61acc410910b140e096c7b441ad89022cea09bc19b041e064c2e281ad028e0ad41e0818f0d5614a41ad8136835b083c0c9818f0d5606b436884810b9a46b4321865305422cc412285290d5a20848858791049e0874597424f8336051c15a83c105c637344f0831122a506b60c7809d0326066c107839324862ca45fc89330565064e0c7824f041e22bc146819b028e0ad41e089e114061a443248481032606b46bf82850d5e0f2c15088210aaa1e440bf930313890b8e0cd83c115be1ad454e4245831e0274594886117f20acc0cd820f028e0ad41e082448567066c10783c1088a2d8a146c24f0336083c0a382b50782063c1468ddb115e09163298193035a0912146c24f031e2fe40a3936504ba344c56d425197f24d9456f424f841e26ac0c78665101e208c10e8cef17f908766ed818f831e2b740c786a515ad063e107819b0726063c127821d033639141e08b66849f083c0c78147049e39144ce86531a022812127c19b072608763238c8c831f063c5fb819b1b863a9a0c7c19b041e051c15a8393043a323472283c107da09440d6819b041e0e4c6468e45032622bc6bf86bd050a194c0cd820f072632347228481028e0ad41e08b670616428c31b82b3049e0a34552818f0cfa08047a28bff088a2cb2146ce45028e09843b78bfb17fe141434b912a84a3088c3c3421d843a1924722421d8da2051c107819b0726370c10e80a1032a0d9c672902b073215948319101106e442c6e68f54843b066c6e1814704c220a458882cf1eaa1d8c4068669053e11845d6420f92ce398c0a3825b1caa08741078184843b1a945f2420fa382212476880a11b11051e1718147030a083c0cd821d04a20a343638bee828f066c107821d04a202bc328828d072612040c98ed7028e22bc35c84d50cee1b6c34182850dc2176233bc6770cea1ffa370c2ad192917663288481028e02bc4da8c8f1802374c2ec46838d0619ec2ea86371cbe369a35cc0af1dae064c24086bd21a21a0434186750cf636ec4668e5f20c91ad64ce8653088909460cd82e314e229bc6be821d0782376c32982508d4b370c0cd42e3833608746e1820e843b083c93187571c8a1874410910b043a20a456b8ccb23010b4e12a884915ad08765f2819b281e02740158ea6841f066c17182d317ca12841698829041e0b4c30e821d1041187672286af0d661a4c5e4855f17b516560ea82a1197d08768858e4515ae460412a8013043912860ca82af0c390b4e107859505c6061425082d3033516562ca820f05c6128420091791559165610782e309421654061819b17262cb435a8b2d172606140cd8395032a306c56e8e8f024a08144794595841e0b8c250859517261a945b986b915b91a965ff8b9303360e5444b8adc8b2b083c17186a50b2a066c1ef8b950dda376c85486530cea1af2352c4a106260abc35246c79cc64d944b346a583360e546d3838704aa06543848e628b2b083c17184a10b2a2a749b289e48b2b0b8c0cd85971c5e165457945979b0643fa2cac6b318fe26e441544a1833618ec5c78bef09422ca41e08b630d4a2b62250c19b0c762fdc5c78bef0b2a1acc250882b07321e9c4858e7d16c6049463f8ad88b2b32dc5fb44018b2e16642ca84008b2f22042cb8eb48d7339140c2819b072a065460d890b1d1e04941cc8205078e1e84885832504be281235acb6715ba1a961cd898c85c7083c537819b1afa498c1e08a3f149629c41ce82e30aca48943c642e3841e29bc0cd8d7d24c60f0451f8a4b073a3fb215bc837040a0332107c20f14960adc50e819b24c60f0451f86a504aa0b8c535864d25ea29b48098a708d4b066c93183c1147e312453846238c1a090c1e090a310020d7c65944298d121af432484810d4a3b5c259813525ea4a220c9c1930a2236ea107c19b056e083c45780af029e18ec465853f085200e40308ed68853066c1078429029d141e35288d88853090c306439784be34b2169c0af029e120476b8255028e10544a6420f9eaa066c83186c71d4e193c107902b085211b4793828105a600ac1cb4429841e40ac3638ea70a0e066c7dc9063115e1a2431186e10852008c2038409080a242435a86a30d7242042ab935d052a4e4a370c19b1e4a15943704623841e1b1c753819b1f72188c214c8830851188e33f86850d1210147808caa841f1b1c753850703363ee4457802b1052188c3428683062e220c01c820f119e2b5a107c5070336193c236820e919f22bc283803903363ee41ca8e330806155c5d684f902fe233c12a8c8905424a02467c64f0bd6) (ReplayFast.packedGroup 6 0x363a3ffc48f1b1d1e7690f8f868f2b1ecc39a843f002a04ea3b8c0eb00521cb424484a31f2e12ec27987d10e1e4cdc3b8461d81d600f4783870d0e221c643a8809b27163634244861c8f0f03ac3e8870f1e0e4cdc6c787719e961c868b48f8680ff339c3878f0700fe363c3908fd88eaf00a424484970e5a363a390d18b28d91b862be853d19ce4f6c38587a90dbe3e5c26c87711f461612363c44319cd1a9626986170ee207fc786460b8952363c24e8f971f3e130c1fe860b24a6111a305cce701c200f4244805f0f6a1c6404d81a70356317476941ad822e04542018c4d0359176601483011f0d15c696d817a8a0b146493a8f9c896300a422f84651f26339c02f90c082b30564258442d82ce339a1f6d4110a650f7e22e837e8783117428e837fa4163c1a1b3c51d17550c2e2248f9485a7057c77e42b3989a0acc9658f868567016c25693531f0d093e32b8fa083f335ec0fc41ada1b211320cec1571cf103ee26084bf1f4238f47ce40df892e1c82014c3c1035a3e7407d8efd03c2093c7cc8593097e0b4c06f819d09e61f4c3a8820b0566382c07d8efd0052033c0d381ab0a0906761278f99092e06747c942b3849e3e640d68f9d01f63bf42c984bf05a6037c02281b505c63e4c0ce8ee501350676014824f1f320344244848f27c23e5a014c1ad07da1a1429e855307820fb401481a71e7e3e4408f80cf033a0dfc7c281ad1f3a07b41278f99097e037c7c380f719ce01941ef94b8805310b41b38d8f049e3e640d68f9d097e0fb416980df0b2607840148f91023639e41718f9306160acc2b8430b835a3e74068852106150b8e24b8ee5184500a60d68f9d03c2093c7cc859306ce363c06f820b035a3e740f0824f1f32164c04284bf05a6037c3a587530fca1f542b984f30dba123c7d08f970c720bc401487c300d63e52159c79d0ea6082a0d6c2d3049e3e6430582e31f260acc6738a830e1a1c640d68c23078106b60d68d8f0c163bf43528ed30352382c1f681150bb251e2352c2e31f260b4c127860b0566339c541870b0f5217641f68f99019e047c0cf89370d4906b61718f9305a6093c30582b319ce2a0c38587a90bb23bf41f68f99019e06ac0d68ed31f2e047c0cf853d0dbd1ae602881308bb3069c1718f93049e3e641598ce712920f02171c5d905c51ad60ef81dd1f22046c73c41ad836a06b2356d09d1da5176603a860b1dfa49dc7ca83670bb1182e06580d10c151a9629e86df1f2d1a0e25d8f96835b06b47054677821a18da336c51d0c6f053473c4623835614f4282c7471da50fb615983ed06ce032c06885051f2a176477e860b9c323e1a2eccd8f19ce093c7cc84bd05a6037c1ef874f0fa217647c9860b09e63634244848f0c3b3b4c9938f968c17093c2cc8f988bb306e44a44505989a03441f68f9f0c164a0a1f6c24f1f323e741f6859308590fb67ce836707da363a216cefd01f703ec7c34429829639e21f6c2e3049e3e6425f82d301be0f7c3e8849909e50f7e16983dd8e1e3c1a1e0cd8f06cf03c47c34029849e3e647ce84bf05a6037c0688085005239e403381eb0f861f34279849706cd00a606880cb00523bf4a6d8f86805302141278f991f3a12fc1e0802900ca0b8a1e0c2d3049e3e6406f87cd09e6123c1cdd0d31f2d0c2e9288f9485a70b4c068830b06cf49447c9430b849e3e6423082e38566339a169c24f23ca0ace07b8f86851b1c940ee825182b639e2127c0ff1f0d0926231845d1f2608767cf833b1f2906b60d381ab1da6044c1ee419b952e054473c418586fa3e120a3c4bd01d213cc3e8915d0e1e20ba09bcc370db501de09b8649030a01dc0a3819b035a0f041ef8e5507421a6c10e8bef18320f147008b150f42194c2e689670eea332431f421d830a066c09b81ad0782395434d807707be0e846f086ed1832380458a8653099506b609b818500ee06b4127821d04922e545fc8f29133a1e543298810843b0874127c1ad030a01dc1ef8e551da22fbc1cd869b267e0bdc70041ad80ee06141938147056a175c0d689028493120432483a9088a194c40286410aca0a8488091a5062106b60d6821d830a04dc03b8b4716d23beca108dc8835b061409b8077035a2e541cd91051e5106b60c28137088a194c32a8805235a06b4107c565284906160c28a8b030a066c09b81471b120f04580820f13ae40041ce8b2e841f061403b8b0e835b01dc5c84185826e122403b81470336069c0d683df1caa259c10e820f030908764b38147056a01dc17f821d1da204dc0cd868922a2398c12d824904da3d3c360837484930d7c2e38d9112ce051c731825b056a3d3c88d90430a25091650c8664843b01dc1ef8147073a400473141ad833604dc1e08077035a281c4f089e923521e943cf8705211e19942a38653235a280a0d6c077026e12043248489028e08740d68b9515be096c8c08a190f0619943bc865325ce0aea0d6c21d033604dc0a382b507822d2403b81ad048a2e3c12e894b235a173432982850cca0a846eb880c848b1204324839d1d5e139421641ad833604dc0a382b507822d2445786490902092470d92810542267432985c7035a01dc6ed8665101a20543ba87a7057e46a404a84291725087609b84810336051c15a83c116921924457807705fe2da410e8b63133a06b42e382490ca6485c70d8ddb16ce)))) (q (q (ReplayFast.packedGroup 6 0x1cb401e8f9b00ee162407484650389031e20181111cf2044c76981e3022e0454081803d1f3601dc2c48c4d0a0a04ec8a690db0e9e1c446c68efd02be339c783846500ff3e647cf805789a2112a01ec07f00ae00f47c9805f0806479c8cb864d102d00f6014807702ce339c02b8d8f007a038403f8c4d018e3e642d6859f09a23bf47ce810d1f2e051c769808f01ba4c1c7c3414783560fa2086d0d300fd031e03f816719ce031425d839a80af00a403b804d189a36d4396865100ae3e642a182db1f0d015e2728029009a1cb46da807f00ae434c9184057821a013402b807f080651dc88e81ad018d0436026872080ff00a403b804d02ce339c2c48f95021a3e648f284bd01d203147c981510912051c27985f30fa21c3c03f8f07266e363c7a58db5095a179c16f8cb90c5905460628f9301d2013403b858900523ba48cb8d8f080a3c1c7cb8715091e5322086cf9500ee01340b385ad0b3e3bf47ce810d1f26054429c8e790a42182c890410d80ee16b477e859f1f3a059c67380e71f2a115c021807903361c2a062c04d00ee16243ab93db23aa20d2026c0770b12069c0628d8f0392070c77e8ed303b606f47c9804d1f3203ac105874f0e1e4f6c673810d02ce3e6a086c077018a363c08681bd1f2601347cc81c91dfa070c76981db0b12069c075820b0e9e1c3c9ed8ce70ea61f548ae874b0a4e117c2da8429039a3e543368faa839b073485c84f309163e5a214c1bd1f2601347cc80c51b1e072477e81c31da6076c03b8589034e03ac105874f0e1e4f6c673874d0e8614f49968636839b130425d8fa1039a3e5a086c1bd1f2601347cc80c51b1e072477e81c31da6076c03b8589034e03ac105874f0e1e4f6c67387530faa1d2c244810d1f3616d4215845f09e613047d081cd900618e47c892a91f0904360de8f93009a3e640628d8f03923bf40e18ed303b601dc2c481a701d6082c3a7870f27b610b2026c1bd1f2603146c781c91dfa070c76981db039a01dc0d38589005231340268ce70086039c105874f0e1e01e42318d6d1f36134427e84ab0a8501360628d8f03863b4c0e681a700ee00a40b38f9b009a13440a68e7909fa04342c48c4d093e12ac7cb90b71f3a151428c84c5210501360b38f9b037a3e4c0628d8f03863b4c0e68077189a3e5422a804d093e12ac7cb90b71f3a155428b8bb6809b06f47c983f702ce3e6c03580c51b1e070c7698087039a015c03b8029189a02d47c3893105ae4ea485b8f4b1f0a3e7402682371dba1ed433b86f2837b03146c781c91dfa070c76981db039a015c0d38077037a11242148497a232339a214cf950b123134073820b0e9e1c3c2148f4b266e11747c38f9b1262150a214cb4f1f0d06f60628d8f03923bf40e18ed303b6069c03b85891f3203ac105874f0ea61c3c3ea81bd0852339c8f29337038a3d2c8348f8688533e640de8f95097a03146c781c91dfa01dc2c481a701d6059c7cd8459092d0b4e96d8ce6838b1224251868309e506f620180c51b1e07240e181cd232e3a3c2ec40c580ee069c2c48095018a3e4c1698ce7037a3bf40e28f99094e10a48f286d1080639648cb44a781c23c1c30e87111f3a1d4443d41c58a823b4c0e281bd1dfa0b4c67380c51f2601dc62685711f36150c2538647084d15c604780e1034e16242248f9508ba3c1c3888751041630bc0ef8f9d1f22152e6ea8f868a8306f477e82d319ce00f407080c51f26025403b81a70b1200a40bf8d8d03a61d3c3a686d30e1e453438c8f070136122421485411a4216da2a0c0770b3e465c7ce8151080639e47ca810d082d10a62dc927723c906f616980c51f26069c03b81bd042a089c769842903c615042d385ad1f3a3e6c7a387370e864cb429e8545215e3e5a2a0cce701c201940428f990a82126c25e84bb07363e522a0cf9919ce038438b870b27163c1c7cb90d323c9126e0f187350e821f0c8a09383074e0c9c1b283b91f21125e31b81dd10c614743ca874a85a703147c9811b8052059c0a6815f0ae1031606280e101c60b4c67340c580ee03147cd811b1cf2059c0238415034e16240148ce712923e642d68efd10c61d3c3a6870f0e323c1c04d8d6d087f12249cc411b818a05447cd40c5887e39e4062811b081f3b4c03b858908c63c1c38887511b1a052c77e40c5887e39e40d3802903ee03147ca8455081e125c2488f991cc23e5a207c0471052046e0a68ce6818b06f477e808f087e39e40888047034e01dc2c48029189a0314244809b0e3a1d4410581e103be3e747c884dd26ba046c1a68ebf025e3a4c207854b0b9d03160de8efd008e069c03b85890936026c38b871d0f521d4410580c503c23e749e794d51f2d126e24b88611f3110fe02381a700ee162421f851d0a323e547ce849b037a3bf4431874d0e32026c2448491279e3e5a24dc4dd008e069c03b85891da6078c086849b0912026c38b871d0e821d440c488630a7a48b477e449b9da604340f18047034e126c04d87170e82062429e90b90a823e5a21fc0770a4e353402381a7105e1ee438e843f1846026c7ca8f9911071224430c4d1106f00a427e482f834e01dc2c490db0ea235a44318ed3037a3bf221fc3f708aa011c2c4928d1dba10fc7cc8f9d018a169c77e8c43056a3de47c348299e0e03848d84811822251e2402cce700fa3c1c7ec946d22d2) (q (ReplayFast.packedGroup 6 0x10d476984ed0012382c02280290136061c7598f9082cf077424785990471037e7cc80091c1601147c989491846339c38d873302ce117c7cd80df0251059e7cc8f930012005470540df8012382c0828250802b308c38d873301ca4df400a80de8223002470581af020e1c2c3a081110311057e0048e0b1da606bc67380e100523e4c4a487bb1f323e6c26781598b5a13fa088c1e703ca3e747c884d9022105360048e0b23761cdc38c84930651051e244849d093e051c7c98d8f0e361c748a6875102b23b4ca58814c82b3002470581071b1a15642c0414d829a07ec2a691f282a346ec73c414d9f2a002470580291f3a078403f902f1cf207dc730414b899e20da0a3c0091c16122424f813b8652363a099c0291cc1046e20280551011045e29e90ae822b0814004852702ed044ea588f94822337f47c3410d8012382c08384c90a2e420c29e90af1f2603ee76e8e7526f9031e082841680ff145c29082511f3500f601e840321a6437c26e80db005231347c3807f018e0b9c21340c784f6205a03fd375141e0c12023c0091c1607fc0fa81fb1cf23bf476981a910c500f62c48f990012382c7c9803d008e076403f8ce727b603a43888751018e12fc7ce85a303f63bf476981a90415031e7cc8ce727b61c543ea858900ae3e5c41a84891f0e046c85c407f83b23e4c2c48f990012382c8698f97091605b477e815b01d608e473c8d8f03d2069c431874d0f8a3f22023c03d1f2616247cc804700fe05b467340479f323bf4075803d0012382c7c9804b0b12011c7ce81e1018e339c8698f97091608e46c7815b1cf224bc0d381e8818f162403f40c599b21522023c03d1f2616247cc80471cf2056c673807f8736015e9ed91d51571011e26e8f991dfa03ac0048e0b1f26012c014892f03524f2406e403d8012382c7c9804b1f323e6c22f803d1cf2041402b8efd0b6a077426e87c903523b4c0fd804680af002401e817904423e4c7cc8f9b08be434c7cb848b02b22e9a01ec03d02a601367c98f990b1200a467393db0e2a1f5455c8f970126135c90d403d9f263e647cd845f0012382c02585b509ba07fc01e85bb0da60744023c5870a7a15346198f96807b16d477e8f931f323e6c22f800902fa261c0048e0b005206d40d48d8f1da6013c059927102b1002602680091f2600f473c8111008e3e643ab814d19ce03ec0864047808e3e5426890df009a432a01ec0471f2a00247c9803d1f36013462680c7006a045408b81131da601fc0998ce7008603147cc8057100a1c2c39a85051ad103160998ce7018e011c7ca80091f26313406284c10c223e82099c0c70266011c7ca8077007a057c2da84dd251d04ce0638035008e42b47ca407f822e045401a80471f2a00247c9803d1f36313422f807e818f00247c9803d1f3600a406384630d8d031e099804d018e04ec35c8ce6827700f403a817a818f00247c9804d00ee031c7ce85a71f321d5c0af8ce701f651f46c740c7818e3b4c01e8f9b1e8e436c388813b02be339a09dc04d1e0e0436a3c8d8e818f00247c980c71f3a04340af8ce702763e6425f80c48277011c7ca802909a201ea086c03d026600a4221817a818f023c0238f9500521374613405f808624f2023c04d008e363c02f88111cf1017e01e8f9b00123e4c22a8366808f00f47cd80091f26115402f80470012025409d86490969011e01e8f9b00123e4c22a804d00521cb46c780c71f2e12440238e79029a339c8428f0707be1c2c28b87a902963e7480e8efd03fe188a023c0c71f2e130c014804d0e5a363c0048f930922011c1fb803d1f36115403b85890a3a4a5c8ee87b50f7214f43d690db0fbe10746b485351da6043c0898747076e068a063c029009a1cb46c780c71f3210cc01e8f9b00ee162409d8e790a3a043451285a71dfa051c9c78ed2828f440c6c6413b807a3e6c0048f9308aa01340a68ce71e0e1c2c3d98edd1f3a49c4207410d809a00f47cd80091f26115403b85890a3a4a5c3dc90db0fbe35a429a8ed30a92044c42240c7807a3e6c0048f9308aa013403b8589097a1d5c07280c509e6339c3e8814d22ba4a3473c405f86ce39e2004c0c71f3200247ca803d1f364464673845d007a031c7cc911919ce01347488d8f00123e5402f8f9b1e0e1c2c39a81310222044c73c8ed30a3a35a2063c0091f2a00f47cd804d005212f422c810d0fa21f3438780c71f2e04ec6c78f0719ce05340af8e791dfa14740ee87948277128c396410d80123e54086803d1f36116425e80770b1204ec67380e909e612248cb413b807a139403b905b0f39043601e8f9b08b212f401484051f2e031c3e882d300ee1624074810d0ffe13ca063c03d1f36116402680770b124574387927f0a3a19b473c8ce702963c1c77e87711b1d002601e8f9b08060024673814d1cf214142248f9909622eaa004c00908923e62004c0091b1e031c03b80fb0912123c7cb809309ae42e427280291f0e037408dc21b233d03ee01e8f9b08ca3c1c38a87d50e221d44070804d00ee162427984bf09763e747cb893701263b4c7c38d8d01f63bf2004c03d1f360134014872d1d22128c2448f991f2e12ec08d8ce701d2119408687d10f9e1c3c3e28079001211ca063c403007a3e6c01481030222044c73c8ed303c6031c6c7850502761cfc3ea82d3021b01347488f990052) (ReplayFast.packedGroup 6 0x13401480811b1e01ec267849f02b101ee0018f93012600a47cc80b719ce019407493db0e1603847ca84d701ba0f8403d81f31f3a3b4c7c884bf20ce03f617c82f10c723e82070c04d033a013405d80031f2602dc67393db0e161cd40148417035502ee0048e0b020a067205bc16d00990206001804d02da02048698d6c8103002402680031c16020476981af02da339c7c9804b105212240af408181fa01340ab8e7903163e740048e0b020a000c7c980291f3202047ca84d700f5020622984bd00e7105c290873f0f7a4a5a001c04d0012382c99d8d8f21a63e540398f99008a03940da81af1dfa3b4c0b68ce723ca000c38581571cf22a5c0c58f9c809b03846c78081009e013499c8f92809b04340d380b70816135c04081131da601347ce81e70012382c08380e11b1e3e6c9be872f0e6a1d0495281891cf214f4243849f1f321f2405d410d816e03846c78081009e01347ce81131da63e6c0048e0b005202cc24f84a31f323e4c22f858f021a14c429b85190d5600f473c898f02a606a477e410d8012382c08387db0fb244b439a937d254a06a408840b781c2363c040804f009a3e747cd80091c1600a47ca8517016e02cc244849f09463e647c98fab27f649a205bc04d1f3a3e6c7ca85170102002470581131da6041c0d380fb1f26046c7cc81a3175502060268f9d02263b4c0708d8f1f3611bc0148ce7022a3e647c384cf093e52c48348f9508ba02040d393ff0219020628b8e910a923e4c1f68edc809b002470581131da6041c0708d8f1f3602dc244849f09463e647c9808119ce4f6c074870d24da1eb40d492691dfa3e540bc804d0dc1020605b80e11b1e128c7c9849f1f3212247cd80091c1602047ca92690f561ebc3d987d1251a3e2c088ce790177054c77e4081816e03846c780bb015a02047c340bb801203846c780b709463e4c0148e0b02263b4c0838489093e3e6405d80b1034e044477e84a5189a072c2d48076817700247058f9b0096117c027805919ce3d2c9ed870d0f5a44b42108cfd187502de26c80091c16044c769810701c2363c7cd802903923e4c09980b7016a03b40d3802319ce4df43dd84870e5e02ec29e92728267002470581c91f2613640898ed301c2363c7cd8029039a008c027848719ce14f4231909d0265073608980e11b1e00a40e680b2822300247058f9b02263b4c08381db0f9204447cc41cd801200a41f0843a8393136408980e11b1e00240148c4d276e3ba41ca843b191607d42d48584835b169c27f413387c23bf208bc15319cd044e049802902263e7426c8c268227044c7cc80e11b1e3e6c23780091c16163c08b8133037e3bf40f080eb04161d3c8a687dd254a39e40fb81a303b2024c01480dc8267045c0708d8f08de044c7cc8115009e3e6c2c785650012382c3f784a31f26264c2da81531cf207947c380811f29045e0708d8f08de044c7cc8115009e3e6c2c784bf012600247058029034e1fbc24484a31f26012c22f811709e61f448ae87af0fba3b7420d84210a6e3e541fa810f09ae114470d8354822f044c7cc8f9b08de04540048e0b0b1e12fc0758efd02a639e428c855d0bc1045667380e90359044e0708d8f08de00a4626849f02263e7408a81a70fde21b467381ad01ce3e1c77e864b25960b6c2d88c5a822b04542a78c4d005203846c781131f3a127c7cd81331fae07bc3f78e911dfa339c39c8f92822b313401480e11b1e044c7ce849f099e3e6c91d93e32172121c0df8f931f2a0fd477e84550fc1044e24f854d03f6104491d80350046174c0e39091016a192c8e990b722ed03860708efd02263e740048e0b036a01147cd8111822a07fc09940e19f36024c0048e0b04f6339c07090d31f2a117478381c91da606bc3dd8111008a045c7c941c984f611bc0e48f9d0a9a42c40e6427ba1a609ec7c9811b039909ee7ca8f9b02a639e40048e0b03ca0734128d0c71f39086e0a98e7883cb4a9486e8edc839b002470581bb0089044e23781c90012382c7cd80e303c206d42c880450416046c3a78f9322ba044a0e4cce701c206b67cd8f97012600247058ce7007e00a40d68f9908ca163c25f80790e161c4438a87b30e6a1f7c3ea92a509e639e424481d9039a3e4c76e8f95039242e20ecc58f1f2e135c7ca85170a6107367cd81ad1f32163c6738465097e0024705803f00f21c543ea84f309121c2c39a92a51cf2024c01493e1039314f406e81c38012382c0f881f70d5a3bf2039c02900e506b6673802900e63e6c0048e0b007e3e4c23180790e161ecc089cedd0225059e0048e0b007e133c2688f971f2a117428b80dfa41601e2022c1ad1f0e06f467380091c1601140828e79020e3b4c06f8f99012a20948f2846508063e6c22690df26ba055c35391f523d6186c1ca81d6808b3e640b38f9b008a068c0d68ce7104a06f615a85d8835b061c06f41ab87c23e720d1c45902f7434c7ca404582ce037c0048e0b008a3e647cd8f97091e05ec0cdcce7030f00a496d417b88ca20a20b3c0df1f320024705804502ce339c0bd8f97091e20a48f284031f3e00f422690df0a763e1c31391f523d636bc213417b82ce339c7cc80e50012382c022809521a63e543988c1482cf037c7cc80091c1601540b68efd02b639e40b38f97080a05ec0ee8437047105ee0498f9901ca16242c98f9d09b2))) (q (ReplayFast.packedGroup 6 0x1624037820c808f002c0f080091c16011c05b8e79021a46ec8a6874f022202f404c4111801602dc73c810d0012382c08280031f2e13140f0808b0f6e039c0cd410d8a420c2a05bc04700063e5c00584c503c2022c626911919ce019407380b71da6023c0fb8f9f02223e6c224810d1f2a14f41fe8ca3034a044c3f48a4f0b12159c8ae84470be618bc35f915109f1044e047802901ba13547d082f905e606147c8411181ce002c014816701b904362248f95223202dc7698205021a000c7cb911919ce039c0328047001613140f0808b0fd21c942c487c5203a122427c410d823207dc04780090052037426a8fa105f20bcc7c38f911f0a4b149d38393124902de67380e70012382c02380031f2e002c0f085451d8e1d043a58099841201be1e192c51f0d011e0048e0b034e06d47488d8e8017000c7cb800b09863e5426380991f4100f6004820502ed002e01e8f9d008e002c0378f988017002c7d0803d1f36011c1248ce7016e44647c940b780163e8401e8f9b008e11547ca809995e23e7a023c00b1f4202647c881df007a3e6c7ce80031f2e022c0048e0b00520444673803f01ce24f405b870d0e220bc438c87511f0e39b4086804703f6363c2cd8ed305923e640d487bb1f4a3e4a088c00b1f4202647c8803d1f3a08140048029022a23a408882f1022639b208acf9d007a081400480eb01c63e646c78f87011a0324089c1ff02ed044604c8f9103be000c7cb808b0e4a1c643e1874b021204360ef80091c1606d407e8c1f04120ad47c383c31ef102de0328110801702dc6c780091c16038c0058f9301323e4417c81df1f3a000c7cb808b24ee3e5403587250e3206f460f40b780163e4c01e8f9d0052313405b806f02190446892893c816f002c7c980991f220be401e8f9b1f3a00a462692771f2a01ac05b810d9f32134c7d28e9109520e5419b90b709f502de0ef80031f2e022c01480eb0b364d0c92687d5034e0714774400b81323e4417c81df007a3e6c0018f9701160024705805f19ce02dc00581090217124446140b780063e5c045803d1f3602647c881df05f2017c67380091c1620046c780e309225014392405f80ca118c073912500bd026601e8205001205f40048e0b01323e4c7ce80031f2e00a405b8fa11006378c6c7808f0922230c0838ed2816f002470580991f26012c7ce8201005202dc2698e171f0a08140018f9705e63e1c6ea808f011a3b4c0e788711b1e20f424888b0813302dc24b80b7007a3e6c04c845d0615026607380091c1600fc7ce80b7127a1c3438c810b1b1e06d404c82b525aa3e1a085c08d0a9502de01e8f9b1f3a000c7cb80091c1600a47cc80fd01d6166c6c7808d1bc63e8405b8ce7007e015c232893d1f261c2c38a805b0ed61f547c381c5016a4ea483482b51f0a3d2c11b91c8816f03f4084406f9f36117c22c8f9324ee3e5201ecf9d007a02dc03780fd02124792037cf9d005201ba084c8011b1d02de7ce80091c1600a405b810d19ce00fc07380790e1a1c6408484d30b3e13ec24484a9027504260048e0b1f3a0434673803f01ce01e438587410e6a000c7cb803d1f2a130c035808b01fa363c0848e79020a077409c87c3022207ec1008ed31f220e9c91f41099f3a02dc07e8d8f00b602345d5803d1f2a000c7cb84c307fa0024705810d19ce00fc07380790e161ecc220869d00d6149c0458029189a07fc08881db0d6a077c7698f9102324d746f1834d1f4210242fa803904661bbc084810b0ce2142a088c08d00063e5c26183fd0f661104035808b00521f0c06e84e1049d04360c380b681fb002470581b50089038607180e7231a363a05bc029016e134c07e8500816f000c7cb803d1f2a130c1fe8f9301fa02dc38680e1088201ac102808b1f322a0c0758ce7051a17cc32b92871f4103f67c980031f2e00f47ca84c30012382c2c4859f1f3203ac245805709e6339c3e787d30e321d441948d8f03d2069c0ad88631cf103860018f97007a3e541fe84c30f6a45743e880b70b12167c7cc80eb091613ca05bc7c500063e5c01480811f32134c27d8489068211c2040c7c506821b7a03dc70b009b1ea4239403d8052013401e84dd21be10340018ebb0af9013626e924a8007434c0408d8f00f63bf40048e0b036a01140018f93009601340a58489028e339c6b68828810305ec0048e0b00f63bf405b8ed30352076c0438081021a038424f8f99012600a408880dd040203f47c84111897a01ac0758599249902de08681410103038424f8f9900063e4c22984bd00f63bf407584891f3a02dc0f08593041613cc0d387d10f0e45740408ce6821b038424f8f9900063e4c22984bd00f63bf407584890012382c26c84791f3a02dc0f08593041613cc0d381a90f9a3b4c54b8ca31cf1038603d8efd00063e4c0048e0b0052052c7cc80eb01c2036c25c84d709b2136c7ca8f9d016e3e840f085930416069c0d487ef01663b4c673801f27b64bbc0cf870b0a7a1f9432a857281c303840268c4d021a339c3f780ed072a04442d08c8a8223043467380ed0fde038403d8009086a10ea086c14b1f3201ec77e859902963e640018f9327b61c443a880e100f63bf407580930052011c06e40e180f63bf40a58f9901d600247058f9d03c2164c2ce80b782f6000c7c9874f0e1e4f6c673915d1f3a020603f8faa80f7) (q (ReplayFast.packedGroup 6 0x2c77e8f951f36145c7ce80450442002c77e800103e2013c30b8d8f1f32016c0378f92808b3e547cd85171f3a00c4673800b1dfa08847ca8f9b08ba002c77e800103e20114000811d0012382c01f81a700163bf40f880031f2e3e541fe806b0116013c6c7808d037e185c7698f99020e03a403780791f261c2c20386ef046600e2022c1a700163bf4352857d008a302c0df8d8e809f002c77e800103e2185c022403180163bf40a980019f2a002c77e8e790062000428e816d1f3500067ca80031f2e0ff4261800100e6000c7cb8f951cf200041fe84c300620024705810500d6022c014813d1ad24fb41938ed31f2245547a5804908e61f1c37a823722fe3e12018ce791f2a000c7cb80091c16339c01f803100be013c93f405f8012382c0008e79020a000c7cb8f9507fa130c8f2805f1f3a105c039cc9d0e6d017e00590c71df900c602f8ce7000239e47ca800b1dfa148428e8f9d1f3600c486391e480630024705803f00063e5c7ca83fd098600c47cc80e900f601e2018cf9500163bf40018f97216200c429e84a9203a363c1ee87c680bf00247058ce71cf204140018f971f2a130c0058efd1f2635b4039805f1f3a14740fa8f9b0b4601bc03fc6171f3101be0018f9727b61c2c023c7a91f9100c60058efd0b4600a47c440018012382c73c810500063e5c7ca84c300163bf4014848900023e640188f930922363c0238d6d00e63e7426981ac80bf012c94b804f8f721ef486d8715110a40ba023c0091c1604140018f970986002c77e804f0fde09f40b681a71da63e6c0f184550a3a4df43ca872e806339e40008f9909123e540188d8f0336000c7cb804707823e6a023c00b25a63bf2018ce7900023e640058efd189a3e1c02d8931239d000624480091c1604140018f971f2a0ff4035800b1dfa022c014848f0916363c7c9805b01de4edc13e81a71da6078c01880e919ce3e1c0b682c905ae3e6c7c28f4b0a3a000411b925a8063078c0048e0b020a3e540058efd00063e5c0188737229a1d0c52781890a8a3e740fa8df709c23e841798f8705923e12018c1e309ca0024705810500063e5c7ca84c300d6002c77e808b205e105c28e8f9d1f3607d40b68ce723ca00fc03c82b309361c2a005c03101fa363c00580652319002e00580311f32164c07580031f2e13140f0808b0012382c02381b72499011e0238f9300be39e403f80991d7a3e840378f86813300c47cc8f950132479422c810c8133000c7cb83fd0e1e45740188f9901d600247058c0501323edc673407f806203f46c780471f26016c046800b1f32164c07581e10aca000c0048e0b00521d3c10581a7035202c47698f8705920b5c08c8ca312124fe42a8405f8062002c7cc859301d607840148f8700de3e8402f914d0e9e455a02fc0091c1604140238f9300be002a037c03101fa363c0238f9300b600a462682f905e63e447c293a9059212b41e6830280bf105c10e4047806203f46c7800b1f32164c0018f9700ae463201ec4ab066e4cf2018c0091c16011c7c9804b0016000c7cb80311da6041c0d4854500de04a2018c03d008e3e4c00581e100063e5c0048e0b189a01fc2c480b71b1e00c40738ce71f0e013c498854305b6017a018c07f007a02cc73c815b006102de24882388063162401880091c16011c7c9804b00063e5c00584c503c215940458ce700ca1fa48b081a70e1e328c03c85511ada143c85640b3807a01fc2d585890062002470580471f26012c0018f97001613140f0808b00523134082892f02161edc0d38d8f0a423e5485680350046103441880b31a8202c203fc03d0062000c7cb80471f260fe40048e0b0096002c26281e1011600a427c8501091213447ca806b01c245848a687af083635b40ad807f02a1017e0e38700807b3e6c0238f9300063e5c0048e0b001602dc769808b098a0784018805f19ce00f405e853d194606941c782051002075a05ecf9b01821f640048e0b00063e5c00580471f2602dc76984c50b220fe4014803d01f61f2c29887e708aa1f1405e40fb83ee15940018c4d0a2e4d747ca84d1215a113c20693670aa20d2a060c0031f2e011c7c9800b098a0fe401487b30f523b7405ec471087e3e5205bc107035215149be806f8e8a3b1a018c02900de00c467380991af23e5204cc07f001500c603a8047000600a40188d6d1f3e13442278607000a13f2018c04700ea00247c9800b040a00a405b8f9509a242b401880dd013205ca05bc0bd00063e5c26292ef0be604d4127409980063e5c0fb92bb038501be05e80091c16011c7c9804b00063e5c0378e790132339c05b8f951ada037a05bc02909a242b42278031257e3e7c7c8860705f23e8204cc06f1cf23e1c0238f930012382c04c81071da6023c0fb881b1f2a2eac22a810c813301bc73c8f87248e3d2c06080bd008e3e4c00581e100063e5c0048e0b005202647c282f105e608dc7c88fa10df24a446928751011e02342c48ba5041502660378e791f0e011c7c9800b0012382c04880991f420be47c881fd10363e5405b80fb021b056c7cd40b78012382c0d381b514ee363a04cc0031f2e002c26280091c16032469281f70b123b4c0d4822e80df000c7cb80091c1646ec0378ce7029a0422037d0db0e2245343a780bd0012382c0238f930096002c0f0802900ea01e46b684d10a02) (ReplayFast.packedGroup 6 0x21404481b48373021c0448891113a223c44686a106da228a0dad30d11e106b60a689128357158c47d41a98c960abc1f341a58ac2157c42c41a38bae0676355800883371b74332418b8bae00220c4c0910126035445c4187a38a0bb20bec0370c961754156817c830b00e4706937082fb18fc8ac864282f709048ed414d86c205320b3c3231545057e1d48d5482b33ce403b41579f060a6469b41519e0a19920a6c6e900ee08b4081414b8d4e49e20a4cda915a903268cf80c8828f37e46874141868a14fa09eca892092388a09dc395191504e631d835c8267208c357412b88321dfa094d0f310463d4418f4127875238c208dc6d113fe41aa06fd0cf01bd002e1ca800a82330e3c10141178ba23aaa08ac5c516d9001e32f800682271a2c92741118c9627ca086c68b24f9042e48a89088213173431941038a7223f497b85b710ea42cc786801f188103f61b085391a99011618980450eb903ee65c807681df23f403b40eb85760bdc33240e581ca098416180eb03760c92075d10b0f4206e41e440e584c203863bb877921e61e94853832481bf011468640db8b8e0a1412189df263246fc76b40c5868a172a060c25f053e2dac3b140bf84be2c448f140bd9d5e27c205dcc6f08ae31a205bc0e505c502ce24485488133446c6f3408b8c4e1ada040c0a1013901fe82685ea80fb3c3c83b839d16b901ee2e485ee80f30b348de40738af61552037c3b3283101ae50a89bd134e09844ed40679a3e284c53e825b15f1017e2e68dbe809f2c74292404b840221f2023c4c1068d01162e3828904ce09a4a0b8485007100f627b911280630e5405785951b4d00a634887ed0bf5002e05482e8801309b44c08031001600240149373123500c6004800b0d2639ec17f863112e23f6429684eb06c64014193816902ba05bc0b88e251d123c4c682924908c2116c6d58fef1ff2016c8f34029938e097450f400b8c620bfc13689ad1eb9002613683d91301000e18088fe8003002c77e80471f32000c00082508007011c7cc804500123e4c0188ce700163bf4014846323be3e6a000c0471f32000402290df004600c4673800b1dfa00a462680031e0e363c7c3803d239d000e0018f97098a012c000804521be00d40048f9307f2002c77e870b0f5211c43cd853d1da607bc0cf82210ad9012e0238f9911060002023c0031f2e00247c9803119ce11849ed80570e161c342c487a901021b7c5dd8f9c808b00247c9803119ce00040018f9709a213747cc8f9d08c24f6c02b8bab0e16159c55340098062339c000800b1dfa100c22490df1f3212e426e8f9d00123e6c232858f009e087c8ca8f8680130004201804521be379c88e800b1dfa02ec0ab800109ba3e742248f99097217cc73c8009008e3e1a004c1eb0062339c0748fa100ca000c7cb808b0012382c7c2834705e61c3c9ea87251f6e1fac3e284cd0ade13ac23a4047800213747ce8e7903d600c467380e91f42036c032800b1dfa000c7cb808b0012382c023870b0e1e1cd43a0927b0e7a3e4419383d522fe0ee41038ed2808f000426e8f9d1cf207ac0188ce701d20024705803f00ca002c77e8fb725623e4417c84eb23ea003c15a871f1b1d01160228f9900023e7c19d8fa1080600c4673800b1dfa000c7cb90df175613742328f9d1f3602ec0ab8e7903d638247c382f923d60f547c8404588920002018c187008a3e6c0188f9900063e5c0048e0b1f26012c1fc845f0916106c02387aa808b002c0b68efc8063002c77e816d2232002c77e821b1f363e4c01491551e9604240048e0b020a019c0018f9707f2012c0058efd011601143798737006101160018f9707f212440048e0b0096017c20f810500163bf412c812b008a1cba02fc0091c16002c77e87ab008b1cd4018d2a504a100060058efd0002054c0058efd00023e54673803108ba055c7cd40318012382c01f805f008a069c01880031f2e3e541fe806b00163bf40458c4d06fe49fc05f8d8f0f7a44b40df87151da601f408386f3024e3e1c12b91cf1e960164498405f80be002c77e800102a6479202fc00b1dfa3e64000805f01d2045a02fc0031f2e00c47ca927f0f7a1c540058efd000200247058fb7022d011601880011f2a002c77e80031f2e002470580451f32054c67391e5007e03a406f40458062002c77e800100063e5c7ca83fd0012382c014815319ce055c01f8f9b07be11746c7927f017e3a443dc87ad1f261f7c9348489018a14ca018c00b1dfa00040f88f95008a3e6c28b8f9d00be01fc7ca80451f3600040058efd0062017c0a98ce708ba0024705803f005207c411885150a36000c7cb83fd098601ac045806f01d2013c7c980790a561c2c38687b30e3244b4985807302924d7400f81031da61bbc095907f0b860c346c786fd103203bc693877d0f1236bc6328b2c80e73e540228f9b0002002c77e803102a6339c22e80031f2e0024705803f01d201e4385870d0e321ea4261806f1f260ff40a180731b1e03bc244847280e7002c77e800103e23e540018f970012382c83f848f1da64c6c80e405f9f2a01147cd85171f3a00c40058efd0002000c7cb84c30b12169c7cc8459022e013e0058efd00063e5c0048e0b007e03a402b80791f261c543ea84f30912123c0778d8e808b002c77e8157000100c60058efd0002055c0188ce7034e))))) (q (q (q (ReplayFast.packedGroup 6 0x96c147860f1e9e4c640088bb883170bfc0cf818b0be618bc7ec418b80020c4c5fd86a719f6062c1a8419f80020bfc189832706ca27c412d8fd90c5e17cc3538351033e0bbc42e823d0cb9067e7a78fbf237e46f42ba837d1b3a1d7c76d81b31305062e1cc832706ca0f143d08775221608fc0c5825b05161d6c3b6819f057e3efc04a837d06e23b6c0d9893f1daa07520cfc2ef0551062e1e287a1221608fc3ba832705760bbc32e885c82db05b4063cac114b21a9c05089f505fe096c7a780c70c4e2e040c586530df6096c15d8dd90eee0e643b288e304ee3eba0c5c3f11fb60e6437f88e282db2af40b68baf014227d406382ff0316296c5c189bb04b63d3c09484010bce1ddc3d1880f1f9e0b0c7508669098202da0c5c0a121fe2084413882b0eea1d9c3d3818b07320f143c68a490ca6014602892388317171434583130d4e238c1a982770c120a6c7d78255112a004c1d784250c3105b635580a10315054e50d8b57238228f2071d2390c61031e17f8fd881674eac5fd409f92f2158c5ad409b8c9e326a04bd1b9141901461508d70809b14e403b403b871e32e200ac01501ee3f6200ac8011b6e430496d8051203e38b400a9041007640a4063871b0e9e013481e815b02da38a478f82d101c6307c10491cb1fb101361fb845503ca1f8474c81531e3d00ee00a90412182014401d801f25b64554400804d0136407c716903d1b6e025c0a98e99254a1cdc3e2912d18523b9c0f7819f21a614f4818849107f2131423840979c5a40f46db8f1f05a207842c882391886122490880b3056a13449538096809b43040288e2d25b6008c400816d05a2013486f409ba182008c04f90de802b4304011801524ea40a200ad15510024b6c860801f004601440d6809b203e3d9c6308015206e06bc81e816d248241ac0e78edf22a207ec36c90910a9a12d20d7c45513ea2af412d825f14ae50345d741ad9c5a407c6db81a705a206bc0b6815303ea3b9c81e8e99033e24dc29e9031092249d481484550a3a477204dd0c1004606b404d90df2051026e86092db203e00ec00f88011b6e0fdc0da8f1f01c6026c77381fb033e24dc29e9031098612441da84708137020c4008db72182008496d901f00a238b400a9037036a3c7c07183f7035a45547b3803b020e06e481e815b24823a64244924901360c9c38b93b1052200020dcc52708aa4a9c46180b3131106d60b68ec3207906b626e84d32052005481b409fa182014471692db203e20046db81a7013e3b9c0e7810702da054c110903d1d324df40f18e4b0e5e14f439a8f47208224e4294409f834e43040288e2d25b6407c01d801d100236dc0269029002a40dc0d684cf208240c424880c70e360ca404f8f1f056a3f6410f82fc818f45748a68edd207a056c0638e98802b4b6c80f90c100a238b44008db708a60052026c4b9203e36dc26b84d1206240dc90883f91846013438b4187830e480a0d6c4d3184d01be1c983b3031a01bc0e881d325723cac90341ab824a00c20d2c2b715dd058e2e6828481c314845d5408980d2019414e408381c2020c41080888107020c0708089a1fe06fc35740878c9211ec0b1863c810b037c3ae40838f22020c042808711f6071446980890fc62432044c08511f6021c41587a701c206e40d68cf10185021e0da8898810b0214244879122161dd40708083121a004c12a81a5113222cc67588f1118a011446940858912207c84787910eea06e407080850112021c08788c51232422465a88d30ca606ac44c82c104ba21da0d5c1b90786192c1578ea3094206aa043c91910561e9c3c881b90786021c04280892662234c0e3856310be128468b8899024a326445941c78ab624120dfc693125106e607081b9037e1a5434988c8837f03840df86ae8373237405081c9038e1a2c07081bf21fe237435588d70d6606e41c8864f216a3dca0e4c0e1037e43fc46e80811176021c044888b11ae097c64441c781c206fc0e386931241071e35780e0838b23c445941bf91ba0714070809d121a070c0df8898838b23740508821035b06b445941c3a8ae01da0dfc821036b1dd499741ad8f2223c446941a5810a022415e40e1838a03840d2889881c321dc070825b116503860d680e1010a022415c87790f4a06d44528efb117506d6077891281c3021404480e1057d06b648981b5035a03bc42841ad836a21340d2884b108e0c24042808904b60caa0d2c1a5036a217c2ae89048357331c3aa41a5923206940d681ab036a06fa0d2c1ab0ac206ac0da81c30a1206920e1c1b5035621540e188650f2e214a0e2c1ad11b906ae0d688dd0c96244c0da81ab071a142465c89010ac621a20d5c8d3038a01dc043808926621e5c41d85471222244c0da81ab10ca1a6462b8653099621ac64988468357021c04493310f2e20ec48981ab1b9223f446241c5810e022499887971076151c48881b5116e213434c856318ae24cc45641c3836a06b4043808910aa4cc442b41bf8ac2215a0dac913036a01da0dec6870706104c09085128373021c04488a311763ecc445417d82120a22027c0a3015202bc250818d03220abc027817d23f506d697d81ad116606e43738689036a32b40de91ef11f506f604380850912156c2138899121a23b4482826108320654767891d1add06e61c781b591fa30942b281b911a6) (q (ReplayFast.packedGroup 6 0x1abc410910b2219040603b8b950dce1a2458781010c964bec085865323664c4c5a3844519a9042e08086a318c5040606d8b8f13d22dfc525825d02562e1432481010ca64eac15087f1155904065258665101a2c4455640db80ee033e31386a3211502e6373807680fb27a483c8b8f0be62e4c3178cef1042442c18f8255114101c603f91bc805b48f4009401ba216508c91a8ad51f5a4952008c011014a006c094801280371a9c00d80a5056a028417f864d00fa1a2c2e283130d0e01c42f78d3d084a00b418e80b90a2239a464b8b4d021602342cf8fc281730c4c0bb882b0f4e51842898121070e184c1c78399020100b62e280710022029415a8d3d0036321c01686a70d160c4c343817710421dd415080b90a2604840678339245635c492a40cf8036029435380b90d1617141898687002201c469e8513023a19349d992790732194c3c689bb140d02e60488071019e006a038c01b014a0ad4353831300e1029686781410172006c03b80a5246a036c067c68b0b8a1a9c18986870a2219342f78425033e0432052c6a700361a2c2e283130d0e0e3c0528e05044242541a7811281730504008801b014205dc41587a71042442c009825514960c9409291b71a2e02e2038d11b2086033a016c6ab005a01c20a0c6a70b8a006ca2683130281050e472854307fd05061c6868b028101f600d83130b8a1a2c35390cf00fa29941c68141855e47fc14487e319e628e203ec01102ee209c38288210eea03ac12d86a8803700440bb882122161aac00d807d16ba14a4635918104aa004c0a786a904b6299203ec07d0c9a05dc00d863b035e321a067c5c50d16036c1ab407d80fa00440bb88212216004c12a918116b101f600881771042442c009825523022d4c2758880803700440bb88212216006c009825523024a845ac401b802205dc41587a70d56006c06785290d52096c53294571e1e01f41e240cf8022006c3268255019e34f432685c504aa17bc4c284250d1605dc41587a7103e423c03b8143028224ec12d894721c625fc1e2839d1335050e4f0942304b628fc1ae8b6882831574353817710421e448859185036e06c4902930307320a8418e80391cd2300c3588143230e2e2a067c2550d1621e412d889b00ee438c8b3401b802205dc410910b23021a9c2e2801b02da0c7c183868b019e099c46a8e692845033e00d85c502da00440bb882122164604345942302ee208488591810d4e0c7c18388d51cd20a3c8d0401b802205dc410910b23020c7c183801b2846235432685c50bde10946438b5d0d161a9c7348687051e47f42408b6904ea424c2b283990aaa4b941ac401b990e17142f38175002205dc410910b2302508a008c07702ee209c38286ab0316050400880130bca006c0a58339019d006e0088013219e011400d90e6802300443268177104e1c140a5401183160ce432681410d5617143538011019f00b44c5401186720d24326868b02da18ec8718161028a004440090c1243e0bb40679134828b05140b981788283062c2e2868b0d4e2f5466881ad0c9a321c0a0863b21c637a40b083490672004481e814502e705cc1de85af262506b60c585c50d161a9c3238ead00fe3cf41a192ce8317062c0d680130b8a439c75b890b0c8e2cec766818b02ee06b48738eb70c8e242c0d7c8270e0a262c0a5c2a3029506b60d6818b21cd06b62e2816d03161a2c353817710561e9c0d69457003622a445391a91179006ea2b801304ce17140b6868b0d4e05dc41087911cd2377c1838e1b153a3adc242801b06de155a0d6c313289a0aac01b8e688317062c0bb88270e0a24cc332419b82ee20ac3d391a910662a7a0c5ccd10c9a171434586a702ee20ac3d388270e0a2b5431d8c8715be31ac8fe818b190609d4329898b124e0c4c1c781bc83172abc0cd83c482ef1acc87f907682db09a46428012825309540948777101e03aa028c9bb0252194c3bb805082c31a2c1f1408381061fa20adc083050d031e04186ee817b020c3e140198106006204cc0830de901c62e286a700e22f54a0480990c4101c60b686a701420c4c2e2868b177e01c40098d3d0c9a17c405e80c724a249d422490d30226034448781610965031e17f8fd119ea117422d8880817b06b406592da80e305b435380a105fe0c4c67d85e700e23f447e78bb908a61154922815b1ffd01c62f380a105fe0c4c345882d296a03448aa8600805b1a9c05083132826183c31882ff02da01c431880a1017a180c18980130c9a17c4063808f012200b4065802507124b6c9008399069205dc293817882ef1acc41587a70202359c0b940c78c6202f400985f1084a180c69e83130d4e504c343860902da0284307828f007239a408e812106a623e41cc80c71002301c0bb81cf0a4e1acc41587a702030f148d940c78026028417f864d2472249c0038371093a128c75f86db198a23dc08040719d8201c205ec631018e028417f8a6f0142183c7e882770c6206bc1cc80bd03162adc1e28eaf0f46116c3b2829c817b0e64304860f1fa21a9c05083130b8a315444480bd00e2116c22984eb1e9e33d47e78615180e26741239254835f18c4304860f0d4e31542e2831306a60a3c867892700e2104c1d78039084a47e49178cd6835b0c4c353840900aa00e40cfc2b1063901c6821801100e22ee20c5c2ff0316) (ReplayFast.packedGroup 6 0x1041fa8023006a134403286d70d9e4744098813718a61b54630815d187a041404c8347253a31e202ac09121a61b5402b8055102d015ea09809121a601d401f868b0d12109c5e0853b0b1231c4639805718d102463458689012218c46374091812200fc345868908b618c46394091807e1a2c36b86cf0d121b54a0980bb084e12a42448c3118de318422e8c750a76167c2d6858902d231dc6229403026d010e2318c688083010c0208c4680ab4f1c257402f807e1a2c36a8c731856114c6348427147600cc02a8e12803b0074048802f011a30e46f2403f807e053403b80bf007e04e40af80b912fa00ec5a240b982be04e401f80b9176a2af403b80bf11fa05b44fa803b02a634b44b4415f8172057c4fa8bb5157a054c624415f807e02e435180770dce14e436280b9157a27d40a991810f061c143bc813912fa2ed401f80770dce16243448627175e0b3c09d815f149104e60b98139017200fc5da8abd00ee1b9c05f89f502a646043c1877d0ff2423c8b8853911fa022c3eb8baf24de39044704173827201dc01f88fd02db2af405c89f502a62d145da8d2d15fd04e609c810d007d04e601f807711fa04e20a9c0bf007e095412f92f5175d04e65da80b9007e2af403b86e7017e1a2409c8baf2626054c1d08d2b13e9054e0728a2e827301dc067803e817302e45d840fb80ee03861078c24818f2dac4fc40b9976a04e40638a57017202fc01f80fb064e02fc01f89f51aaa330c3eb40b9818e295c070803f0d1202e409d80bf007e1a2403b815315fe25a40b690e31619054e47e803e817302e401f41518caa1a5c0a940e1818e02fc01f868919d2038452480b9262503864fa86550d2e00fc976866507320e941d1880d101e202c40a910b0eca1fdc84787a7193e0f2458d831302a20c8433780e10bf505462c68089036e05442fe829d0992020a0a8c31301c200fa063c697007e031c32a813902e6054458d8e01062627d41cc8665101e1d940708fae82a302fc01f817319d204e432a80c7161a0c4c4fa866504b6203440581510eea423c6b882c318da0a840dd839907020e3c4be41738272031c0b989f50caa00fc332825b16362034407880b22161d948478fad063e3ebc6368b45060e09dc1cc8d1882e7195434b914b16a504e6063803f01de2a1a070c2770a0d031e4fa869705021954332880f10161e2c3fb908f1d4a17f464f866f01c20cca05fc0bf01de00fa05fc0c7017e2aa409c86d1150e19245618abb284a2afc2b1856519ca254a09cc64b017e286c323813913ea2ebc05f825d15322b0c8d486490f4221cc55d4139818e2aa405fc0bf0c8e2eba05fcbb5018e04e405f864916f902fe32580bf0272192452a416d8a8e2c5c41d4153873a06942a340bf992204e432d86590c9203944738a11162227d43d080bf07920f140ef80828273192c4b885d704da27d406382ff16d620343348499091a12546c38f5707ae3d4a063c14d007d031605180a910660c4c75f932323fe06446bf403f976600fc5d789f526ca2af205ec6650ca6484a028d173040a01161ce8330807f2ecc01f8abd13ea096c028403f976605b401f82550022453a01fcbb3008a05b40b98a5b0d1e27d4449817710561e9c41387671042442c18f832502a60c3418780a114920bfc26f83c507920a7c17a83a501ce3edc01f870b014a2eac90480c7017a18bc21e8ff8808b2ed40b681731766433c2e38177103e423c410910b014a453c317825525fe460402290eb02721f8c31d8972808b433c062804516a505ce50d8ac302e605d40e18aa882eb0f0c5d9817710561e9c5d483c482db05b45d98b1b0d2a1abc41587a71df62ed20b6c9f517662c6c6b5816d0202207c84788210f222ecc3238175109209541538cc102f2295a0c5cc6b00ed05e65d985c7103e423c4108791219e0e44686863b176a0d7439182a106222d4a0baca1b158605cc54c8127907e049a0b9d0cf00561f8c4a98563157505b66b588212216373455e4161871e075c0e8809503220afc16182a104aa285c114415f8cca0b0c3348659016d052e1ad8c60828b1a7c1e290fd21f101c632385c70d56453c31780708283024404992b6827b0c6437b408f811e06446bf838f0c8e004c2f7813d08460ac41be8c08825748d456a9373208d02163f18084825321bc6bd82192325048600a91e8823b06c43c74101820204345c98121023a2e440948141171d04a6556810d22f22e4a090c12902422e3c525810113d20bfc12e826d06be3d3a094c121171e292c5c993731559048608e8b91020204840088b928243040408e8b910c4e0bfc1af8fd8823b047432a8b94823b040408980ef1725044e3818176821b03bc080cb7f02022e4403e8b930d12044c5c785bf00ee1b9c0868b950caa4b345c28d41149615fc4f4411382022e445878113050227a2089c113170a04045c88b7f172a24ac40787f7161e1a7c32a833f1711044e0808b910226292c58789e9197a2ab2089c64d00fa2e4c08680fb871a03ea086c10117222e545878b4702be27a203ecb0f155a0c240808b910d5601f2085c38f054904065bf8b0f02022e4c34a810b171e030c5c284eb1cf5042e5ca810117262c3c34a86af103e423c46f810b155a21245118255024a004c68690f502722d1c5cb897f03062e2a085caad149604045c98b0f0d2a))) (q (ReplayFast.packedGroup 6 0x1394041c0651e99017e02a89d904be031c599405580aa2fb403b800501c2010202ac03100aa2fb4002804100ee1b9c29c8d4f184a022c272856522ea2cda02bc0bb19d901560188b34807b0314271403180ee23f4002402f84aa36cc01740058062001401e805513b2015c4f54055800a015401e803100be2c4c6b58821221600c4002804115623734526863b0056004c12a808280bf2fb40028055007a010487f8821104e20ac3ba87050f4e46a402f8b05005628cc075825b151d017e6a2800480ab001402a8c031a961abc329882b0f4e017c5f68e8d010e46a404a89e30a4a282a04ac00517da3a346018d4b0ca64d9404a852515d102560028c030d5e20ac3d391a916bd021e0028bed006227ac5cd852516964e94558405f8062002202ac03d166a00146b5882b166a00c45cc8d4317d900f60188055007a00140bb882b0f4e017c5cc83c5073220cc5b7839d17d9017e0208055000a05dc410910b0c7600ac009825500be020e0188ab123022d2a02fc00502ee20ac3d383c50732010431d805f03362fb202fc005002609540bb8821221646045af4055800a05dc41587a71042442c018800900aa29344d983c9078a0e6402f808304aa02948c840838082081451090cf063e46041838a41071e0e041588211023209ac114405f800a05dc41587a7006229341e283c903be227c41387050ece01040d3801314be09548c186690cca0a7c27382f9010501560028031001205dc413870510421dd4075825500bd00f601885d7001200f412a80310082053c4fe825f21cd00f62eb800502ee209c382876710421fd401880410012192c01e805515d2272435385cd0cca19a414d86530bbe139413b863d0c4a1054a1a90b880ab1c24002403d9a260012018c06d001e001401885d7008206043248158806301040c5800f00623c7400780410062089c375800517da1a3c1c98ddb0ca6195473d8c1123de13942e682a711de09bc7a092e30f821912018c03116de00f40508b3514e628240028bed0d1e1abc410910b1b9a2b9a01ec03116de028459a8ae7000a2fb434786af1042442c0208cd3067900c65738a09000a2fb4018821714e500c65f68005008243fc8ce91c11042049412a879100622f4a006d0ff10421e441e880550621001677880051826171c020864d17da24b404a85ef010e09540068b71017e025c5ce86ed007a02ac59c8d2d15d502ae1898ebf2456063406e4097808200345b8838f000a304c01f863b14ea2c9c0508c0f16722bac2778a0d16863732006c0051826025432685c70bde095401f8041001a0e4c5938c0f09de2bac5a19180801b0014609864d0b8e02542f78255001a2fb204ac00f00820014609863b14ea19345f6809516e201dc79c8aeb1c7e00360068aea812b00146098041017e24b4211842502160e645f680051826010431d8a7520ea193403b86eb173a0fc46ec82a1016500160648004801b31245ce4005901a01040028e85101a2fb4006864901cd003653a82a115d61fc45064005882a00145b8809715d50016406892d00820e3c05f86d1001a001404a80ab015e128c53a80ff15124adc70684f1021103fe20a82a111b62baa002c00d000a02fc3688041071e24b425980ff1d8a03740c6812720bd03fe23f80bf0da22fb4496804101fe0ac407340ff871e03fc3769099207e43c207fc38f21de088c0c893d103ad001620a8bed09ca42bc331823b0ca600145fd400d80822fb47428a7501fe0ac433286530caa0f6c5fd80071ab20032093c38f042632ba006c0bf0da224b402084b72226003475f83991c562ce45ce8dc515d503fe05f86d117da039e33280b38ca6195405940c995d6019450640bf801e4544020409f89d600fa020c041243201dc47e809f164902ee1d0877d2216423c3d090e91269027e04f8bed074201dc29c80858dce0f14a1287a50aca1c146ac85b280832b54020809f02ee2fb405d8cff010a20ac3d3812b19e2508a05dc0850292267a042c0411322027c0bb8ad517da33fc4838b5f0ac60c4c0428a6703264952020c04100fa015c59240b984c2219a04fc0412365026619691a709c5015e34a81330f463bec5f6404180ee2b5402b921917da010404c854904aa4704050809e8133003c04c864d102601b402b9219003705dc00d8820813301040508ad500da015c90c81771042442c04c8a731e422dba04ccad500da015c90c89430e1102460078d4080db003c78e807680cb097c5b5405f8022464202bc07711fa01060a6804117d50156329805e8083003c02a8bed0d1e01dc59280410c9a04cc40987931072049ca114055821e2f9a021c25d053d01065e38563132100d6193807d064e043c6a28bf8805f0abc325838d070a098c271804f0a91007622f803e801f504c62c868b0d1218c401a80410ec2003c00e8c2b18de491c7be8801029603240174041801e19d43398041282637a461580232185010601a800f0d161a249cd862d18de30ac4009247026a00ba01ac00f007e1a2c34480350c5a30ac07b92dd218231a4011844d18de115463a817118c100d6a09800f0cea19cc310861f185603dc860802300d9003e048805501fe134427e805501fe0c04345809100aa42b429f94130d12434c01f8449008631d429d8c4b0daa205c0078c53046e16b462280e70b3e31dc0f08c71098a) (q (ReplayFast.packedGroup 6 0x624052817902e9020607d80768083017404080a5020e51340bb881f211e20843fa804102f2364a052c0a526ca27840bb882122161e44040810700ee02cc08080a526ca0e540288a06814b041c0bb80770166040441587a715be46a454e409996ca46a45fe40818a5e017602e80c302ee208408385d701320954a2a8431024a10544658129014a041c1c6831301020abc8368ae317e504a60cd8ed7015a09c204cc107032e0264052c19700ba05dc4108101014a01944f040a580ba05dc410910b1902165c503405d80ee01740cb81070bae04a41c6815b1af60b34052860d0325056e0cb810702520e3402e80c322ce029486882ad062a1754129819b0ca60c7413b8005076215744b040a5820e029400f8ad4825301740cb810702b6064c094819b855a1832094c1070bae04a40ad801f014901760cb817710421fd408386510bae0e54057814f04aa177c20a943515c64b1402e91c6832f05cc0834193800a05dc40f908f0aba2bb40c98950814b05dc05288270e0a194401c80ad15aa029e24089b109661a0427291990d79029623e8ad4803f007c32884811bbe029470e80a70cf1056e083850915a904be1c9812e820f068c04e835b020d044e0988076820f175c0d1809d0302044c0bb88210f22442c40f815b1a3e1a3c74680a106d225140cb82fb134a041c8c241978346027405090a30bae06043248177104e1c1415193aa82b7175c355826d0c623d9a083c049064e0004893930324de05fc083839902b62d442e08dbb23ee143400241718aa20012089c1130ca6068c0bb88210eea1fd42eb818102e2176c2de8ee126f505c62eb81a30302194c0bb8821162201dc12e8d1f1d1a27348d68649000a04c40b84193929e3ac44ac4183800a156c5e590e726ca27da0bec9230009002e0c882af02fa0a24320800b0b9a4baa0bcc195055e1284903873b13a638aa0bac55b000905ce03b81618ca203ea0aec25f1ece05cc7c0815d02de3be20aec25f02e63e047b381610bae109c2548d8b02d205747038e77020a230a0b9d119007e097c2248ce282c300fc12f84190bbe05843fd8769053d058612f803f083212242eb897b02c2097c01f84190bae05cc92b8f6082e7175c244842682c300fc03a825f091210640b985d7084e05820b9c44918423d4a0b0c16119bd05c62ae837882db0b644ea89ed13823a5c4f741619eda11747b74143a302461412a81aa801f003c0a1415f801e346a09dc00f02750566007833482a7003c475414b801e07e20a4c00f18f904e60078c8a826f003c85a4133801e104a098c00f1e7104be00791ee825b003c8a8412b801e20b2093c00f1025047e0078cf2821b003c854410b801e23e207fc00f262503ee00790e281cf003c88a40e1801e4d9a06fc00f05c1032600786da818f003c34340ab807e00bc00d85e7005a0ffa047c00f0a86050c2f391e8805b47f4904401b805e004c00d863b0912468c0168a8b146201dc635807d0326275a016c0ab005e468c40f908f10421e44885801b00ee1a3c009864d0b8e00b41d78c6b00fa32d41d089350ca645b42b29239124e0814150849d094616e4188906b0da604940e9884f011e2a72055c02f234620ac3d388210eea004c00d863b219e29c456f8b2f14461a5403b812518d601f49c08d3307922da41cc820502c1006e007802f0b8e004c1d784230c9a00b445090cf0036383405591e100ee43fc409882b00fa350c59240ab801e06840b186bd0562377c2ff401b805e171c009801b0d7a01163298b311a95006e00d802f0b8e004c1d784230c9a00b445090cf008a0014063807728ae2e5c0558ae513362cbc0c18b68815702ac87f40c7805e171c35983af0026433c450864d005a108c02280ab9056001403b8b250aba4784a2b8d4312fd011600781a102c61af415686050072377c734811f1b7500be06380b7015600bc09280c901be01146af40dfa1fe20ac3d38efb1abd032605580b7021e00fc063802f025e192c0968109024a032487f8821103e20ac3fa910b211e1e9c06f884f196a194c9c091d31539037e0618a8b163e0c84337928a81932cbc022c6950d5e2084885884f15bd00be0078077021e0884064813b087641ac0bf80450d2a1abc410879106d61a540878077072a4f046a28adf16d200bc3844045821e01dc1ca93c10c962a2c59790ff1042013c8858791008a2c02064cd5f00ee043c11086950d5e030c41587a70192156c002892301b72e5c1e240c98d2a1abc4108ac51622297200cc2830031031e0558100816f02ac05b80bf806a2ca205bc10115b2067405b8bf90b2e2d8a05bc02516521a540178848815701b4055809d165202744d688488167003c78e40ab813a2b62052c57b032e2dd204bc6eb00ed01562e3864700fe22848678481133a0a141218ddf246e4c72018c50901bd001602a8031021a001204ad355007d01560a680048063025402a80050062036c573409580aa02545744041871e192c1578833018a0b1c175403180aa01040188a8e80832fb402a8041034e025c51089c900870e846ee94250cb20f143d087751be21e9438287a30eca1fd42c58d5d1d5e010c23080b6812f003c002804100ee1b9c09d4055800a2fb402a80fb008102560028bed008201dc6a78c2500bf13942814055800a03bc00280550082276402f8d4f010f) (ReplayFast.packedGroup 6 0xe2011c5d7014e192403b8023026e0022011c0a700ee13d42eb80ab090200f401f8631018e139427b80331dae200405880210046437c443859f0aa21554340828506ee485a019c481117e175c20a8273047600cc05f91ad0b9a2c7490b819900e5031e01f84f50902192487684b32386031c2748273100203c4090840707b605646fd40c7a1be49447fe40c3935602aa02ac0ab0c5e0152031c063007d02660478261013100360068bf6817f00345fd40bd801a0f6205bc00d1b3102be00690868157003490c40a7801a335a052c00d17c102760068bce81330034531408f801a2b3a040c00d170d01f60068bd680f7003455b4075801a2b72038c00d165901460068a6e80830034540403d801a2ffa01ac00d16cd00c60068afc805f0034513402d801a273a015c00d1409006e326842300f500561be91ae8027154c002400f9e4a0012006c01315be00540bb881f211e209c382800f15b62a740068ca70a8e37ac2b2810109ca23bc03b4013805a00ac006801b0c76004c12a8015001e47047468b64805b00ac00d800d0c76004c12a8015001e3654410910b1ed100ae00a8041001e3654410882b22161e443d3802b00ea2fe400a800f008200b47468b76805b003400d8395001e01040288e8d174100ae036801a80531924089401b803600b4324801b001a1aac08980088037003c8a7801b02ee209c38291bd054648e200dc00f0c8e171c00a802121ad0056006838f001e005401780a128a2006c32584a1055e00f406288cb217a234497591eb258a04242b487548037005401780a103390056006800f0c8e00ac03889b6801b0054325800f0036201c014854904aa00340188d951042442c8c092a112e900c60078843002a192c00d8807005200342a482550d5e20848859181167900a600786ab0c5e006c2e3800d002a192c00788a104aa01dca2b880703423654410882b22161e9c08091811ed202645468ca68037006c03680148037010400d802917f1006e00d8176805300a400a8833073205dc41587a70082003c1e28d47174100a602080be802320049238186801b01040088af912be003c57a800d02ee20ac3d380151a8e0e6441980750ac605cc5654011802a00441c8864b013a04dc4ae40118b8e05dc40f908f002a192c0078807005200445e2856312c625442a3894e80232b345688a9b0a8e2aaa006c00d006a2b442b18962801b00d41cf8035001e00340088bc50e0e0992008c015002200c400780350a9222d4325800d0d56059c000808106c5004601a854904aa003c006804115ea00445484035802a003c00686ab006a433c92c807728ae1f8c1b18d95000220ac03e81670f4e0f141ce904e806b01045488173006901166759181160100560078041008a00540478e8d15e9023e00a808f013b003c2e3802983422b5200ac045002a00a404e8041001e003412d8e8d14f102760078041238221247468b3f01422dda014c08f008a00541e1800d001e365441387050ffa1d9c410910b0eea171c8a781a104aa00148e080eb10920c7c3378029146e028452240299a8e329c32a85f903da15bc014827f075a1e6414f8c350ccd023e022800f0b4901160078d95104e1c144108775008a453c12a80eb14e101160208bf8802b003c6ca88210eea1aac00488270e0a453c12a80eb236e270c91a4011850246ac677400f801e010405b800f002a00b400780150306003c03b80110626516c3258015062e0c54183868502ee20ac3d38821221603ec03a831f04aa152409d86f10222011203ac04115f22acc8d48aa0808b0e5418f832104aa049408d401580ee004418b83130d0a003c2e6801502c201146c0809d136101160088077002a058418983170d0a1a9c0078045015e0e540a7814b1ef5011600780c2803701045fc810115b202944ca4011801e004400d802d8d560604004401b802200560bb88270e0a1a9c00786ab001218c405080bc802301dc008800728b6192c2e686a7018e05dc4138705001e1aac318812b022e00540618509003e377c05680a6802b05841ca814f1bea084413840118b9a1a9c00880770c9605dc41587a7001e010407d8b6317f246a45c74011818e47fc1448c0d071a0a24157811e801f004403b800f0dd6057c00780150c8e006c0939394802b011491c400f807e1aac1b1802d001e00547ec8d15258a119481b400f807e003401691a3104e1d9c3558363003609542f3800f00ea48e43038bc3053d01d68d1882b0f4e149c3558363237e01d48de8053015501d603e90bd01b5003e2f3803f0c8e0bfc162800f0ad64a02016c6470036003401f86ab06c6023c2f386b3104e1d9c12a802d001e2ee403a829e801f0bfc16a921f001d023e01f86471d5a005481e8fd905fe0b548f59251011d038658c803e8187010482340a599fe2d8a04ec17710561e9c4108791221601045d18af9078a050c1cc890b16f1003604e800d0022281c7468a02813b0104500400d813a00bc05289bd13a226fc62889cd0c8e0032052c2e50036095418f88490f0a463c4ee409d813a01040528077016e0e2c59383d2814b027403b804118d602da04ec0a5013a275a052c9c113aa459400d409d9a8a281a02ec0e1029101060528041020e027402e807d163e2f4487f8f170caa20ac3298bcd0f4e14949c08b58814b010408781070c96)))) (q (q (ReplayFast.packedGroup 6 0x19c17f8013004a09b403382ff1eb500d600185c70c8e1b9c0458927079604d43a4403380ee00c60188a07005e00c456f8003004a00cc5cb8b2f006a2fe40678bfd197a20745384035a286097c03280c10f0620343fc8669020e177a019c003004a2cbc080803300e62ff40678d2b17f100ce01292b5020100c601780311516000c29c8025000604041d08084806300b40198031006a00940018101284a159418483a10d321b9c29c85b3017616dc2728ceb040a37bc19787a30f3e0a643c587bf059640842908116806b000c01281011402033c60c8a0280630094001810100661b9c01a80310a72015c4d74035804a0e5c0804031804a000c08080330dce14e41e980bb0122213c01889e08067000c012802f13ae04040198b29019e2cac9768655172e00d45188563048900d600186e7013500ce0018025005e275c08086e701ca324c5188b0101223fea018c1b7023900be0778002805b000c03b802d11fa000c0128be302022c8c1d089fb1aaa033c5ef402d804a01dc5f1810117ba00b459183a115a634ac4fd402d91fa000a015caf71bd900a634b869917bd00960a68002803f029c9154015871e383c32582af09c60cf40278384801b17740b8400b9a0e404408480fb201a447480540059a22406c0889024800701d400f800300da0052001c005002a002c0018076801700540148015012e00541c9800b00ee00d401580c9044e31ac019918514861dcc006877d01e200bc01e8c1d211e035c2b2866b1975002e00a817f0316005400680bd007a01dc01a802b005a2dec64480650be60ea41d58763101a02240058665053619a407480d9008d008e9e68024802b007c01e801500a20054011803502761bb403a83950202054405f839d00ea30b432583950f2203349378225042a0a843b793ac802b040403a8005006a0e74800802a80273d64007c0db19b5002e12f829e800f036c6854005800a191c00340098f4e1dec00a400580ee002c00480130c920014368822700aa028401680250b9a003c33f8319052200c447787290aed00c6113800b071e167c018837b0ee600ba018c22725aa0fba007c00b0026192405e826d005a1734368800500aa089c0128003001e00c447792d511fe18c40b48e06806315dc89e84e123ea19141be80d6804b00942db40159b720aea009c1310029003e0058005001a003c0188013005f089c995933d11dd004e1c78023001600bc2ad8013010100c61c7800b006100be2ad8098801f0e3c005800520ae088408f8f48800b0e3c053800f005e04f401c90a1070e18d400280c5015a010201cc38f014e04f4017800b0d0a0c6c0628093007200c63b982270011009639385768037446c00d402380160142009c387031e0e0a003c03d001e001c05f86550cca202c8478c9f0ade0292003c00f0016014401e802b00ee04c4080855b013a06241c780750012049c6968a190b8a01c433486650d4e13943298c670046001c0c8810b20f9003e053800f0126032c06980d5004a00140988582801f0e3c064800f006204f40178013008301ec563803880270e3c017813d002616a43b98119007100c605680c30009003e1c780c9001e030c00280c509c24972007c02f071e04f401887731812383401c8387001e45ec69d40318dda084c091402f811a02c406240158012002e1c7804101660094017818d014e0644025801506f6192c0058031077e01bc85e91951e8235fc46886a700ba04cc063404ba3da010418980b3009620e47518653007a040465a8070809743cc0208075060e00bc0598ccf0063192c012804f09c500be0208031005e01041c793bf008202cc01280a90146012c05680ab01b9012e0078013011a0612020c041014e0e3c15788c702760e1404980c303521bb2020c07d025a05cc3764005814e0012018c2211d2900be2ad809c805b01040b080bf001a000c01680b710cd00b600680bf005a00bc2bf8030808302cc05f80410006003405f80bd268a1fd440688670096199a020c00d0006195401880b90081000e001814d003d000e07e822700060494887839303a21bac11385b901e602cc09884ab016a00844d492d509fa035c26a9359015d012e04f808e8007049488780030dd603c470180d1044e0e4c0e884390095000e09282270726074488781290242216c6f180b30726089c3758131000601641e7843922fe02be05986eb18d604bc07180bd276e02ba090c1210b3e353a02cc26d00b2193405a41298166089c375839306020fba093c07500a2096c01540af815e3dc2090d10f159203cc37582270e4e13f42558130823f03442bb400387e6032407882dd000501f62ac855b00f900fe234803e8237119c01f411788d600fa089c459007d044622b803e821f116c01f410988ba00fa083c461007d03ee231803e81d7115401f40db88ca00fa063c53d0a2500162aa8004818b155c00240c389060012058c485000902b62bc8004815715ec00240a7832a0012046c50f000901ee288800480e71a7c87c406f811a031202ac21300dd00ce05983e48047050430c401f805601dc05580a700460034867824b084a108c00f805502c60a8406180510cca20343ba8d7100e9008e2eb80ab007a029c03b88bf0c92120401181610a1211f400f80ad1dae12cc3188d2902ba139403d8a9d073a3aba00fc19b003e) (q (ReplayFast.packedGroup 6 0xfa011c8a100ee03f40468099005e01c40118021004e00b4076948b004900866fd8295004200dc21780e0804b2284012402380e203f40468099005e0704013802d01ca430401180258066012a011c38f1dbd001e003807701fa0234047802f0046024403340239142015a003c8a100ee03f4046802f000e0f4c05b80cb004a1394757400781fa023400380d5004600ac68e8fe501ce038ca63402b805e0a5a011c0fd011a0264047802f011202cc02d80d30382009c016810f004634ec0be9138800f03f4046802f00e20704013802d01da00ac003802f0112009c07e867b0cfe023404c808f0b761c9c08780f90cc2080469d80af227a1912015c0711fc9001e017808906e60e3c015804a80032b7c0008076800b281c140944b0ec60a6a000c00100a202dc0034001800200140638006800b00040028bf50c763dfa002c0050126281c017805d182e051440e80d0800b193c01780f1018602a420180ee800301c40028a0700ee023c07e80cf0cfa19ec04d864d068a17a4051807f020600ec13580011a09026e0498309140e402453880cb1bfe13945a14093805e2cba020c04115bd01ee57a92ed00f501be063807680cf02ec05b811480b301dc0678b2a80af015c67e80e880af26b4074405180ce03a200cc2350031012e1bc80e8807f134c2bb403982364dfc01f40018072000201dc7b1000100c68978000805b0594000402782d6000200ec0930001004e0378000801f0004007802d004e05ac03a84270026007485f8cf901b63fa200ec0010026009c0378075001e109c0538fea80270004013806f02d6004c00e810704f100760008013004e01bc01690bf1ffd004e0138075001e00b400e804b0075003e013807500b2003c03b805500ae00f412f809c801f01dc0008027005a05ac03a809300de08142d9809100261594018826d00e2014400780c880b30404016c02d09f20884000802700ea1394049804f807a016402b402d8002009c049808d005a134402780910136054a027c001004e4e84272816b00ea01bc10280ab04da013c7ad80fb19b502ae000802700ea09b49d0802d09a21394102804f24a23d4a027ceb5017900b60008027218e01bc1028155005a4e84027847714d2294c48f404f89ca3ad4027402d8002009c049806f02aa026c8638091011202ec314802c804f00040b78026813b001c019803d011631244bb4027811a009a04bc25f00ad01b60558d2d1d6d01ae04c80e08063000404d806b1d9602f2013c111012d001e018899a80030004002c09900ed000600280710002044c7ea4001800a0004038811f26823f42000c11f000a01c47ea8001000e01dc047801d004e301c2dd4027800a01c47e7400b811e15942d9400581ae047c0028077011e0274315864f01ea03ca002c11f000e0004050811f000e00049a0800500ee023c08e862b1f723a442f385e3004e32cc176838d0112002a013c02701ae4bcc08b8119011a0364036817b20e1045e07180e71ec5009e06b8297011a01b436886d3004d001608b8004823f0234088806c8227044c075810900023f3c88c8cf4823b027403b411981ae0a5a008c0110525043e04785b6800f0464087911d000e409208cc119003a036c6844119a036041c688410f8226043c6884117822e342c07d9016822f03ac0848d0881eb03d4047806d180e455498a4115811600cc4cd92ed132d035e06b80768223023c03b40e589ee02d2005c0e50015042e01989968207023c96492850b650406065807680771c4c5fc4025804a05b2001c03b0005033e067800281fb422c00140f38206000a078c115000503be681800281d300941ba40e7804a47aa072c025148d038e012919e81b31b2c00140d7945a000a06ac02522cd034e0128cc681a3009458340cd804a1caa065cd4f000503262f68002818f268400140c5804a2592061cd57000503060128b08817f009458540bd804a0b6205dc025172d02e601292ea816f4bec00140b5a5ee000a059c0251dfd02c60128ca0815f009472940ab804a3352054c46d0005029e0129194814b309400140a3a66a000a050c02525890276366800281370d7c00140998a72000a04bc6c50005024e3608002811f1b9c001408d8d46000a045c0250201022601283ba810b00941824081804a2ad203ec025138101ee0128ab280eb189c0014073804a2a12038c02505fd01be361800280db1b24001405d804a2e7a02dc025189d014601282ff04da3d62025c00300ee353c001804b00ee0004019899506be000c01280550066040402880cf074235544cb404b80ee012c00186e700b3020c02a8669101a2c4409d89ae80a3000c6a7805080af00cc4ca4055806624ea028c03312d5013e0128b88809b0094a60404b80ee000c6a7803c808f009454292ed15250106012810107422a2a01ec03312ad00461268ae08003000c0268003004a00f435186cb0d921b4436980011002004409f802505fe3f4a008c01104d90006001803d219a40cc68781092046183c00080fb20320cec81c86cb0be644a48f38f65028e016c9f88db1227e1c2c870403da0660104023803d1a1d011e02380f71fa5011e020920d2181010681190330212343c075901925ba3f4a01ec0fb223a406201cc0030072042480285e70d76039c726403980063fe42f386bb01ce148a009c02504da) (ReplayFast.packedGroup 5 0xbc00f8a71003e005c0048cbd165d00460178b28801717cc2eb80228013005c03b802f00220004004807515f6004c00540118be600640108647002100660008013011601dc00c801d15f1008600080130be6008431580251f1a0a0400f802f1529007e0008013003e022a012c0250002004c2f9802101723eec91c80e301ce00040098e17009a03dc0ab40258002004c03b808f0be6008400c86530caa2be401a92390bba4eec01280a1014e16ea012cf8d0bee3fd2011c62b0001008656f802f0a4e000400480750042002c03b40218116149c00fc01d00ed0026017801915f200040458a911bba195457a808b0032003c03a8af9005e0024548400b8116008c0058a92803b1a5c32a934907d6202c102810f211e4ca200cc0190116287401e81a715be010c0178a8a8033000400e813b0079005e4e28007805e001c045400d89ca0402003c00713ae281c184869b074200341e38ecb199a0cbc3d087a30f3e01a4885878b0f7e423c4279021196a01240f581050cb64fc400c913f002e1c2c165851f0a421bf41fd8038801b0814004c20f003d001e0038a07011634b44e2400780ee281c0038001003a004c045805513ae26bc4e28c4913c20e3c1898009102a19a49a484e51406003c2dd4007800200744e2800713c20e3409c400780ee281c04591810efa423c00e8013073a1e044608205054216dc2b286e50dc6194c9d68028800301dc012808f004200040038255005e00ac006809100da3fea006c0fd0d1a023433e8099005e0224013800c805703f404780df011a031c110810d072a14fc0eb947b005a01aa006c08f008a1df484786e318da15945ef80310c5215bc0064027805e02c2012c00701fa023488d8025237a28a41364021805e0104010402580a60184035402180ee03f40468099000e0954000802f004a01ec3f9802115250096017800100ee03f4046802700fa0094040402780ee00040178ed9000e009c3298e00804f3ab4030808f247201e443f91bc804b4bb46aa8072803f01dc04c810e800f00bc0038041003d008e54983a10101007e00f800700ee026407e808d005e00040238d5500430204005d4251d5e1394005401f800e01dc07e808d000200bc4de807d18322732003c001005e001c00f808b0742275a00fc007114201dc07e808d01320004017801f018202fc066825f00ca16fc3ac8f80803f001c1cc88a100ee03f433f808d0132023c017802301aa02449fa8297003e00840128dfb10820212012c099004e043a010c09903f6008405684d309ba4c6c6f98062804303f40468099011e00bc06e822b0b7634c45aa8020803f032c052801f031a))) (q (ReplayFast.packedGroup 3 0x1dc00080131fc63f7c07581091fba005467b400d8016000403a800500de042a005c00b0012001c0068077002e00040098023001e022c0878565284a004200bc001002600240038023001e01dc04380b4801b2fe40068082802b044401d400b8046044403b80010026003c2dd84e5009d00160458019003a00bc002800b002a25bc00a80090032005c00e802f000a17cc0a2881d0189005608880191f720012005c06f0222193c97680ff01890016017801d002e002c0048077000a00544b680971a590056052805f0195001600e800b134600bc00480170032002c5a08005028a09541cc8015018100760d380328033) (q (ReplayFast.packedGroup 2 0x1c53f4009805e002c0028058800f002c004800704b6000c0008075000a34b46e68bd90f061c1404a400d8016000403a8005000600240178007078a3abc3d0809f22162c846e68a608007002c0178077000201d400980050c9a0034038801b0206004400180bf0112003a008c00b000201d4002810a801f) (ReplayFast.packedGroup 1 0x8b000a000c005800100ea01dc00380c72069001e004800b000201d4002800d0742)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38745 : (runProg 6 (evenMask 217) (s38745,get4 s38745 0) p38745).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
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
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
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
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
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
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h24 h28 h30 h42 h46 h52 h56 h64 h76 h84 h87 h90 h100 h106 h107 h117 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38745 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3787,(R (R Z7725 u24 24) u52 52),(R u1 Z3 1)⟩,⟨(R u71 Z751 71),(R (R (R Z5151 u42 42) u84 84) u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1675 1),(R Z5794 u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2642,Z7088,Z2642,Z2642⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z4162 u84 84),Z7847,(R (R Z190 u84 84) u100 100)⟩,⟨Z926,(R Z5312 u127 127),Z926,Z926⟩,⟨(R u117 Z1905 117),Z6716,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2961 121),(R Z7241 u24 24),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z386,Z4527,Z386,Z386⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R Z5421 u42 42) u106 106),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z6835 u24 24),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3328,Z7416,Z3328,Z3328⟩⟩,⟨⟨Z602,Z4986,Z602,Z602⟩,⟨(R Z1495 u125 125),(R Z5596 u100 100),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6943,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3566,(R Z7562 u52 52),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3859,(R Z7748 u28 28),(R u65 Z22 65)⟩,⟨(R u76 Z797 76),(R Z5200 u90 90),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1738 u42 42),(R Z5986 u24 24),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2661,(R Z7123 u24 24),Z2661,Z2661⟩⟩,⟨⟨Z286,Z4246,Z286,Z286⟩,⟨Z1023,(R Z5334 u90 90),Z1023,Z1023⟩,⟨Z1956,Z6742,Z1956,Z1956⟩,⟨(R u57 Z3034 57),Z7262,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4599 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5459,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2207,(R Z6861 u52 52),Z2207,Z2207⟩,⟨Z3380,Z7454,Z3380,Z3380⟩⟩,⟨⟨Z649,Z5040,Z649,Z649⟩,⟨Z1560,Z5638,Z1560,Z1560⟩,⟨Z2486,(R Z6984 u24 24),Z2486,Z2486⟩,⟨Z3615,(R Z7596 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3931,(R (R Z7766 u28 28) u52 52),(R u1 Z38 1)⟩,⟨(R u65 Z840 65),Z5227,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,Z6318,Z1788,Z1788⟩,⟨(R (R u117 Z2769 117) u125 125),Z7153,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4322 u100 100),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5361 u90 90) u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1987 7),(R Z6762 u52 52),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3115,Z7295,Z3115,Z3115⟩⟩,⟨⟨Z519,(R Z4921 u90 90),Z519,Z519⟩,⟨Z1377,(R Z5498 u127 127),Z1377,Z1377⟩,⟨(R u46 Z2304 46),Z6887,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3441,Z7482,Z3441,Z3441⟩⟩,⟨⟨Z681,(R (R Z5075 u84 84) u90 90),Z681,Z681⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z5691 u100 100),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R u57 Z2515 57),Z7017,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3656,(R Z7636 u24 24),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4084 u42 42) u106 106),Z7811,(R u65 Z71 65)⟩,⟨Z882,Z5263,Z882,Z882⟩,⟨Z1831,(R (R Z6562 u28 28) u52 52),Z1831,Z1831⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z7179,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4434 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1121,(R (R Z5383 u90 90) u107 107),Z1121,Z1121⟩,⟨(R u71 Z2023 71),Z6799,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7355 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4947 u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u76 Z1439 76),(R (R Z5544 u42 42) u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6912,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3505,(R Z7523 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5105 u42 42) u84 84) u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1649,(R (R (R Z5759 u42 42) u106 106) u107 107),Z1649,Z1649⟩,⟨Z2589,Z7056,Z2589,Z2589⟩,⟨Z3732,(R Z7700 u24 24),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3824,(R (R Z7730 u24 24) u52 52),(R u1 Z7 1)⟩,⟨(R Z779 u12 12),(R Z5166 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1695 65),(R (R Z5810 u107 107) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2646,(R Z7096 u24 24),Z2646,Z2646⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4184 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z940,(R Z5316 u90 90),Z940,Z940⟩,⟨Z1924,Z6724,Z1924,Z1924⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7246 u24 24) u52 52),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4562 u42 42) u106 106),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u57 Z1239 57),Z5425,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2097 57),(R Z6840 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3341,(R Z7435 u24 24),Z3341,Z3341⟩⟩,⟨⟨Z621,(R Z5000 u100 100),Z621,Z621⟩,⟨(R Z1499 u125 125),(R (R (R Z5608 u42 42) u106 106) u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2454,Z6954,Z2454,Z2454⟩,⟨Z3574,(R Z7581 u24 24),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3863,(R (R Z7752 u28 28) u52 52),(R u65 Z26 65)⟩,⟨(R u76 Z801 76),(R (R Z5207 u90 90) u127 127),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R (R Z1760 u100 100) u106 106),Z6014,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7130 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z290,(R Z4264 u90 90),Z290,Z290⟩,⟨(R Z1049 u53 53),(R (R Z5340 u90 90) u100 100),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1963,(R Z6746 u52 52),Z1963,Z1963⟩,⟨(R (R Z3069 u107 107) u127 127),Z7273,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R (R Z4619 u107 107) u127 127),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1355,(R (R Z5467 u42 42) u106 106),Z1355,Z1355⟩,⟨Z2247,(R Z6867 u52 52),Z2247,Z2247⟩,⟨Z3386,Z7464,Z3386,Z3386⟩⟩,⟨⟨Z653,(R Z5059 u84 84),Z653,Z653⟩,⟨Z1566,(R Z5661 u100 100),Z1566,Z1566⟩,⟨Z2490,(R Z6989 u24 24),Z2490,Z2490⟩,⟨Z3620,Z7607,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4052 u84 84),Z7778,(R u1 Z43 1)⟩,⟨(R u65 Z849 65),(R Z5235 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6374,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7157,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4335 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1105,(R Z5366 u90 90),Z1105,Z1105⟩,⟨(R u7 Z1995 7),Z6772,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3120,Z7302,Z3120,Z3120⟩⟩,⟨⟨(R Z545 u107 107),Z4931,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1384,(R Z5512 u107 107),Z1384,Z1384⟩,⟨Z2332,(R Z6891 u28 28),Z2332,Z2332⟩,⟨Z3449,Z7489,Z3449,Z3449⟩⟩,⟨⟨Z689,(R (R Z5080 u84 84) u90 90),Z689,Z689⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R Z5710 u42 42) u106 106),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),Z7027,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3666,(R (R Z7650 u28 28) u52 52),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4095,Z7823,(R u7 (R u1 Z100 1) 7)⟩,⟨Z909,(R (R Z5270 u42 42) u106 106),Z909,Z909⟩,⟨(R Z1842 u52 52),(R Z6622 u52 52),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),(R Z7186 u52 52),(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4473 u42 42) u100 100) u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1126,(R Z5392 u90 90),Z1126,Z1126⟩,⟨(R u56 Z2036 56),Z6811,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u126 Z3303 126),Z7367,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4954 u100 100),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5550 u42 42) u106 106) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2404,(R Z6921 u24 24),Z2404,Z2404⟩,⟨Z3515,Z7532,Z3515,Z3515⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5117 u42 42) u84 84) u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1653,(R (R Z5763 u42 42) u106 106),Z1653,Z1653⟩,⟨Z2607,Z7063,Z2607,Z2607⟩,⟨Z3754,(R Z7707 u24 24),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3829,(R Z7737 u28 28),(R u1 Z14 1)⟩,⟨(R u76 Z785 76),(R Z5181 u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1703 65),Z5823,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2651,Z7104,Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4203,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5321 u90 90),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1931,Z6733,Z1931,Z1931⟩,⟨(R u57 Z3020 57),(R Z7251 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4571 u42 42) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),(R Z5434 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2128 121),(R Z6844 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3355,(R Z7440 u24 24),Z3355,Z3355⟩⟩,⟨⟨Z631,(R (R Z5013 u42 42) u106 106),Z631,Z631⟩,⟨(R u126 Z1541 126),(R (R Z5612 u42 42) u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2461,Z6963,Z2461,Z2461⟩,⟨Z3591,(R Z7588 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,(R (R Z7757 u28 28) u52 52),(R u65 Z30 65)⟩,⟨Z808,(R (R Z5212 u42 42) u106 106),Z808,Z808⟩,⟨(R (R Z1764 u100 100) u106 106),(R Z6094 u52 52),(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z7143 u52 52),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z294,(R (R (R Z4274 u42 42) u90 90) u106 106),Z294,Z294⟩,⟨(R u117 Z1067 117),(R Z5344 u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1972 u110 110),(R Z6753 u24 24),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7277,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4666,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1364 u28 28),(R (R Z5480 u107 107) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z6876 u52 52),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3413,Z7469,Z3413,Z3413⟩⟩,⟨⟨(R u46 Z659 46),(R (R Z5064 u84 84) u107 107),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1580,(R (R (R Z5667 u42 42) u100 100) u106 106),Z1580,Z1580⟩,⟨Z2500,(R Z6996 u28 28),Z2500,Z2500⟩,⟨Z3641,Z7614,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4063,Z7791,(R u65 Z63 65)⟩,⟨(R u65 Z856 65),Z5242,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1817 u107 107),Z6422,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 Z2818 126),Z7163,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4374 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1109,(R (R Z5372 u90 90) u127 127),Z1109,Z1109⟩,⟨(R u71 Z2010 71),(R Z6783 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3201 126),Z7313,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4939 u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1389,Z5516,Z1389,Z1389⟩,⟨(R (R Z2342 u110 110) u125 125),Z6895,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3472,(R Z7513 u24 24),Z3472,Z3472⟩⟩,⟨⟨(R Z701 u110 110),(R (R (R Z5087 u84 84) u90 90) u127 127),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1638,(R (R (R Z5716 u42 42) u106 106) u127 127),Z1638,Z1638⟩,⟨(R u121 Z2548 121),(R Z7032 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3691,(R (R Z7690 u24 24) u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4136 u84 84),(R Z7828 u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5276 u42 42) u106 106) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1893,(R Z6666 u52 52),Z1893,Z1893⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7200 u52 52),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4490 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1143 7),(R Z5401 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u56 Z2049 56),(R Z6819 u28 28),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3318,Z7379,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z592 76),Z4966,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1475,Z5564,Z1475,Z1475⟩,⟨Z2423,Z6925,Z2423,Z2423⟩,⟨Z3522,(R Z7544 u52 52),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z736 71),(R Z5125 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1657,(R (R Z5769 u42 42) u106 106),Z1657,Z1657⟩,⟨Z2612,(R Z7072 u28 28),Z2612,Z2612⟩,⟨Z3763,(R Z7712 u24 24),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3835,(R Z7743 u28 28),(R u1 Z18 1)⟩,⟨(R u76 Z791 76),(R Z5195 u90 90),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1724,(R Z5852 u127 127),Z1724,Z1724⟩,⟨Z2657,(R Z7119 u24 24),Z2657,Z2657⟩⟩,⟨⟨Z268,(R (R Z4215 u42 42) u106 106),Z268,Z268⟩,⟨Z973,(R (R Z5328 u90 90) u100 100),Z973,Z973⟩,⟨(R u46 Z1939 46),(R Z6738 u28 28),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u57 Z3030 57),(R (R Z7255 u28 28) u52 52),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4587 u42 42) u106 106) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),Z5438,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2196,Z6849,Z2196,Z2196⟩,⟨Z3373,(R Z7446 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z641,(R (R Z5019 u42 42) u106 106),Z641,Z641⟩,⟨Z1553,Z5626,Z1553,Z1553⟩,⟨(R u46 Z2469 46),(R Z6969 u52 52),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3610,(R Z7592 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3883,(R Z7762 u28 28),(R u65 Z34 65)⟩,⟨(R u1 Z819 1),(R Z5221 u127 127),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1770,Z6202,Z1770,Z1770⟩,⟨(R u117 Z2761 117),Z7149,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z298,(R Z4292 u90 90),Z298,Z298⟩,⟨(R (R Z1097 u24 24) u30 30),(R (R Z5351 u90 90) u127 127),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z1977,Z6758,Z1977,Z1977⟩,⟨Z3104,(R Z7285 u52 52),Z3104,Z3104⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4905 u84 84) u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1372,Z5486,Z1372,Z1372⟩,⟨(R u76 Z2287 76),(R Z6881 u52 52),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3425,Z7473,Z3425,Z3425⟩⟩,⟨⟨(R u46 Z667 46),(R Z5071 u84 84),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R Z1600 u87 87),(R (R Z5673 u100 100) u107 107),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R Z2504 u110 110),Z7006,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3647,Z7627,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4079,(R Z7801 u52 52),(R u65 Z67 65)⟩,⟨Z873,(R Z5256 u100 100),Z873,Z873⟩,⟨Z1823,(R (R Z6526 u24 24) u52 52),Z1823,Z1823⟩,⟨(R u56 Z2833 56),Z7167,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4422 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1115,(R (R (R Z5376 u42 42) u90 90) u106 106),Z1115,Z1115⟩,⟨(R u71 Z2018 71),Z6789,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3208 126),Z7336,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4943 u90 90) u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1393,(R (R Z5532 u42 42) u106 106),Z1393,Z1393⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6899 u52 52),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3498,(R Z7517 u24 24),Z3498,Z3498⟩⟩,⟨⟨Z705,(R Z5094 u84 84),Z705,Z705⟩,⟨Z1642,(R Z5746 u127 127),Z1642,Z1642⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7046,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3725,(R (R (R Z7695 u24 24) u28 28) u52 52),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z4152 u42 42) u84 84) u106 106),Z7843,(R Z163 u12 12)⟩,⟨Z918,Z5298,Z918,Z918⟩,⟨Z1899,(R Z6710 u52 52),Z1899,Z1899⟩,⟨(R u121 Z2953 121),(R Z7217 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4514 u42 42) u106 106),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1149 7),(R (R Z5407 u90 90) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z6831 u24 24),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3323,(R Z7409 u52 52),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z596 76),Z4971,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1484,(R Z5576 u127 127),Z1484,Z1484⟩,⟨Z2429,(R Z6936 u28 28),Z2429,Z2429⟩,⟨Z3531,(R Z7555 u52 52),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z745 71),(R Z5146 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),(R (R (R Z5778 u42 42) u106 106) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2634 u52 52),Z7079,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3780,(R (R Z7716 u24 24) u52 52),Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3789,(R Z7727 u24 24),(R u1 Z4 1)⟩,⟨Z754,(R (R (R Z5152 u42 42) u84 84) u106 106),Z754,Z754⟩,⟨(R u65 Z1689 65),(R (R Z5795 u107 107) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2643,Z7090,Z2643,Z2643⟩⟩,⟨⟨Z194,(R Z4168 u84 84),(R Z7849 u52 52),Z194⟩,⟨Z928,(R Z5313 u90 90),Z928,Z928⟩,⟨(R u117 Z1911 117),(R Z6720 u24 24),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2962 121),(R Z7243 u24 24),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z387,(R (R (R Z4554 u42 42) u106 106) u107 107),Z387,Z387⟩,⟨(R (R Z1232 u87 87) u120 120),(R Z5422 u107 107),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z6836 u24 24),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3333,Z7418,Z3333,Z3333⟩⟩,⟨⟨Z609,Z4989,Z609,Z609⟩,⟨(R Z1496 u125 125),(R (R Z5597 u100 100) u127 127),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2451 u127 127),(R Z6944 u52 52),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3568,Z7563,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3860,(R Z7749 u28 28),(R u65 Z23 65)⟩,⟨Z798,(R Z5201 u90 90),Z798,Z798⟩,⟨Z1744,(R Z5990 u28 28),Z1744,Z1744⟩,⟨Z2663,(R Z7124 u24 24),Z2663,Z2663⟩⟩,⟨⟨Z287,(R Z4251 u127 127),Z287,Z287⟩,⟨Z1044,(R Z5335 u90 90),Z1044,Z1044⟩,⟨Z1957,Z6743,Z1957,Z1957⟩,⟨(R u121 Z3046 121),Z7267,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z436,(R Z4602 u107 107),Z436,Z436⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z5464 u42 42) u106 106) u107 107),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2209,Z6864,Z2209,Z2209⟩,⟨Z3382,Z7456,Z3382,Z3382⟩⟩,⟨⟨Z650,(R Z5046 u127 127),Z650,Z650⟩,⟨Z1562,(R Z5642 u127 127),Z1562,Z1562⟩,⟨Z2487,(R Z6985 u24 24),Z2487,Z2487⟩,⟨Z3616,Z7601,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3935 u42 42) u106 106),Z7769,(R u1 Z39 1)⟩,⟨(R u65 Z843 65),Z5229,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1789,Z6322,Z1789,Z1789⟩,⟨(R (R u117 Z2770 117) u125 125),Z7154,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4330 u42 42) u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z5362 u90 90) u100 100) u127 127),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z6764,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3117,(R Z7297 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u76 Z522 76),Z4922,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1378,(R Z5502 u127 127),Z1378,Z1378⟩,⟨Z2306,Z6888,Z2306,Z2306⟩,⟨Z3443,(R Z7484 u52 52),Z3443,Z3443⟩⟩,⟨⟨Z683,(R (R (R Z5076 u84 84) u90 90) u100 100),Z683,Z683⟩,⟨Z1606,(R (R Z5692 u100 100) u127 127),Z1606,Z1606⟩,⟨(R u57 Z2522 57),Z7018,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3661,(R Z7639 u24 24),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z88,(R Z4086 u107 107),Z7812,Z88⟩,⟨Z884,Z5266,Z884,Z884⟩,⟨Z1833,Z6602,Z1833,Z1833⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z7181,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4442,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1123,(R (R Z5388 u90 90) u107 107),Z1123,Z1123⟩,⟨Z2024,(R Z6804 u52 52),Z2024,Z2024⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7357 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z4951 u90 90) u127 127),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5545 u42 42) u106 106),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z6915 u52 52),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3509,(R Z7524 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u7 Z716 7),(R Z5107 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1650,(R (R (R (R Z5760 u42 42) u106 106) u107 107) u127 127),Z1650,Z1650⟩,⟨Z2598,(R Z7058 u28 28),Z2598,Z2598⟩,⟨Z3735,(R Z7701 u24 24),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3826,(R Z7733 u28 28),(R u1 Z9 1)⟩,⟨(R Z780 u12 12),(R Z5167 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1698 65),(R (R Z5816 u107 107) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2647,(R Z7097 u28 28),Z2647,Z2647⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4187 u84 84) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z941,(R (R (R Z5317 u42 42) u90 90) u106 106),Z941,Z941⟩,⟨Z1925,Z6726,Z1925,Z1925⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7247 u24 24),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4566 u42 42) u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1242 57),Z5426,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2099 57),(R Z6841 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3351,(R Z7436 u24 24),Z3351,Z3351⟩⟩,⟨⟨Z625,(R (R Z5002 u42 42) u106 106),Z625,Z625⟩,⟨(R u126 Z1530 126),(R (R Z5609 u42 42) u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u46 Z2456 46),(R Z6957 u52 52),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3575,(R Z7583 u24 24),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3864,(R Z7753 u28 28),(R u65 Z27 65)⟩,⟨(R u76 Z802 76),Z5208,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1761 u100 100),(R Z6022 u52 52),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z7132 u28 28),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z291,(R (R Z4266 u90 90) u100 100),Z291,Z291⟩,⟨Z1054,(R Z5341 u90 90),Z1054,Z1054⟩,⟨Z1966,Z6747,Z1966,Z1966⟩,⟨Z3071,Z7274,Z3071,Z3071⟩⟩,⟨⟨(R (R Z464 u12 12) u42 42),Z4628,(R (R Z464 u12 12) u42 42),(R (R Z464 u12 12) u42 42)⟩,⟨Z1358,(R (R Z5468 u42 42) u106 106),Z1358,Z1358⟩,⟨Z2248,Z6871,Z2248,Z2248⟩,⟨Z3388,Z7465,Z3388,Z3388⟩⟩,⟨⟨Z654,(R Z5060 u84 84),Z654,Z654⟩,⟨Z1569,(R (R (R (R Z5663 u42 42) u100 100) u106 106) u107 107),Z1569,Z1569⟩,⟨Z2497,(R (R Z6990 u24 24) u52 52),Z2497,Z2497⟩,⟨Z3632,Z7609,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4055,Z7779,(R u1 Z44 1)⟩,⟨(R u65 Z851 65),(R (R Z5237 u42 42) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1814 u100 100),(R Z6394 u52 52),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7158,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4342,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1106,(R Z5367 u90 90),Z1106,Z1106⟩,⟨(R u7 Z1996 7),Z6773,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3121,(R Z7305 u52 52),Z3121,Z3121⟩⟩,⟨⟨(R u76 Z573 76),(R Z4936 u127 127),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1385,Z5513,Z1385,Z1385⟩,⟨Z2334,Z6892,Z2334,Z2334⟩,⟨Z3469,(R Z7491 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z692,(R (R Z5081 u84 84) u90 90),Z692,Z692⟩,⟨Z1633,(R (R Z5711 u42 42) u106 106),Z1633,Z1633⟩,⟨(R u121 Z2542 121),Z7028,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3670,Z7668,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4099,Z7824,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5271 u42 42) u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1843 u52 52),Z6634,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u57 Z2939 57),(R Z7191 u24 24),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4474 u42 42) u100 100) u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1127,(R Z5395 u90 90),Z1127,Z1127⟩,⟨(R u56 Z2042 56),Z6813,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z3306 126),Z7370,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z4956 u42 42) u106 106),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5552 u107 107),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2406,(R Z6922 u28 28),Z2406,Z2406⟩,⟨Z3517,(R Z7537 u52 52),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z723 7),(R Z5119 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1654,(R (R Z5766 u42 42) u106 106),Z1654,Z1654⟩,⟨Z2608,Z7065,Z2608,Z2608⟩,⟨Z3756,(R Z7708 u24 24),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3830,(R Z7738 u28 28),(R u1 Z15 1)⟩,⟨Z787,(R (R Z5182 u84 84) u127 127),Z787,Z787⟩,⟨(R u65 Z1704 65),Z5826,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2652,(R Z7105 u52 52),Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4205 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5322 u90 90),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u46 Z1933 46),Z6734,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u57 Z3021 57),(R Z7252 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4583 u42 42) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1274 121),Z5435,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6845 u28 28),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3357,(R (R Z7442 u24 24) u52 52),Z3357,Z3357⟩⟩,⟨⟨Z632,(R (R Z5014 u42 42) u106 106),Z632,Z632⟩,⟨(R u126 Z1542 126),(R (R Z5615 u42 42) u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2463,Z6965,Z2463,Z2463⟩,⟨Z3593,(R Z7589 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3880,(R Z7759 u28 28),(R u65 Z31 65)⟩,⟨Z811,Z5214,Z811,Z811⟩,⟨Z1765,Z6138,Z1765,Z1765⟩,⟨(R u117 Z2746 117),Z7145,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨Z295,(R (R (R Z4275 u42 42) u90 90) u106 106),Z295,Z295⟩,⟨(R Z1070 u87 87),(R Z5346 u90 90),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R Z1974 u110 110),(R Z6754 u28 28),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7281 u52 52),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z493,(R Z4670 u127 127),Z493,Z493⟩,⟨(R Z1365 u28 28),Z5481,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2266 u12 12) u42 42),Z6878,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3415,Z7470,Z3415,Z3415⟩⟩,⟨⟨(R u46 Z661 46),(R Z5065 u84 84),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1582,(R (R (R Z5670 u42 42) u100 100) u106 106),Z1582,Z1582⟩,⟨(R Z2501 u110 110),(R Z6997 u28 28),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3642,(R Z7616 u52 52),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4064,(R Z7792 u52 52),(R u65 Z64 65)⟩,⟨Z859,(R Z5246 u127 127),Z859,Z859⟩,⟨Z1819,(R Z6486 u52 52),Z1819,Z1819⟩,⟨Z2825,Z7164,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4383 u42 42) u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1110,(R (R (R (R Z5373 u42 42) u90 90) u106 106) u107 107),Z1110,Z1110⟩,⟨(R u71 Z2012 71),Z6785,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3203 126),(R Z7322 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z4940 u90 90) u100 100),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1390,(R (R (R Z5522 u42 42) u100 100) u106 106),Z1390,Z1390⟩,⟨(R (R Z2344 u110 110) u125 125),Z6896,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3475,(R Z7514 u24 24),Z3475,Z3475⟩⟩,⟨⟨(R Z702 u110 110),(R Z5088 u84 84),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1639,Z5726,Z1639,Z1639⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7034 u52 52),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3692,(R (R Z7692 u24 24) u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4148 u84 84),Z7831,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z915 u90 90),Z5286,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1894 u53 53),(R Z6682 u52 52),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 Z2949 121),Z7203,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4494 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1145 7),(R (R Z5402 u90 90) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2052,Z6822,Z2052,Z2052⟩,⟨Z3319,(R Z7400 u24 24),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z593 76),(R Z4967 u100 100),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1476,Z5570,Z1476,Z1476⟩,⟨Z2425,(R Z6930 u52 52),Z2425,Z2425⟩,⟨Z3524,Z7547,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5126 u84 84) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1658,(R (R Z5772 u42 42) u106 106),Z1658,Z1658⟩,⟨Z2613,Z7073,Z2613,Z2613⟩,⟨Z3775,(R Z7713 u24 24),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3840,(R Z7744 u28 28),(R u65 Z19 65)⟩,⟨Z794,(R (R Z5196 u90 90) u100 100),Z794,Z794⟩,⟨(R Z1734 u42 42),(R Z5868 u127 127),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2658,(R Z7120 u24 24),Z2658,Z2658⟩⟩,⟨⟨Z269,(R (R Z4216 u42 42) u106 106),Z269,Z269⟩,⟨(R (R (R Z992 u24 24) u28 28) u52 52),(R Z5329 u90 90),(R (R (R Z992 u24 24) u28 28) u52 52),(R (R (R Z992 u24 24) u28 28) u52 52)⟩,⟨(R u46 Z1942 46),Z6739,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u57 Z3031 57),Z7258,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4590 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),(R (R (R Z5444 u42 42) u100 100) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2197,Z6853,Z2197,Z2197⟩,⟨Z3375,(R Z7448 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z644,(R (R (R Z5020 u42 42) u106 106) u127 127),Z644,Z644⟩,⟨Z1554,Z5627,Z1554,Z1554⟩,⟨Z2472,Z6973,Z2472,Z2472⟩,⟨Z3611,(R Z7593 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z35,Z3886,(R Z7763 u28 28),Z35⟩,⟨(R u1 Z821 1),Z5222,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1773,Z6206,Z1773,Z1773⟩,⟨(R u117 Z2764 117),(R Z7150 u52 52),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4311 u90 90) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R Z5352 u90 90) u100 100),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R u7 Z1981 7),Z6759,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3106,Z7286,Z3106,Z3106⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4911 u42 42) u84 84) u106 106),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1373,(R Z5487 u127 127),Z1373,Z1373⟩,⟨(R (R (R Z2289 u100 100) u106 106) u107 107),Z6884,(R (R (R Z2289 u100 100) u106 106) u107 107),(R (R (R Z2289 u100 100) u106 106) u107 107)⟩,⟨Z3427,Z7479,Z3427,Z3427⟩⟩,⟨⟨(R u46 Z670 46),(R (R Z5072 u84 84) u127 127),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R (R Z1601 u87 87) u127 127),(R (R (R Z5679 u100 100) u107 107) u127 127),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R Z2506 u110 110),Z7009,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3649,Z7629,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4080,Z7802,(R u65 Z68 65)⟩,⟨Z875,(R (R Z5257 u100 100) u127 127),Z875,Z875⟩,⟨Z1825,(R Z6538 u28 28),Z1825,Z1825⟩,⟨(R u56 Z2834 56),(R Z7168 u52 52),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4430 u42 42) u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1116,(R (R (R Z5377 u42 42) u90 90) u106 106),Z1116,Z1116⟩,⟨(R u71 Z2019 71),(R Z6795 u24 24),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R (R Z7343 u24 24) u28 28),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4944 u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u76 Z1426 76),Z5534,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6900,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3500,(R Z7518 u24 24),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z707 7),(R Z5096 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1643,(R (R (R Z5754 u42 42) u106 106) u107 107),Z1643,Z1643⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7048,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3726,(R (R Z7696 u24 24) u28 28),Z3726,Z3726⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4154 u84 84) u107 107),(R Z7844 u52 52),Z164⟩,⟨Z919,Z5301,Z919,Z919⟩,⟨(R u117 Z1900 117),Z6713,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2955 121),Z7220,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4515 u42 42) u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1222,(R (R Z5411 u90 90) u127 127),Z1222,Z1222⟩,⟨(R Z2078 u100 100),(R Z6832 u24 24),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3324,(R Z7412 u24 24),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z597 76),(R Z4978 u127 127),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1485,(R Z5580 u127 127),Z1485,Z1485⟩,⟨Z2431,Z6937,Z2431,Z2431⟩,⟨Z3534,Z7557,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R (R Z5148 u42 42) u84 84) u106 106) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1669 1),(R (R Z5781 u42 42) u106 106),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2635 u52 52),(R Z7080 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3783,(R Z7717 u24 24),Z3783,Z3783⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3822,(R (R Z7728 u24 24) u52 52),(R u1 Z5 1)⟩,⟨Z758,(R (R (R Z5155 u42 42) u84 84) u106 106),Z758,Z758⟩,⟨(R u65 Z1692 65),(R Z5800 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2644,Z7092,Z2644,Z2644⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4172 u84 84),(R Z7851 u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨Z935,(R Z5314 u90 90),Z935,Z935⟩,⟨(R u117 Z1914 117),(R Z6721 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2963 121),(R Z7244 u24 24),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4559 u42 42) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),Z5423,(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨Z2083,(R (R Z6837 u24 24) u52 52),Z2083,Z2083⟩,⟨Z3335,Z7427,Z3335,Z3335⟩⟩,⟨⟨Z615,(R Z4990 u127 127),Z615,Z615⟩,⟨(R Z1497 u125 125),(R (R Z5598 u42 42) u106 106),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6946,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3570,(R Z7568 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3861,(R Z7750 u28 28),(R u65 Z24 65)⟩,⟨Z799,(R Z5203 u90 90),Z799,Z799⟩,⟨Z1757,Z5998,Z1757,Z1757⟩,⟨Z2665,(R (R Z7126 u24 24) u52 52),Z2665,Z2665⟩⟩,⟨⟨Z288,(R Z4255 u90 90),Z288,Z288⟩,⟨(R Z1046 u53 53),(R Z5338 u90 90),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1960,Z6744,Z1960,Z1960⟩,⟨(R u121 Z3048 121),Z7268,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z440,(R Z4614 u107 107),Z440,Z440⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5465 u42 42) u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2212,Z6865,Z2212,Z2212⟩,⟨Z3384,Z7461,Z3384,Z3384⟩⟩,⟨⟨Z651,(R (R Z5057 u84 84) u90 90),Z651,Z651⟩,⟨Z1563,(R Z5646 u127 127),Z1563,Z1563⟩,⟨Z2488,(R Z6987 u24 24),Z2488,Z2488⟩,⟨Z3617,Z7602,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3939 u107 107),Z7773,(R u1 Z40 1)⟩,⟨(R u65 Z845 65),Z5230,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1790,(R Z6342 u52 52),Z1790,Z1790⟩,⟨(R (R u117 Z2771 117) u125 125),Z7155,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4331 u42 42) u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1103,(R (R (R Z5363 u42 42) u90 90) u106 106),Z1103,Z1103⟩,⟨(R u7 Z1992 7),(R Z6768 u24 24),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3118,Z7298,Z3118,Z3118⟩⟩,⟨⟨(R u76 Z525 76),Z4924,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1379,(R Z5509 u100 100),Z1379,Z1379⟩,⟨Z2310,Z6889,Z2310,Z2310⟩,⟨Z3445,Z7485,Z3445,Z3445⟩⟩,⟨⟨Z684,(R (R (R (R Z5078 u42 42) u84 84) u90 90) u106 106),Z684,Z684⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R Z5708 u42 42) u106 106) u107 107),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),(R Z7020 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3663,(R (R Z7641 u24 24) u52 52),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4087 u107 107),(R Z7813 u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨Z887,(R (R (R Z5268 u42 42) u106 106) u107 107),Z887,Z887⟩,⟨Z1836,Z6610,Z1836,Z1836⟩,⟨(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),Z7183,(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4450,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1124,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1124,Z1124⟩,⟨Z2030,(R Z6807 u24 24),Z2030,Z2030⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7359 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z586 76),Z4952,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1447,(R (R Z5546 u42 42) u106 106),Z1447,Z1447⟩,⟨Z2401,Z6919,Z2401,Z2401⟩,⟨Z3510,(R Z7526 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R u7 Z719 7),(R Z5108 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1651,(R (R Z5761 u42 42) u106 106),Z1651,Z1651⟩,⟨Z2599,Z7059,Z2599,Z2599⟩,⟨Z3750,(R (R Z7703 u24 24) u52 52),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3827,(R Z7734 u28 28),(R u1 Z12 1)⟩,⟨(R Z783 u12 12),(R Z5170 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1700 65),Z5817,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2648,Z7100,Z2648,Z2648⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4195,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z943,(R (R Z5318 u90 90) u107 107),Z943,Z943⟩,⟨(R u46 Z1926 46),Z6728,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z3018,(R Z7249 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4567 u42 42) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1244 57),(R Z5431 u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2100 57),(R Z6842 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3352,(R Z7437 u24 24),Z3352,Z3352⟩⟩,⟨⟨Z628,Z5010,Z628,Z628⟩,⟨(R u126 Z1535 126),(R (R Z5610 u42 42) u106 106),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u46 Z2458 46),Z6959,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3579,(R Z7584 u24 24),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3866,(R Z7754 u28 28),(R u65 Z28 65)⟩,⟨(R u76 Z803 76),Z5209,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R Z1762 u100 100) u106 106),Z6030,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R (R Z2716 u84 84) u100 100),(R (R Z7135 u28 28) u52 52),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨Z292,(R Z4271 u90 90),Z292,Z292⟩,⟨(R u117 Z1056 117),(R (R (R Z5342 u42 42) u90 90) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1969,Z6748,Z1969,Z1969⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7275,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z467 76),Z4644,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1361,(R (R Z5471 u42 42) u106 106),Z1361,Z1361⟩,⟨Z2250,Z6874,Z2250,Z2250⟩,⟨Z3390,(R Z7466 u52 52),Z3390,Z3390⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z5061 u84 84) u100 100),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1574,(R (R (R Z5665 u42 42) u100 100) u106 106),Z1574,Z1574⟩,⟨Z2498,(R Z6992 u28 28),Z2498,Z2498⟩,⟨Z3633,(R Z7610 u52 52),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4059 u90 90),(R Z7780 u52 52),(R u1 Z45 1)⟩,⟨(R u65 Z853 65),Z5239,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z6410 u28 28),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u126 Z2815 126),Z7160,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4344,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1107,(R Z5368 u90 90),Z1107,Z1107⟩,⟨(R u7 Z1997 7),Z6780,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3123,(R Z7309 u24 24),Z3123,Z3123⟩⟩,⟨⟨(R u76 Z574 76),(R Z4937 u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1386,Z5514,Z1386,Z1386⟩,⟨Z2336,Z6893,Z2336,Z2336⟩,⟨Z3470,Z7503,Z3470,Z3470⟩⟩,⟨⟨Z695,(R (R Z5083 u84 84) u90 90),Z695,Z695⟩,⟨Z1634,(R (R Z5712 u42 42) u106 106),Z1634,Z1634⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7029 u52 52),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3689,(R (R Z7688 u24 24) u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4114,(R Z7825 u52 52),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5272 u42 42) u106 106),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1844 u52 52),Z6638,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u57 Z2941 57),Z7195,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4475 u42 42) u100 100) u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1128,(R (R Z5396 u90 90) u127 127),Z1128,Z1128⟩,⟨(R u56 Z2044 56),(R Z6816 u52 52),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7377,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z590 76),Z4960,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5558 u107 107) u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2407,Z6923,Z2407,Z2407⟩,⟨Z3519,Z7539,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z725 7),(R Z5121 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1655,(R (R (R Z5767 u42 42) u106 106) u127 127),Z1655,Z1655⟩,⟨Z2610,(R Z7066 u52 52),Z2610,Z2610⟩,⟨Z3757,(R Z7709 u24 24),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3832,(R (R Z7739 u28 28) u52 52),(R u1 Z16 1)⟩,⟨Z788,(R Z5193 u90 90),Z788,Z788⟩,⟨Z1712,(R Z5837 u127 127),Z1712,Z1712⟩,⟨Z2655,Z7111,Z2655,Z2655⟩⟩,⟨⟨Z247,(R Z4208 u100 100),Z247,Z247⟩,⟨(R Z967 u84 84),(R (R Z5326 u90 90) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u46 Z1935 46),Z6735,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u57 Z3022 57),(R Z7253 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4584 u42 42) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),Z5436,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2191,(R (R Z6846 u28 28) u52 52),Z2191,Z2191⟩,⟨Z3359,(R Z7444 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z635,(R (R Z5015 u42 42) u106 106),Z635,Z635⟩,⟨(R u126 Z1546 126),(R (R (R Z5616 u42 42) u106 106) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u46 Z2465 46),Z6966,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3594,(R Z7590 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R Z7760 u28 28),(R u65 Z32 65)⟩,⟨(R u1 Z814 1),Z5216,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1767,Z6142,Z1767,Z1767⟩,⟨(R u117 Z2755 117),Z7147,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z296,(R (R Z4278 u90 90) u107 107),Z296,Z296⟩,⟨Z1076,(R Z5347 u90 90),Z1076,Z1076⟩,⟨(R Z1975 u110 110),Z6756,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3102,Z7283,Z3102,Z3102⟩⟩,⟨⟨Z506,(R Z4706 u127 127),Z506,Z506⟩,⟨Z1369,Z5482,Z1369,Z1369⟩,⟨(R Z2267 u12 12),(R Z6879 u52 52),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3422,Z7471,Z3422,Z3422⟩⟩,⟨⟨Z663,(R Z5066 u84 84),Z663,Z663⟩,⟨Z1585,(R (R (R (R Z5671 u42 42) u100 100) u106 106) u127 127),Z1585,Z1585⟩,⟨(R Z2502 u110 110),(R Z6998 u28 28),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3644,Z7623,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4067,Z7798,(R u65 Z65 65)⟩,⟨Z864,(R Z5247 u100 100),Z864,Z864⟩,⟨Z1820,(R (R Z6494 u24 24) u28 28),Z1820,Z1820⟩,⟨(R u56 Z2830 56),(R Z7165 u52 52),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4384 u42 42) u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1113,(R (R (R Z5374 u42 42) u90 90) u106 106),Z1113,Z1113⟩,⟨(R u71 Z2013 71),Z6786,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3204 126),Z7325,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4941 u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1391,(R Z5524 u100 100),Z1391,Z1391⟩,⟨(R (R Z2345 u110 110) u125 125),Z6897,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3489,(R Z7515 u24 24),Z3489,Z3489⟩⟩,⟨⟨(R Z703 u110 110),(R Z5089 u84 84),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1640,Z5732,Z1640,Z1640⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7042 u24 24),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3696,(R (R Z7693 u24 24) u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4150 u42 42) u84 84) u106 106),(R Z7835 u52 52),Z141⟩,⟨(R (R Z916 u84 84) u90 90),Z5290,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1895 u53 53),(R Z6694 u52 52),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u121 Z2951 121),(R Z7205 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4506 u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1146 7),(R Z5403 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2058,(R (R Z6829 u24 24) u28 28),Z2058,Z2058⟩,⟨Z3321,Z7404,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z594 76),Z4968,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1478,(R Z5571 u127 127),Z1478,Z1478⟩,⟨Z2426,Z6934,Z2426,Z2426⟩,⟨Z3528,Z7548,Z3528,Z3528⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R (R Z5128 u42 42) u84 84) u100 100) u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1659,(R (R (R Z5773 u42 42) u106 106) u127 127),Z1659,Z1659⟩,⟨Z2625,Z7075,Z2625,Z2625⟩,⟨Z3776,(R Z7714 u24 24),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R Z7745 u28 28),(R u65 Z20 65)⟩,⟨(R u76 Z795 76),(R (R (R Z5198 u42 42) u90 90) u106 106),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1735,Z5958,Z1735,Z1735⟩,⟨Z2659,(R Z7121 u24 24),Z2659,Z2659⟩⟩,⟨⟨Z270,(R Z4219 u107 107),Z270,Z270⟩,⟨(R (R (R Z995 u24 24) u28 28) u52 52),(R (R (R Z5330 u42 42) u90 90) u106 106),(R (R (R Z995 u24 24) u28 28) u52 52),(R (R (R Z995 u24 24) u28 28) u52 52)⟩,⟨Z1951,Z6740,Z1951,Z1951⟩,⟨(R u57 Z3032 57),Z7260,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4594 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1282 u90 90),(R (R Z5453 u100 100) u127 127),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2198,(R Z6854 u52 52),Z2198,Z2198⟩,⟨Z3376,(R Z7450 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z646,(R Z5021 u107 107),Z646,Z646⟩,⟨Z1557,Z5630,Z1557,Z1557⟩,⟨(R Z2479 u64 64),(R (R Z6982 u24 24) u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3613,(R Z7594 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3898,(R (R Z7764 u28 28) u52 52),(R u1 Z36 1)⟩,⟨(R u1 Z823 1),(R Z5223 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1776,(R Z6226 u52 52),Z1776,Z1776⟩,⟨(R (R u117 Z2766 117) u125 125),Z7151,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4312 u90 90) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1099 u24 24) u54 54),(R (R (R (R Z5353 u42 42) u90 90) u100 100) u106 106),(R (R Z1099 u24 24) u54 54),(R (R Z1099 u24 24) u54 54)⟩,⟨(R u7 Z1984 7),Z6760,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3107,(R Z7288 u52 52),Z3107,Z3107⟩⟩,⟨⟨(R Z517 u12 12),(R Z4915 u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1375,(R Z5493 u127 127),Z1375,Z1375⟩,⟨Z2295,Z6885,Z2295,Z2295⟩,⟨Z3428,Z7480,Z3428,Z3428⟩⟩,⟨⟨Z679,(R (R Z5073 u84 84) u90 90),Z679,Z679⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z5680 u100 100),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2507,Z7011,Z2507,Z2507⟩,⟨Z3651,(R Z7630 u52 52),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4082 u42 42) u106 106),Z7808,(R u65 Z69 65)⟩,⟨Z877,(R (R Z5258 u42 42) u106 106),Z877,Z877⟩,⟨Z1827,(R Z6542 u28 28),Z1827,Z1827⟩,⟨(R Z2851 u53 53),(R Z7170 u52 52),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z4431 u42 42) u106 106),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1118,(R (R (R Z5380 u42 42) u90 90) u106 106),Z1118,Z1118⟩,⟨(R u71 Z2021 71),(R Z6796 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3231,(R Z7346 u24 24),Z3231,Z3231⟩⟩,⟨⟨(R u76 Z582 76),(R Z4945 u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1427,(R (R (R Z5542 u42 42) u106 106) u107 107),Z1427,Z1427⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6905,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3501,(R (R Z7520 u24 24) u52 52),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5101 u84 84) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1644,(R (R (R Z5755 u42 42) u106 106) u107 107),Z1644,Z1644⟩,⟨(R (R Z2585 u54 54) u58 58),Z7050,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3727,(R Z7697 u24 24),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4158 u84 84),Z7845,(R Z165 u12 12)⟩,⟨Z922,(R Z5302 u127 127),Z922,Z922⟩,⟨Z1902,Z6714,Z1902,Z1902⟩,⟨(R u121 Z2956 121),(R Z7239 u24 24),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4516 u42 42) u106 106),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5417 u90 90) u127 127),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z6833 u24 24),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3325,(R Z7413 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u76 Z598 76),(R Z4979 u100 100),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1487,(R Z5587 u100 100),Z1487,Z1487⟩,⟨(R (R Z2448 u107 107) u127 127),Z6939,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3563,(R Z7559 u52 52),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5149 u42 42) u84 84) u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1672 1),(R (R (R Z5782 u42 42) u106 106) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2638 u52 52),Z7081,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3784,(R Z7718 u24 24),Z3784,Z3784⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,(R Z7729 u24 24),(R u1 Z6 1)⟩,⟨Z773,(R (R (R (R Z5156 u42 42) u84 84) u106 106) u127 127),Z773,Z773⟩,⟨(R u65 Z1694 65),(R (R Z5801 u107 107) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2645,(R Z7093 u52 52),Z2645,Z2645⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4182 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z938,(R (R Z5315 u90 90) u100 100),Z938,Z938⟩,⟨Z1919,Z6723,Z1919,Z1919⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7245 u24 24),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4560 u42 42) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1235,Z5424,Z1235,Z1235⟩,⟨(R u57 Z2095 57),(R Z6839 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3339,(R (R Z7434 u24 24) u28 28),Z3339,Z3339⟩⟩,⟨⟨Z620,(R (R (R Z4992 u42 42) u100 100) u106 106),Z620,Z620⟩,⟨(R Z1498 u125 125),Z5606,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6948 u24 24),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3572,(R (R Z7578 u24 24) u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3862,(R Z7751 u28 28),(R u65 Z25 65)⟩,⟨Z800,(R Z5206 u90 90),Z800,Z800⟩,⟨(R (R Z1759 u100 100) u106 106),Z6002,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨Z2694,(R Z7128 u28 28),Z2694,Z2694⟩⟩,⟨⟨Z289,(R Z4260 u90 90),Z289,Z289⟩,⟨(R Z1047 u53 53),(R (R Z5339 u90 90) u127 127),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1962,Z6745,Z1962,Z1962⟩,⟨(R u121 Z3059 121),(R Z7270 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4618 u107 107) u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1341,(R (R Z5466 u42 42) u106 106),Z1341,Z1341⟩,⟨Z2242,Z6866,Z2242,Z2242⟩,⟨Z3385,Z7463,Z3385,Z3385⟩⟩,⟨⟨Z652,(R Z5058 u84 84),Z652,Z652⟩,⟨Z1564,(R (R (R Z5653 u42 42) u100 100) u106 106),Z1564,Z1564⟩,⟨Z2489,(R Z6988 u24 24),Z2489,Z2489⟩,⟨Z3619,(R Z7603 u52 52),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4051 u84 84),Z7777,(R u1 Z42 1)⟩,⟨(R u65 Z847 65),(R Z5234 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1791,Z6370,Z1791,Z1791⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7156 u52 52),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4334 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1104,(R Z5365 u90 90),Z1104,Z1104⟩,⟨(R u7 Z1993 7),(R Z6769 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3119,Z7300,Z3119,Z3119⟩⟩,⟨⟨Z531,(R (R Z4927 u42 42) u106 106),Z531,Z531⟩,⟨Z1381,(R (R Z5511 u42 42) u106 106),Z1381,Z1381⟩,⟨(R Z2321 u61 61),(R Z6890 u24 24),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3446,(R Z7486 u52 52),Z3446,Z3446⟩⟩,⟨⟨Z686,(R (R (R Z5079 u84 84) u90 90) u107 107),Z686,Z686⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5709 u42 42) u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7021,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3665,(R Z7643 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4092,(R Z7815 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨Z897,(R (R Z5269 u42 42) u106 106),Z897,Z897⟩,⟨(R Z1839 u52 52),Z6614,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64),Z7185,(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64),(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4469 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1125,(R Z5391 u90 90),Z1125,Z1125⟩,⟨(R u56 Z2033 56),(R Z6808 u28 28),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u126 Z3302 126),(R (R Z7360 u28 28) u52 52),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z587 76),Z4953,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1461,(R (R Z5549 u42 42) u106 106),Z1461,Z1461⟩,⟨Z2402,Z6920,Z2402,Z2402⟩,⟨Z3512,(R (R Z7529 u28 28) u52 52),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5114 u84 84) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1652,(R (R Z5762 u42 42) u106 106),Z1652,Z1652⟩,⟨Z2602,Z7061,Z2602,Z2602⟩,⟨Z3752,(R Z7705 u24 24),Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3828,(R Z7736 u28 28),(R u1 Z13 1)⟩,⟨(R Z784 u12 12),(R Z5172 u84 84),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u65 Z1701 65),Z5821,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2649,Z7102,Z2649,Z2649⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4199,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z958,(R Z5319 u90 90),Z958,Z958⟩,⟨Z1928,Z6731,Z1928,Z1928⟩,⟨(R u57 Z3019 57),(R Z7250 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4570 u42 42) u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1245 57),(R (R Z5433 u42 42) u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2126 121),(R Z6843 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3353,(R Z7439 u24 24),Z3353,Z3353⟩⟩,⟨⟨Z629,(R (R (R Z5012 u42 42) u106 106) u107 107),Z629,Z629⟩,⟨(R u126 Z1536 126),(R (R Z5611 u42 42) u106 106),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2459,(R Z6961 u28 28),Z2459,Z2459⟩,⟨Z3589,(R (R Z7586 u24 24) u52 52),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3868,(R Z7756 u28 28),(R u65 Z29 65)⟩,⟨Z804,(R Z5210 u100 100),Z804,Z804⟩,⟨(R Z1763 u106 106),Z6074,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z7138,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z293,(R Z4272 u90 90),Z293,Z293⟩,⟨(R u117 Z1058 117),(R (R Z5343 u90 90) u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1971 u110 110),Z6749,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7276 u52 52),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z477 76),Z4654,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1363 u28 28),(R (R (R Z5472 u42 42) u106 106) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2259,Z6875,Z2259,Z2259⟩,⟨Z3412,Z7467,Z3412,Z3412⟩⟩,⟨⟨Z657,(R (R (R Z5063 u42 42) u84 84) u106 106),Z657,Z657⟩,⟨Z1578,(R (R (R Z5666 u42 42) u100 100) u106 106),Z1578,Z1578⟩,⟨Z2499,(R Z6994 u28 28),Z2499,Z2499⟩,⟨Z3635,Z7613,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4060 u90 90),Z7787,(R u65 Z62 65)⟩,⟨(R u65 Z854 65),Z5241,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6418,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u126 Z2816 126),(R Z7161 u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4362,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1108,(R Z5371 u90 90),Z1108,Z1108⟩,⟨(R u71 Z2007 71),(R Z6782 u24 24),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3200 126),Z7312,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4938 u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1388,Z5515,Z1388,Z1388⟩,⟨Z2339,Z6894,Z2339,Z2339⟩,⟨Z3471,(R (R Z7512 u24 24) u28 28),Z3471,Z3471⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z5086 u84 84) u90 90),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1637,(R (R Z5715 u42 42) u106 106),Z1637,Z1637⟩,⟨(R u121 Z2547 121),Z7030,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3690,(R (R Z7689 u24 24) u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4128 u84 84) u90 90),Z7826,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z913 u84 84),(R (R Z5275 u42 42) u106 106),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1871,(R Z6646 u52 52),Z1871,Z1871⟩,⟨(R u57 Z2946 57),Z7197,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4486 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1141 7),(R Z5397 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u56 Z2047 56),(R Z6818 u24 24),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3317,Z7378,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z591 76),(R Z4965 u127 127),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5560,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2413,Z6924,Z2413,Z2413⟩,⟨Z3521,Z7542,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z733 71),(R Z5122 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1656,(R (R Z5768 u42 42) u106 106),Z1656,Z1656⟩,⟨Z2611,Z7070,Z2611,Z2611⟩,⟨Z3762,(R (R Z7710 u24 24) u52 52),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3833,(R Z7741 u28 28),(R u1 Z17 1)⟩,⟨(R u76 Z790 76),(R Z5194 u90 90),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1713,(R Z5846 u127 127),Z1713,Z1713⟩,⟨Z2656,Z7113,Z2656,Z2656⟩⟩,⟨⟨Z267,Z4209,Z267,Z267⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5327 u90 90),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1937,(R Z6737 u24 24),Z1937,Z1937⟩,⟨(R u57 Z3029 57),(R Z7254 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4586 u42 42) u106 106) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),Z5437,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2194,(R Z6847 u28 28),Z2194,Z2194⟩,⟨Z3372,(R Z7445 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z638,(R (R Z5016 u42 42) u106 106),Z638,Z638⟩,⟨(R Z1547 u90 90),(R (R Z5624 u107 107) u127 127),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u46 Z2467 46),Z6968,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3596,(R Z7591 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3882,(R (R Z7761 u28 28) u52 52),(R u65 Z33 65)⟩,⟨(R u1 Z817 1),Z5217,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1768,(R Z6162 u52 52),Z1768,Z1768⟩,⟨(R u117 Z2758 117),Z7148,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z297,(R (R Z4279 u90 90) u107 107),Z297,Z297⟩,⟨Z1082,(R Z5350 u90 90),Z1082,Z1082⟩,⟨(R Z1976 u110 110),Z6757,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3103,Z7284,Z3103,Z3103⟩⟩,⟨⟨Z512,(R Z4904 u84 84),Z512,Z512⟩,⟨Z1370,Z5483,Z1370,Z1370⟩,⟨(R (R Z2268 u12 12) u42 42),Z6880,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3424,(R Z7472 u52 52),Z3424,Z3424⟩⟩,⟨⟨(R u46 Z665 46),(R Z5068 u84 84),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1591,(R (R Z5672 u100 100) u107 107),Z1591,Z1591⟩,⟨(R Z2503 u110 110),(R (R Z6999 u28 28) u52 52),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3645,(R Z7625 u52 52),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4071,Z7799,(R u65 Z66 65)⟩,⟨Z866,(R (R (R Z5248 u42 42) u100 100) u106 106),Z866,Z866⟩,⟨Z1822,(R Z6502 u24 24),Z1822,Z1822⟩,⟨(R u56 Z2832 56),Z7166,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4419 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1114,(R (R (R Z5375 u42 42) u90 90) u106 106),Z1114,Z1114⟩,⟨(R u71 Z2016 71),Z6788,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3206 126),(R Z7332 u24 24),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z579 76),(R (R (R Z4942 u42 42) u90 90) u106 106),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1392,(R (R Z5531 u100 100) u127 127),Z1392,Z1392⟩,⟨(R (R Z2346 u110 110) u125 125),Z6898,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3495,(R Z7516 u24 24),Z3495,Z3495⟩⟩,⟨⟨(R Z704 u110 110),(R (R (R Z5092 u42 42) u84 84) u106 106),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1641,Z5736,Z1641,Z1641⟩,⟨Z2560,Z7045,Z2560,Z2560⟩,⟨Z3722,(R (R Z7694 u24 24) u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z4151 u42 42) u84 84) u106 106),(R Z7838 u52 52),(R Z162 u12 12)⟩,⟨Z917,Z5292,Z917,Z917⟩,⟨(R Z1897 u53 53),(R Z6702 u52 52),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2952 121),(R Z7213 u52 52),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4510 u100 100) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1148 7),(R Z5406 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2071,(R Z6830 u24 24),Z2071,Z2071⟩,⟨Z3322,Z7406,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4969 u42 42) u106 106),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1481,Z5572,Z1481,Z1481⟩,⟨Z2427,(R Z6935 u24 24),Z2427,Z2427⟩,⟨Z3530,(R Z7550 u52 52),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5138 u42 42) u84 84) u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1663 1),(R (R Z5777 u42 42) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2632,Z7077,Z2632,Z2632⟩,⟨Z3778,(R Z7715 u24 24),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3858,(R (R Z7746 u28 28) u52 52),(R u65 Z21 65)⟩,⟨(R u76 Z796 76),(R (R Z5199 u90 90) u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1737 u42 42),Z5962,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2660,(R Z7122 u24 24),Z2660,Z2660⟩⟩,⟨⟨Z272,Z4221,Z272,Z272⟩,⟨(R (R (R Z996 u24 24) u28 28) u52 52),(R Z5332 u90 90),(R (R (R Z996 u24 24) u28 28) u52 52),(R (R (R Z996 u24 24) u28 28) u52 52)⟩,⟨Z1954,Z6741,Z1954,Z1954⟩,⟨(R u57 Z3033 57),Z7261,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4595 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5454 u42 42) u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2202,Z6856,Z2202,Z2202⟩,⟨Z3378,(R (R Z7451 u28 28) u52 52),Z3378,Z3378⟩⟩,⟨⟨Z647,Z5030,Z647,Z647⟩,⟨Z1559,(R Z5637 u127 127),Z1559,Z1559⟩,⟨Z2485,(R Z6983 u24 24),Z2485,Z2485⟩,⟨Z3614,(R (R Z7595 u28 28) u52 52),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3915,(R Z7765 u28 28),(R u1 Z37 1)⟩,⟨(R u1 Z825 1),(R (R Z5225 u42 42) u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1787,Z6266,Z1787,Z1787⟩,⟨(R (R u117 Z2767 117) u125 125),Z7152,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z306 7),Z4316,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R Z5355 u90 90) u100 100),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨(R u7 Z1986 7),Z6761,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3114,(R Z7290 u52 52),Z3114,Z3114⟩⟩,⟨⟨(R Z518 u12 12),(R Z4919 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1376,Z5494,Z1376,Z1376⟩,⟨(R u46 Z2302 46),Z6886,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3430,(R Z7481 u52 52),Z3430,Z3430⟩⟩,⟨⟨Z680,(R (R Z5074 u84 84) u90 90),Z680,Z680⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R Z5686 u100 100) u127 127),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u57 Z2509 57),Z7015,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3654,(R (R Z7633 u24 24) u28 28),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4083 u42 42) u106 106),(R Z7810 u52 52),(R u65 Z70 65)⟩,⟨Z879,Z5260,Z879,Z879⟩,⟨Z1829,(R Z6550 u28 28),Z1829,Z1829⟩,⟨(R u117 Z2863 117),(R Z7178 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z334,(R (R Z4432 u42 42) u106 106),Z334,Z334⟩,⟨Z1119,(R (R (R (R Z5381 u42 42) u90 90) u106 106) u127 127),Z1119,Z1119⟩,⟨(R u71 Z2022 71),Z6798,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7349 u24 24),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4946 u90 90),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u76 Z1430 76),(R (R Z5543 u42 42) u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6906 u24 24),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3503,(R Z7522 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z713 7),(R Z5102 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1646,(R (R (R Z5756 u42 42) u106 106) u107 107),Z1646,Z1646⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7051 u52 52),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3729,(R Z7698 u24 24),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4160 u84 84),(R Z7846 u52 52),(R Z166 u12 12)⟩,⟨Z924,(R Z5306 u127 127),Z924,Z924⟩,⟨(R u117 Z1903 117),Z6715,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2957 121),(R Z7240 u24 24),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4524,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5419 u100 100),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R Z2080 u120 120),(R Z6834 u24 24),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3326,Z7415,Z3326,Z3326⟩⟩,⟨⟨Z599,(R (R Z4981 u42 42) u106 106),Z599,Z599⟩,⟨Z1490,(R (R (R Z5588 u42 42) u100 100) u106 106),Z1490,Z1490⟩,⟨(R Z2449 u107 107),Z6941,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3564,Z7561,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5150 u42 42) u84 84) u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1674 1),(R (R (R Z5788 u42 42) u106 106) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2640,(R Z7084 u24 24),Z2640,Z2640⟩,⟨Z3786,(R Z7723 u24 24),Z3786,Z3786⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38745 ok38745)
